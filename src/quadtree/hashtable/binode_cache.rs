use super::base::{CacheField, ConcurrentHashTable, HashtableSlot, Idx, MAX_ALLOCS_PER_TASK, NULL_IDX};
use super::node_store::NodeStore;
use super::super::{parallel_executors::GcSweepExecutor, status};
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};

pub struct CacheEntry {
    key: (Idx, Idx),
    /// Dual-purpose field: computed binode result or processing data pointer.
    payload: CacheField<(Idx, Idx)>,
    /// Chain pointer (also free-list link when freed).
    next: AtomicU32,
    status: AtomicU8,
}

impl Default for CacheEntry {
    fn default() -> Self {
        Self {
            key: (0, 0),
            payload: CacheField::default(),
            next: AtomicU32::new(NULL_IDX),
            status: AtomicU8::new(0),
        }
    }
}

// SAFETY: Concurrent access is protected by the status state machine
// (for `payload` and `status`) and by atomic chain operations on `next`.
unsafe impl Sync for CacheEntry {}

impl HashtableSlot for CacheEntry {
    fn next(&self) -> &AtomicU32 {
        &self.next
    }
}

impl CacheEntry {
    pub fn key(&self) -> (Idx, Idx) {
        self.key
    }

    pub fn payload(&self) -> &CacheField<(Idx, Idx)> {
        &self.payload
    }

    pub fn status(&self) -> &AtomicU8 {
        &self.status
    }
}

/// Caches results of `StreamLife`'s `update_binode` operation.
///
/// Even and odd levels have separate 32-bit index spaces. A task already
/// carries its level, so the extra index bit costs no space in the queue.
pub struct BinodeCache {
    tables: [ConcurrentHashTable<CacheEntry>; 2],
    capacity: usize,
    length_limit: usize,
}

impl BinodeCache {
    pub fn new(cap_log2: u32, entry_capacity: usize, threads_cnt: usize) -> Self {
        let tables = std::array::from_fn(|_| {
            ConcurrentHashTable::new(cap_log2.saturating_sub(1), entry_capacity, threads_cnt)
        });
        let capacity = entry_capacity.min(tables[0].capacity().saturating_mul(2));
        let length_limit = capacity.saturating_sub(threads_cnt * MAX_ALLOCS_PER_TASK);
        Self { tables, capacity, length_limit }
    }

    fn table(&self, size_log2: u32) -> &ConcurrentHashTable<CacheEntry> {
        &self.tables[(size_log2 & 1) as usize]
    }

    fn hash(&self, key: (Idx, Idx)) -> usize {
        let mut h = (u64::from(key.0) << 32) | u64::from(key.1);
        h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (h ^ (h >> 31)) as usize
    }

    pub fn find(&self, key: (Idx, Idx), size_log2: u32) -> Option<Idx> {
        self.table(size_log2).find(self.hash(key), |slot| slot.key == key)
    }

    pub fn entry(&self, key: (Idx, Idx), size_log2: u32, shard_idx: usize) -> Idx {
        let table = self.table(size_log2);
        let (idx, inserted) = table.find_or_create(
            self.hash(key),
            shard_idx,
            |slot| slot.key == key,
            |slot| unsafe { (*slot).key = key },
        );
        if inserted {
            table.shard(shard_idx).increment();
        }
        idx
    }

    pub fn get(&self, idx: Idx, size_log2: u32) -> &CacheEntry {
        self.table(size_log2).get(idx)
    }

    /// Keep rooted pending work and finished pairs whose keys and results survive node GC.
    /// Workers have joined; run after marking and before recycling node indices.
    pub fn retain_marked<Meta: Default + Sync>(&mut self, nodes: &NodeStore<Meta>) {
        for table in &mut self.tables {
            GcSweepExecutor::new(table).run(|entry| {
                let state = entry.status().load(Ordering::Relaxed);
                if state & status::PENDING != 0 {
                    assert_ne!(state & status::GC_MARK, 0, "pending pair was not rooted");
                    entry.status().store(status::PENDING, Ordering::Relaxed);
                    return false;
                }
                if state != status::FINISHED {
                    return true;
                }
                let (a, b) = entry.key();
                let (x, y) = entry.payload().get_value();
                ![a, b, x, y].into_iter().all(|idx| nodes.get(idx).status.load(Ordering::Relaxed) & status::GC_MARK != 0)
            });
        }
    }

    pub fn clear(&mut self) {
        for table in &mut self.tables {
            table.clear();
        }
    }

    pub fn bytes_total(&self) -> usize {
        self.tables.iter().map(ConcurrentHashTable::bytes_total).sum()
    }

    pub fn len(&self) -> usize {
        self.tables.iter().map(ConcurrentHashTable::len).sum()
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    /// Single-threaded use after all workers have joined.
    pub fn for_each_entry(&self, mut f: impl FnMut(&CacheEntry)) {
        for table in &self.tables {
            table.for_each_idx(|idx| f(table.get(idx)));
        }
    }

    pub fn exceeds_load_factor(&self) -> bool {
        let [even, odd] = self.tables.each_ref().map(|table| table.length.len_upper_bound());
        let per_table = self.tables[0].length_limit;
        even > per_table || odd > per_table || even + odd > self.length_limit
    }
}
