use super::base::{CacheField, ConcurrentHashTable, HashtableSlot, Idx, NULL_IDX, Shard};
use super::node_store::{NodeStore, ShardedRef};
use super::super::{lanes::LaneMask, parallel_executors::GcSweepExecutor, status};
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, Ordering};

mod retention;

pub struct CacheEntry {
    key: (Idx, Idx),
    /// Dual-purpose field: computed binode result or processing data pointer.
    payload: CacheField<(Idx, Idx)>,
    /// Chain pointer (also free-list link when freed).
    next: AtomicU32,
    status: AtomicU8,
    level: u16,
}

impl Default for CacheEntry {
    fn default() -> Self {
        Self {
            key: (0, 0),
            payload: CacheField::default(),
            next: AtomicU32::new(NULL_IDX),
            status: AtomicU8::new(0),
            level: 0,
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

/// Shared only by the workers in one executor run.
pub(in crate::quadtree) struct ChunkBudget<'a> {
    nodes: &'a NodeStore<LaneMask>,
    pairs: &'a BinodeCache,
    pub(super) full: AtomicBool,
}

impl ChunkBudget<'_> {
    pub(super) fn check(&self) {
        if self.pairs.exceeds_budget(self.nodes) {
            self.full.store(true, Ordering::Relaxed);
        }
    }
}

/// Caches results of `StreamLife`'s `update_binode` operation.
pub struct BinodeCache {
    inner: ConcurrentHashTable<CacheEntry>,
    shared_limit: Option<usize>,
}

impl BinodeCache {
    pub fn new(cap_log2: u32, entry_capacity: usize, threads_cnt: usize) -> Self {
        Self {
            inner: ConcurrentHashTable::new(cap_log2, entry_capacity, threads_cnt),
            shared_limit: None,
        }
    }

    /// Sweeping recycles slots within their original table. Only unallocated bytes
    /// can be shared, so count the chunks each table owns, including partial ones.
    pub fn share_budget(&mut self, nodes: &mut NodeStore<LaneMask>, bytes: usize) {
        let nodes = &mut nodes.inner;
        let pairs = &mut self.inner;
        let node_bytes = nodes.chunk_bytes();
        // Even a tiny budget must allow the first pair to be inserted.
        let pair_bytes = pairs.chunk_bytes().max(ConcurrentHashTable::<CacheEntry>::CHUNK_BYTES);
        let used = node_bytes + pair_bytes;
        if used < bytes {
            self.shared_limit = Some(bytes);
            nodes.set_byte_limit(bytes - pair_bytes);
            pairs.set_byte_limit(bytes - node_bytes);
        } else {
            // In-flight tasks can cross the budget. Reuse the chunks under fixed live limits.
            self.shared_limit = None;
            let share = |size: usize| (size as u128 * bytes as u128 / used as u128) as usize;
            nodes.set_byte_limit(share(node_bytes));
            pairs.set_byte_limit(share(pair_bytes));
        }
    }

    pub(in crate::quadtree) fn budget<'a>(&'a self, nodes: &'a NodeStore<LaneMask>) -> Option<ChunkBudget<'a>> {
        self.shared_limit.map(|_| ChunkBudget {
            nodes,
            pairs: self,
            full: AtomicBool::new(self.exceeds_budget(nodes)),
        })
    }

    pub fn exceeds_budget(&self, nodes: &NodeStore<LaneMask>) -> bool {
        // Chunk counts only grow while workers run. The executor checks again after joining.
        self.inner.exceeds_load_factor()
            || self.shared_limit.is_some_and(|limit| nodes.inner.chunk_bytes() + self.inner.chunk_bytes() > limit)
    }

    fn hash(&self, key: (Idx, Idx)) -> usize {
        let mut h = (u64::from(key.0) << 32) | u64::from(key.1);
        h = (h ^ (h >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (h ^ (h >> 31)) as usize
    }

    pub fn find(&self, key: (Idx, Idx)) -> Option<Idx> {
        self.inner.find(self.hash(key), |slot| slot.key == key)
    }

    /// Find or create a cache entry for the given binode key.
    /// Returns `(index, was_inserted)`.
    fn entry_inner(&self, shard: &Shard<'_>, key: (Idx, Idx), size_log2: u32) -> (Idx, bool) {
        self.inner.find_or_create(
            self.hash(key),
            shard,
            |slot| slot.key == key,
            |slot| unsafe {
                (*slot).key = key;
                (*slot).level = u16::try_from(size_log2).unwrap_or(u16::MAX);
            },
        )
    }

    /// Find or create a cache entry. Uses the global (non-sharded) length counter.
    pub fn entry(&self, key: (Idx, Idx), size_log2: u32) -> Idx {
        let (idx, inserted) = self.entry_inner(&Shard::MAIN, key, size_log2);
        if inserted {
            self.inner.increment_length();
        }
        idx
    }

    pub fn get(&self, idx: Idx) -> &CacheEntry {
        self.inner.get(idx)
    }

    pub fn create_ref(&self, shard_idx: usize) -> BinodeCacheRef<'_> {
        ShardedRef {
            base: self,
            shard: Shard { index: shard_idx, budget: None },
            length_shard: self.inner.shard(shard_idx),
        }
    }

    /// Keep pending work, complete selected levels and pairs rooted by the interrupted update.
    /// Workers have joined; run after marking and before recycling node indices.
    pub fn retain_marked(&mut self, nodes: &NodeStore<LaneMask>, min_level: Option<u32>) {
        GcSweepExecutor::new(&mut self.inner).run(|entry| {
            let state = entry.status().load(Ordering::Relaxed);
            if state & status::PENDING != 0 {
                assert_ne!(state & status::GC_MARK, 0, "pending pair was not rooted");
                entry.status().store(status::PENDING, Ordering::Relaxed);
                return false;
            }
            if state != status::FINISHED {
                return true;
            }
            if entry.should_retain(nodes, min_level) {
                return false;
            }
            // Future scans of allocated chunks also see recycled slots.
            entry.status().store(status::NOT_STARTED, Ordering::Relaxed);
            true
        });
    }

    pub fn clear(&mut self) {
        self.inner.clear();
    }

    pub fn bytes_total(&self) -> usize {
        self.inner.bytes_total()
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    pub fn capacity(&self) -> usize {
        self.inner.capacity()
    }

    /// See [`ConcurrentHashTable::for_each_idx`]. Single-threaded use only.
    pub fn for_each_idx(&self, f: impl FnMut(Idx)) {
        self.inner.for_each_idx(f);
    }
}

pub type BinodeCacheRef<'a> = ShardedRef<'a, BinodeCache>;

impl BinodeCacheRef<'_> {
    /// Find or create a cache entry. Uses the per-thread sharded length counter.
    pub fn entry(&self, key: (Idx, Idx), size_log2: u32) -> Idx {
        let (idx, inserted) = self.base.entry_inner(&self.shard, key, size_log2);
        if inserted {
            self.length_shard.increment();
        }
        idx
    }

    pub fn get(&self, idx: Idx) -> &CacheEntry {
        self.base.get(idx)
    }

    pub fn exceeds_load_factor(&self) -> bool {
        self.base.inner.exceeds_load_factor()
    }
}

#[cfg(test)]
mod tests;
