//! # Concurrent chained hashtable with per-thread node chunks
//!
//! ## Layout
//!
//! - A fixed-size **bucket array** of `AtomicU32`. Each bucket holds the
//!   `Idx` of the head of its chain (or `NULL_IDX = 0` for empty).
//! - A fixed-size **chunks table** (`Box<[Chunk<E>]>`). Each `Chunk<E>`
//!   has an `AtomicPtr` to its node storage, lazily allocated on first
//!   claim. `chunks[0]` is reserved (its storage stays null) so that any
//!   `Idx` with `chunk_id == 0` is null.
//! - One **`ThreadState`** per shard, holding the thread's current chunk,
//!   bump-pointer offset within it, and a thread-local free-list head.
//! - A global `next_chunk_id: AtomicU32` bumped via `fetch_add` to claim
//!   new chunks.
//!
//! ## Idx encoding
//!
//! ```text
//! ┌────────────────────────┬────────────────────────┐
//! │       chunk_id         │       offset           │
//! │      32 - CHUNK_LOG2   │      CHUNK_LOG2        │
//! └────────────────────────┴────────────────────────┘
//! ```
//!
//! `Idx = 0` (`chunk_id=0`, offset=0) means null.
//!
//! ## Lock-free `find_or_create`
//!
//! Walk chain → if key matches, return that Idx. Otherwise allocate a new
//! slot from this thread's pool, initialize, set `next` to current head,
//! Release-CAS the bucket head. On CAS failure, walk only the *new*
//! portion of the chain looking for the same key (someone else may have
//! inserted it concurrently); if not found, update `next` to the new head
//! and retry the CAS.
//!
//! Under same-key contention, only the first thread does the CAS; all
//! others find their key on retry. No spinlock; no per-slot lock.

use super::binode_cache::ChunkBudget;
use super::super::sharded_statistics::{LengthShard, ShardedLength};
use crossbeam::utils::CachePadded;
use std::{
    cell::UnsafeCell,
    sync::{
        Mutex,
        atomic::{AtomicPtr, AtomicU32, Ordering},
    },
};

/// Index into a [`ConcurrentHashTable`]. Encoded as `(chunk_id, offset)`;
/// see module-level docs.
pub type Idx = u32;

/// The null Idx. Chunk 0 is reserved (its storage is never allocated), so
/// any encoded Idx with `chunk_id == 0` is null. `Idx::default()` is `0`.
pub const NULL_IDX: Idx = 0;

/// Log2 of the per-chunk node count. 16 → 64 K nodes per chunk.
const CHUNK_LOG2: u32 = 16;
const CHUNK_SIZE: u32 = 1 << CHUNK_LOG2;
const OFFSET_MASK: u32 = CHUNK_SIZE - 1;
// A borrowed free batch occupies less than the existing one-chunk-per-worker reserve.
pub(crate) const RECYCLE_BATCH_SIZE: usize = CHUNK_SIZE as usize / 64;

/// Bound on the number of `find_or_create_*` allocations a worker may issue
/// inside a single `process_task` invocation. The cancellation flag is read
/// only between tasks, so once a task starts it can claim up to this many
/// new slots before observing the flag. Used to size the safety margin
/// between [`ConcurrentHashTable::length_limit`] (cancellation threshold)
/// and the table's hard capacity.
///
/// Recursive lane classification checks the limit before allocating each
/// pseudochild. Other task stages allocate a bounded set of overlapping nodes,
/// dependencies and results, including up to 13 inline base cases with one
/// leaf allocation each; the reserve also covers the current pseudochild.
const MAX_ALLOCS_PER_TASK: usize = 64;

fn allocation_limit(capacity: usize, threads_cnt: usize) -> usize {
    capacity.saturating_sub(threads_cnt.saturating_mul(MAX_ALLOCS_PER_TASK))
}

pub(super) fn chunk_id(idx: Idx) -> u32 {
    idx >> CHUNK_LOG2
}

pub(super) fn offset_in_chunk(idx: Idx) -> u32 {
    idx & OFFSET_MASK
}

pub(super) fn encode_idx(chunk_id: u32, offset: u32) -> Idx {
    assert!(offset < CHUNK_SIZE);
    (chunk_id << CHUNK_LOG2) | offset
}

/// Trait for types that can be stored in a [`ConcurrentHashTable`].
pub trait HashtableSlot: Default + Sync {
    /// The chain pointer (also doubles as free-list link when freed).
    fn next(&self) -> &AtomicU32;
}

/// Union that stores either a type-erased pointer or an inline value.
union PtrOrValue<V: Copy> {
    ptr: *mut u8,
    value: V,
}

/// Dual-purpose cache field storing either processing data (pointer) or
/// a computed result (value). Thread-safe interior mutability via [`UnsafeCell`].
///
/// Used by both [`QuadTreeNode`](crate::quadtree::node::QuadTreeNode) (caches `Idx` results) and
/// [`CacheEntry`](super::CacheEntry) (caches `(Idx, Idx)` binode results).
///
/// Concurrent access is coordinated by the status state machine of the
/// surrounding node/entry (see the `quadtree::status` module docs):
/// - The pointer is installed by the owner during the `PROCESSING` init
///   barrier (no other thread can observe the slot at that point).
/// - While `PENDING` or `ACTIVE` is set, the pointed-to `ProcessingData`
///   is mutated by the owner (during `ACTIVE`, on fields that pushers
///   never touch) and by pushers (only the `dependents` list, under
///   `DEPS_LOCK`).
/// - The owner writes the final value during the `PROCESSING` finish barrier.
///   It stays immutable until GC. For an unrooted node, the worker that claims
///   `STRUCTURE_MARK` can reuse the value until sweep, after all workers join.
pub struct CacheField<V: Copy>(UnsafeCell<PtrOrValue<V>>);

// SAFETY: Protected by the status state machine.
unsafe impl<V: Copy> Sync for CacheField<V> {}

impl<V: Copy> Default for CacheField<V> {
    fn default() -> Self {
        CacheField(UnsafeCell::new(PtrOrValue {
            ptr: std::ptr::null_mut(),
        }))
    }
}

impl<V: Copy> std::fmt::Debug for CacheField<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CacheField").finish()
    }
}

impl<V: Copy> CacheField<V> {
    pub fn get_value(&self) -> V {
        unsafe { (*self.0.get()).value }
    }

    pub fn set_value(&self, v: V) {
        unsafe { (*self.0.get()).value = v }
    }

    /// # Safety
    /// The slot must contain a live pointer of type T, published by the init
    /// barrier. The caller must prevent the finish barrier from replacing it.
    /// Access to the pointee must obey its own field-level synchronization.
    pub unsafe fn get_ptr<T>(&self) -> *mut T {
        unsafe { (*self.0.get()).ptr.cast::<T>() }
    }

    pub fn set_ptr<T>(&self, ptr: *mut T) {
        unsafe { (*self.0.get()).ptr = ptr.cast::<u8>() }
    }
}

/// One chunk's storage. Lazy-allocated on first claim; `storage` is null
/// until then. The `Box<[UnsafeCell<E>]>` is reconstructed from the raw
/// pointer + known length (`CHUNK_SIZE`) in [`Chunk::release`] for drop.
pub(super) struct Chunk<E> {
    storage: AtomicPtr<UnsafeCell<E>>,
}

impl<E> Chunk<E> {
    pub(super) fn new() -> Self {
        Self {
            storage: AtomicPtr::new(std::ptr::null_mut()),
        }
    }

    /// Get a raw pointer to a slot inside this chunk. Caller must have
    /// observed (e.g. via Acquire load through bucket head) that the
    /// chunk has been claimed.
    pub(super) fn slot(&self, offset: u32) -> *mut UnsafeCell<E> {
        let base = self.storage.load(Ordering::Acquire);
        assert!(!base.is_null(), "lookup of Idx in unclaimed chunk");
        unsafe { base.add(offset as usize) }
    }

    /// Drop the storage and reset to null. Single-threaded use only
    /// (called from `clear()` and `Drop`).
    pub(super) fn release(&mut self) {
        let raw = *self.storage.get_mut();
        *self.storage.get_mut() = std::ptr::null_mut();
        if !raw.is_null() {
            unsafe {
                let slice = std::ptr::slice_from_raw_parts_mut(raw, CHUNK_SIZE as usize);
                drop(Box::from_raw(slice));
            }
        }
    }
}

impl<E> Drop for Chunk<E> {
    fn drop(&mut self) {
        self.release();
    }
}

/// Per-thread allocator state. Owner-only mutation; other threads only
/// read via `Idx` lookups (which go through the chunks table, not the
/// thread state).
pub(crate) struct ThreadState {
    /// Chunk this thread is currently allocating from. `0` = none yet.
    pub(super) current_chunk_id: u32,
    /// Bump-pointer offset within `current_chunk_id`.
    pub(super) next_offset_in_chunk: u32,
    /// Head of this thread's free list (or `NULL_IDX` if empty).
    pub(crate) free_list_head: Idx,
}

impl ThreadState {
    pub(super) fn new() -> Self {
        Self {
            current_chunk_id: 0,
            next_offset_in_chunk: 0,
            free_list_head: NULL_IDX,
        }
    }

    pub(super) fn reset(&mut self) {
        *self = Self::new();
    }
}

/// A worker borrows its budget for the duration of one parallel update.
pub(in crate::quadtree) struct Shard<'a> {
    pub(super) index: usize,
    pub(in crate::quadtree) budget: Option<&'a ChunkBudget<'a>>,
}

impl Shard<'_> {
    pub(super) const MAIN: Self = Self { index: 0, budget: None };
}

/// Concurrent chained hashtable backed by per-thread node chunks.
///
/// See module docs for the full design.
pub(crate) struct ConcurrentHashTable<E> {
    /// Bucket array. Each entry is the head Idx of a chain.
    pub(crate) buckets: Box<[AtomicU32]>,
    /// Chunks table. `chunks[0]` is reserved as null; chunks[1..] are
    /// claimed lazily by threads via `next_chunk_id.fetch_add`.
    pub(super) chunks: Box<[Chunk<E>]>,
    /// Bump pointer for chunk claims. Starts at 1 (chunk 0 reserved).
    pub(super) next_chunk_id: AtomicU32,
    /// Per-thread allocator state, padded to keep independent writers off the same cache line.
    pub(crate) thread_states: Box<[CachePadded<UnsafeCell<ThreadState>>]>,
    /// Length tracking (existing sharded mechanism).
    pub(crate) length: ShardedLength,
    /// GC splits recycled slots into batches that any allocating worker can claim.
    pub(crate) recycled_batches: Mutex<Vec<Idx>>,
    /// Cancellation threshold: when `len_upper_bound > length_limit`, callers
    /// stop fetching new tasks. Set below `capacity` by [`MAX_ALLOCS_PER_TASK`]
    /// × `threads_cnt` so that the post-cancel allocation burst can complete
    /// without exceeding `capacity` or exhausting the chunks table.
    pub(super) length_limit: usize,
    /// Current entry limit, including space for tasks already in flight.
    capacity: usize,
    /// Hard ceiling set by the chunk directory at construction.
    max_capacity: usize,
}

// SAFETY:
// - `buckets`, `chunks`, `next_chunk_id`, `length` are all atomic / Sync.
// - `thread_states[i]` is mutated only by shard `i` (or single-threadedly
//   in `clear()`/`Drop`); other threads do not access `thread_states`.
// - `Chunk<E>::storage` is an `AtomicPtr` published with Release before
//   any Idx into the chunk can be observed by other threads.
unsafe impl<E: Sync> Sync for ConcurrentHashTable<E> {}

impl<E: HashtableSlot> ConcurrentHashTable<E> {
    pub(super) const CHUNK_BYTES: usize = CHUNK_SIZE as usize * size_of::<E>();

    /// Create a table with `2^cap_log2` buckets and a separate entry capacity,
    /// capped by what the chunks table can address.
    ///
    /// ## Cancellation budget
    ///
    /// `length_limit = capacity − threads × MAX_ALLOCS_PER_TASK` is the
    /// soft cancellation threshold. A worker observes the threshold only
    /// between tasks; once inside `process_task` it can claim up to
    /// [`MAX_ALLOCS_PER_TASK`] new slots before re-checking. Reserving
    /// `threads × MAX_ALLOCS_PER_TASK` slots of headroom guarantees the
    /// post-cancel burst stays within `capacity`, so we never need to
    /// over-provision chunks beyond what's addressable.
    ///
    /// ## Chunks table sizing
    ///
    /// The table must address `capacity` nodes plus one partial chunk per
    /// thread (each thread can be mid-fill on its own chunk), plus the
    /// reserved chunk 0. The maximum chunk id is `2^(32 - CHUNK_LOG2)`
    /// (the `Idx = (chunk_id, offset)` encoding); when that limit binds
    /// (`entry_capacity ≈ 2^32`), `capacity` is reduced accordingly.
    ///
    /// `threads_cnt` is the number of shards (one `ThreadState` per shard).
    pub(super) fn new(cap_log2: u32, entry_capacity: usize, threads_cnt: usize) -> Self {
        let max_cap_log2 = std::mem::size_of::<Idx>() as u32 * 8;
        assert!(
            cap_log2 <= max_cap_log2,
            "Hashtables bigger than 2^{max_cap_log2} are not supported"
        );
        let bucket_count = 1usize << cap_log2;

        // Hard ceiling from the `Idx` encoding: chunk id fits in
        // `32 - CHUNK_LOG2` bits, so there are `2^(32 - CHUNK_LOG2)` chunk
        // slots in total (chunk 0 reserved as the null sentinel).
        let chunk_id_count = 1usize << (std::mem::size_of::<Idx>() as u32 * 8 - CHUNK_LOG2);
        // Reserve one chunk per shard for partial-chunk in-flight allocations
        // (each thread can have its own current_chunk only partially filled).
        // Plus chunk 0 reserved.
        let max_storage_chunks = chunk_id_count.saturating_sub(1).saturating_sub(threads_cnt);
        let max_storage_nodes = max_storage_chunks * CHUNK_SIZE as usize;

        // Bucket count controls lookup cost; entry capacity controls cancellation.
        let capacity = entry_capacity.min(max_storage_nodes);

        // Pre-allocate enough chunk slots to back `capacity` nodes plus per-
        // thread partial chunks plus the reserved chunk 0. Cap at the hard
        // ceiling.
        let needed_chunks = capacity
            .div_ceil(CHUNK_SIZE as usize)
            .saturating_add(threads_cnt)
            .saturating_add(1)
            .min(chunk_id_count);
        let chunks: Box<[Chunk<E>]> = (0..needed_chunks).map(|_| Chunk::new()).collect();

        let buckets: Box<[AtomicU32]> = (0..bucket_count)
            .map(|_| AtomicU32::new(NULL_IDX))
            .collect();

        let thread_states: Box<[CachePadded<UnsafeCell<ThreadState>>]> = (0..threads_cnt)
            .map(|_| CachePadded::new(UnsafeCell::new(ThreadState::new())))
            .collect();

        Self {
            buckets,
            chunks,
            // Skip chunk 0 (reserved as null sentinel).
            next_chunk_id: AtomicU32::new(1),
            thread_states,
            length: ShardedLength::new(threads_cnt),
            recycled_batches: Mutex::new(Vec::new()),
            length_limit: allocation_limit(capacity, threads_cnt),
            capacity,
            max_capacity: capacity,
        }
    }

    /// Prefetch the bucket head for `hash`.
    pub(super) fn prefetch_bucket(&self, hash: usize) {
        #[cfg(target_arch = "x86_64")]
        unsafe {
            let bucket = hash & (self.buckets.len() - 1);
            let ptr = self.buckets.as_ptr().add(bucket).cast::<i8>();
            std::arch::x86_64::_mm_prefetch(ptr, std::arch::x86_64::_MM_HINT_T0);
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = hash;
    }

    /// Get a reference to the entry at the given `Idx`.
    ///
    /// # Panics
    /// If `idx == NULL_IDX` or its chunk is out of bounds or not yet claimed.
    pub(crate) fn get(&self, idx: Idx) -> &E {
        // TODO: assert_ne!(idx, NULL_IDX, "get(NULL_IDX)");
        let cid = chunk_id(idx);
        let off = offset_in_chunk(idx);
        let slot_ptr = self.chunks[cid as usize].slot(off);
        unsafe { &*(*slot_ptr).get() }
    }

    /// Mutable raw access for the inserting thread, before publication.
    /// SAFETY: caller guarantees no other thread can observe this slot
    /// (i.e. this slot has just been allocated and the publishing CAS
    /// has not yet run).
    pub(super) fn get_uninit_mut(&self, idx: Idx) -> *mut E {
        let cid = chunk_id(idx);
        let off = offset_in_chunk(idx);
        let slot_ptr = self.chunks[cid as usize].slot(off);
        unsafe { (*slot_ptr).get() }
    }

    pub(super) fn find(&self, hash: usize, key_matches: impl Fn(&E) -> bool) -> Option<Idx> {
        let head = self.buckets[hash & (self.buckets.len() - 1)].load(Ordering::Acquire);
        self.find_in_chain(head, &key_matches)
    }

    #[inline]
    fn find_in_chain(&self, mut cur: Idx, key_matches: &impl Fn(&E) -> bool) -> Option<Idx> {
        while cur != NULL_IDX {
            let entry = self.get(cur);
            if key_matches(entry) { return Some(cur); }
            cur = entry.next().load(Ordering::Acquire);
        }
        None
    }

    /// Find an entry matching `key_matches`; if not found, allocate a new
    /// slot, run `init` to populate the key fields, and publish into the
    /// chain via Release-CAS on the bucket head.
    ///
    /// Returns `(idx, was_inserted)`.
    ///
    /// `shard` selects the per-thread allocator (and matters only if
    /// allocation occurs).
    pub(super) fn find_or_create(
        &self,
        hash: usize,
        shard: &Shard<'_>,
        key_matches: impl Fn(&E) -> bool,
        init: impl FnOnce(*mut E),
    ) -> (Idx, bool) {
        let bucket_mask = self.buckets.len() - 1;
        let bucket = hash & bucket_mask;

        // Phase 1: walk chain looking for an existing match.
        let mut head = self.buckets[bucket].load(Ordering::Acquire);
        if let Some(idx) = self.find_in_chain(head, &key_matches) {
            return (idx, false);
        }

        // Phase 2: allocate from this thread's pool; populate fields.
        let new_idx = self.allocate(shard);
        // SAFETY: the freshly-allocated slot is owned by this thread until
        // the publishing CAS in Phase 3.
        let new_ptr = self.get_uninit_mut(new_idx);
        unsafe {
            // Reset all fields to default state (handles free-list reuse
            // where the previous occupant left arbitrary contents).
            std::ptr::write(new_ptr, E::default());
            // Run caller-supplied initializer for the key fields.
            init(new_ptr);
            // Set the chain link.
            (*new_ptr).next().store(head, Ordering::Relaxed);
        }

        // Phase 3: publish via Release-CAS on bucket head.
        loop {
            match self.buckets[bucket].compare_exchange_weak(
                head,
                new_idx,
                Ordering::Release,
                Ordering::Acquire,
            ) {
                Ok(_) => return (new_idx, true),
                Err(actual_head) => {
                    // Walk only the *new* portion of the chain (from
                    // actual_head down to old head) looking for our key
                    // (someone may have inserted it concurrently).
                    let mut cur = actual_head;
                    while cur != head {
                        let entry = self.get(cur);
                        if key_matches(entry) {
                            // Lost the race; recycle our slot.
                            self.deallocate(shard.index, new_idx);
                            return (cur, false);
                        }
                        cur = entry.next().load(Ordering::Acquire);
                    }
                    head = actual_head;
                    unsafe {
                        (*new_ptr).next().store(head, Ordering::Relaxed);
                    }
                }
            }
        }
    }

    /// Allocate a fresh `Idx` from the given thread's pool. Prefers the
    /// free list, then the current bump chunk, then a shared recycled batch.
    /// Claims a new chunk only when those sources are exhausted.
    fn allocate(&self, shard: &Shard<'_>) -> Idx {
        let ts = self.thread_state_mut(shard.index);

        // Free list first.
        if ts.free_list_head != NULL_IDX {
            let idx = ts.free_list_head;
            // SAFETY: the freed slot's `next` field points to the next
            // free entry (set in `deallocate`).
            let entry = self.get(idx);
            ts.free_list_head = entry.next().load(Ordering::Relaxed);
            return idx;
        }

        // Bump within current chunk.
        if ts.current_chunk_id != 0 && ts.next_offset_in_chunk < CHUNK_SIZE {
            let off = ts.next_offset_in_chunk;
            ts.next_offset_in_chunk = off + 1;
            return encode_idx(ts.current_chunk_id, off);
        }

        // Borrow recycled slots only after the bump chunk is full. Thus a worker
        // holds either a partial bump chunk or a recycled batch, not both.
        if let Some(head) = self.recycled_batches.lock().unwrap().pop() {
            ts.free_list_head = self.get(head).next().load(Ordering::Relaxed);
            return head;
        }

        // Claim a new chunk.
        self.claim_chunk(ts);
        if let Some(budget) = shard.budget {
            budget.check();
        }
        let off = ts.next_offset_in_chunk;
        ts.next_offset_in_chunk = off + 1;
        encode_idx(ts.current_chunk_id, off)
    }

    fn claim_chunk(&self, ts: &mut ThreadState) {
        let id = self.next_chunk_id.fetch_add(1, Ordering::Relaxed);
        assert!(
            (id as usize) < self.chunks.len(),
            "chunks table exhausted (id={}, max={})",
            id,
            self.chunks.len()
        );
        // Allocate storage for this chunk.
        let storage: Box<[UnsafeCell<E>]> = (0..CHUNK_SIZE as usize)
            .map(|_| UnsafeCell::new(E::default()))
            .collect();
        let raw = Box::into_raw(storage).cast::<UnsafeCell<E>>();
        // Publish: any subsequent observation of an Idx in this chunk
        // (via a Release-CAS on a bucket head) synchronizes with this
        // Release.
        self.chunks[id as usize]
            .storage
            .store(raw, Ordering::Release);
        ts.current_chunk_id = id;
        ts.next_offset_in_chunk = 0;
    }

    pub(super) fn deallocate(&self, shard_idx: usize, idx: Idx) {
        let ts = self.thread_state_mut(shard_idx);
        let entry = self.get(idx);
        entry.next().store(ts.free_list_head, Ordering::Relaxed);
        ts.free_list_head = idx;
    }

    /// Called by the shard's GC worker after all mutator threads have joined.
    pub(crate) fn take_local_free_list(&self, shard_idx: usize) -> Idx {
        std::mem::take(&mut self.thread_state_mut(shard_idx).free_list_head)
    }

    /// SAFETY: caller must access only their own shard. We rely on
    /// the executor's per-thread sharding discipline.
    #[allow(clippy::mut_from_ref)]
    pub(super) fn thread_state_mut(&self, shard_idx: usize) -> &mut ThreadState {
        unsafe { &mut *self.thread_states[shard_idx].get() }
    }

    pub(super) fn increment_length(&self) {
        self.length.inc_global();
    }

    pub(super) fn shard(&self, shard_idx: usize) -> LengthShard<'_> {
        self.length.shard(shard_idx)
    }

    /// Reset the table: clear buckets, drop all chunk storages, reset
    /// per-thread states, and reset the chunk-id counter. Single-threaded
    /// (called between updates).
    pub(super) fn clear(&mut self) {
        for b in &self.buckets {
            b.store(NULL_IDX, Ordering::Relaxed);
        }
        for chunk in &mut self.chunks {
            chunk.release();
        }
        self.next_chunk_id.store(1, Ordering::Relaxed);
        for ts in &mut self.thread_states {
            ts.get_mut().reset();
        }
        self.length.set(0);
        self.recycled_batches.get_mut().unwrap().clear();
    }

    pub(super) fn chunk_bytes(&self) -> usize {
        // Chunk 0 is the null sentinel. Recycled slots still occupy storage.
        let next = self.next_chunk_id.load(Ordering::Relaxed) as usize;
        (next - 1) * Self::CHUNK_BYTES
    }

    pub(super) fn bytes_total(&self) -> usize {
        let chunks_table = self.chunks.len() * std::mem::size_of::<Chunk<E>>();
        let buckets = self.buckets.len() * std::mem::size_of::<AtomicU32>();
        let thread_states =
            self.thread_states.len() * std::mem::size_of::<CachePadded<UnsafeCell<ThreadState>>>();
        let recycled =
            self.recycled_batches.lock().unwrap().capacity() * std::mem::size_of::<Idx>();
        self.chunk_bytes() + chunks_table + buckets + thread_states + recycled
    }

    pub(super) fn len(&self) -> usize {
        self.length.len_exact()
    }

    pub(super) fn set_byte_limit(&mut self, bytes: usize) {
        self.capacity = (bytes / size_of::<E>()).min(self.max_capacity);
        self.length_limit = allocation_limit(self.capacity, self.thread_states.len());
    }

    pub(super) fn capacity(&self) -> usize {
        self.capacity
    }

    pub(super) fn exceeds_load_factor(&self) -> bool {
        self.length.len_upper_bound() > self.length_limit
    }

    /// Invoke `f` once per `Idx` whose backing storage has been allocated
    /// (i.e. every offset of every claimed chunk: `chunk_id` ∈ [1,
    /// `next_chunk_id`), offset ∈ [0, `CHUNK_SIZE`)).
    ///
    /// `0..capacity()` is **not** a valid Idx range — `Idx` is encoded
    /// `(chunk_id << CHUNK_LOG2) | offset`, so iteration must walk the
    /// chunk/offset axes explicitly. Some yielded Idxs may have status
    /// `NOT_STARTED` (slot was never published, was on a thread's free
    /// list, or sits past a chunk's high-water mark); callers must filter
    /// on the slot's own state.
    ///
    /// SAFETY: single-threaded use only — does not synchronize with
    /// concurrent `claim_chunk` / `allocate`. Intended for cancellation /
    /// GC paths after `thread::scope` has joined.
    pub(super) fn for_each_idx(&self, f: impl FnMut(Idx)) {
        self.indices(0, 1).for_each(f);
    }

    fn indices(&self, worker: usize, workers: usize) -> impl Iterator<Item = Idx> {
        let end = self.next_chunk_id.load(Ordering::Relaxed);
        let start = 1 + u32::try_from(worker).unwrap();
        (start..end).step_by(workers).flat_map(|chunk| (0..CHUNK_SIZE).map(move |off| encode_idx(chunk, off)))
    }

    /// Parallel version of `for_each_idx` for GC. Each worker owns a disjoint set of chunks.
    pub(super) fn fold_slots<T: Send>(
        &self,
        init: impl Fn(usize) -> T + Sync,
        visit: impl Fn(Idx, &E, &mut T) + Sync,
    ) -> Vec<T> {
        let workers = self.thread_states.len();
        std::thread::scope(|scope| {
            let mut jobs = Vec::with_capacity(workers);
            for worker in 0..workers {
                let mut partial = init(worker);
                let visit = &visit;
                jobs.push(scope.spawn(move || {
                    for idx in self.indices(worker, workers) {
                        visit(idx, self.get(idx), &mut partial);
                    }
                    partial
                }));
            }
            jobs.into_iter().map(|job| job.join().unwrap()).collect()
        })
    }
}

/// Hash function for node hashtable lookup (polynomial hash with mixing).
pub(super) fn compute_hash(nw: Idx, ne: Idx, sw: Idx, se: Idx) -> usize {
    let h = 0u32
        .wrapping_add(nw.wrapping_mul(5))
        .wrapping_add(ne.wrapping_mul(17))
        .wrapping_add(sw.wrapping_mul(257))
        .wrapping_add(se.wrapping_mul(65537));
    h.wrapping_add(h >> 11) as usize
}
