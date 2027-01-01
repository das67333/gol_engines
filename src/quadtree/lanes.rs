use super::hashtable::Idx;
use ahash::AHashMap;
use std::sync::{
    Mutex, OnceLock,
    atomic::{AtomicU16, AtomicU64, Ordering::Relaxed},
};

pub(super) type LaneCode = AtomicU16;

// Codes 0..=255 are literal masks. The empty descriptor also needs no lookup.
const EMPTY: u16 = 256;
const FIRST_SLOT: usize = EMPTY as usize + 1;
const OVERFLOW: u16 = u16::MAX;
const SLOTS: usize = OVERFLOW as usize - FIRST_SLOT;

#[derive(Default)]
pub(super) struct LaneCache {
    slots: OnceLock<Box<[AtomicU64]>>,
    overflow: Mutex<AHashMap<Idx, u64>>,
}

impl LaneCache {
    // Slots are immutable once claimed. The node's status_extra release/acquire
    // publishes both the code and its descriptor to readers.
    pub fn encode(&self, idx: Idx, value: u64) -> u16 {
        if value < 256 {
            return value as u16;
        }
        if value == 0xffff {
            return EMPTY;
        }

        let slots = self.slots.get_or_init(|| (0..SLOTS).map(|_| AtomicU64::new(0)).collect());
        let hash = value ^ value.rotate_left(27);
        let hash = (hash ^ (hash >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let start = (hash ^ (hash >> 27)) as usize % SLOTS;
        for offset in 0..8 {
            let slot = (start + offset) % SLOTS;
            let cell = &slots[slot];
            let mut found = cell.load(Relaxed);
            if found == 0 {
                found = cell.compare_exchange(0, value, Relaxed, Relaxed).err().unwrap_or(value);
            }
            if found == value {
                return (FIRST_SLOT + slot) as u16;
            }
        }

        // Recomputing uncached descriptors can repeat an entire recursive walk.
        self.overflow.lock().unwrap().insert(idx, value);
        OVERFLOW
    }

    pub fn decode(&self, idx: Idx, code: u16) -> u64 {
        match code {
            0..=255 => u64::from(code),
            EMPTY => 0xffff,
            OVERFLOW => self.overflow.lock().unwrap()[&idx],
            _ => self.slots.get().unwrap()[usize::from(code) - FIRST_SLOT].load(Relaxed),
        }
    }

    pub fn retain(&mut self, live: impl Fn(Idx) -> bool) {
        let overflow = self.overflow.get_mut().unwrap();
        overflow.retain(|&idx, _| live(idx));
        if overflow.len() < overflow.capacity() / 4 {
            overflow.shrink_to_fit();
        }
    }

    pub fn bytes_total(&self) -> usize {
        let slots = self.slots.get().map_or(0, |slots| size_of_val(&**slots));
        slots + self.overflow.lock().unwrap().capacity() * size_of::<(Idx, u64)>()
    }
}

#[cfg(test)]
mod tests;
