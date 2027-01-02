//! Keep the largest complete levels of cached `StreamLife` transitions that fit
//! alongside the roots of an interrupted update. All update workers have joined.

use super::{BinodeCache, CacheEntry, ConcurrentHashTable, Idx, NodeStore, status};
use crate::quadtree::{LEAF_SIZE_LOG2, lanes::LaneMask};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

type Nodes = NodeStore<LaneMask>;
type Table = ConcurrentHashTable<CacheEntry>;

impl CacheEntry {
    fn level(&self, nodes: &Nodes) -> u32 {
        if self.level != u16::MAX {
            return u32::from(self.level);
        }
        // The level hint fits in spare bytes. Deeper trees still have an exact height.
        let mut node = nodes.get(self.key.0);
        let mut level = LEAF_SIZE_LOG2;
        while !node.is_leaf() {
            node = nodes.get(node.nw);
            level += 1;
        }
        level
    }

    fn endpoints(&self) -> [Idx; 4] {
        let (a, b) = self.key;
        let (x, y) = self.payload.get_value();
        [a, b, x, y]
    }

    pub(super) fn should_retain(&self, nodes: &Nodes, cutoff: Option<u32>) -> bool {
        cutoff.is_some_and(|level| self.level(nodes) >= level)
            || self.endpoints().into_iter().all(|id| nodes.get(id).status.load(Relaxed) & status::GC_MARK != 0)
    }
}

impl BinodeCache {
    /// Mark whole levels, largest first, reserving half of each table for further work.
    /// Pending work and pairs rooted independently of this pass always survive.
    pub fn mark_transitions(&self, nodes: &Nodes, required: usize) -> Option<u32> {
        let node_slots = (nodes.inner.length_limit / 2).saturating_sub(required);
        self.mark_levels(nodes, node_slots, self.inner.length_limit / 2)
    }

    fn mark_levels(&self, nodes: &Nodes, mut remaining: usize, pair_slots: usize) -> Option<u32> {
        if remaining == 0 {
            return None;
        }
        let counts = level_counts(&self.inner, nodes);
        let levels = fitting_levels(&counts, pair_slots);
        let lowest = *levels.last()?;
        let index = level_index(&self.inner, nodes, &counts, lowest);

        let mut cutoff = None;
        for level in levels {
            let marker = LevelMarker {
                table: &self.inner,
                nodes,
                level: u32::try_from(level).unwrap(),
                limit: remaining,
                progress: AtomicUsize::new(0),
            };
            let added = marker.mark(&index, level - lowest);
            if added > remaining {
                break;
            }
            remaining -= added;
            cutoff = Some(marker.level);
        }
        cutoff
    }
}

fn fitting_levels(counts: &[Vec<usize>], mut slots: usize) -> Vec<usize> {
    let height = counts.iter().map(Vec::len).max().unwrap_or(0);
    let mut levels = Vec::new();
    for level in (0..height).rev() {
        let count: usize = counts.iter().filter_map(|row| row.get(level)).sum();
        if count > slots {
            break;
        }
        if count != 0 {
            levels.push(level);
            slots -= count;
        }
    }
    levels
}

fn level_counts(table: &Table, nodes: &Nodes) -> Vec<Vec<usize>> {
    table.fold_slots(
        |_| Vec::new(),
        |_, entry, counts| {
            if entry.status.load(Relaxed) == status::FINISHED {
                let level = entry.level(nodes) as usize;
                if level >= counts.len() {
                    counts.resize(level + 1, 0);
                }
                counts[level] += 1;
            }
        },
    )
}

fn level_index(table: &Table, nodes: &Nodes, counts: &[Vec<usize>], lowest: usize) -> Vec<Vec<Vec<Idx>>> {
    table.fold_slots(
        |worker| {
            counts[worker]
                .iter()
                .skip(lowest)
                .map(|&n| Vec::with_capacity(n))
                .collect()
        },
        |id, entry, rows: &mut Vec<Vec<Idx>>| {
            if entry.status.load(Relaxed) == status::FINISHED {
                let level = entry.level(nodes) as usize;
                if level >= lowest {
                    rows[level - lowest].push(id);
                }
            }
        },
    )
}

struct LevelMarker<'a> {
    table: &'a Table,
    nodes: &'a Nodes,
    level: u32,
    limit: usize,
    progress: AtomicUsize,
}

impl LevelMarker<'_> {
    fn mark(&self, index: &[Vec<Vec<Idx>>], row: usize) -> usize {
        std::thread::scope(|scope| {
            let mut jobs = Vec::new();
            for ids in index.iter().filter_map(|rows| rows.get(row)).filter(|ids| !ids.is_empty()) {
                jobs.push(scope.spawn(move || self.mark_chunk(ids)));
            }
            jobs.into_iter().map(|job| job.join().unwrap()).sum()
        })
    }

    fn mark_chunk(&self, ids: &[Idx]) -> usize {
        // Stop early on the first rejected level without contending on a counter for every node.
        const BATCH: usize = 4096;
        let mut count = 0;
        let mut stack = Vec::new();
        for &id in ids {
            if self.progress.load(Relaxed) > self.limit {
                break;
            }
            stack.extend(self.table.get(id).endpoints());
            while let Some(idx) = stack.pop() {
                let node = self.nodes.get(idx);
                let old = node.status.load(Relaxed);
                if old & (status::GC_MARK | status::STRUCTURE_MARK) != 0 {
                    continue;
                }
                assert_eq!(old & status::PENDING, 0, "pending node was not rooted");
                if node.status.compare_exchange(old, status::STRUCTURE_MARK, Relaxed, Relaxed).is_err() {
                    continue;
                }
                // Only the first marker writes this discarded result slot. Sweep reads it
                // after all markers join, so it can discard a partially marked last level.
                node.cache.set_value(self.level);
                count += 1;
                if count % BATCH == 0 && self.progress.fetch_add(BATCH, Relaxed) + BATCH > self.limit {
                    return count;
                }
                if !node.is_leaf() {
                    stack.extend(node.parts());
                }
            }
        }
        count
    }
}

#[cfg(test)]
mod tests;
