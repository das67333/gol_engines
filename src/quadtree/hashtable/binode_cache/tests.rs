use super::*;
use std::sync::atomic::Ordering::Relaxed;

#[test]
fn retained_transitions_keep_their_structure_and_drop_unrooted_results() {
    // Level 4 can be excluded by either budget. Only the rooted pair should
    // survive there, even though the level 5 transition keeps mid and leaf alive.
    for (node_slots, pair_slots, keep_top) in [(3, 1, true), (3, 4, true), (2, 4, false)] {
        let mut nodes = NodeStore::<LaneMask>::new(4, 1024, 2);
        let mut pairs = BinodeCache::new(4, 1024, 2);
        let base = nodes.find_or_create_leaf_from_u64(1);
        let root = nodes.find_or_create_node(base, base, base, base);
        let leaf = nodes.find_or_create_leaf_from_u64(2);
        let other = nodes.find_or_create_leaf_from_u64(3);
        let mid = nodes.find_or_create_node(leaf, leaf, leaf, leaf);
        let top = nodes.find_or_create_node(mid, mid, mid, mid);
        let unused = nodes.find_or_create_node(other, other, other, other);
        nodes.get(mid).directions.store(1, Relaxed);
        nodes.get(mid).lanes.0.store(0b11, Relaxed);
        nodes.get(mid).cache.set_value(other);
        nodes.get(mid).status.store(status::FINISHED, Relaxed);
        for (level, input, result) in [(5, top, mid), (4, mid, leaf), (4, unused, other), (4, root, base)] {
            let idx = pairs.create_ref(input as usize % 2).entry((input, input), level);
            let pair = pairs.get(idx);
            pair.payload.set_value((result, result));
            pair.status.store(status::FINISHED, Relaxed);
        }
        // A second pass also visits recycled slots from the first collection.
        for _ in 0..2 {
            nodes.mark(&[(root, 4)], true);
            let cutoff = pairs.mark_levels(&nodes, node_slots, pair_slots);
            pairs.retain_marked(&nodes, cutoff);
            nodes.sweep(true, cutoff);
            let rooted = pairs.find((root, root)).unwrap();
            assert_eq!(pairs.get(rooted).payload.get_value(), (base, base));
            assert!(pairs.find((mid, mid)).is_none());
            assert!(pairs.find((unused, unused)).is_none());
            if keep_top {
                assert_eq!(nodes.len(), 5);
                let idx = pairs.find((top, top)).unwrap();
                assert_eq!(pairs.get(idx).payload.get_value(), (mid, mid));
                assert_eq!(nodes.get(mid).directions.load(Relaxed), 1);
                assert_eq!(nodes.get(mid).lanes.0.load(Relaxed), 0b11);
                assert_eq!(nodes.get(mid).status.load(Relaxed), status::NOT_STARTED);
            } else {
                assert!(pairs.find((top, top)).is_none());
                assert_eq!(nodes.len(), 2);
            }
        }
    }
}
