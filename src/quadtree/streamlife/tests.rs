use super::*;
const SEED: u64 = 42;

#[test]
fn capacity_plan_respects_memory_budget() {
    for mib in [1, 4, 8 * 1024, 20 * 1024, 32 * 1024, 48 * 1024, 64 * 1024, 128 * 1024] {
        let (node_log, cache_log, entries) = StreamLifeEngine::capacity_plan(mib);
        let bucket_bytes = std::mem::size_of::<std::sync::atomic::AtomicU32>() as u64;
        let bytes = bucket_bytes * ((1u64 << node_log) + (1u64 << cache_log)) + entries as u64;
        assert_eq!(bytes, u64::from(mib) << 20);
    }
}

#[test]
fn either_table_can_use_most_of_the_entry_budget() {
    let mut engine = StreamLifeEngine::new(24, 1);
    let bytes = engine.entry_budget;
    let node_bytes = size_of::<QuadTreeNode<LaneMask>>();
    let pair_bytes = size_of::<CacheEntry>();
    let mem = &engine.base.mem;
    // Grow both tables beyond their first chunk before filling the pair cache.
    let inputs: Vec<_> = (0..bytes / node_bytes / 10)
        .map(|i| {
            let leaf = mem.find_or_create_leaf_from_u64(i as u64);
            mem.find_or_create_node(leaf, leaf, leaf, leaf)
        })
        .collect();
    for i in 0..=bytes / pair_bytes {
        engine.bicache.entry((inputs[i / inputs.len()], inputs[i % inputs.len()]), 4);
        if engine.should_stop() { break; }
    }
    assert!(engine.should_stop());
    let used = engine.bicache.len() * pair_bytes;
    assert!(used > bytes / 2);
    assert!(used + mem.len() * node_bytes <= bytes);

    engine.collect_preserving_work(&[(engine.base.root, engine.base.size_log2)], true);
    assert!(engine.base.mem.capacity() * node_bytes + engine.bicache.capacity() * pair_bytes <= bytes);
    assert!(!engine.should_stop());

    // Clearing the pair table returns its chunks to the shared budget.
    engine.run_gc();
    for i in 1..=bytes / node_bytes {
        engine.base.mem.find_or_create_leaf_from_u64(i as u64);
        if engine.base.mem.exceeds_load_factor() { break; }
    }
    assert!(engine.base.mem.exceeds_load_factor());
    assert!(engine.base.mem.len() * node_bytes > bytes / 2);
}

#[test]
fn overflow_preserves_state_and_allows_retry() {
    let snapshot = |pattern: &Pattern| {
        (pattern.get_size_log2(), pattern.to_format(crate::PatternFormat::PackedCells).unwrap())
    };
    for topology in [Topology::Unbounded, Topology::Torus] {
        for threads in [1, 2] {
            for failed_step in [0, 1] {
                let mut engine = StreamLifeEngine::new(4, threads);
                engine.load_pattern(&Pattern::random(5, Some(SEED)).unwrap(), topology).unwrap();
                engine.update(0).unwrap();
                let before = engine.current_state();

                // One root entry exceeds this cache's zero soft limit, independently of the pattern.
                let mut cache = std::mem::replace(&mut engine.bicache, BinodeCache::new(0, 1, threads));
                assert!(engine.update(failed_step).is_err());
                assert_eq!(snapshot(&engine.current_state()), snapshot(&before));

                // The saved cache still contains indices from before rollback, so clear it before reuse.
                cache.clear();
                engine.bicache = cache;
                let mut reference = StreamLifeEngine::new(4, threads);
                reference.load_pattern(&before, topology).unwrap();
                assert_eq!(engine.update(0).unwrap(), reference.update(0).unwrap());
                assert_eq!(snapshot(&engine.current_state()), snapshot(&reference.current_state()));
            }
        }
    }
}

#[test]
fn final_merge_overflow_preserves_state_and_allows_smaller_retry() {
    // Opposing, separated gliders leave both output universes nonempty.
    let pattern = Pattern::from_format(
        crate::PatternFormat::RLE,
        b"x = 64, y = 64, rule = B3/S23\n8$9bo$10bo$8b3o$21$48b3o$48bo$49bo!",
    ).unwrap();
    let mut engine = StreamLifeEngine::new(1, 1);
    engine.load_pattern(&pattern, Topology::Unbounded).unwrap();
    let before = engine.current_state();
    let (root, size_log2) = (engine.base.root, engine.base.size_log2);
    assert_eq!(size_log2, 6);

    // Warm only the executor result. The subsequent public update reuses it,
    // so the exhausted store is first encountered by the final root merge.
    engine.base.generations_per_update_log2 = Some(3);
    let (mut dx, mut dy) = (BigInt::ZERO, BigInt::ZERO);
    for _ in 0..engine.base.frames_for_update(3) {
        engine.add_frame(&mut dx, &mut dy).unwrap();
    }
    let framed_size = engine.base.size_log2;
    let blank = engine.base.blank_nodes.get_mut(framed_size, &engine.base.mem);
    let biroot = StreamLifeExecutor::new(&engine, (engine.base.root, blank), framed_size).run(None).unwrap();
    let output_blank = engine.base.blank_nodes.get(framed_size - 1);
    assert!(biroot.0 != output_blank && biroot.1 != output_blank);
    engine.base.root = root;
    engine.base.size_log2 = size_log2;
    for cells in 0.. {
        if engine.base.mem.exceeds_load_factor() {
            break;
        }
        engine.base.mem.find_or_create_leaf_from_u64((1 << 63) | cells);
    }
    assert_eq!(
        algorithm::merge_final_universes(&engine.base.mem, &engine.base.blank_nodes, biroot, framed_size - 1),
        None,
    );
    assert!(engine.update(3).is_err());
    let snapshot = |pattern: &Pattern| {
        (pattern.get_size_log2(), pattern.to_format(crate::PatternFormat::PackedCells).unwrap())
    };
    assert_eq!(snapshot(&engine.current_state()), snapshot(&before));

    let mut reference = StreamLifeEngine::new(1, 1);
    reference.load_pattern(&before, Topology::Unbounded).unwrap();
    assert_eq!(engine.update(0).unwrap(), reference.update(0).unwrap());
    assert_eq!(snapshot(&engine.current_state()), snapshot(&reference.current_state()));
}
