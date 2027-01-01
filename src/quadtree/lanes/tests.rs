use super::*;

#[test]
fn more_descriptors_than_codes_survive_collection() {
    let mut cache = LaneCache::default();
    let entries: Vec<_> = (1..=70_000)
        .map(|idx| {
            let value = (u64::from(idx) << 32) | 1;
            (idx, value, cache.encode(idx, value))
        })
        .collect();

    for &(idx, value, code) in &entries {
        assert_eq!(cache.decode(idx, code), value);
    }
    cache.retain(|idx| idx % 2 == 0);
    for &(idx, value, code) in &entries {
        if idx % 2 == 0 {
            assert_eq!(cache.decode(idx, code), value);
        }
    }
    assert!(cache.overflow.get_mut().unwrap().keys().all(|idx| idx % 2 == 0));
}
