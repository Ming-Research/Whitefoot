//! Temporary (#2046).
use super::permission_of;

#[test]
fn permissions() {
    let table = permission_of(include_bytes!("../../../driver/tests/tmp_probe/zz-permission.wf"));
    let mut said = String::new();
    for name in [
        "own", "own_formed_inside", "beside_segment", "two_formations", "neighbour", "fixed",
        "overlapping_ranges", "overlapping_range_beside_index", "rows", "rows_fixed", "rows_chosen",
        "index_chosen", "pair_apart", "pair_meeting", "pair_of_formations", "pair_with_segment",
    ] {
        let judged = table.named(name).expect("a table");
        for one in &judged.loops {
            said.push_str(&format!("PROBE {name} loop {:?} {:?}\n", one.verdict, one.actualization));
        }
        for one in &judged.pairs {
            said.push_str(&format!("PROBE {name} pair {:?}\n", one.verdict));
        }
    }
    panic!("{said}");
}
