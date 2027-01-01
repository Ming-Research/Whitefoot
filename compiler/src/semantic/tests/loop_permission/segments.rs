//! [PAR-2, REF-4] a loop that forms `&s[i]` reads the length of segment i,
//! which is part of the element iteration i writes.

use super::super::segment_references::FUNCTIONS;
use super::{only_loop, permission_of, permitted};

#[test]
fn a_loop_forming_and_filling_its_own_segment_keeps_its_permission() {
    let source = format!(
        "{FUNCTIONS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    permitted(source.as_bytes(), "each_its_own");
}

/// [OWN-7, REF-4, PAR-1, PAR-2] Distinct positions and disjoint ranges
/// of `s.all` separate even across formations. A segment can overlap the
/// run, and `two_formations` reads position zero in every iteration while
/// the first iteration writes it.
/// A histogram over the run accumulates each cell [PAR-4]; the split has no
/// private copy of such a run, so it lowers in order.
#[test]
fn elements_of_one_formation_of_all_are_apart_only_from_each_other() {
    let table = permission_of(include_bytes!("all_of_segments.wf"));
    let expected = [
        ("own", true),
        ("own_formed_inside", true),
        ("beside_segment", false),
        ("two_formations", false),
        ("neighbour", false),
        ("fixed", false),
        ("overlapping_ranges", false),
        ("overlapping_range_beside_index", false),
        ("rows_fixed", false),
        // Two iterations take distinct positions, of one list or of two.
        ("rows_chosen", true),
        ("index_chosen", false),
        ("histogram", true),
    ];
    assert_eq!(
        expected.map(|(name, _)| (name, only_loop(&table, name).verdict.is_granted())),
        expected
    );
    assert_eq!(only_loop(&table, "histogram").actualization, None);
    for (name, apart) in [
        ("pair_apart", true),
        ("pair_meeting", false),
        ("pair_of_formations", true),
        ("pair_with_segment", false),
    ] {
        let pairs = &table.named(name).expect("a permission table").pairs;
        let calls = pairs
            .iter()
            .find(|pair| pair.first.callee_name == "fill" && pair.second.callee_name == "fill")
            .expect("the pair of the two calls");
        assert_eq!(
            calls.verdict.is_granted(),
            apart,
            "{name}: {:?}",
            calls.verdict
        );
    }
}
