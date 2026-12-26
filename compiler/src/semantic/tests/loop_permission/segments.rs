//! [PAR-2, REF-4] a loop that forms `&s[i]` reads the length of segment i,
//! which is part of the element iteration i writes.

use super::super::segment_references::FUNCTIONS;
use super::{LoopDenial, LoopVerdict, denial, only_loop, permission_of, permitted};

#[test]
fn a_loop_forming_and_filling_its_own_segment_keeps_its_permission() {
    let source = format!(
        "{FUNCTIONS}\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    permitted(source.as_bytes(), "each_its_own");
}

/// [OWN-7, REF-4, PAR-1, PAR-2] one formation of `s.all` is one run, so its
/// elements at the loop's own index are apart and so are two disjoint ranges
/// of it. Nothing tells it from a segment or from another formation, and a
/// range that starts elsewhere in each round shares elements with the next.
/// An indexed accumulator is a cell of an `Array` or `Slots`, so a histogram
/// over the run is refused too.
#[test]
fn elements_of_one_formation_of_all_are_apart_only_from_each_other() {
    let table = permission_of(include_bytes!("all_of_segments.wf"));
    for name in ["own", "own_formed_inside"] {
        let judged = only_loop(&table, name);
        assert_eq!(judged.verdict, LoopVerdict::PermittedEligible, "{name}");
    }
    for name in [
        "beside_segment",
        "two_formations",
        "neighbour",
        "fixed",
        "overlapping_ranges",
        "overlapping_range_beside_index",
        "rows_fixed",
        "rows_chosen",
        "index_chosen",
        "histogram",
    ] {
        let refused = denial(only_loop(&table, name), 2);
        assert!(matches!(refused, LoopDenial::SharedWrite { .. }), "{name}: {refused:?}");
    }
    for (name, apart) in [
        ("pair_apart", true),
        ("pair_meeting", false),
        ("pair_of_formations", false),
        ("pair_with_segment", false),
    ] {
        let pairs = &table.named(name).expect("a permission table").pairs;
        let calls = pairs.first().expect("the pair of the two calls");
        assert_eq!(calls.verdict.is_eligible(), apart, "{name}: {:?}", calls.verdict);
    }
}
