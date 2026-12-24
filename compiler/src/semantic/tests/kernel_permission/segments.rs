//! [REF-4, OP-15] the new checker's permission of a segment reference's
//! formation beside a statement that replaces the whole or writes a segment.

use super::super::segment_references::{FUNCTIONS, corners};
use super::{concrete, grants, kind, only_loop, report};

#[test]
fn a_segment_reference_reads_the_length_it_captures() {
    let functions = concrete(FUNCTIONS);
    let pairs = [
        ("replaced_before_all", "swap(first: &s, second: &t)", "let run = &s.inner.all", false),
        ("replaced_after_one", "let run = &s.inner[0_u64]", "swap(first: &s, second: &t)", false),
        ("written_before_all", "fill(item: 4_u64", "let run = &s.inner.all", true),
        ("written_before_another", "fill(item: 4_u64", "let run = &s.inner[1_u64]", true),
    ];
    let wrong = pairs
        .into_iter()
        .filter(|(name, first, second, granted)| grants(&functions, name, first, second) != *granted)
        .map(|(name, ..)| format!("{name}: {}", report(&functions, name)))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-2] iteration i reads the length of segment i alone.
#[test]
fn a_loop_forming_and_filling_its_own_segment_keeps_its_permission() {
    let functions = concrete(FUNCTIONS);
    assert_eq!(kind(&only_loop(&functions, "each_its_own").verdict), "granted", "{}", report(&functions, "each_its_own"));
}

/// The corner pairs and loops the active permission's test judges too.
#[test]
fn the_corners_of_a_segments_length_read_are_judged_alike() {
    let functions = concrete(corners::FUNCTIONS);
    let pairs = corners::PAIRS.map(|(name, first, second, _)| {
        (name, first, second, grants(&functions, name, &format!("{first}("), &format!("{second}(")))
    });
    let loops = corners::LOOPS.map(|(name, _)| (name, kind(&only_loop(&functions, name).verdict) == "granted"));
    let reports = corners::LOOPS.map(|(name, _)| report(&functions, name)).join("\n");
    assert_eq!((pairs, loops), (corners::PAIRS, corners::LOOPS), "{reports}");
}
