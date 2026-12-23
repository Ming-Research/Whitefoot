//! [PAR-1, PAR-2, SHARE-2] the new checker over the rows of
//! `permission/key_sets.rs` and the loops of
//! `loop_permission/key_set_corners.rs`, and what it separates that the
//! active checker does not.

use super::super::loop_permission::key_set_corners::LOOPS;
use super::super::permission::key_sets::{CHANGED_INDEX, ROWS, Row, source};
use super::{FunctionRecord, concrete, function, kind, only_loop, report};

/// The verdict on the last pair whose members spell what the row's do, with
/// the function's report where it is not granted.
fn verdict(functions: &[FunctionRecord], row: &Row) -> String {
    let (record, permissions) = function(functions, row.name);
    let (first, second) = row.spelled;
    let found = permissions
        .pairs
        .iter()
        .rfind(|pair| record.spell(&pair.first).contains(first) && record.spell(&pair.second).contains(second));
    match found.map(|pair| kind(&pair.verdict)) {
        Some(granted) if granted == "granted" => granted,
        Some(other) => format!("{other}: {}", report(functions, row.name)),
        None => format!("no such pair: {}", report(functions, row.name)),
    }
}

/// [`CHANGED_INDEX`] is judged with the rows: the set the entries were
/// selected by is the one the index gave at the formation, so a write of the
/// element the index gives now is apart from it.
#[test]
fn every_way_to_a_maps_entries_reads_the_key_sets_they_depend_on() {
    let functions = concrete(&source());
    let wrong = ROWS
        .iter()
        .chain([&CHANGED_INDEX])
        .map(|row| (row.name, verdict(&functions, row), row.overlaps))
        .filter(|(_, verdict, overlaps)| {
            verdict.starts_with("no such pair") || (verdict == "granted") != *overlaps
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn a_loop_reads_the_key_set_another_iteration_may_write() {
    let functions = concrete(LOOPS);
    let expected = [
        ("next_set", false),
        ("last_set", false),
        ("outer_alias", true),
        ("read_only", true),
        ("sets_apart", true),
    ];
    let verdicts = expected.map(|(name, _)| (name, kind(&only_loop(&functions, name).verdict) == "granted"));
    let reports = expected.map(|(name, _)| report(&functions, name)).join("\n");
    assert_eq!(verdicts, expected, "{reports}");
}
