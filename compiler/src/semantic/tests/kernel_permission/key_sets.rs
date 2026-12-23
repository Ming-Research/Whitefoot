//! [PAR-1, PAR-2, SHARE-2] the new checker over the rows of
//! `permission/key_sets.rs` and the loops of
//! `loop_permission/key_set_corners.rs`, and what it separates that the
//! active checker does not.

use super::super::loop_permission::key_set_corners::LOOPS;
use super::super::permission::key_sets::ROWS;
use super::{MAIN, concrete, concrete_of, function, judged, kind, only_loop, report};

/// The verdict on the pair whose members spell `spelled`, in a program of
/// `items`.
fn verdict(items: &str, name: &str, spelled: (&str, &str)) -> String {
    let (outcome, groups) = judged(&format!("{items}{MAIN}"));
    if outcome != "accepted" {
        return format!("not accepted: {outcome:.900}");
    }
    let functions = concrete_of(groups);
    let (record, permissions) = function(&functions, name);
    let found = permissions.pairs.iter().rfind(|pair| {
        record.spell(&pair.first).contains(spelled.0) && record.spell(&pair.second).contains(spelled.1)
    });
    found.map_or_else(
        || format!("no such pair: {}", report(&functions, name)),
        |pair| match kind(&pair.verdict).as_str() {
            "granted" => "granted".to_owned(),
            other => format!("{other}: {}", report(&functions, name)),
        },
    )
}

#[test]
fn every_way_to_a_maps_entries_reads_the_key_sets_they_depend_on() {
    let wrong = ROWS
        .iter()
        .map(|row| (row.name, verdict(&row.items(), row.name, row.spelled), row.overlaps))
        .filter(|(_, verdict, overlaps)| {
            verdict.starts_with("no") || (verdict == "granted") != *overlaps
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The set the entries were selected by is the one the index gave at the
/// formation: a write of the element the index gives now is apart from it.
#[test]
fn a_changed_index_does_not_move_the_dependency() {
    let row = ROWS.iter().find(|row| row.name == "index_changed_since").expect("the row stands");
    let changed = row.items().replace("fill(keys: &sets^[0_u64]);", "fill(keys: &sets^[at]);");
    assert_eq!(verdict(&changed, row.name, row.spelled), "granted");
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
