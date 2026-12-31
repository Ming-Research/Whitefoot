//! [PAR-1, PAR-2, SHARE-2] the checker over the rows of `permission/key_sets.rs` and the loops of
//! `loop_permission/key_set_corners.rs`, and what it separates by the state each place is read in.

use super::super::loop_permission::key_set_corners::LOOPS;
use super::super::permission::key_sets::{CHANGED_INDEX, ROWS, Row, source};
use super::{
    FunctionRecord, MAIN, concrete, concrete_of, function, grants, judged, kind, only_loop, report,
};
use crate::semantic::kernel::tallies::{Counting, Tally};

/// The verdict on the last pair whose members spell what the row's do, with
/// the function's report where it is not granted.
fn verdict(functions: &[FunctionRecord], row: &Row) -> String {
    let (record, permissions) = function(functions, row.name);
    let (first, second) = row.spelled;
    let found = permissions.pairs.iter().rfind(|pair| {
        record.spell(&pair.first).contains(first) && record.spell(&pair.second).contains(second)
    });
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
    let verdicts = expected.map(|(name, _)| {
        (
            name,
            kind(&only_loop(&functions, name).verdict) == "granted",
        )
    });
    let reports = expected
        .map(|(name, _)| report(&functions, name))
        .join("\n");
    assert_eq!(verdicts, expected, "{reports}");
}

/// Entries a loop selects by the key set of a leaf `levels` two-way choices
/// below `root`, used beside a write of `written`. They are first selected by
/// the set of a leaf reached with no choice, so that no fact after the loop
/// names the length of the chosen one's: a read below the choices is one read
/// for each path, and a problem that holds a fact of it grows with them
/// whatever the key sets cost.
fn selected_below_a_descent(levels: usize, written: &str) -> String {
    let each = |text: &dyn Fn(usize) -> String| (1..=levels).rev().map(text).collect::<String>();
    let types = (1..=levels)
        .map(|level| {
            format!(
                "nocopy struct L{level} {{\n  items: Array<L{}, 2>;\n}}\n\n",
                level - 1
            )
        })
        .collect::<String>();
    let parameters = each(&|level| format!(", x{level}: u64, y{level}: u64"));
    let bounds =
        each(&|level| format!("  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"));
    let steps = each(&|level| {
        let below = level - 1;
        format!(
            "  let q{below} = &q{level}^.items[x{level}];\n  if n > {level}_u64 {{\n    set q{below} = &q{level}^.items[y{level}];\n  }}\n"
        )
    });
    let straight = each(&|level| format!(".items[x{level}]"));
    format!(
        "const letters: Array<u8, 2> =[97_u8, 98_u8];\n\nnocopy struct L0 {{\n  keys: KeySet;\n}}\n\n{types}nocopy struct Top {{\n  tree: L{levels};\n  mine: KeySet;\n}}\n\nfn total(entries: &Entries<u8>) -> result: u64 reads(entries) {{\n  return entries^.len;\n}}\n\nfn fill(keys: &KeySet) -> result: unit writes(keys) {{\n  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);\n  return unit;\n}}\n\nfn probe(m: &ConcurrentHashMap<u8>, root: &Top, n: u64{parameters}) -> result: u64 reads(m), writes(root) contract {{\n{bounds}}} {{\n  let q{levels} = &root^.tree;\n{steps}  let first = &root^.tree{straight};\n  let entries = &m^[first^.keys];\n  for (i in 0_u64..n) {{\n    set entries = &m^[q0^.keys];\n  }}\n  let count = total(entries: entries);\n  fill(keys: &{written});\n  return count;\n}}\n"
    )
}

/// [PAR-1, SHARE-2] the key sets a reference depends on are derived with work
/// that grows with the choices they are reached through, not with the paths
/// those choices give, which double at each level.
#[test]
fn the_key_sets_of_entries_are_found_with_work_that_grows_with_the_levels_above_them() {
    for (written, granted) in [("root^.mine", true), ("q0^.keys", false)] {
        let mut before = None;
        for levels in [2, 4, 8] {
            let counting = Counting::start();
            let functions = concrete(&selected_below_a_descent(levels, written));
            let work = counting.of(Tally::PlacePair);
            assert_eq!(
                grants(&functions, "probe", "let count = total", "fill(keys:"),
                granted,
                "{written} at {levels} levels: {}",
                report(&functions, "probe")
            );
            eprintln!("{written} at {levels} levels: {work}");
            assert!(work > 0, "the places met are counted");
            if let Some(before) = before {
                assert!(
                    work <= 5 * before,
                    "{written}: {work} at {levels} levels, {before} at half as many"
                );
            }
            before = Some(work);
        }
    }
}

/// [WIN-2, SHARE-2, PAR-1] a key set in a page is apart from its window's
/// next slot where the page was formed under the length the window still has,
/// and not where a call may have shortened the window since: the read of the
/// key set that a use of its entries makes knows its page as a read of the
/// page does.
#[test]
fn a_key_set_in_a_page_is_apart_from_an_append_while_the_window_keeps_its_length() {
    let source = |between: &str| {
        format!(
            "fn total(entries: &Entries<u8>) -> result: u64 reads(entries) {{\n  return entries^.len;\n}}\n\nfn cut(window: &Paged<KeySet>) -> result: unit writes(window.last), writes(window.len) {{\n  if window^.len > 0_u64 {{\n    let old = take_back(window: window);\n  }}\n  return unit;\n}}\n\nfn probe(m: &ConcurrentHashMap<u8>, sets: &Paged<KeySet>, spare: KeySet) -> result: u64 reads(m), writes(sets) contract {{\n  requires 0_u64 < sets^.pages.len;\n}} {{\n  let page = &sets^.pages[0_u64];\n{between}  if 0_u64 < page^.len {{\n    let entries = &m^[page^[0_u64]];\n    if sets^.len < sets^.cap {{\n      let count = total(entries: entries);\n      place_back(window: sets, value: move spare);\n      return count;\n    }}\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    let kept = concrete(&source(""));
    assert!(
        grants(&kept, "probe", "let count = total", "place_back("),
        "{}",
        report(&kept, "probe")
    );
    // The page ends with the shortening [REF-2], so the program is no longer
    // accepted; the pair is judged all the same.
    let (_, groups) = judged(&format!("{}{MAIN}", source("  cut(window: sets);\n")));
    let shortened = concrete_of(groups);
    assert!(
        !grants(&shortened, "probe", "let count = total", "place_back("),
        "{}",
        report(&shortened, "probe")
    );
}
