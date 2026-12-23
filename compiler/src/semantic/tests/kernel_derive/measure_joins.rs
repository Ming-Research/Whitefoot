//! [STATE-2, STATE-4, DER-1] a length or a head a storage row leaves in one
//! branch, read after the join through a value that has cases of its own: a
//! subscript that may be the call's, or a reference two arms bound. The
//! bounds of what the row leaves hold only where the call ran, so nothing
//! follows of the measures before it on the path that skipped the call. Each
//! claim has an assignment, given beside it, that reaches it and refutes it.

use crate::semantic::kernel::derive::{Outcome, Shortcuts};

use super::checked;
use super::invariants::walk;

/// The outcome of the invariant `name` of the function `turn` of `items`.
fn outcome(items: &str, name: &str) -> Outcome {
    let (kept, _) = checked(items, "turn");
    let mut state = kept.state().expect("the state forms");
    let outcomes = walk(&kept, &mut state, Shortcuts::On).invariants;
    let found = outcomes.iter().find(|(known, _)| known == name).unwrap_or_else(|| panic!("{name} is judged: {outcomes:?}"));
    found.1.clone()
}

/// `turn` whose body is `body` and two invariants: `kept`, which holds, and
/// `leak`, which does not.
fn turn(head: &str, contract: &str, body: &str, kept: &str, leak: &str) -> String {
    format!("struct Pair {{\n  low: Slots<u64, 8>;\n  high: Slots<u64, 8>;\n}}\n\nfn turn{head} contract {{\n{contract}}} {{\n{body}  invariant kept: {kept};\n  invariant leak: {leak};\n  return unit;\n}}\n")
}

/// The programs, each with the assignment that refutes its `leak`.
fn programs() -> Vec<(&'static str, String)> {
    let rows = "(rows: &Array<Slots<u64, 8>, 4>, i: u64, r: u64) -> result: unit writes(rows)";
    let same = "  requires i < 4_u64;\n  requires r == i;\n";
    let picked = "  let picked = if flag {\n    give &pair^.low;\n  } else {\n    give &pair^.high;\n  }\n";
    vec![
        (
            "row r is empty: the call is skipped",
            turn(
                rows,
                same,
                "  let before = rows^[r].len;\n  let count = rows^[i].len;\n  if 1_u64 <= count {\n    let gone = take_back(window: &rows^[i]);\n  }\n  let now = rows^[r].len;\n",
                "now <= 8_u64",
                "before + now >= 1_u64",
            ),
        ),
        (
            "both windows are empty: the call is skipped",
            turn(
                "(pair: &Pair, flag: Bool) -> result: unit writes(pair)",
                "  requires pair^.low.len <= 8_u64;\n",
                &format!("{picked}  let before = picked^.len;\n  if 1_u64 <= before {{\n    let gone = take_back(window: picked);\n  }}\n  let now = picked^.len;\n"),
                "now <= 8_u64",
                "before + now >= 1_u64",
            ),
        ),
        (
            "both windows are empty and index is 1: the call is skipped",
            turn(
                "(rows: &Array<Slots<u64, 8>, 4>, source: &Slots<u64, 8>, i: u64, r: u64, index: u64) -> result: unit writes(rows), writes(source)",
                same,
                "  let before = rows^[r].len;\n  let more = source^.len;\n  let count = rows^[i].len;\n  if index <= more {\n    let moved = more - index;\n    let room = 8_u64 - count;\n    if moved <= room {\n      split_off(source: source, index: index, destination: &rows^[i]);\n    }\n  }\n  let now = rows^[r].len;\n",
                "now <= 8_u64",
                "index <= before + more + now",
            ),
        ),
        (
            "row r is empty: the call is skipped",
            turn(
                "(rows: &Array<Ring<u64, 8>, 4>, i: u64, r: u64) -> result: unit writes(rows)",
                same,
                "  let before = rows^[r].len;\n  let count = rows^[i].len;\n  if 1_u64 <= count {\n    let gone = take_front(window: &rows^[i]);\n  }\n  let now = rows^[r].len;\n",
                "now <= 8_u64",
                "before + now >= 1_u64",
            ),
        ),
    ]
}

/// [STATE-4] what the skipped call's length would owe is not known after the
/// join, though the length after it is read in a case of its own.
#[test]
fn a_length_with_cases_of_its_own_gives_no_bound_past_the_join() {
    let mut leaked = Vec::new();
    for (refuted_by, items) in programs() {
        assert_eq!(outcome(&items, "kept"), Outcome::Proved, "{items}");
        let leak = outcome(&items, "leak");
        if leak == Outcome::Proved {
            leaked.push(format!("{refuted_by}:\n{items}"));
        }
    }
    assert!(leaked.is_empty(), "{} claims that do not hold are proved:\n{}", leaked.len(), leaked.join("\n"));
}

/// [STATE-3, OP-17] after a front row in one branch, the head is the one the
/// row turns it to or the one before; nothing says the ring has a slot.
#[test]
fn a_head_one_branch_turns_says_nothing_of_the_capacity_past_the_join() {
    for (condition, call) in [
        ("count < room", "place_front(window: &cell^.inner, value: 5_u64)"),
        ("0_u64 < count", "let gone = take_front(window: &cell^.inner)"),
    ] {
        let items = turn(
            "(cell: &Box<Ring<u64>>) -> result: unit writes(cell)",
            "  requires cell^.inner.head <= cell^.inner.cap;\n",
            &format!("  let count = cell^.inner.len;\n  let room = cell^.inner.cap;\n  if {condition} {{\n    {call};\n  }}\n  let turned = cell^.inner.head;\n"),
            "turned <= room",
            "turned + room >= 1_u64",
        );
        assert_eq!(outcome(&items, "kept"), Outcome::Proved, "{items}");
        assert_ne!(outcome(&items, "leak"), Outcome::Proved, "a ring of capacity 0 refutes it:\n{items}");
    }
}
