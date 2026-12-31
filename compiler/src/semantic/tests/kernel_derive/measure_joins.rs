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
    let found = outcomes
        .iter()
        .find(|(known, _)| known == name)
        .unwrap_or_else(|| panic!("{name} is judged: {outcomes:?}"));
    found.1.clone()
}

/// `turn` whose body is `body` and two invariants: `kept`, which holds, and
/// `leak`, which does not.
fn turn(head: &str, contract: &str, body: &str, kept: &str, leak: &str) -> String {
    format!(
        "struct Pair {{\n  low: Slots<u64, 8>;\n  high: Slots<u64, 8>;\n}}\n\nfn turn{head} contract {{\n{contract}}} {{\n{body}  invariant kept: {kept};\n  invariant leak: {leak};\n  return unit;\n}}\n"
    )
}

/// The programs, each with the assignment that refutes its `leak`.
fn programs() -> Vec<(&'static str, String)> {
    let rows = "(rows: &Array<Slots<u64, 8>, 4>, i: u64, r: u64) -> result: unit writes(rows)";
    let same = "  requires i < 4_u64;\n  requires r == i;\n";
    let picked =
        "  let picked = if flag {\n    give &pair^.low;\n  } else {\n    give &pair^.high;\n  }\n";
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
                &format!(
                    "{picked}  let before = picked^.len;\n  if 1_u64 <= before {{\n    let gone = take_back(window: picked);\n  }}\n  let now = picked^.len;\n"
                ),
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
        (
            "row r is empty: both calls are skipped",
            turn(
                rows,
                same,
                "  let before = rows^[r].len;\n  let first = rows^[i].len;\n  if 1_u64 <= first {\n    let gone = take_back(window: &rows^[i]);\n  }\n  let second = rows^[i].len;\n  if 1_u64 <= second {\n    let gone = take_back(window: &rows^[i]);\n  }\n  let now = rows^[r].len;\n",
                "now <= 8_u64",
                "before + now >= 1_u64",
            ),
        ),
        (
            "both windows hold 2^63 elements: the call is skipped",
            turn(
                "(rows: &Array<Box<Slots<u64>>, 4>, source: &Box<Slots<u64>>, i: u64, r: u64) -> result: unit writes(rows), writes(source)",
                same,
                "  let before = rows^[r].inner.len;\n  let more = source^.inner.len;\n  let count = rows^[i].inner.len;\n  let room = rows^[i].inner.cap - count;\n  if more <= room {\n    append(destination: &rows^[i].inner, source: &source^.inner);\n  }\n  let now = rows^[r].inner.len;\n",
                "now <= 18446744073709551615_u64",
                "before + more <= 18446744073709551615_u64",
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
    assert!(
        leaked.is_empty(),
        "{} claims that do not hold are proved:\n{}",
        leaked.len(),
        leaked.join("\n")
    );
}

/// [STATE-3, OP-17] where the call ran, the length it leaves is known exactly
/// through a value with cases of its own: at a subscript that is the call's,
/// through the reference two arms bound, and in the windows it may name.
#[test]
fn a_length_with_cases_of_its_own_is_exact_where_the_call_ran() {
    let pair = "(pair: &Pair, source: &Slots<u64, 8>, flag: Bool) -> result: unit writes(pair), writes(source)";
    let small = "  requires pair^.low.len <= 2_u64;\n  requires pair^.high.len <= 2_u64;\n  requires source^.len == 3_u64;\n";
    let picked = "  let low = pair^.low.len;\n  let high = pair^.high.len;\n  let picked = if flag {\n    give &pair^.low;\n  } else {\n    give &pair^.high;\n  }\n  let before = picked^.len;\n  append(destination: picked, source: source);\n";
    for items in [
        turn(
            "(rows: &Array<Slots<u64, 8>, 4>, i: u64, r: u64) -> result: unit writes(rows)",
            "  requires i < 4_u64;\n  requires r == i;\n  requires rows^[i].len >= 1_u64;\n",
            "  let before = rows^[r].len;\n  let gone = take_back(window: &rows^[i]);\n  let now = rows^[r].len;\n",
            "now + 1_u64 == before",
            "now == before",
        ),
        turn(
            pair,
            small,
            &format!("{picked}  let now = picked^.len;\n"),
            "now == before + 3_u64",
            "now == before + 2_u64",
        ),
        turn(
            pair,
            small,
            &format!("{picked}  let first = pair^.low.len;\n  let second = pair^.high.len;\n"),
            "first + second == low + high + 3_u64",
            "first == low + 3_u64",
        ),
    ] {
        assert_eq!(outcome(&items, "kept"), Outcome::Proved, "{items}");
        assert_ne!(outcome(&items, "leak"), Outcome::Proved, "{items}");
    }
}

/// [STATE-3, OP-17] after a front row in one branch, the head is the one the
/// row turns it to or the one before; nothing says the ring has a slot.
#[test]
fn a_head_one_branch_turns_says_nothing_of_the_capacity_past_the_join() {
    for (condition, call) in [
        (
            "count < room",
            "place_front(window: &cell^.inner, value: 5_u64)",
        ),
        (
            "0_u64 < count",
            "let gone = take_front(window: &cell^.inner)",
        ),
    ] {
        let items = turn(
            "(cell: &Box<Ring<u64>>) -> result: unit writes(cell)",
            "  requires cell^.inner.head <= cell^.inner.cap;\n",
            &format!(
                "  let count = cell^.inner.len;\n  let room = cell^.inner.cap;\n  if {condition} {{\n    {call};\n  }}\n  let turned = cell^.inner.head;\n"
            ),
            "turned <= room",
            "turned + room >= 1_u64",
        );
        assert_eq!(outcome(&items, "kept"), Outcome::Proved, "{items}");
        assert_ne!(
            outcome(&items, "leak"),
            Outcome::Proved,
            "a ring of capacity 0 refutes it:\n{items}"
        );
    }
}

/// [TYPE-12, STATE-4] a page count read after the join is bounded by the
/// length of its own path: the length the skipped take would have left gives
/// no bound, and the one it leaves where it ran still does.
#[test]
fn a_page_count_after_a_take_in_one_branch_gives_no_bound_past_the_join() {
    let mut wrong = Vec::new();
    for (refuted_by, items) in [
        (
            "p is empty: the call is skipped and the count is zero",
            turn(
                "(p: &Paged<u64>) -> result: unit writes(p)",
                "  requires p^.len <= p^.cap;\n",
                "  let before = p^.len;\n  if 1_u64 <= before {\n    let gone = take_back(window: p);\n  }\n  let pages = p^.pages.len;\n",
                "pages <= before",
                "before + pages >= 1_u64",
            ),
        ),
        (
            "row r is empty: the call is skipped and the count is zero",
            turn(
                "(rows: &Array<Box<Paged<u64>>, 4>, i: u64, r: u64) -> result: unit writes(rows)",
                "  requires i < 4_u64;\n  requires r == i;\n",
                "  let before = rows^[r].inner.len;\n  let count = rows^[i].inner.len;\n  if 1_u64 <= count {\n    let gone = take_back(window: &rows^[i].inner);\n  }\n  let pages = rows^[r].inner.pages.len;\n",
                "pages <= before",
                "before + pages >= 1_u64",
            ),
        ),
        (
            "p holds two elements, on one page",
            turn(
                "(p: &Paged<u64>, flag: Bool) -> result: unit writes(p)",
                "  requires 2_u64 <= p^.len;\n",
                "  if flag {\n    let gone = take_back(window: p);\n  }\n  let pages = p^.pages.len;\n",
                "pages >= 1_u64",
                "pages >= 2_u64",
            ),
        ),
    ] {
        if outcome(&items, "kept") != Outcome::Proved {
            wrong.push(format!("not proved though it holds:\n{items}"));
        }
        if outcome(&items, "leak") == Outcome::Proved {
            wrong.push(format!("proved though refuted by: {refuted_by}:\n{items}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-12, STATE-3] a storage row gives the length it leaves and no page
/// count: the count after it is a value of its own, known by its bounds, and
/// is not the length, whether the window is named or reached by a reference
/// two arms bound.
#[test]
fn a_page_count_after_a_storage_row_is_not_the_length_it_leaves() {
    let mut wrong = Vec::new();
    for items in [
        turn(
            "(p: &Paged<u64>) -> result: unit writes(p)",
            "  requires p^.len == 2_u64;\n  requires 2_u64 < p^.cap;\n",
            "  place_back(window: p, value: 1_u64);\n  let pages = p^.pages.len;\n",
            "pages <= 3_u64",
            "pages >= 2_u64",
        ),
        turn(
            "(p: &Paged<u64>) -> result: unit writes(p)",
            "  requires p^.len == 3_u64;\n",
            "  let gone = take_back(window: p);\n  let pages = p^.pages.len;\n",
            "pages >= 1_u64",
            "pages >= 2_u64",
        ),
        turn(
            "(p: &Paged<u64>) -> result: unit writes(p)",
            "  requires p^.len == 3_u64;\n",
            "  clear(window: p);\n  let pages = p^.pages.len;\n",
            "pages == 0_u64",
            "pages >= 1_u64",
        ),
        turn(
            "(rows: &Array<Box<Paged<u64>>, 4>, flag: Bool) -> result: unit writes(rows)",
            "  requires rows^[0_u64].inner.len == 3_u64;\n  requires rows^[1_u64].inner.len == 3_u64;\n",
            "  let picked = if flag {\n    give &rows^[0_u64].inner;\n  } else {\n    give &rows^[1_u64].inner;\n  }\n  let gone = take_back(window: picked);\n  let pages = picked^.pages.len;\n",
            "pages >= 1_u64",
            "pages >= 2_u64",
        ),
    ] {
        if outcome(&items, "kept") != Outcome::Proved {
            wrong.push(format!("not proved though it holds:\n{items}"));
        }
        if outcome(&items, "leak") == Outcome::Proved {
            wrong.push(format!("proved though it does not hold:\n{items}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The same inputs as the Lean source reader. With add true an element
/// grows from one to two. The last input instead measures the range itself,
/// whose length is two on either arm. Neither admits the stronger bound.
#[test]
fn joined_element_lengths_respect_the_growing_arm() {
    let cases = include_str!("../../../../../tests/conformance/JoinMeasures.txt");
    for (index, source) in cases.split("---\n").enumerate() {
        let stronger = source.replace("<= 2_u64;", "<= 1_u64;");
        assert_ne!(source, stronger);
        let upper = outcome(source, "bound");
        let false_bound = outcome(&stronger, "bound");
        assert_eq!(upper, Outcome::Proved, "{index}: {source}");
        assert_ne!(false_bound, Outcome::Proved, "{index}: {stronger}");
    }
}
