//! [TYPE-12, STATE-2] A measure's bound holds of the measures of one value
//! read in one state: the draft's verdicts where two reads are of two states
//! or two values, and where a bound is asked in the direction no cell states.
//! A checker that kept a page count, or a head, beside a newer length or
//! capacity would hold a contradiction and accept each program refused here.

use super::{MAIN, assert_accepted, rejected};
use crate::RuleSet;

/// The relation `left op right` as a requirement.
fn relation(op: &str) -> String {
    format!(
        "fn holds(left: u64, right: u64) -> result: unit pure contract {{\n  requires left {op} right;\n}} {{\n  return unit;\n}}\n\n"
    )
}

fn accepts(op: &str, probe: &str) {
    assert_accepted(&format!("{}{probe}{MAIN}", relation(op)), RuleSet::Draft);
}

fn rejects(op: &str, probe: &str, rule: &str) {
    let source = format!("{}{probe}{MAIN}", relation(op));
    let (failure, _) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some(rule), "{failure}");
}

/// `row` between two reads of the page count of a storage of length `len`.
fn counted(len: &str, row: &str, asked: &str) -> String {
    format!(
        "fn probe(p: &Paged<u64>) -> result: unit writes(p) contract {{\n  requires p^.len == {len};\n  requires p^.len < p^.cap;\n}} {{\n  let before = p^.pages.len;\n{row}  let after = p^.pages.len;\n  holds({asked});\n  return unit;\n}}\n"
    )
}

/// The count is zero before the first append and above zero after it.
#[test]
fn a_page_count_is_read_anew_after_the_first_append() {
    let probe = counted(
        "0_u64",
        "  place_back(window: p, value: 1_u64);\n",
        "left: before, right: after",
    );
    accepts("<", &probe);
    rejects("==", &probe, "REL-6");
}

/// The count is above zero before the last take and zero after it.
#[test]
fn a_page_count_is_read_anew_after_the_last_take() {
    let row = "  let last = take_back(window: p);\n";
    accepts("==", &counted("1_u64", row, "left: after, right: 0_u64"));
    rejects(
        "==",
        &counted("1_u64", row, "left: before, right: after"),
        "REL-6",
    );
}

/// A count is at most the length, so an offset below the length is not proved
/// below the count.
#[test]
fn an_element_offset_selects_no_page() {
    rejects(
        "==",
        "fn probe(p: &Paged<u64>, k: u64) -> result: unit reads(p) contract {\n  requires k < p^.len;\n} {\n  let page = &p^.pages[k];\n  return unit;\n}\n",
        "OP-4",
    );
}

/// A head read before its ring is replaced by one of capacity zero is no head
/// of the new ring.
#[test]
fn a_head_is_not_bounded_by_the_capacity_of_a_later_ring() {
    let probe = |early: &str, late: &str| {
        format!(
            "fn probe(cell: &Box<Ring<u64>>) -> result: unit writes(cell) {{\n{early}  let none = box_ring_new::<u64>(capacity: 0_u64);\n  set cell^ = move none;\n{late}  let cap = cell^.inner.cap;\n  holds(left: head, right: cap);\n  return unit;\n}}\n"
        )
    };
    let head = "  let head = cell^.inner.head;\n";
    accepts("<=", &probe("", head));
    rejects("<=", &probe(head, ""), "REL-6");
}

/// [TYPE-12, STATE-4] past two joins a page count is still bounded through the
/// length of each value passed, and a ring's head through the capacity, though
/// no input says anything else of either.
#[test]
fn a_count_and_a_head_are_bounded_over_two_joins_by_the_measure_beside_them() {
    let probe = |held: &str, built: &str, known: &str, asked: &str, last: &str| {
        let arms = |one: &str, other: &str| {
            format!(
                "    let inner = if flag {{\n      give make(count: {one});\n    }} else {{\n      give make(count: {other});\n    }}\n    give move inner;\n"
            )
        };
        format!(
            "fn make(count: u64) -> result: Box<{held}> pure contract {{\n  ensures result.inner.{known} <= count;\n}} {{\n  return {built};\n}}\n\nfn probe(flag: Bool, other: Bool, count: u64) -> result: unit pure contract {{\n  requires count <= 8_u64;\n}} {{\n  let selected = if other {{\n{}  }} else {{\n{}  }}\n  let part = selected.inner.{asked};\n  holds(left: part, right: count);\n  return unit;\n}}\n",
            arms("count", "count"),
            arms("count", last)
        )
    };
    let paged = |last| {
        probe(
            "Paged<u64>",
            "box_paged_new::<u64>(capacity: count)",
            "len",
            "pages.len",
            last,
        )
    };
    let ring = |last| {
        probe(
            "Ring<u64>",
            "box_ring_new::<u64>(capacity: count)",
            "cap",
            "head",
            last,
        )
    };
    accepts("<=", &paged("count"));
    accepts("<=", &ring("count"));
    rejects("<=", &paged("9_u64"), "REL-6");
    rejects("<=", &ring("9_u64"), "REL-6");
}
