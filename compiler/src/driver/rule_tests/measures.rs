//! [TYPE-12, STATE-2] A measure's bound holds of the measures of one value read in one state: the
//! specification's verdicts where two reads are of two states or two values, and where a bound is
//! asked in the direction no cell states. A checker that kept a page count, or a head, beside a
//! newer length or capacity would hold a contradiction and accept each program refused here.

use super::{MAIN, assert_accepted, judge, rejected};

/// The relation `left op right` as a requirement.
fn relation(op: &str) -> String {
    format!(
        "fn holds(left: u64, right: u64) -> result: unit pure contract {{\n  requires left {op} right;\n}} {{\n  return unit;\n}}\n\n"
    )
}

fn accepts(op: &str, probe: &str) {
    assert_accepted(&format!("{}{probe}{MAIN}", relation(op)));
}

fn rejects(op: &str, probe: &str, rule: &str) {
    let source = format!("{}{probe}{MAIN}", relation(op));
    let (failure, _) = rejected(&source);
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

/// [TYPE-12, STATE-4] A join bounds the head of a ring in a payload where one
/// input's facts bound it and the other passes a ring of which only the
/// capacity is known: the head there is at most that capacity. A second join
/// reads the bound the first one recorded.
#[test]
fn a_payload_s_head_is_within_its_ring_s_capacity_after_a_join() {
    let probe = |joins: usize, body: &str| {
        let arm = |pad: &str| {
            format!(
                "if flag {{\n{pad}  give nine();\n{pad}}} else {{\n{pad}  let whole = plain();\n{pad}  give Held::Full(ring: move whole);\n{pad}}}"
            )
        };
        let selected = if joins == 1 {
            arm("  ")
        } else {
            format!(
                "if other {{\n    let inner = {}\n    give move inner;\n  }} else {{\n    give nine();\n  }}",
                arm("    ")
            )
        };
        format!(
            "enum Held {{\n  Full(ring: Ring<u64, 24>);\n  Empty();\n}}\n\nfn nine() -> result: Held pure contract {{\n  ensures when Full(ring: r): r.head <= 9_u64;\n}} {{\n  let made = ring_new::<u64, 24>();\n  return Held::Full(ring: move made);\n}}\n\nfn plain() -> result: Ring<u64, 24> pure {{\n  let made = ring_new::<u64, 24>();\n  return move made;\n}}\n\nfn probe(flag: Bool, other: Bool) -> result: unit pure {{\n  let selected = {selected}\n  match move selected {{\n    Full(ring: r) => {{\n      let head = r.head;\n{body}      return unit;\n    }}\n    Empty() => {{\n      return unit;\n    }}\n  }}\n}}\n"
        )
    };
    let within = |bound: u64| format!("      holds(left: head, right: {bound}_u64);\n");
    // 24 times the first factor fits a `u64`, and 24 times the second does not.
    let scaled = |factor: u64| {
        format!(
            "      let scaled = head * {factor}_u64;\n      holds(left: scaled, right: scaled);\n"
        )
    };
    let mut refused = Vec::new();
    for joins in [1, 2] {
        for body in [within(24), scaled(768_614_336_404_564_650)] {
            let source = format!("{}{}{MAIN}", relation("<="), probe(joins, &body));
            if let Err(failure) = judge(&source) {
                refused.push(format!("{joins} joins, {body}: {failure}"));
            }
        }
    }
    assert!(refused.is_empty(), "{}", refused.join("\n"));
    for joins in [1, 2] {
        rejects("<=", &probe(joins, &within(23)), "REL-6");
        rejects(
            "<=",
            &probe(joins, &scaled(768_614_336_404_564_651)),
            "OP-17",
        );
    }
}
