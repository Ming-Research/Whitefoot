//! [EFF-1] the draft writes the entries of a category in the order of their
//! parameters and, below one parameter, in the byte order of their paths.

use super::{assert_accepted, rejected};
use crate::RuleSet;

/// A function over two references whose body makes the accesses `body`, with
/// its effect row `row`.
fn probe(row: &str, body: &str) -> String {
    format!(
        "struct Span {{\n  low: u64;\n  high: u64;\n}}\n\nfn probe(second: &Span, first: &Span) -> result: unit {row} {{\n{body}  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    )
}

const WRITES: &str = "  set second^.low = 1_u64;\n  set second^.high = 2_u64;\n  set first^.low = 3_u64;\n";
const READS: &str = "  let one = second^.low;\n  let two = first^.low;\n  let three = first^.high;\n";

/// The declared order of the parameters decides between two roots, not the
/// spelling of their names, and the bytes of the paths decide below one root,
/// not the declared order of the fields.
#[test]
fn draft_rules_accept_a_row_in_the_canonical_order() {
    for (row, body) in [
        ("writes(second.high), writes(second.low), writes(first.low)", WRITES),
        ("reads(second.low), reads(first.high), reads(first.low)", READS),
    ] {
        assert_accepted(&probe(row, body), RuleSet::Draft);
        assert_accepted(&probe(row, body), RuleSet::Active);
    }
}

/// A row in another order is the active rules' accepted row and the draft's
/// rejection at the complete `effects`, in either category.
#[test]
fn draft_rules_refuse_a_row_out_of_the_canonical_order() {
    for (row, body) in [
        ("writes(second.low), writes(second.high), writes(first.low)", WRITES),
        ("writes(first.low), writes(second.high), writes(second.low)", WRITES),
        ("reads(first.high), reads(first.low), reads(second.low)", READS),
        ("reads(second.low), reads(first.low), reads(first.high)", READS),
    ] {
        let source = probe(row, body);
        assert_accepted(&source, RuleSet::Active);
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        assert_eq!(failure.rule_id(), Some("EFF-1"), "{row}: {failure}");
        assert!(failure.to_string().contains("in the byte order of their paths"), "{row}: {failure}");
        assert_eq!(cited, row, "{failure}");
    }
}

/// An entry is judged for its order before it is judged for a repeated path,
/// so a repeated entry behind one that comes after it is out of order, and
/// one directly behind its equal is repeated under both rule sets.
#[test]
fn draft_rules_judge_an_entrys_order_before_its_repetition() {
    let row = "reads(second.low), reads(first.low), reads(second.low)";
    let source = probe(row, READS);
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!((failure.rule_id(), cited), (Some("EFF-1"), row), "{failure}");
    let (failure, cited) = rejected(&source, RuleSet::Active);
    assert_eq!((failure.rule_id(), cited), (Some("EFF-1"), "reads(second.low)"), "{failure}");
    let source = probe("reads(second.low), reads(second.low), reads(first.low)", READS);
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (failure, cited) = rejected(&source, rules);
        assert_eq!((failure.rule_id(), cited), (Some("EFF-1"), "reads(second.low)"), "{failure}");
    }
}

/// The bytes of a whole path decide, not its steps one by one: `[` stands
/// before `_` and after the digits, and `.` before all of them, so `cells2` comes before an element of `cells`, which comes before
/// `cells_b`. The Lean model compares the same text (`Entry.text`).
#[test]
fn draft_rules_order_paths_by_their_bytes_and_not_by_their_steps() {
    let order = ["s.cells.len", "s.cells2", "s.cells[i]", "s.cells_b"];
    let source = |paths: &[&str]| {
        let row = paths.iter().map(|path| format!("reads({path})")).collect::<Vec<_>>().join(", ");
        (
            format!(
                "struct Wide {{\n  cells: Slots<u64, 4>;\n  cells2: u64;\n  cells_b: u64;\n}}\n\nfn probe(s: &Wide, i: u64) -> result: u64 {row} {{\n  let two = s^.cells2;\n  let under = s^.cells_b;\n  if i < s^.cells.len {{\n    return s^.cells[i];\n  }}\n  return under;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
            ),
            row,
        )
    };
    let (canonical, _) = source(&order);
    assert_accepted(&canonical, RuleSet::Draft);
    for at in 1..order.len() {
        let mut swapped = order;
        swapped.swap(at - 1, at);
        let (text, row) = source(&swapped);
        assert_accepted(&text, RuleSet::Active);
        let (failure, cited) = rejected(&text, RuleSet::Draft);
        assert_eq!((failure.rule_id(), cited), (Some("EFF-1"), row.as_str()), "{failure}");
    }
}

/// The row an [EFF-2] repair tells the writer to declare is in the canonical
/// order, so it is accepted where it is written. The body's accesses are kept
/// by declared field and by window part, which is another order: `low` before
/// `high`, and `next` before `len`.
#[test]
fn a_suggested_row_is_accepted_where_it_is_written() {
    let source = |row: &str| {
        format!(
            "struct Span {{\n  low: u64;\n  high: u64;\n}}\n\nfn append_and_zero(span: &Span, rows: &Slots<u8, 8>) -> result: unit {row} contract {{\n  requires rows^.len < rows^.cap;\n}} {{\n  set span^.low = 0_u64;\n  set span^.high = 0_u64;\n  place_back(window: rows, value: 0_u8);\n  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        )
    };
    let suggested = "writes(span.high), writes(span.low), writes(rows.len), writes(rows.next)";
    for rules in [RuleSet::Draft, RuleSet::Active] {
        let (failure, _) = rejected(&source("writes(span.high), writes(span.low)"), rules);
        assert_eq!(failure.rule_id(), Some("EFF-2"), "{failure}");
        assert!(failure.to_string().contains(&format!("declare the row as `{suggested}`,")), "{failure}");
        assert_accepted(&source(suggested), rules);
    }
}
