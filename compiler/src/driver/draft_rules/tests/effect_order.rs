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
