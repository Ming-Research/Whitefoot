//! [REL-3, REL-4, REL-6, PRF-1] the subscripts a function's invariants and
//! their certificates read, and a requirement's below a page selector. The
//! expected verdicts follow from the rules: a subscript is defined where its
//! offset lies below its base's length, in the state its relation is judged
//! in, before that relation.

use super::requirement_subscripts::{decided, field};
use super::{MAIN, judge, span};
use crate::semantic::DraftKept;
use crate::semantic::draft_decisions::{Decision, decisions};
use crate::RuleSet;

const ROWS: &str = "rows: &Array<Slots<u8, 8>, 4>, i: u64";

/// `probe`, whose subscript `i` lies below `limit`, with `body`.
fn probe(limit: &str, body: &str) -> String {
    format!("fn probe({ROWS}) -> result: u64 pure contract {{\n  requires i < {limit};\n}} {{\n{body}  return 0_u64;\n}}\n{MAIN}")
}

/// Checks that the new checker rejects `source` at the subscript `cited`
/// under REL-6 in `place`, and gives the printed rejection.
fn refused(source: &str, cited: &str, place: &str) -> String {
    let Err(failure) = decided(source) else {
        panic!("accepted: {source}");
    };
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{source}{text}");
    assert_eq!(&source[span(&failure)], cited, "{source}{text}");
    assert_eq!(field(&text, "place"), place, "{text}");
    text
}

#[test]
fn a_page_selector_s_subscript_in_a_requirement_is_decided_under_the_draft_rules() {
    let source = |page: &str| {
        format!(
            "fn probe(p: &Paged<u64>) -> result: u64 reads(p) contract {{\n  requires 2_u64 <= p^.pages.len;\n  requires 0_u64 < p^.pages[{page}].len;\n}} {{\n  let r = &p^.pages[0_u64];\n  return r^[0_u64];\n}}\n{MAIN}"
        )
    };
    let verdict = decided(&source("0_u64"));
    assert!(verdict.is_ok(), "{verdict:?}");
    refused(&source("2_u64"), "[2_u64]", "Requirement");
}

#[test]
fn a_local_invariant_s_subscript_is_decided_under_the_draft_rules() {
    let body = "  invariant small: 0_u64 <= rows^[i].len;\n";
    let verdict = decided(&probe("4_u64", body));
    assert!(verdict.is_ok(), "{verdict:?}");
    refused(&probe("5_u64", body), "[i]", "LocalInvariant");
    // A read the two sides cancel is still a read, and the invariant itself
    // is no fact for it.
    refused(&probe("5_u64", "  invariant same: rows^[i].len == rows^[i].len;\n"), "[i]", "LocalInvariant");
    refused(&probe("4_u64", "  invariant past: 0_u64 <= rows^[4_u64].len;\n"), "[4_u64]", "LocalInvariant");
    // The bound may be a fact of the body rather than of the entry.
    let guarded = "  if i < 4_u64 {\n    invariant small: 0_u64 <= rows^[i].len;\n  }\n";
    assert!(decided(&probe("9_u64", guarded)).is_ok());
}

/// `probe` with a counted loop to `end` whose invariant reads `index`.
fn looped(end: &str, index: &str) -> String {
    probe(
        "4_u64",
        &format!("  for (\n    k in 0_u64..{end},\n    invariant fits: 0_u64 <= rows^[{index}].len\n  ) {{\n  }}\n"),
    )
}

#[test]
fn a_header_invariant_s_subscript_is_decided_at_each_input_under_the_draft_rules() {
    for (end, index) in [("4_u64", "3_u64"), ("4_u64", "i"), ("3_u64", "k")] {
        let verdict = decided(&looped(end, index));
        assert!(verdict.is_ok(), "{end}, {index}: {verdict:?}");
    }
    // The header after the last iteration reads one past the last element.
    let text = refused(&looped("4_u64", "k"), "[k]", "LoopHeaderInvariant");
    assert_eq!(field(&text, "instance"), "k + 1_u64 < rows^.len", "{text}");
    let fix = field(&text, "mechanical_fix");
    assert!(fix.contains("`invariant forall fits(") && fix.contains("`requires forall fits_all("), "{fix}");
    assert!(!fix.contains("guard") && !fix.contains("incoming instance"), "{fix}");
    refused(&looped("4_u64", "4_u64"), "[4_u64]", "LoopHeaderInvariant");
    // A bound over entry values alone may also be required.
    let unbounded = looped("4_u64", "i").replace("requires i < 4_u64", "requires i < 5_u64");
    let text = refused(&unbounded, "[i]", "LoopHeaderInvariant");
    let fix = field(&text, "mechanical_fix");
    assert!(fix.contains("every incoming instance of invariant `fits`") && fix.contains("add `requires i < "), "{fix}");
    assert!(!fix.contains("guard"), "{fix}");
}

/// `probe` with a certificate of `steps` for a target no basis decides.
fn certified(limit: &str, steps: &str) -> String {
    format!(
        "fn probe({ROWS}, p: u64, k: u64, j: u64, n: u64) -> at: u64 pure contract {{\n  requires i < {limit};\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  let at = base + j;\n  invariant fits: base + j < span {{\n{steps}  }}\n  return at;\n}}\n{MAIN}"
    )
}

#[test]
fn a_certificate_step_s_subscript_is_decided_with_the_certificate_under_the_draft_rules() {
    let read = "    use (0_u64 <= rows^[i].len);\n";
    let steps = format!("    use n times (p < k);\n    use (j < n);\n{read}");
    let verdict = decided(&certified("4_u64", &steps));
    assert!(verdict.is_ok(), "{verdict:?}");
    let redundant = |limit: &str| probe(limit, &format!("  invariant fits: i <= 9_u64 {{\n{read}  }}\n"));
    for (source, disposition) in [
        (certified("5_u64", &steps), "Unproved"),
        // Redundancy is judged before any step's reads.
        (redundant("4_u64"), "Redundant"),
        (redundant("5_u64"), "Redundant"),
    ] {
        let Err(failure) = decided(&source) else {
            panic!("accepted: {source}");
        };
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("PRF-1"), "{source}{text}");
        assert_eq!(field(&text, "disposition"), disposition, "{text}");
        assert_eq!(text.contains("i < rows^.len"), disposition == "Unproved", "{text}");
    }
    // A step the draft's grammar does not admit leaves the certificate with
    // no verdict, and its reads unanswered.
    let retired = certified("4_u64", &format!("    use 2 times (p < k);\n{read}"));
    let (_, made) = decisions(|| judge(&retired, RuleSet::Draft));
    assert!(
        made.iter().any(|(function, decision)| function == "probe"
            && matches!(decision, Decision::Kept { why: DraftKept::Unanswered(_), .. })),
        "{made:?}"
    );
}
