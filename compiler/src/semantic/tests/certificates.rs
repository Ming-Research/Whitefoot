//! Which step of a written certificate a rejection cites [PRF-1], and the
//! value a written sum of literals has in a relation [REL-1].

use super::{assert_accepts, cited_text, with_semantics};
use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

const MAIN: &str = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The step and the source text a rejected certificate cites.
fn rejected_step(source: &[u8]) -> (Option<String>, String) {
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("expected a rejected certificate, got {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Prf1, "{issue:?}");
        let SemanticIssueKind::RejectedCertificate { step, .. } = issue.kind() else {
            panic!("expected a rejected certificate, got {issue:?}");
        };
        (step.clone(), cited_text(source, issue.location()))
    })
}

fn increment(requirement: &str) -> String {
    format!(
        "fn increment(x: u8, middle: u8) -> result: u8 pure contract {{
  requires {requirement};
}} {{
  invariant upper_bound: x <= 254_u8 {{
    use (x <= middle);
    use (middle <= 254_u8);
  }}
  return x;
}}

{MAIN}"
    )
}

#[test]
fn the_first_step_not_derived_is_cited() {
    for (given, missing) in [
        ("middle <= 254_u8", "use (x <= middle);"),
        ("x <= middle", "use (middle <= 254_u8);"),
    ] {
        assert_eq!(
            rejected_step(increment(given).as_bytes()),
            (Some(missing.to_owned()), missing.to_owned())
        );
    }
}

/// A difference groups to the left, and a written group is a value of its
/// own.
#[test]
fn a_written_sum_of_literals_has_the_value_its_groups_give() {
    for (expression, result) in [
        ("9_u64 - 4_u64 - 3_u64", 2),
        ("9_u64 -(4_u64 - 3_u64)", 8),
        ("(1_u64 + 2_u64) * 2_u64", 6),
        ("2_u64 *(1_u64 + 2_u64)", 6),
    ] {
        let gap = if expression.starts_with('(') { "" } else { " " };
        assert_accepts(
            format!(
                "fn check() -> result: unit pure {{\n  invariant upper:{gap}{expression} <= {result}_u64;\n  invariant lower:{gap}{expression} >= {result}_u64;\n  return unit;\n}}\n\n{MAIN}"
            )
            .as_bytes(),
        );
    }
}
