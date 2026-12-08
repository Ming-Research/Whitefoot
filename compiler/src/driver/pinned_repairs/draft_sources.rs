//! The repairs the new checker's answers print under the draft's rules
//! [`crate::RuleSet::Draft`]: an operation's domain [OP-17], a subscript's
//! bounds [OP-4], a range formation [REF-4] and a contract's instance
//! [REL-6] not derived, each carried out as written and accepted with no
//! goal proved only in a contradictory state.

use super::harness::contradictory_successes_under;
use crate::RuleSet;
use crate::semantic::draft_decisions::{Decision, decisions};

/// Guarding a goal the state refutes is no repair [DIAG-1]: where the guard's
/// entering state is contradictory, the goal inside it is proved only
/// because of that, and under the draft's rules the new checker, which
/// decides the function, reports it as the active checker reports its own.
#[test]
fn a_guard_around_a_refuted_op17_goal_succeeds_only_in_a_contradictory_state_under_the_draft_rules() {
    let uninhabited = br#"fn bump(x: u8) -> r: u8 pure contract {
  requires x < 0_u8;
} {
  if x +defined 1_u8 {
    let y = x + 1_u8;
    return y;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let (contradictions, decided) =
        decisions(|| contradictory_successes_under("guarded-refuted-goal.wf", uninhabited, RuleSet::Draft));
    let contradictions = contradictions.expect("a guard in a contradictory entering state is accepted");
    assert!(
        decided
            .iter()
            .any(|(function, decision)| function == "bump" && *decision == Decision::Decided { accepted: true }),
        "the new checker decides `bump`: {decided:?}"
    );
    assert!(
        contradictions
            .iter()
            .any(|found| found.starts_with("a IntegerDomain goal") && found.ends_with("in `bump`, by the new checker")),
        "the operation inside the contradictory state is proved by contradiction: {contradictions:?}"
    );
}
