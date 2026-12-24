//! [OP-5, DER-3] An `if`'s condition judged by the new checker under the
//! draft's rules: rejected where the basis decides it, by the facts of the
//! state at the condition, and admitted otherwise.

use super::{MAIN, assert_accepted, judge, rejected};
use crate::RuleSet;
use crate::semantic::draft_decisions::{Decision, decisions};

/// The rejection of `items` for a redundant condition: the bytes it cites
/// and its rendering.
fn decided(items: &str) -> (String, String) {
    let source = format!("{items}{MAIN}");
    let ((failure, cited), decisions) = decisions(|| rejected(&source, RuleSet::Draft));
    assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
    assert_eq!(failure.kind_name(), Some("RedundantCondition"), "{failure}");
    assert!(
        decisions.iter().any(|(_, decision)| *decision == Decision::Decided { accepted: false }),
        "the new checker rejects: {decisions:?}"
    );
    (cited.to_owned(), failure.to_string())
}

fn assert_line(rendered: &str, line: &str) {
    assert!(rendered.lines().any(|found| found.trim() == line), "no line {line:?}:\n{rendered}");
}

/// [DIAG-1] the rejection names the truth and the facts that decide the
/// condition as the source writes them, a local's name included.
#[test]
fn a_decided_condition_names_its_truth_and_its_facts() {
    let body = |test: &str| {
        format!(
            "fn probe(x: u64, y: u64) -> result: u64 pure {{\n  let low = iand(x, 7_u64);\n  if low >= y {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n\n"
        )
    };
    for (test, truth) in [("low < y", "True"), ("low >= y", "False")] {
        let (cited, rendered) = decided(&body(test));
        assert_eq!(cited, test);
        assert_line(&rendered, &format!("decided: {truth}"));
        assert_line(&rendered, &format!("residual: {test}"));
        assert_line(&rendered, "facts: [\"low < y\"]");
    }
    assert_accepted(&format!("{}{MAIN}", body("low < 3_u64")), RuleSet::Draft);
}

/// [OP-17] a domain query over constants has its value in the basis.
#[test]
fn a_domain_query_over_constants_is_decided() {
    let body = |left: &str| {
        format!("fn probe() -> result: u8 pure {{\n  let x = {left};\n  if x +defined 1_u8 {{\n    return 1_u8;\n  }}\n  return 0_u8;\n}}\n\n")
    };
    let (cited, rendered) = decided(&body("255_u8"));
    assert_eq!(cited, "x +defined 1_u8");
    assert_line(&rendered, "decided: False");
    let (_, rendered) = decided(&body("254_u8"));
    assert_line(&rendered, "decided: True");
}

/// [DER-3, STATE-2] a disjunction fails in one way, so one part known true
/// decides it, and a conjunction holds in one way, so one part known false
/// does. With no part known neither is decided.
#[test]
fn a_combination_is_decided_by_one_part_that_settles_it() {
    let body = |known: &str, test: &str| {
        format!("fn probe(p: Bool, q: Bool) -> result: u64 pure {{\n  if {known} {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n\n")
    };
    let (_, rendered) = decided(&body("bnot(p)", "bor(p, q)"));
    assert_line(&rendered, "decided: True");
    let (_, rendered) = decided(&body("p", "band(p, q)"));
    assert_line(&rendered, "decided: False");
    for (known, test) in [("p", "bor(p, q)"), ("bnot(p)", "band(p, q)")] {
        assert_accepted(&format!("{}{MAIN}", body(known, test)), RuleSet::Draft);
    }
}

/// A flag tests what is known only of itself: an unknown one is admitted, and
/// one tested again inside its own branch is decided.
#[test]
fn a_flag_is_decided_inside_its_own_branch() {
    let body = |inner: &str| {
        format!("fn probe(flag: Bool, other: Bool) -> result: u64 pure {{\n  if flag {{\n    if {inner} {{\n      return 1_u64;\n    }}\n    return 2_u64;\n  }}\n  return 3_u64;\n}}\n\n")
    };
    let (cited, rendered) = decided(&body("flag"));
    assert_eq!(cited, "flag");
    assert_line(&rendered, "facts: [\"flag\"]");
    assert_accepted(&format!("{}{MAIN}", body("other")), RuleSet::Draft);
}

/// [STATE-1, OP-5] a state the basis finds contradictory admits a condition.
#[test]
fn a_condition_in_a_contradictory_state_is_admitted() {
    let source = format!(
        "fn probe(x: u64) -> result: u64 pure contract {{\n  requires x < 0_u64;\n}} {{\n  if x < 4_u64 {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n\n{MAIN}"
    );
    assert_accepted(&source, RuleSet::Draft);
}

/// [FN-2, OP-5] a generic body's condition is judged at its template: one its
/// own facts decide is rejected whether the function is instantiated never or
/// twice, and one an instance's argument would decide is admitted.
#[test]
fn a_generic_body_s_condition_is_judged_at_its_template() {
    let uses = |calls: &str| format!("fn uses(x: u64) -> result: unit pure {{\n{calls}  return unit;\n}}\n\n");
    let twice = uses("  let a = pick::<2>(x: x);\n  let b = pick::<0>(x: x);\n");
    let pick = |test: &str| {
        format!("fn pick<const n: u64>(x: u64) -> result: u64 pure {{\n  if x >= n {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n\n")
    };
    for calls in [String::new(), twice.clone()] {
        let source = format!("{}{calls}{MAIN}", pick("x < n"));
        let (verdict, decisions) = decisions(|| judge(&source, RuleSet::Draft));
        let failure = verdict.expect_err("the condition is decided at the template");
        assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
        let rejections = decisions
            .iter()
            .filter(|(_, decision)| *decision == Decision::Decided { accepted: false })
            .count();
        assert_eq!(rejections, 1, "{decisions:?}");
        assert_accepted(&format!("{}{calls}{MAIN}", pick("n < 5_u64")), RuleSet::Draft);
    }
}
