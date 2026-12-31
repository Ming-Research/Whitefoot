//! [OP-5, DER-3] An `if`'s condition judged by the checker: rejected where the basis decides it, by
//! the facts of the state at the condition, and admitted otherwise.

use super::{MAIN, assert_accepted, judge, rejected};
use crate::semantic::decisions::{Decision, decisions};

/// The rejection of `items` for a redundant condition: the bytes it cites
/// and its rendering.
fn decided(items: &str) -> (String, String) {
    let source = format!("{items}{MAIN}");
    let ((failure, cited), decisions) = decisions(|| rejected(&source));
    assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
    assert_eq!(failure.kind_name(), Some("RedundantCondition"), "{failure}");
    assert!(
        decisions
            .iter()
            .any(|(_, decision)| *decision == Decision::Decided { accepted: false }),
        "the checker rejects: {decisions:?}"
    );
    (cited.to_owned(), failure.to_string())
}

fn assert_line(rendered: &str, line: &str) {
    assert!(
        rendered.lines().any(|found| found.trim() == line),
        "no line {line:?}:\n{rendered}"
    );
}

/// [DIAG-1] the rejection names the truth and the facts that decide the
/// condition as the source writes them, a local's name included.
#[test]
fn a_decided_condition_names_its_truth_and_its_facts() {
    let body = |test: &str| {
        format!(
            "fn probe(x: u64, y: u64) -> result: u64 pure {{\n  let low = iand(x, 7_u64);\n  if low >= y {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
        )
    };
    for (test, truth) in [("low < y", "True"), ("low >= y", "False")] {
        let (cited, rendered) = decided(&body(test));
        assert_eq!(cited, test);
        assert_line(&rendered, &format!("decided: {truth}"));
        assert_line(&rendered, &format!("residual: {test}"));
        assert_line(&rendered, "facts: [\"low < y\"]");
    }
    assert_accepted(&format!("{}{MAIN}", body("low < 3_u64")));
}

/// [OP-17] a domain query over constants has its value in the basis.
#[test]
fn a_domain_query_over_constants_is_decided() {
    let body = |left: &str| {
        format!(
            "fn probe() -> result: u8 pure {{\n  let x = {left};\n  if x +defined 1_u8 {{\n    return 1_u8;\n  }}\n  return 0_u8;\n}}\n"
        )
    };
    let (cited, rendered) = decided(&body("255_u8"));
    assert_eq!(cited, "x +defined 1_u8");
    assert_line(&rendered, "decided: False");
    let (_, rendered) = decided(&body("254_u8"));
    assert_line(&rendered, "decided: True");
}

/// [DIAG-1, OP-17] a domain query decided over an operand that the facts give
/// one value names every fact that gives it, one that does not mention the
/// operand included, and no other fact about the operand.
#[test]
fn a_decided_domain_query_names_the_facts_that_give_its_operand() {
    let (cited, rendered) = decided(
        "fn probe(x: u8, z: u8, w: u8) -> result: u8 pure contract {\n  requires x >= z;\n  requires z == 255_u8;\n  requires w <= x;\n} {\n  if x +defined 1_u8 {\n    return 1_u8;\n  }\n  return 0_u8;\n}\n",
    );
    assert_eq!(cited, "x +defined 1_u8");
    assert_line(&rendered, "decided: False");
    assert_line(&rendered, "facts: [\"z <= x\", \"z == 255_u8\"]");
}

/// [DER-3, STATE-2] a disjunction fails in one way, so one part known true
/// decides it, and a conjunction holds in one way, so one part known false
/// does. With no part known neither is decided.
#[test]
fn a_combination_is_decided_by_one_part_that_settles_it() {
    let body = |known: &str, test: &str| {
        format!(
            "fn probe(p: Bool, q: Bool) -> result: u64 pure {{\n  if {known} {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
        )
    };
    let (_, rendered) = decided(&body("bnot(p)", "bor(p, q)"));
    assert_line(&rendered, "decided: True");
    let (_, rendered) = decided(&body("p", "band(p, q)"));
    assert_line(&rendered, "decided: False");
    for (known, test) in [("p", "bor(p, q)"), ("bnot(p)", "band(p, q)")] {
        assert_accepted(&format!("{}{MAIN}", body(known, test)));
    }
}

/// A flag tests what is known only of itself: an unknown one is admitted, and
/// one tested again inside its own branch is decided.
#[test]
fn a_flag_is_decided_inside_its_own_branch() {
    let body = |inner: &str| {
        format!(
            "fn probe(flag: Bool, other: Bool) -> result: u64 pure {{\n  if flag {{\n    if {inner} {{\n      return 1_u64;\n    }}\n    return 2_u64;\n  }}\n  return 3_u64;\n}}\n"
        )
    };
    let (cited, rendered) = decided(&body("flag"));
    assert_eq!(cited, "flag");
    assert_line(&rendered, "facts: [\"flag\"]");
    assert_accepted(&format!("{}{MAIN}", body("other")));
}

/// [STATE-1, OP-5] a state the basis finds contradictory admits a condition.
#[test]
fn a_condition_in_a_contradictory_state_is_admitted() {
    let source = format!(
        "fn probe(x: u64) -> result: u64 pure contract {{\n  requires x < 0_u64;\n}} {{\n  if x < 4_u64 {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n{MAIN}"
    );
    assert_accepted(&source);
}

/// [FN-2, OP-5] a generic body's condition is judged at its template: one its
/// own facts decide is rejected whether the function is instantiated never or
/// twice, and one an instance's argument would decide is admitted.
#[test]
fn a_generic_body_s_condition_is_judged_at_its_template() {
    let uses = |calls: &str| {
        format!("\nfn uses(x: u64) -> result: unit pure {{\n{calls}  return unit;\n}}\n")
    };
    let twice = uses("  let a = pick::<2>(x: x);\n  let b = pick::<0>(x: x);\n");
    let pick = |test: &str| {
        format!(
            "fn pick<const n: u64>(x: u64) -> result: u64 pure {{\n  if x >= n {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
        )
    };
    for calls in [String::new(), twice.clone()] {
        let source = format!("{}{calls}{MAIN}", pick("x < n"));
        let (verdict, decisions) = decisions(|| judge(&source));
        let failure = verdict.expect_err("the condition is decided at the template");
        assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
        let rejections = decisions
            .iter()
            .filter(|(_, decision)| *decision == Decision::Decided { accepted: false })
            .count();
        assert_eq!(rejections, 1, "{decisions:?}");
        assert_accepted(&format!("{}{calls}{MAIN}", pick("n < 5_u64")));
    }
}

const TWICE: &str = "  let both = band(p, q);\n  if both {\n    if both {\n      return 1_u64;\n    }\n    return 2_u64;\n  }\n  return 3_u64;\n";

/// A function of two flags and two integers below 8, with the body given.
fn of_two(body: &str) -> String {
    format!(
        "fn probe(p: Bool, q: Bool, x: u64, y: u64) -> result: u64 pure contract {{\n  requires x < 8_u64;\n  requires y < 8_u64;\n}} {{\n{body}}}\n"
    )
}

/// The body that tests `test` where `known` holds.
fn inside(known: &str, test: &str) -> String {
    format!(
        "  if {known} {{\n    if {test} {{\n      return 1_u64;\n    }}\n    return 2_u64;\n  }}\n  return 3_u64;\n"
    )
}

/// [DER-3] a conjunction is decided where each member is, a disjunction
/// where one is, a negated one by its members' negations, and a combination
/// a fact states by that fact.
#[test]
fn a_combination_of_known_parts_is_decided() {
    let after = |failed: [&str; 2], test: &str| {
        let [first, second] = failed;
        format!(
            "  if {first} {{\n    return 0_u64;\n  }}\n  if {second} {{\n    return 0_u64;\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n"
        )
    };
    for (body, cited, truth) in [
        (after(["bnot(p)", "bnot(q)"], "band(p, q)"), "band(p, q)", "True"),
        (after(["p", "q"], "bor(p, q)"), "bor(p, q)", "False"),
        ("  let a = x < 9_u64;\n  let b = y < 9_u64;\n  if band(a, b) {\n    return 1_u64;\n  }\n  return 2_u64;\n".to_owned(), "band(a, b)", "True"),
        (inside("band(p, q)", "band(p, q)"), "band(p, q)", "True"),
        (TWICE.to_owned(), "both", "True"),
        (inside("bor(p, q)", "bor(p, q)"), "bor(p, q)", "True"),
        (inside("bxor(p, q)", "bxor(p, q)"), "bxor(p, q)", "True"),
    ] {
        let (found, rendered) = decided(&of_two(&body));
        assert_eq!(found, cited, "{body}");
        assert_line(&rendered, &format!("decided: {truth}"));
    }
}

/// [DER-3, REL-2] a disjunction a requirement states decides the condition
/// that states it again, of which neither part is known: a literal is its
/// number on both sides. A part over another bound states another relation,
/// and so does one over a sum the body binds, whose definition the basis does
/// not open.
#[test]
fn a_disjunction_a_requirement_states_decides_its_condition() {
    let probe = |above: &str, parts: &str| {
        format!(
            "fn probe(x: u64, y: u64) -> result: u64 pure contract {{\n  define below = x < 2_u64;\n{above}  requires y <= 100_u64;\n  requires bor(below, above);\n}} {{\n{parts}  if bor(low, high) {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
        )
    };
    let plain = "  define above = y > 5_u64;\n";
    let (cited, rendered) = decided(&probe(
        plain,
        "  let low = x < 2_u64;\n  let high = y > 5_u64;\n",
    ));
    assert_eq!(cited, "bor(low, high)");
    assert_line(&rendered, "decided: True");
    let over_a_sum = "  define after = y + 1_u64;\n  define above = after > 5_u64;\n";
    for (above, parts) in [
        (plain, "  let low = x < 1_u64;\n  let high = y > 5_u64;\n"),
        (
            over_a_sum,
            "  let next = y + 1_u64;\n  let low = x < 2_u64;\n  let high = next > 5_u64;\n",
        ),
    ] {
        assert_accepted(&format!("{}{MAIN}", probe(above, parts)));
    }
}

/// [DER-3] a member not known leaves a conjunction undecided, and an
/// exclusive disjunction is neither a conjunction nor a disjunction, so its
/// members do not decide it.
#[test]
fn a_combination_with_an_unknown_part_is_admitted() {
    for (known, test) in [
        ("p", "band(p, q)"),
        ("bor(p, q)", "band(p, q)"),
        ("bor(p, q)", "p"),
        ("band(p, q)", "bxor(p, q)"),
    ] {
        assert_accepted(&format!("{}{MAIN}", of_two(&inside(known, test))));
    }
}

/// [DER-3, STATE-1] a fact that holds only on the paths through one arm of a
/// join states nothing after it: the later test is still needed.
#[test]
fn a_combination_known_on_one_path_is_admitted() {
    let joined = |guarded: &str, test: &str| {
        of_two(&format!(
            "  if {guarded} {{\n    if bor(p, q) {{\n    }} else {{\n      return 0_u64;\n    }}\n  }}\n  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n"
        ))
    };
    assert_accepted(&format!("{}{MAIN}", joined("x < y", "bor(p, q)")));
}

/// [OP-5, DIAG-4] a condition is reported after the goals of its function: a
/// loop header invariant the body does not keep decides the condition, and
/// the invariant is what is wrong.
#[test]
fn a_goal_not_proved_is_reported_before_a_condition_it_decides() {
    let body = |last: &str| {
        format!(
            "fn probe(n: u64) -> result: u64 pure {{\n  let kept = 0_u64;\n  for (\n    i in 0_u64..n,\n    invariant small: kept <= 4_u64\n  ) {{\n    if kept <= 4_u64 {{\n      set kept = {last};\n    }}\n  }}\n  return kept;\n}}\n"
        )
    };
    let source = format!("{}{MAIN}", body("5_u64"));
    let (failure, _) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    let (cited, _) = decided(&body("4_u64"));
    assert_eq!(cited, "kept <= 4_u64");
}

/// [OP-5, GRAM-7] the condition of a value `if`, and of a later link of a
/// chain, is judged as a statement's is.
#[test]
fn the_condition_of_each_kind_of_link_is_decided() {
    let body = |tests: &str| {
        format!(
            "fn probe(x: u64) -> result: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n{tests}}}\n"
        )
    };
    for tests in [
        "  let got = if x < 9_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  return got;\n",
        "  let got = if x < 3_u64 {\n    give 1_u64;\n  } else if x < 9_u64 {\n    give 2_u64;\n  } else {\n    give 3_u64;\n  }\n  return got;\n",
        "  if x < 3_u64 {\n    return 1_u64;\n  } else if x < 9_u64 {\n    return 2_u64;\n  }\n  return 3_u64;\n",
    ] {
        let (cited, rendered) = decided(&body(tests));
        assert_eq!(cited, "x < 9_u64", "{tests}");
        assert_line(&rendered, "disposition: redundant");
    }
}
