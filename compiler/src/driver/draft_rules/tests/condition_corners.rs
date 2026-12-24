//! [OP-5, DER-3] Corner cases of a branch condition judged by its basis. Each
//! verdict follows from the draft's rules: a condition is decided by the
//! theory step over the facts of its state, by a fact that states its
//! relation under no condition, or by its members, and by nothing else.

use super::{MAIN, judge};
use crate::RuleSet;

/// What the draft's rules give a program: the truth its one decided condition
/// has, or none where every condition is admitted.
type Verdict = Option<bool>;

fn verdict(items: &str) -> Result<Verdict, String> {
    let source = format!("{items}{MAIN}");
    let Err(failure) = judge(&source, RuleSet::Draft) else {
        return Ok(None);
    };
    let text = failure.to_string();
    let decided = |truth: &str| text.lines().any(|line| line.trim() == format!("decided: {truth}"));
    match failure.rule_id() {
        Some("OP-5") if decided("True") => Ok(Some(true)),
        Some("OP-5") if decided("False") => Ok(Some(false)),
        _ => Err(text),
    }
}

/// Judges every case, so that one run names each that is wrong.
fn assert_verdicts(cases: &[(&str, String, Verdict)]) {
    let wrong = cases
        .iter()
        .filter_map(|(name, items, expected)| {
            let found = verdict(items);
            (found != Ok(*expected)).then(|| format!("{name}: expected {expected:?}, found {found:?}"))
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A function over two flags and two integers with the requirements, the
/// lines before its test and the condition given.
fn probe(requires: &[&str], before: &str, test: &str) -> String {
    let clauses = requires.iter().map(|clause| format!("  requires {clause};\n")).collect::<String>();
    format!(
        "fn probe(p: Bool, q: Bool, x: u64, y: u64) -> result: u64 pure contract {{\n  requires y <= 100_u64;\n{clauses}}} {{\n{before}  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
    )
}

/// [DER-3, STATE-2] a combination of flags a requirement states decides the
/// condition whose edge publishes that relation. A flag states that it holds
/// the true variant and `bnot(p)` that relation's negation, so
/// `bnot(p is True)` in a contract is what `bnot(p)` states in a body.
#[test]
fn a_combination_of_flags_a_requirement_states_decides_its_condition() {
    let not_p = "  let off = bnot(p);\n";
    assert_verdicts(&[
        ("a disjunction", probe(&["bor(p is True, q is True)"], "", "bor(p, q)"), Some(true)),
        ("a negated disjunction", probe(&["bnot(bor(p is True, q is True))"], "", "bor(p, q)"), Some(false)),
        ("a negated conjunction", probe(&["bnot(band(p is True, q is True))"], "", "band(p, q)"), Some(false)),
        ("a disjunction of a negated flag", probe(&["bor(bnot(p is True), q is True)"], not_p, "bor(off, q)"), Some(true)),
        ("an exclusive disjunction", probe(&["bxor(p is True, q is True)"], "", "bxor(p, q)"), Some(true)),
        ("a negated exclusive disjunction", probe(&["bnot(bxor(p is True, q is True))"], "", "bxor(p, q)"), Some(false)),
        ("a disjunction of others", probe(&["bor(p is True, x < 2_u64)"], "", "bor(p, q)"), None),
    ]);
}

/// [DER-3] the same over comparisons, whose negation is the opposite
/// comparison; the members of a negated disjunction are facts of their own.
#[test]
fn a_negated_combination_of_comparisons_is_read_by_its_members() {
    let parts = "  let low = x < 2_u64;\n  let high = y > 5_u64;\n";
    assert_verdicts(&[
        ("a negated conjunction", probe(&["bnot(band(x < 2_u64, y > 5_u64))"], parts, "band(low, high)"), Some(false)),
        ("its negated members", probe(&["bor(x >= 2_u64, y <= 5_u64)"], parts, "band(low, high)"), Some(false)),
        ("a member of a negated disjunction", probe(&["bnot(bor(x >= 8_u64, y > 50_u64))"], "", "x < 9_u64"), Some(true)),
        ("one side of a negated conjunction", probe(&["bnot(band(x < 2_u64, y > 5_u64))"], "", "x < 2_u64"), None),
    ]);
}

/// [DER-1, DER-3] a truth literal is its variant, and the theory step finds
/// the literals of one flag and of its negation contradictory with no fact.
#[test]
fn a_combination_with_a_literal_or_a_flag_and_its_negation() {
    let on = "  let on = True();\n";
    let off = "  let off = bnot(p);\n";
    let inside = "  if bnot(p) {\n    return 0_u64;\n  }\n  let on = True();\n";
    assert_verdicts(&[
        ("a literal", probe(&[], on, "on"), Some(true)),
        ("a disjunction with a literal", probe(&[], on, "bor(p, on)"), Some(true)),
        ("a conjunction with a literal", probe(&[], on, "band(p, on)"), None),
        ("a conjunction of a known flag and a literal", probe(&[], inside, "band(p, on)"), Some(true)),
        ("a flag or its negation", probe(&[], off, "bor(p, off)"), Some(true)),
        ("a flag and its negation", probe(&[], off, "band(p, off)"), Some(false)),
        ("a flag and itself", probe(&[], "", "band(p, p)"), None),
    ]);
}

const TYPES: &str = "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nenum Shape {\n  Dot();\n  Line(length: u64);\n  Round(radius: u64);\n}\n\n";

fn over_types(requires: &[&str], before: &str, test: &str) -> String {
    let clauses = requires.iter().map(|clause| format!("  requires {clause};\n")).collect::<String>();
    format!(
        "{TYPES}fn probe(a: Pair, b: Pair, m: Shape, n: Shape, c: Bool) -> result: u64 pure contract {{\n  requires a.left <= 100_u64;\n{clauses}}} {{\n{before}  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
    )
}

/// [REL-1, DER-3, OP-16] a value equality is the conjunction of its parts'
/// comparisons, and its negation the disjunction of theirs.
#[test]
fn a_value_equality_is_decided_by_its_parts() {
    let left = "a.left == b.left";
    let right = "a.right == b.right";
    assert_verdicts(&[
        ("each part equal", over_types(&[left, right], "", "a == b"), Some(true)),
        ("each part equal, the disequality", over_types(&[left, right], "", "a != b"), Some(false)),
        ("one part equal", over_types(&[left], "", "a == b"), None),
        ("one part different", over_types(&["a.left < b.left"], "", "a == b"), Some(false)),
        ("one part different, the disequality", over_types(&["a.left < b.left"], "", "a != b"), Some(true)),
        ("the equality stated", over_types(&["a == b"], "", "a == b"), Some(true)),
        ("the disequality stated", over_types(&["a != b"], "", "a == b"), Some(false)),
        ("a part of the equality stated", over_types(&["a == b"], "", "a.right == b.right"), Some(true)),
        ("a part of the disequality stated", over_types(&["a != b"], "", "a.right == b.right"), None),
        ("an enum's equality stated", over_types(&["m == n"], "", "m == n"), Some(true)),
        ("an enum's disequality stated", over_types(&["m != n"], "", "m == n"), Some(false)),
        ("an enum's equality tested again", over_types(&[], "  if m != n {\n    return 0_u64;\n  }\n", "m == n"), Some(true)),
        ("an enum's equality failed before", over_types(&[], "  if m == n {\n    return 0_u64;\n  }\n", "m == n"), Some(false)),
        ("a struct's equality failed before", over_types(&[], "  if a == b {\n    return 0_u64;\n  }\n", "a == b"), Some(false)),
        ("an equality on one arm", over_types(&[], "  if c {\n    if a != b {\n      return 0_u64;\n    }\n  }\n", "a == b"), None),
    ]);
}

/// [STATE-1, DER-3] a fact is of the values a combination read: once a name
/// it tested takes another value, the combination is to be tested again.
#[test]
fn a_combination_over_a_name_written_since_is_admitted() {
    let body = |test: &str, write: &str| {
        probe(&[], &format!("  let now = p;\n  if {test} {{\n  }} else {{\n    return 0_u64;\n  }}\n{write}"), test)
    };
    let write = "  set now = x < y;\n";
    let looped = "  for (i in 0_u64..y) {\n    set now = i < x;\n  }\n";
    assert_verdicts(&[
        ("a conjunction", body("band(now, q)", write), None),
        ("a disjunction", body("bor(now, q)", write), None),
        ("an exclusive disjunction", body("bxor(now, q)", write), None),
        ("a disjunction a loop writes", body("bor(now, q)", looped), None),
        ("a disjunction not written", body("bor(now, q)", ""), Some(true)),
    ]);
}

/// [STATE-2, DER-3] a match on a computed flag gives the fact its branch
/// gives, and so does a proved local invariant that states a combination.
#[test]
fn a_combination_a_match_or_an_invariant_states_decides_its_condition() {
    let matched = "fn probe(p: Bool, q: Bool) -> result: u64 pure {\n  let either = bor(p, q);\n  match either {\n    True() => {\n      if either {\n        return 1_u64;\n      }\n      return 2_u64;\n    }\n    False() => {\n      return 3_u64;\n    }\n  }\n}\n".to_owned();
    let held = "  invariant held: bor(q is True, p is True);\n";
    assert_verdicts(&[
        ("a match", matched, Some(true)),
        ("an invariant", probe(&["bor(p is True, q is True)"], held, "bor(q, p)"), Some(true)),
    ]);
}

/// [OP-5] a second decided condition in the branch the first never takes is
/// in a contradictory state, so the first is the one reported.
#[test]
fn the_outer_of_two_decided_conditions_is_reported() {
    let source = format!(
        "fn probe(x: u64) -> result: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n  if x > 20_u64 {{\n    if x > 30_u64 {{\n      return 1_u64;\n    }}\n    return 2_u64;\n  }}\n  return 3_u64;\n}}\n{MAIN}"
    );
    let failure = judge(&source, RuleSet::Draft).expect_err("the outer condition is decided");
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("OP-5"), "{text}");
    assert!(text.lines().any(|line| line.trim() == "residual: x > 20_u64"), "{text}");
}

/// [DER-3] a combination of many rows, one bound after another, is judged on
/// the stack the compiler's own threads have, as any program is.
#[test]
fn a_long_chain_of_rows_is_judged_on_the_compiler_s_stack() {
    let chain = |rows: usize| {
        let mut body = String::from("  let c0 = bor(p, q);\n");
        for row in 1..=rows {
            let family = if row % 2 == 0 { "bor" } else { "band" };
            body.push_str(&format!("  let c{row} = {family}(c{}, q);\n", row - 1));
        }
        probe(&[], &body, &format!("c{rows}"))
    };
    let source = chain(3000);
    let judged = std::thread::Builder::new()
        .stack_size(8 << 20)
        .spawn(move || verdict(&source))
        .expect("a thread for the check")
        .join()
        .expect("the check ends");
    assert_eq!(judged, Ok(None));
}
