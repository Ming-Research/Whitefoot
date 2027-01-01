//! [OP-5, DER-3] Corner cases of a branch condition judged by its basis. Each verdict follows from
//! the specification's rules: a condition is decided by the theory step over the facts of its
//! state, by a fact that states its relation under no condition, or by its members, and by nothing
//! else.

use super::{MAIN, judge};

/// What the specification's rules give a program: the truth its one decided condition has, or none
/// where every condition is admitted.
type Verdict = Option<bool>;

fn verdict(items: &str) -> Result<Verdict, String> {
    let source = format!("{items}{MAIN}");
    let Err(failure) = judge(&source) else {
        return Ok(None);
    };
    let text = failure.to_string();
    let decided = |truth: &str| {
        text.lines()
            .any(|line| line.trim() == format!("decided: {truth}"))
    };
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
            (found != Ok(*expected))
                .then(|| format!("{name}: expected {expected:?}, found {found:?}"))
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A function over two flags and two integers with the requirements, the
/// lines before its test and the condition given. A requirement's combination
/// names its parts: `low` and `high` a comparison, each opposite with `not_`
/// before it.
fn probe(requires: &[&str], before: &str, test: &str) -> String {
    let named = [
        ("low", "x < 2_u64"),
        ("high", "y > 5_u64"),
        ("fourth", "x == 4_u64"),
        ("fourth_or_high", "bor(fourth, high)"),
        ("not_low", "x >= 2_u64"),
        ("not_high", "y <= 5_u64"),
        ("low_or_high", "bor(low, high)"),
        ("low_and_high", "band(low, high)"),
    ];
    let used = |name: &str, text: &str| {
        text.split(|at: char| !at.is_alphanumeric() && at != '_')
            .any(|word| word == name)
    };
    let mut texts = requires
        .iter()
        .map(|clause| (*clause).to_owned())
        .collect::<Vec<_>>();
    let mut defines = Vec::new();
    for (name, relation) in named.iter().rev() {
        if texts.iter().any(|text| used(name, text)) {
            texts.push((*relation).to_owned());
            defines.push(format!("  define {name} = {relation};\n"));
        }
    }
    defines.reverse();
    let clauses = requires
        .iter()
        .map(|clause| format!("  requires {clause};\n"))
        .collect::<String>();
    format!(
        "fn probe(p: Bool, q: Bool, x: u64, y: u64) -> result: u64 pure contract {{\n{}  requires y <= 100_u64;\n{clauses}}} {{\n{before}  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n",
        defines.concat()
    )
}

/// [DER-3] a negated combination of comparisons is the combination of the
/// opposite ones; the members of a negated disjunction are facts of their own.
#[test]
fn a_negated_combination_of_comparisons_is_read_by_its_members() {
    let parts = "  let small = x < 2_u64;\n  let large = y > 5_u64;\n";
    assert_verdicts(&[
        (
            "a negated conjunction",
            probe(&["bnot(low_and_high)"], parts, "band(small, large)"),
            Some(false),
        ),
        (
            "its negated members",
            probe(&["bor(not_low, not_high)"], parts, "band(small, large)"),
            Some(false),
        ),
        (
            "a member of a negated disjunction",
            probe(&["bnot(low_or_high)"], "", "y < 9_u64"),
            Some(true),
        ),
        (
            "one side of a negated conjunction",
            probe(&["bnot(low_and_high)"], "", "x < 2_u64"),
            None,
        ),
    ]);
}

/// [DER-1, DER-3] the negation of an equality is one disequality, which
/// makes a bound it excludes the end of strict, whether a contract writes it
/// `!=` or `bnot` of the `==`, or as a member of a negated disjunction.
#[test]
fn a_negated_equality_is_a_disequality() {
    let from = "x >= 4_u64";
    assert_verdicts(&[
        (
            "a disequality",
            probe(&[from, "x != 4_u64"], "", "x > 4_u64"),
            Some(true),
        ),
        (
            "a negated equality",
            probe(&[from, "bnot(fourth)"], "", "x > 4_u64"),
            Some(true),
        ),
        (
            "its own test",
            probe(&["bnot(fourth)"], "", "x == 4_u64"),
            Some(false),
        ),
        (
            "a member of a negated disjunction",
            probe(&[from, "bnot(fourth_or_high)"], "", "x > 4_u64"),
            Some(true),
        ),
        ("the bound alone", probe(&[from], "", "x > 4_u64"), None),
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
        (
            "a disjunction with a literal",
            probe(&[], on, "bor(p, on)"),
            Some(true),
        ),
        (
            "a conjunction with a literal",
            probe(&[], on, "band(p, on)"),
            None,
        ),
        (
            "a conjunction of a known flag and a literal",
            probe(&[], inside, "band(p, on)"),
            Some(true),
        ),
        (
            "a flag or its negation",
            probe(&[], off, "bor(p, off)"),
            Some(true),
        ),
        (
            "a flag and its negation",
            probe(&[], off, "band(p, off)"),
            Some(false),
        ),
        ("a flag and itself", probe(&[], "", "band(p, p)"), None),
    ]);
}

const TYPES: &str = "struct Pair {\n  left: u64;\n  right: u64;\n}\n\nenum Shape {\n  Dot();\n  Line(length: u64);\n  Round(radius: u64);\n}\n\n";

fn over_types(requires: &[&str], before: &str, test: &str) -> String {
    let clauses = requires
        .iter()
        .map(|clause| format!("  requires {clause};\n"))
        .collect::<String>();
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
        (
            "each part equal",
            over_types(&[left, right], "", "a == b"),
            Some(true),
        ),
        (
            "each part equal, the disequality",
            over_types(&[left, right], "", "a != b"),
            Some(false),
        ),
        ("one part equal", over_types(&[left], "", "a == b"), None),
        (
            "one part different",
            over_types(&["a.left < b.left"], "", "a == b"),
            Some(false),
        ),
        (
            "one part different, the disequality",
            over_types(&["a.left < b.left"], "", "a != b"),
            Some(true),
        ),
        (
            "the equality stated",
            over_types(&["a == b"], "", "a == b"),
            Some(true),
        ),
        (
            "the disequality stated",
            over_types(&["a != b"], "", "a == b"),
            Some(false),
        ),
        (
            "a part of the equality stated",
            over_types(&["a == b"], "", "a.right == b.right"),
            Some(true),
        ),
        (
            "a part of the disequality stated",
            over_types(&["a != b"], "", "a.right == b.right"),
            None,
        ),
        (
            "an enum's equality stated",
            over_types(&["m == n"], "", "m == n"),
            Some(true),
        ),
        (
            "an enum's disequality stated",
            over_types(&["m != n"], "", "m == n"),
            Some(false),
        ),
        (
            "an enum's equality tested again",
            over_types(&[], "  if m != n {\n    return 0_u64;\n  }\n", "m == n"),
            Some(true),
        ),
        (
            "an enum's equality failed before",
            over_types(&[], "  if m == n {\n    return 0_u64;\n  }\n", "m == n"),
            Some(false),
        ),
        (
            "a struct's equality failed before",
            over_types(&[], "  if a == b {\n    return 0_u64;\n  }\n", "a == b"),
            Some(false),
        ),
        (
            "an equality on one arm",
            over_types(
                &[],
                "  if c {\n    if a != b {\n      return 0_u64;\n    }\n  }\n",
                "a == b",
            ),
            None,
        ),
    ]);
}

/// [STATE-1, DER-3] a fact is of the values a combination read: once a name
/// it tested takes another value, the combination is to be tested again.
#[test]
fn a_combination_over_a_name_written_since_is_admitted() {
    let body = |test: &str, write: &str| {
        probe(
            &[],
            &format!(
                "  let now = p;\n  if {test} {{\n  }} else {{\n    return 0_u64;\n  }}\n{write}"
            ),
            test,
        )
    };
    let write = "  set now = x < y;\n";
    let looped = "  for (i in 0_u64..y) {\n    set now = i < x;\n  }\n";
    assert_verdicts(&[
        ("a conjunction", body("band(now, q)", write), None),
        ("a disjunction", body("bor(now, q)", write), None),
        (
            "an exclusive disjunction",
            body("bxor(now, q)", write),
            None,
        ),
        (
            "a disjunction a loop writes",
            body("bor(now, q)", looped),
            None,
        ),
        (
            "a disjunction not written",
            body("bor(now, q)", ""),
            Some(true),
        ),
    ]);
}

/// [OP-5] a second decided condition in the branch the first never takes is
/// in a contradictory state, so the first is the one reported.
#[test]
fn the_outer_of_two_decided_conditions_is_reported() {
    let source = format!(
        "fn probe(x: u64) -> result: u64 pure contract {{\n  requires x < 8_u64;\n}} {{\n  if x > 20_u64 {{\n    if x > 30_u64 {{\n      return 1_u64;\n    }}\n    return 2_u64;\n  }}\n  return 3_u64;\n}}\n{MAIN}"
    );
    let failure = judge(&source).expect_err("the outer condition is decided");
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("OP-5"), "{text}");
    assert!(
        text.lines()
            .any(|line| line.trim() == "residual: x > 20_u64"),
        "{text}"
    );
}

/// [REL-1, STATE-2, DER-1, DER-3] a value of a type with two variants that is
/// not one of them is the other; with three variants it may be either of the
/// two left, until one of those is excluded too.
#[test]
fn a_value_that_is_not_one_variant_is_decided_by_those_left() {
    let probe = |same: &str, before: &str, test: &str| {
        format!(
            "enum Side {{\n  Left();\n  Right();\n}}\n\nenum Color {{\n  Red();\n  Green();\n  Blue();\n}}\n\nfn probe(s: Side, t: Side, c: Color, p: Bool, q: Bool) -> result: u64 pure contract {{\n  define same = {same};\n  requires bnot(same);\n}} {{\n{before}  if {test} {{\n    return 1_u64;\n  }}\n  return 2_u64;\n}}\n"
        )
    };
    let not_left = "  let left = Side::Left();\n  let right = Side::Right();\n  let is_right = s == right;\n  if s == left {\n    return 0_u64;\n  }\n";
    let not_red = "  let red = Color::Red();\n  let green = Color::Green();\n  if c == red {\n    return 0_u64;\n  }\n";
    let not_red_nor_blue = "  let red = Color::Red();\n  let green = Color::Green();\n  let blue = Color::Blue();\n  if c == red {\n    return 0_u64;\n  }\n  if c == blue {\n    return 0_u64;\n  }\n";
    assert_verdicts(&[
        (
            "the other of two",
            probe("p == q", not_left, "s == right"),
            Some(true),
        ),
        (
            "the other of two, as a member",
            probe("p == q", not_left, "bor(q, is_right)"),
            Some(true),
        ),
        (
            "one of two left",
            probe("p == q", not_red, "c == green"),
            None,
        ),
        (
            "the last of three",
            probe("p == q", not_red_nor_blue, "c == green"),
            Some(true),
        ),
        (
            "two values a contract negates the equality of",
            probe("s == t", "", "s == t"),
            Some(false),
        ),
        (
            "two flags a contract negates the equality of",
            probe("p == q", "", "p == q"),
            Some(false),
        ),
        (
            "a value of its own",
            probe("s == t", "  let right = Side::Right();\n", "s == right"),
            None,
        ),
        ("a flag of its own", probe("p == q", "", "p"), None),
    ]);
}

/// [DER-1] step 4 still splits a disequality a contract writes as `bnot` of
/// the `==`: the divisor is 1 on each side of 4 and is 0 only at 4.
#[test]
fn a_negated_equality_is_split_for_a_goal() {
    let source = |define: &str, requires: &str| {
        format!(
            "fn probe(x: u64) -> result: u64 pure contract {{\n{define}  requires {requires};\n}} {{\n  let divisor = 0_u64;\n  if x < 4_u64 {{\n    set divisor = 1_u64;\n  }}\n  if x > 4_u64 {{\n    set divisor = 1_u64;\n  }}\n  return 10_u64 / divisor;\n}}\n{MAIN}"
        )
    };
    for (define, requires) in [
        ("", "x != 4_u64"),
        ("  define same = x == 4_u64;\n", "bnot(same)"),
    ] {
        if let Err(failure) = judge(&source(define, requires)) {
            panic!("{requires}: {failure}");
        }
    }
    let failure = judge(&source("", "x <= 9_u64")).expect_err("the divisor is 0 at 4");
    assert_ne!(failure.rule_id(), Some("OP-5"), "{failure}");
}
