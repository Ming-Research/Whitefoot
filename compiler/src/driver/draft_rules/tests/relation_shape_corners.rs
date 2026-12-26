//! The shapes only the draft's grammar has, where they meet what surrounds
//! them: the rule and token a wrong one cites, a relation of each form in each
//! place, a range whose ends are computed, and a route of several fields. Each
//! verdict is read off the draft's text, which each test names.

use super::{MAIN, judge, rejected};
use crate::{CompilationFailure, RuleSet};

#[derive(Debug)]
enum Expect {
    Accept,
    /// Rejected by one of these rules.
    Reject(&'static [&'static str]),
    /// Rejected by one of these rules, or stopped as unsupported: the program
    /// is wrong, and which of its faults is judged first is not specified.
    NotAccepted(&'static [&'static str]),
}
use Expect::{Accept, NotAccepted, Reject};

const REL5: Expect = Reject(&["REL-5"]);
/// What a name that is not declared there [TYPE-5], or not free there
/// [REL-5], breaks; a route's conditions are still cited by the active rule
/// that REL-5 took them from, FN-9.
const NAMES: &[&str] = &["TYPE-5", "REL-5", "FN-9"];
const REL6: Expect = Reject(&["REL-6"]);

fn program(items: &str) -> String {
    format!("{}\n{MAIN}", items.trim_end())
}

fn right(verdict: &Result<(), CompilationFailure>, expected: &Expect) -> bool {
    match (verdict, expected) {
        (Ok(()), Accept) => true,
        (Err(failure), NotAccepted(rules)) => {
            failure.rule_id().is_none_or(|rule| rules.contains(&rule))
        }
        (Err(failure), Reject(rules)) => {
            failure.rule_id().is_some_and(|rule| rules.contains(&rule))
        }
        _ => false,
    }
}

/// Judges each `(name, items, expected)` under the draft's rules and names
/// every one of another verdict.
#[track_caller]
fn hold(cases: Vec<(&str, String, Expect)>) {
    let mut wrong = Vec::new();
    for (name, items, expected) in cases {
        let verdict = judge(&program(&items), RuleSet::Draft);
        if !right(&verdict, &expected) {
            let got = match verdict {
                Ok(()) => "accepted".to_owned(),
                Err(failure) => format!("{failure}"),
            };
            wrong.push(format!(
                "== {name}: expected {expected:?}, got {got}\n{items}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Judges each `(name, items, rule, cited)`: a syntax rejection by `rule` at
/// the bytes `cited`.
#[track_caller]
fn cite(cases: Vec<(&str, String, &str, &str)>) {
    let mut wrong = Vec::new();
    for (name, items, rule, bytes) in cases {
        let source = program(&items);
        let (failure, cited) = rejected(&source, RuleSet::Draft);
        if failure.rule_id() != Some(rule) || cited != bytes {
            wrong.push(format!(
                "== {name}: expected {rule} at `{bytes}`, got `{cited}` in {failure}\n{items}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A function whose one statement before its return is `statement`.
fn body(statement: &str) -> String {
    format!(
        "fn choose(flag: Bool) -> r: Bool pure {{\n  return flag;\n}}\n\nfn probe(a: Bool, b: Bool, row: &[u64]) -> r: unit pure {{\n  {statement}\n  return unit;\n}}\n"
    )
}

/// A function of one contract clause or definition over a requirement.
fn clause(line: &str) -> String {
    format!(
        "fn probe(a: u64, b: u64, flag: Bool, row: &[u64]) -> r: unit pure contract {{\n  {line}\n}} {{\n  return unit;\n}}\n"
    )
}

/// [GRAM-9] each atom-only position refuses a truth application, a truth
/// application's second operand refuses a call, and the span is the first two
/// tokens of the inner start.
#[test]
fn an_atom_only_position_refuses_a_truth_application() {
    cite(vec![
        (
            "the right operand",
            body("let x = a == bnot(b);"),
            "GRAM-9",
            "bnot(",
        ),
        (
            "a subscript",
            body("let x = row^[bxor(a, b)];"),
            "GRAM-9",
            "bxor(",
        ),
        (
            "a range's lower end",
            body("let x = &row^[bor(a, b)..1_u64];"),
            "GRAM-9",
            "bor(",
        ),
        (
            "a range's upper end",
            body("let x = &row^[0_u64..bor(a, b)];"),
            "GRAM-9",
            "bor(",
        ),
        (
            "a counted loop's end",
            body("for (i in 0_u64..band(a, b)) {\n  }"),
            "GRAM-9",
            "band(",
        ),
        (
            "a second operand",
            body("let x = band(a, choose(flag: b));"),
            "GRAM-9",
            "choose(",
        ),
        (
            "a marked call",
            body("let x = band(a, musttail choose(flag: b));"),
            "GRAM-9",
            "musttail choose",
        ),
        (
            "a construction",
            body("let x = bnot(True());"),
            "GRAM-9",
            "True(",
        ),
        (
            "an argument in a relation",
            clause("requires fge(bnot(a), 0.0_f64) is True;"),
            "GRAM-9",
            "bnot(",
        ),
        (
            "a definition's argument",
            clause("define x = cvt::<u64, u32>(band(a, b));\n  requires x <= 1_u32;"),
            "GRAM-9",
            "band(",
        ),
    ]);
}

/// [GRAM-5, REL-1, FORM-3, FORM-1] a wrong shape around a truth row cites the
/// rule whose production stops, at the token where it stops [GRAM-1]; a truth
/// row where a name could stand fails IDENT's exclusion alone [FORM-3].
#[test]
fn a_wrong_shape_beside_a_truth_row_cites_its_production() {
    cite(vec![
        (
            "a comparison as an operand",
            body("let x = bnot(a == b);"),
            "GRAM-5",
            "==",
        ),
        (
            "three operands",
            body("let x = band(a, b, a);"),
            "GRAM-5",
            ",",
        ),
        ("no operand", body("let x = band();"), "GRAM-5", ")"),
        (
            "an application over an application",
            body("let x = band(a, b) == a;"),
            "GRAM-4",
            "==",
        ),
        ("a statement", body("band(a, b);"), "FORM-3", "band"),
        (
            "a field's name",
            "struct Pair {\n  bxor: Bool;\n}\n".to_owned(),
            "FORM-3",
            "bxor",
        ),
        (
            "a parameter's name",
            "fn probe(bnot: Bool) -> r: unit pure {\n  return unit;\n}\n".to_owned(),
            "FORM-3",
            "bnot",
        ),
        (
            "a relation of a truth row",
            clause("requires band(a < b, a < b) is True;"),
            "REL-1",
            "is",
        ),
        (
            "a truth row compared",
            clause("requires bnot(a < b) == flag;"),
            "REL-1",
            "==",
        ),
        (
            "three relations",
            clause("requires bor(a < b, b < a, a == b);"),
            "REL-1",
            ",",
        ),
        (
            "a relation in parentheses",
            clause("requires (a < b);"),
            "REL-1",
            "<",
        ),
        (
            "two relations in a clause",
            clause("requires a < b, b < a;"),
            "REL-1",
            ",",
        ),
        (
            "a side that is a truth row",
            clause("requires flag == bnot(flag is True);"),
            "FORM-3",
            "bnot",
        ),
        (
            "an unknown clause",
            clause("held(row, a);"),
            "FORM-1",
            "held",
        ),
    ]);
}

/// [FORM-2] the layout table's gaps in the new shapes: none before a truth
/// row's `(` or on either side of `..`, one before a step's comparison.
#[test]
fn each_new_shape_has_one_layout() {
    let steps = |step: &str| {
        format!(
            "fn probe(n: u64, p: u64, k: u64) -> r: unit pure contract {{\n  requires n <= 9_u64;\n  requires k <= 9_u64;\n  requires p < k;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base <= span {{\n    {step}\n  }}\n  return unit;\n}}\n"
        )
    };
    let form2 = Reject(&["FORM-2"]);
    hold(vec![
        ("a step", steps("use n times (p <= k);"), Accept),
        (
            "a step without its gap",
            steps("use n times(p <= k);"),
            form2,
        ),
        (
            "a truth row's gap",
            clause("requires bor (a < b, b <= a);"),
            Reject(&["FORM-2"]),
        ),
        (
            "a truth row",
            clause("requires bor(a < b, b <= a);"),
            Accept,
        ),
        (
            "an end's gap",
            clause("requires forall all(k in 0_u64 .. row^.len): row^[k] <= a;"),
            Reject(&["FORM-2"]),
        ),
        (
            "ends in parentheses",
            clause("requires forall all(k in(a + 1_u64) * 2_u64..(b - 1_u64)): row^[k] <= a;"),
            Accept,
        ),
        (
            "ends in parentheses, a gap",
            clause("requires forall all(k in(a + 1_u64) * 2_u64.. (b - 1_u64)): row^[k] <= a;"),
            Reject(&["FORM-2"]),
        ),
    ]);
}

/// [REL-1, REL-2, REL-5, OP-7] a truth row takes one or two relations as its
/// row says, and an operand that is no relation is refused.
#[test]
fn a_truth_row_takes_the_relations_its_row_says() {
    const COUNT: &[&str] = &["REL-5", "OP-7", "OP-1"];
    hold(vec![
        ("one of two", clause("requires band(a < b);"), Reject(COUNT)),
        (
            "two of one",
            clause("requires bnot(a < b, b < a);"),
            Reject(COUNT),
        ),
        (
            "one of two, below",
            clause("requires bnot(bxor(a < b));"),
            Reject(COUNT),
        ),
        (
            "values, one of two",
            body("let x = bor(a);"),
            Reject(&["OP-7", "OP-1"]),
        ),
        (
            "values, two of one",
            body("let x = bnot(a, b);"),
            Reject(&["OP-7", "OP-1"]),
        ),
        ("an integer", clause("requires band(a, a < b);"), REL5),
        (
            "a bare truth value",
            clause("requires band(a < b, flag);"),
            REL5,
        ),
        (
            "a bare truth value below",
            clause("requires bnot(bor(a < b, flag));"),
            REL5,
        ),
        (
            "a tested truth value",
            clause("requires band(a < b, flag is True);"),
            Accept,
        ),
        (
            "unchanged with one version",
            clause("requires 1_u64 <= row^.len;\n  requires bnot(row^[0_u64] unchanged);"),
            REL5,
        ),
    ]);
}

/// [REL-1, REL-3] a definition names the relation or the value it writes, in
/// a truth row, a later definition, a variant atom and a range clause's guard.
#[test]
fn a_definition_stands_for_the_relation_it_writes() {
    let needs = |clauses: &str, call: &str| {
        format!(
            "fn need(a: u64, b: u64, flag: Bool, row: &[u64]) -> r: unit pure contract {{\n{clauses}}} {{\n  return unit;\n}}\n\nfn probe(row: &[u64]) -> r: unit pure {{\n  let yes = True();\n  let no = False();\n  need({call}, row: row);\n  return unit;\n}}\n"
        )
    };
    let small = "  define small = band(a <= 4_u64, b <= 4_u64);\n  define open = flag is True;\n  define outer = bor(bnot(small), open);\n  requires outer;\n";
    let tested = "  define held = flag;\n  requires held is not False;\n";
    let guarded = "  define open = flag is True;\n  requires forall low(k in 0_u64..row^.len) when open: row^[k] <= a;\n";
    hold(vec![
        (
            "open",
            needs(small, "a: 1_u64, b: 2_u64, flag: yes"),
            Accept,
        ),
        (
            "not small",
            needs(small, "a: 1_u64, b: 9_u64, flag: no"),
            Accept,
        ),
        (
            "neither",
            needs(small, "a: 1_u64, b: 2_u64, flag: no"),
            REL6,
        ),
        (
            "a named value",
            needs(tested, "a: 1_u64, b: 2_u64, flag: yes"),
            Accept,
        ),
        (
            "a named value, false",
            needs(tested, "a: 1_u64, b: 2_u64, flag: no"),
            REL6,
        ),
        (
            "a named guard, off",
            needs(guarded, "a: 1_u64, b: 2_u64, flag: no"),
            Accept,
        ),
        (
            "a named guard, on",
            needs(guarded, "a: 1_u64, b: 2_u64, flag: yes"),
            REL6,
        ),
    ]);
}

/// [REL-3, REL-6] the new forms in a local, a header and a type invariant and
/// in a postcondition are owed there and are facts after.
#[test]
fn each_form_is_owed_and_given_in_each_place() {
    let sum = |clauses: &str| {
        format!(
            "fn probe(x: u64, y: u64) -> r: u64 pure contract {{\n{clauses}  requires y <= 9_u64;\n}} {{\n  invariant fits: x +defined y;\n  return x + y;\n}}\n"
        )
    };
    let either = |second: &str| {
        format!(
            "fn probe(x: u64, y: u64) -> r: unit pure {{\n  invariant either: bor(x < y, {second});\n  return unit;\n}}\n"
        )
    };
    let arm = |variant: &str| {
        format!(
            "fn probe(flag: Bool) -> r: unit pure {{\n  if flag {{\n    invariant open: flag is {variant};\n  }}\n  return unit;\n}}\n"
        )
    };
    let toggled = |next: u8, after: u8| {
        format!(
            "fn probe(stop: Bool) -> r: u64 pure contract {{\n  ensures r <= {after}_u64;\n}} {{\n  let n = 0_u64;\n  loop (\n    invariant keep: bor(n == 0_u64, n == 3_u64)\n  ) {{\n    if stop {{\n      break;\n    }}\n    if n == 0_u64 {{\n      set n = {next}_u64;\n    }} else {{\n      set n = 0_u64;\n    }}\n  }}\n  invariant between: n != 1_u64;\n  return n;\n}}\n"
        )
    };
    let lane = |made: u8, given: &str| {
        format!(
            "struct Lane {{\n  open: Bool;\n  count: u64;\n  invariant idle(lane): bor(lane.open is True, lane.count == 0_u64);\n}}\n\nfn make() -> r: Lane pure {{\n  let no = False();\n  return Lane(open: no, count: {made}_u64);\n}}\n\nfn read(lane: Lane) -> r: u64 pure contract {{\n  requires lane.open is {given};\n  ensures r == 0_u64;\n}} {{\n  return lane.count;\n}}\n"
        )
    };
    let most = |clause: &str, asked: &str| {
        format!(
            "fn most(x: u64, y: u64) -> r: u64 pure contract {{\n  ensures {clause};\n}} {{\n  if x < y {{\n    return y;\n  }}\n  return x;\n}}\n\nfn probe() -> r: unit pure {{\n  let got = most(x: 2_u64, y: 5_u64);\n  invariant asked: {asked};\n  return unit;\n}}\n"
        )
    };
    hold(vec![
        ("a domain atom", sum("  requires x <= 9_u64;\n"), Accept),
        ("a domain atom, unproved", sum(""), REL6),
        ("a disjunction", either("y <= x"), Accept),
        ("a disjunction, unproved", either("y < x"), REL6),
        ("a variant atom", arm("True"), Accept),
        ("a variant atom, unproved", arm("False"), REL6),
        ("a header", toggled(3, 3), Accept),
        ("a header, on the back edge", toggled(2, 3), REL6),
        ("a header, the exit asks more", toggled(3, 2), REL6),
        ("a type", lane(0, "False"), Accept),
        ("a type, broken where it is made", lane(1, "False"), REL6),
        ("a type, its other member", lane(0, "True"), REL6),
        (
            "a postcondition",
            most("bor(r == x, r == y)", "got != 3_u64"),
            Accept,
        ),
        (
            "a postcondition, the caller asks more",
            most("bor(r == x, r == y)", "got == 5_u64"),
            REL6,
        ),
        (
            "a postcondition, unproved",
            most("bor(r == x, r < y)", "got != 3_u64"),
            REL6,
        ),
        (
            "a negated postcondition",
            most("bnot(bor(r < x, r < y))", "4_u64 < got"),
            Accept,
        ),
    ]);
}

/// [REL-1, REL-2, REL-3, REL-4] a range's end is an affine expression over
/// the names before it, computed without a domain, and its reads owe their
/// definedness.
#[test]
fn a_range_s_end_is_any_affine_expression() {
    let sorted = |relation: &str, order: &str| {
        format!(
            "fn probe(row: &[u64], x: u64, y: u64) -> r: unit pure contract {{\n  requires y < row^.len;\n  requires {order};\n  requires forall sorted(i in 0_u64..row^.len, j in i + 1_u64..row^.len): row^[i] <= row^[j];\n}} {{\n  invariant asked: row^[x] {relation} row^[y];\n  return unit;\n}}\n"
        )
    };
    let steps = |cells: u8, last: u8| {
        format!(
            "fn need(row: &[u64]) -> r: unit pure contract {{\n  requires forall steps(i in 0_u64..row^.len - 1_u64, j in i + 1_u64..i + 2_u64): row^[i] <= row^[j];\n}} {{\n  return unit;\n}}\n\nfn probe() -> r: unit pure {{\n  let cells = array_filled::<u64, 4>(value: 3_u64);\n  set cells[2_u64] = {last}_u64;\n  need(row: &cells[0_u64..{cells}_u64]);\n  return unit;\n}}\n"
        )
    };
    hold(vec![
        ("sorted", sorted("<=", "x < y"), Accept),
        ("sorted, one more", sorted("<", "x < y"), REL6),
        ("sorted, the other way", sorted("<=", "y < x"), Reject(&["REL-6"])),
        ("no element: an end below zero", steps(0, 1), Accept),
        ("one element", steps(1, 1), Accept),
        ("two elements", steps(2, 1), Accept),
        ("three, the last lower", steps(3, 1), REL6),
        ("four, the last higher", steps(4, 9), REL6),
        (
            "a conversion",
            "fn probe(row: &[u64], n: u32) -> r: unit pure contract {\n  requires 2_u64 <= cvt::<u32, u64>(n);\n  requires 2_u64 <= row^.len;\n  requires forall zero(k in 0_u64..cvt::<u32, u64>(n)): row^[k] == 0_u64;\n} {\n  invariant asked: row^[1_u64] == 0_u64;\n  return unit;\n}\n".to_owned(),
            Accept,
        ),
        (
            "a definition and a sum",
            "fn probe(row: &[u64], n: u64) -> r: unit pure contract {\n  define edge = n * 2_u64;\n  requires 1_u64 <= n;\n  requires 3_u64 <= row^.len;\n  requires forall zero(k in 0_u64..edge + 1_u64): row^[k] == 0_u64;\n} {\n  invariant asked: row^[2_u64] == 0_u64;\n  return unit;\n}\n".to_owned(),
            Accept,
        ),
        ("a truth value", clause("requires forall all(k in 0_u64..flag): row^[k] <= a;"), REL5),
        ("a product of two values", clause("requires forall all(k in 0_u64..a * b): row^[k] <= a;"), REL5),
        ("its own name", clause("requires forall all(k in 0_u64..k + 1_u64): row^[k] <= a;"), NotAccepted(NAMES)),
        (
            "a later name",
            clause("requires forall all(k in 0_u64..j + 1_u64, j in 0_u64..a): row^[k] <= row^[j];"),
            NotAccepted(NAMES),
        ),
        (
            "an unproved subscript",
            clause("requires forall all(k in 0_u64..row^[a] + 1_u64): row^[k] <= b;"),
            REL6,
        ),
    ]);
}

const SPAN: &str = "enum Span {\n  Range(low: u64, high: u64, mark: u64);\n  Empty();\n}\n\n";

/// [REL-5] condition 3, [REL-6, CALL-6]: a route's names stand for the fields
/// it writes them beside, in any order and any number of them.
#[test]
fn a_route_binds_each_name_to_the_field_beside_it() {
    let made = |route: &str, relation: &str, asked: &str| {
        format!(
            "{SPAN}fn span(a: u64, b: u64) -> r: Span pure contract {{\n  ensures when {route}: {relation};\n}} {{\n  if a < b {{\n    return Span::Range(low: a, high: b, mark: 7_u64);\n  }}\n  return Span::Empty();\n}}\n\nfn probe(a: u64, b: u64) -> r: unit pure {{\n  match span(a: a, b: b) {{\n    Range(low: lo, high: hi, mark: tag) => {{\n      invariant asked: {asked};\n    }}\n    Empty() => {{\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    hold(vec![
        (
            "in order",
            made("Range(low: x, high: y)", "x < y", "lo < hi"),
            Accept,
        ),
        (
            "turned",
            made("Range(high: x, low: y)", "y < x", "lo < hi"),
            Accept,
        ),
        (
            "turned, unproved",
            made("Range(high: x, low: y)", "x < y", "lo == lo"),
            REL6,
        ),
        (
            "turned, the caller asks the other",
            made("Range(high: x, low: y)", "y < x", "hi < lo"),
            REL6,
        ),
        (
            "names of the other field",
            made("Range(low: high, high: low)", "high < low", "lo < hi"),
            Accept,
        ),
        (
            "names of the other field, unproved",
            made("Range(low: high, high: low)", "low < high", "lo == lo"),
            REL6,
        ),
        (
            "the last two",
            made("Range(high: x, mark: y)", "y == 7_u64", "tag == 7_u64"),
            Accept,
        ),
        (
            "the last two, unproved",
            made("Range(high: x, mark: y)", "x == 7_u64", "lo == lo"),
            REL6,
        ),
        (
            "all three",
            made(
                "Range(low: x, high: y, mark: z)",
                "band(x < y, z == 7_u64)",
                "lo + tag < hi + 7_u64 + 1_u64",
            ),
            Accept,
        ),
        (
            "beside parameters",
            made(
                "Range(low: x, high: y)",
                "bnot(bor(x != a, y != b))",
                "band(lo == a, hi == b)",
            ),
            Accept,
        ),
        (
            "the result's name",
            made("r is Range(low: x, high: y)", "x < y", "lo < hi"),
            Accept,
        ),
        (
            "the routed result itself",
            made("r is Range(low: x, high: y)", "r is not Empty", "lo == lo"),
            NotAccepted(NAMES),
        ),
        (
            "a parameter's name",
            made("Range(low: a, high: y)", "a < y", "lo == lo"),
            NotAccepted(NAMES),
        ),
        (
            // [REL-3] the fields' names are roots in place of the routed
            // result's, which is then free, as `fn9-pos-ok-selected-receiver`
            // of the conformance cases writes it.
            "the routed result's own name",
            made("Range(low: x, high: r)", "x < r", "lo < hi"),
            Accept,
        ),
    ]);
}

/// [REL-5] condition 3, [TYPE-6, REL-3]: every result but the routed one is a
/// root of the clause, visible in all its signature's postconditions, so a
/// route's name that is another result's is not fresh.
#[test]
fn a_route_s_name_is_not_another_result_s() {
    let made = |route: &str, relation: &str| {
        format!(
            "{SPAN}fn cut(n: u64) -> (kept: Span, spare: u64) pure contract {{\n  requires n <= 9_u64;\n  ensures when {route}: {relation};\n}} {{\n  return Span::Range(low: 1_u64, high: n, mark: 0_u64), 5_u64;\n}}\n"
        )
    };
    let signature = |name: &str| {
        format!(
            "fn cut(n: u64) -> (kept: Span, spare: u64) pure contract {{\n    ensures when kept is Range(low: {name}): {name} == 1_u64;\n  }}"
        )
    };
    let member = |name: &str| format!("{SPAN}interface Cut {{\n  {};\n}}\n", signature(name));
    let formal = |name: &str| {
        let formal = signature(name).replace("\n  ", "\n");
        format!(
            "{SPAN}fn drive<{formal}>(n: u64) -> r: u64 pure {{\n  let (kept, spare) = cut(n: n);\n  return spare;\n}}\n"
        )
    };
    hold(vec![
        (
            "the control",
            made("kept is Range(low: x)", "x == 1_u64"),
            Accept,
        ),
        (
            "one field",
            made("kept is Range(low: spare)", "spare == 1_u64"),
            NotAccepted(NAMES),
        ),
        (
            "the second field",
            made("kept is Range(high: x, low: spare)", "spare == 1_u64"),
            NotAccepted(NAMES),
        ),
        (
            "the result left out",
            made("Range(low: spare)", "spare == 1_u64"),
            NotAccepted(NAMES),
        ),
        ("a member, the control", member("x"), Accept),
        ("a member", member("spare"), NotAccepted(NAMES)),
        ("a formal, the control", formal("x"), Accept),
        ("a formal", formal("spare"), NotAccepted(NAMES)),
    ]);
}

/// [REL-5] condition 3 asks of a field only that the variant declares it, so
/// one that holds no integer is bound too, first or later, and read by steps.
#[test]
fn a_route_binds_fields_of_any_type() {
    let made = |fields: &str, value: &str, route: &str, relation: &str| {
        format!(
            "struct Pair {{\n  first: u64;\n  second: Bool;\n}}\n\nenum Kept {{\n  Both({fields});\n  Neither();\n}}\n\nfn keep(n: u64, flag: Bool) -> r: Kept pure contract {{\n  requires 1_u64 <= n;\n  ensures when Both({route}): {relation};\n}} {{\n  if flag {{\n    let pair = Pair(first: n, second: flag);\n    let cell = box_new::<u64>(value: n);\n    return Kept::Both({value});\n  }}\n  return Kept::Neither();\n}}\n"
        )
    };
    let boxed = ("cell: Box<u64>, size: u64", "cell: move cell, size: n");
    let paired = ("size: u64, pair: Pair", "size: n, pair: pair");
    let flagged = ("size: u64, open: Bool", "size: n, open: flag");
    let with = |(fields, value): (&str, &str), route: &str, relation: &str| {
        made(fields, value, route, relation)
    };
    hold(vec![
        (
            "a box first",
            with(boxed, "cell: c, size: s", "s == n"),
            Accept,
        ),
        (
            "a box last",
            with(boxed, "size: s, cell: c", "s == n"),
            Accept,
        ),
        (
            "a box's content",
            with(boxed, "cell: c, size: s", "c.inner == s"),
            Accept,
        ),
        (
            "a box's content, unproved",
            with(boxed, "cell: c, size: s", "c.inner < s"),
            REL6,
        ),
        (
            "a struct's field",
            with(paired, "size: s, pair: p", "p.first == s"),
            Accept,
        ),
        (
            "a struct's field, unproved",
            with(paired, "size: s, pair: p", "p.first < s"),
            REL6,
        ),
        (
            "a truth value",
            with(flagged, "size: s, open: o", "band(o is True, s == n)"),
            Accept,
        ),
        (
            "a truth value, unproved",
            with(flagged, "size: s, open: o", "o is False"),
            REL6,
        ),
        (
            "a truth value alone",
            with(flagged, "size: s, open: o", "o"),
            REL5,
        ),
    ]);
}

/// [CALL-6] postconditions of one route that contradict each other are
/// refused where the function is declared, whatever order each names the
/// fields in; of two routes they are not.
#[test]
fn a_route_s_contradiction_is_found_by_field() {
    let member = |second: &str| {
        format!(
            "{SPAN}interface Cut {{\n  fn cut(x: u64) -> r: Span pure contract {{\n    ensures when Range(low: a, high: b): a < b;\n    ensures when {second};\n  }};\n}}\n"
        )
    };
    hold(vec![
        (
            "turned",
            member("Range(high: a, low: b): a < b"),
            Reject(&["CALL-6"]),
        ),
        (
            "turned, the same",
            member("Range(high: a, low: b): b < a"),
            Accept,
        ),
        (
            "through the third field",
            member("Range(high: b, mark: c, low: a): band(b < c, c < a)"),
            Reject(&["CALL-6"]),
        ),
        (
            "through the third field, open",
            member("Range(high: b, mark: c, low: a): band(a < c, c < b)"),
            Accept,
        ),
    ]);
}

/// [REL-5] condition 3, [FN-1, FN-2]: a route over one result of a list, and
/// over a generic variant at an instance that orders its values and at one
/// that does not.
#[test]
fn a_route_of_a_result_list_and_of_an_instance() {
    let list = |second: &str, relation: &str| {
        format!(
            "{SPAN}fn cut(n: u64) -> (kept: Span, spare: u64) pure contract {{\n  requires n <= 9_u64;\n  ensures when kept is Range(low: x, high: y): {relation};\n}} {{\n  return Span::Range(low: 1_u64, high: n, mark: 0_u64), {second};\n}}\n"
        )
    };
    let generic = |given: &str, argument: &str, asked: &str| {
        format!(
            "enum Both<T: copy> {{\n  Two(first: T, second: T);\n  Neither();\n}}\n\nfn same<T: copy>(value: T) -> r: Both<T> pure contract {{\n  ensures when Two(first: x, second: y): x == y;\n}} {{\n  return Both<T>::Two(first: value, second: value);\n}}\n\nfn probe(n: u64, f: f64) -> r: unit pure {{\n  match same::<{given}>(value: {argument}) {{\n    Two(first: one, second: two) => {{\n      invariant asked: {asked};\n    }}\n    Neither() => {{\n    }}\n  }}\n  return unit;\n}}\n"
        )
    };
    hold(vec![
        ("a list", list("n", "band(x == 1_u64, y == spare)"), Accept),
        ("a list, unproved", list("0_u64", "y == spare"), REL6),
        (
            "a list, the other result's fact",
            list("n", "x <= spare"),
            REL6,
        ),
        (
            "an integer instance",
            generic("u64", "n", "one == two"),
            Accept,
        ),
        (
            "an integer instance, more",
            generic("u64", "n", "one < two"),
            REL6,
        ),
        ("a float instance", generic("f64", "f", "n == n"), Accept),
    ]);
}

/// [REL-6, FN-4] an actual whose routed postcondition gives less than its
/// formal's, or relates the fields the other way, is never accepted.
#[test]
fn a_formal_s_route_of_two_fields_binds_its_actual() {
    const TWO: &str = "Range(low: x, high: y): x <= y";
    const ONE: &str = "Range(high: y): y == 0_u64";
    let bound = |formal: &str, given: &str, actual: &str| {
        format!(
            "{SPAN}fn drive<fn cut(n: u64) -> r: Span pure contract {{\n  ensures when {formal};\n}}>(n: u64) -> r: u64 pure {{\n  match cut(n: n) {{\n    Range(low: lo, high: hi, mark: tag) => {{\n      return {given};\n    }}\n    Empty() => {{\n      return 0_u64;\n    }}\n  }}\n}}\n\nfn back(n: u64) -> r: Span pure{actual} {{\n  return Span::Range(low: 5_u64, high: 0_u64, mark: n);\n}}\n\nfn probe() -> r: u64 pure {{\n  let got = drive::<fn back>(n: 3_u64);\n  return got;\n}}\n"
        )
    };
    let same = format!(" contract {{\n  ensures when {ONE};\n}}");
    hold(vec![
        ("the control, of one field", bound(ONE, "hi", &same), Accept),
        (
            "no promise",
            bound(TWO, "hi - lo", ""),
            NotAccepted(&["FN-4", "REL-6"]),
        ),
        (
            "the other way",
            bound(
                TWO,
                "hi - lo",
                " contract {\n  ensures when Range(high: x, low: y): x <= y;\n}",
            ),
            NotAccepted(&["FN-4", "REL-6"]),
        ),
        (
            "one field",
            bound(
                TWO,
                "hi - lo",
                " contract {\n  ensures when Range(high: y): y == 0_u64;\n}",
            ),
            NotAccepted(&["FN-4", "REL-6"]),
        ),
    ]);
}

/// [DIAG-5] no alternative of a repair writes text that a rule rejects
/// whatever the rest of the program is. A truth row written where a value
/// stands is no name with a declaration to rename: `band_value(a, b)` is a
/// call with positional arguments, which [GRAM-8] refuses of every function.
#[test]
fn a_misplaced_truth_row_is_not_repaired_by_a_rename() {
    let named = program(&body("let band = 1_u64;"));
    let (failure, _) = rejected(&named, RuleSet::Draft);
    assert!(
        format!("{failure}").contains("rename this name"),
        "{failure}"
    );
    let mut wrong = Vec::new();
    for items in [
        body("band(a, b);"),
        clause("requires flag == bnot(flag is True);"),
        clause("requires flag == band(a < b, b < a);"),
    ] {
        let source = program(&items);
        let (failure, _) = rejected(&source, RuleSet::Draft);
        let text = format!("{failure}");
        if text.contains("rename this name") {
            wrong.push(text);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
