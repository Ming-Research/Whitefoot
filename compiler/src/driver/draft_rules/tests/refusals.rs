//! Programs whose obligation is false at a concrete input, judged under the
//! draft's rules, where the new checker decides the function that owes it.
//! Each case names the input at which its operation's domain fails or its
//! relation is false, so no sound derivation proves it [DER-1, OP-17,
//! REL-6]: the draft's verdict must be a rejection, made by the new
//! checker. Every case of a table is judged before any assertion, so one run
//! lists each case accepted or not decided by the new checker.

use super::{MAIN, judge, rejected};
use crate::{CompilationFailure, CompilerLimits, RuleSet, SourceInput};
use crate::semantic::draft_decisions::{Decision, decisions};

/// The callees whose requirements the cases owe at their calls.
const BOUNDS: &str = "
fn at_most(value: i64, limit: i64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn at_least(value: i64, floor: i64) -> result: unit pure contract {
  requires floor <= value;
} {
  return unit;
}

fn at_most_u(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn at_least_u(value: u64, floor: u64) -> result: unit pure contract {
  requires floor <= value;
} {
  return unit;
}
";

/// Whether the new checker accepted `items` with `BOUNDS`, and what was
/// said: the verdict and every decision made of `probe`.
pub(super) fn verdict_of(items: &str) -> (bool, String) {
    let (verdict, probe) = judged(items);
    let accepted = verdict == "accepted" && probe == [Decision::Decided { accepted: true }];
    (accepted, format!("{verdict}; probe: {probe:?}"))
}

/// The draft's verdict of `items` with `BOUNDS`, and every decision made of
/// `probe`, whose name carries its const generics at the symbolic instance.
fn judged(items: &str) -> (String, Vec<Decision>) {
    let source = format!("{items}{BOUNDS}{MAIN}");
    judged_as(|| judge(&source, RuleSet::Draft))
}

/// [`verdict_of`] in a module whose interface declares `types`, where a
/// field may be `readonly` [MOD-6] and so read below a subscript [FN-8].
pub(super) fn module_verdict_of(types: &str, items: &str) -> (bool, String) {
    let limits = CompilerLimits::default();
    let graph = crate::form_module_graph(
        SourceInput::new("modules.wfg", b"pkg: [std::process];\n\nentry main = pkg::main;\n"),
        limits,
    )
    .expect("one module's graph forms");
    let interface = format!(
        "{types}public fn main() -> status: std::process::ExitStatus pure doc \"Runs the case.\";\n"
    );
    let body = format!("{items}{BOUNDS}{MAIN}");
    let records: [(&str, &[u8]); 2] = [("module.wfm", interface.as_bytes()), ("main.wf", body.as_bytes())];
    let inputs = crate::driver::tests::module_inputs(&graph, &records);
    let (verdict, probe) = judged_as(|| crate::check_module_program_under(&graph, &inputs, limits, RuleSet::Draft));
    let accepted = verdict == "accepted" && probe == [Decision::Decided { accepted: true }];
    (accepted, format!("{verdict}; probe: {probe:?}"))
}

fn judged_as(judge: impl FnOnce() -> Result<(), CompilationFailure>) -> (String, Vec<Decision>) {
    let (verdict, decisions) = decisions(judge);
    let probe = decisions
        .into_iter()
        .filter(|(function, _)| {
            let function = function.strip_prefix("pkg::").unwrap_or(function);
            function.split(['<', ':']).next() == Some("probe")
        })
        .map(|(_, decision)| decision)
        .collect();
    let verdict = match verdict {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => format!("rejected: {failure}"),
    };
    (verdict, probe)
}

/// What went wrong with one case: accepted, or not decided by the new
/// checker, with every decision made of `probe` and the verdict.
fn wrong(name: &str, items: &str) -> Option<String> {
    let (verdict, probe) = judged(items);
    println!("{name}: {verdict}; probe: {probe:?}");
    let refused = verdict.starts_with("rejected");
    (!refused || probe != [Decision::Decided { accepted: false }])
        .then(|| format!("{name}: {verdict}; probe: {probe:?}"))
}

pub(super) fn assert_refused(cases: &[(&str, String)]) {
    let missed = cases
        .iter()
        .filter_map(|(name, items)| wrong(name, items))
        .collect::<Vec<_>>();
    assert!(
        missed.is_empty(),
        "each case must be rejected by the new checker:\n{}",
        missed.join("\n")
    );
}

/// `probe` with `requirements` and a body of `body`; with no requirement,
/// no contract block, which needs a clause [FN-8].
fn probe(parameters: &str, requirements: &str, body: &str) -> String {
    let contract = if requirements.is_empty() {
        String::new()
    } else {
        format!("contract {{\n{requirements}}} ")
    };
    format!(
        "fn probe({parameters}) -> result: unit pure {contract}{{
{body}  return unit;
}}
"
    )
}

/// [OP-17] each Result facts cell holds only under the condition its row
/// states; each case's relation needs the fact where that condition fails,
/// and the comment names an input at which the relation is false.
#[test]
fn a_result_fact_is_not_given_where_its_row_s_condition_fails() {
    let cases = [
        // ishr(-3, 1) == -2 > -3: `r <= a` holds only when a >= 0.
        (
            "ishr-signed-negative",
            probe(
                "x: i64, s: u32",
                "  requires x <= -1_i64;\n  requires s <= 3_u32;\n",
                "  let r = ishr(x, s);\n  at_most(value: r, limit: x);\n",
            ),
        ),
        // iand(-1, 5) == 5 > -1: `r <= a` holds only when a >= 0.
        (
            "iand-negative-operand",
            probe(
                "x: i64, b: i64",
                "  requires 0_i64 <= b;\n  requires b <= 100_i64;\n",
                "  let r = iand(x, b);\n  at_most(value: r, limit: x);\n",
            ),
        ),
        // ior(-1, 0) == -1: the hull holds only when a0 >= 0 and b0 >= 0.
        (
            "ior-negative-operand",
            probe(
                "a: i64, b: i64",
                "  requires -1_i64 <= a;\n  requires a <= 3_i64;\n  requires 0_i64 <= b;\n  requires b <= 3_i64;\n",
                "  let r = ior(a, b);\n  at_least(value: r, floor: 0_i64);\n",
            ),
        ),
        // ixor(1, 2) == 3 > 1.
        (
            "ixor-exceeds-operand",
            probe(
                "a: u64, b: u64",
                "  requires a <= 7_u64;\n  requires b <= 7_u64;\n",
                "  let r = ixor(a, b);\n  at_most_u(value: r, limit: a);\n",
            ),
        ),
        // imulhi(-1, 1) == floor(-1 / 2^64) == -1.
        (
            "imulhi-signed-negative",
            probe(
                "a: i64, b: i64",
                "  requires -1_i64 <= a;\n  requires a <= 1_i64;\n  requires 0_i64 <= b;\n  requires b <= 1_i64;\n",
                "  let r = imulhi(a, b);\n  at_least(value: r, floor: 0_i64);\n",
            ),
        ),
        // -5 % 3 == -2: `0 <= r` holds only when a >= 0 and b >= 0.
        (
            "remainder-signed-negative",
            probe(
                "a: i64, b: i64",
                "  requires -5_i64 <= a;\n  requires a <= 5_i64;\n  requires 2_i64 <= b;\n  requires b <= 3_i64;\n",
                "  let r = a % b;\n  at_least(value: r, floor: 0_i64);\n",
            ),
        ),
        // -7 / 2 == -3, and 2 * -3 == -6 > -7: `k * r <= a` is the
        // unsigned row's alone, since a signed quotient truncates toward
        // zero.
        (
            "signed-quotient-by-a-constant-truncates-toward-zero",
            probe(
                "a: i64",
                "  requires -10_i64 <= a;\n  requires a <= -1_i64;\n",
                "  let r = a / 2_i64;\n  let twice = r * 2_i64;\n  at_most(value: twice, limit: a);\n",
            ),
        ),
        // -7 / 2 == -3 > -7: `r <= a` holds only when a >= 0 and b >= 0.
        (
            "signed-quotient-of-a-negative-dividend",
            probe(
                "a: i64",
                "  requires -10_i64 <= a;\n  requires a <= -1_i64;\n",
                "  let r = a / 2_i64;\n  at_most(value: r, limit: a);\n",
            ),
        ),
        // 10 / 1 == 10: `r <= 9` needs a - 10 * b <= -1, and a <= 10 * b
        // gives only a - 10 * b <= 0.
        (
            "unsigned-quotient-family-one-past",
            probe(
                "total: u64, divisor: u64",
                "  requires 1_u64 <= divisor;\n  requires divisor <= 1000_u64;\n  requires total <= 10_u64 * divisor;\n",
                "  let q = total / divisor;\n  at_most_u(value: q, limit: 9_u64);\n",
            ),
        ),
        // total 10, divisor 1 and pick 0 give 10: the family's instance at
        // j = 9 needs total - 10 * divisor <= -1 in the arm that divides,
        // and total < 11 * divisor does not give it.
        (
            "unsigned-quotient-family-in-one-arm",
            probe(
                "total: u64, divisor: u64, pick: u64",
                "  requires 1_u64 <= divisor;\n  requires divisor <= 1000_u64;\n  requires total < 11_u64 * divisor;\n",
                "  let q = 0_u64;\n  if pick <= 5_u64 {\n    set q = total / divisor;\n  }\n  at_most_u(value: q, limit: 9_u64);\n",
            ),
        ),
        // ishl(2^40, 24) wraps to 0 < 2^40: the hull holds only where the
        // corner hull of a * 2^s lies in the range.
        (
            "ishl-hull-past-the-range",
            probe(
                "a: u64, s: u32",
                "  requires 1_u64 <= a;\n  requires a <= 1099511627776_u64;\n  requires s <= 30_u32;\n",
                "  let r = ishl(a, s);\n  at_least_u(value: r, floor: a);\n",
            ),
        ),
        // u64::MAX +wrap 1 == 0.
        (
            "wrapping-sum-past-the-range",
            probe(
                "x: u64",
                "",
                "  let r = x +wrap 1_u64;\n  at_least_u(value: r, floor: 1_u64);\n",
            ),
        ),
        // 0 -wrap 1 == u64::MAX > 0.
        (
            "wrapping-difference-below-zero",
            probe(
                "a: u64, b: u64",
                "  requires a <= 10_u64;\n  requires b <= 20_u64;\n",
                "  let r = a -wrap b;\n  at_most_u(value: r, limit: a);\n",
            ),
        ),
        // -1 *sat 2 == -2 < -1: `a <= r` holds only when a >= 0.
        (
            "saturating-product-of-a-negative",
            probe(
                "a: i64, b: i64",
                "  requires -10_i64 <= a;\n  requires a <= 10_i64;\n  requires 1_i64 <= b;\n  requires b <= 10_i64;\n",
                "  let r = a *sat b;\n  at_least(value: r, floor: a);\n",
            ),
        ),
        // 0 +sat -1 == -1 < 0: `a <= r` holds only when b >= 0.
        (
            "saturating-sum-with-a-negative",
            probe(
                "a: i64, b: i64",
                "  requires 0_i64 <= a;\n  requires a <= 10_i64;\n  requires -10_i64 <= b;\n  requires b <= 10_i64;\n",
                "  let r = a +sat b;\n  at_least(value: r, floor: a);\n",
            ),
        ),
        // 0 -sat -1 == 1 > 0: `r <= a` holds only when b >= 0.
        (
            "saturating-difference-of-a-negative",
            probe(
                "a: i64, b: i64",
                "  requires 0_i64 <= a;\n  requires a <= 10_i64;\n  requires -10_i64 <= b;\n  requires b <= 10_i64;\n",
                "  let r = a -sat b;\n  at_most(value: r, limit: a);\n",
            ),
        ),
        // imax(0, 1) == 1 > 0.
        (
            "maximum-above-an-operand",
            probe(
                "a: i64, b: i64",
                "  requires 0_i64 <= a;\n  requires a <= 10_i64;\n  requires 0_i64 <= b;\n  requires b <= 10_i64;\n",
                "  let r = imax(a, b);\n  at_most(value: r, limit: a);\n",
            ),
        ),
        // iabs(0) == 0 < 1.
        (
            "absolute-value-may-be-zero",
            probe(
                "a: i64",
                "  requires -100_i64 <= a;\n  requires a <= 100_i64;\n",
                "  let r = iabs(a);\n  at_least(value: r, floor: 1_i64);\n",
            ),
        ),
    ];
    assert_refused(&cases);
}

/// [OP-17] each operation's Domain, at an input where it fails: the
/// rejection is the operation's own.
#[test]
fn an_operation_whose_domain_fails_at_an_input_is_rejected() {
    let cases = [
        // cvt::<i64, u8>(256) is outside u8.
        (
            "conversion-one-past-the-destination",
            probe(
                "x: i64",
                "  requires 0_i64 <= x;\n  requires x <= 256_i64;\n",
                "  let narrow = cvt::<i64, u8>(x);\n  let wide = cvt::<u8, i64>(narrow);\n  at_most(value: wide, limit: 300_i64);\n",
            ),
        ),
        // cvt::<i64, u64>(-1) is outside u64.
        (
            "conversion-of-a-negative-to-unsigned",
            probe(
                "x: i64",
                "  requires -1_i64 <= x;\n  requires x <= 10_i64;\n",
                "  let wide = cvt::<i64, u64>(x);\n  at_most_u(value: wide, limit: 10_u64);\n",
            ),
        ),
        // ishl(a, 64) on u64: the amount must be at most 63.
        (
            "shift-by-the-width",
            probe(
                "a: u64, s: u32",
                "  requires s <= 64_u32;\n",
                "  let r = ishl(a, s);\n  at_least_u(value: r, floor: 0_u64);\n",
            ),
        ),
        // ineg(i64::MIN) is outside i64.
        (
            "negation-of-the-least-value",
            probe("x: i64", "", "  let r = ineg(x);\n  at_least(value: r, floor: r);\n"),
        ),
        // iabs(i64::MIN) is outside i64.
        (
            "absolute-value-of-the-least-value",
            probe(
                "x: i64",
                "  requires x <= 0_i64;\n",
                "  let r = iabs(x);\n  at_least(value: r, floor: 0_i64);\n",
            ),
        ),
        // i64::MIN / -1 is outside i64.
        (
            "signed-quotient-of-the-least-value-by-minus-one",
            probe(
                "a: i64, b: i64",
                "  requires -2_i64 <= b;\n  requires b <= -1_i64;\n",
                "  let r = a / b;\n  at_most(value: r, limit: r);\n",
            ),
        ),
        // i64::MIN % -1 is outside the `%` row's Domain, as `/`'s.
        (
            "signed-remainder-of-the-least-value-by-minus-one",
            probe(
                "a: i64, b: i64",
                "  requires -2_i64 <= b;\n  requires b <= -1_i64;\n",
                "  let r = a % b;\n  at_most(value: r, limit: r);\n",
            ),
        ),
        // -3037000500 * -3037000500 > i64::MAX: only the corner of the two
        // least endpoints is outside the range.
        (
            "product-past-the-range-at-one-corner",
            probe(
                "a: i64, b: i64",
                "  requires -3037000500_i64 <= a;\n  requires a <= 0_i64;\n  requires -3037000500_i64 <= b;\n  requires b <= 0_i64;\n",
                "  let r = a * b;\n  at_least(value: r, floor: 0_i64);\n",
            ),
        ),
        // 0 - 1 is outside u64.
        (
            "difference-below-zero",
            probe(
                "a: u64, b: u64",
                "  requires a <= b;\n",
                "  let r = a - b;\n  at_most_u(value: r, limit: a);\n",
            ),
        ),
    ];
    assert_refused(&cases);
}

/// [STATE-2, STATE-3] a fact about a value that a later write, join, loop
/// or call can change is not kept past it: each case's relation held before
/// that construct and is false after it at the input its comment names.
#[test]
fn a_fact_the_body_may_change_is_not_kept_past_the_change() {
    let cases = [
        // a == 0 writes 9 into v.
        (
            "a-value-written-in-one-arm",
            probe(
                "a: u64",
                "",
                "  let v = 0_u64;\n  if a <= 5_u64 {\n    set v = 9_u64;\n  }\n  at_most_u(value: v, limit: 5_u64);\n",
            ),
        ),
        // n == 1 counts one.
        (
            "a-value-counted-in-a-loop",
            probe(
                "n: u64",
                "  requires n <= 10_u64;\n",
                "  let total = 0_u64;\n  for @count (k in 0_u64..n) {\n    set total = total +wrap 1_u64;\n  }\n  at_most_u(value: total, limit: 0_u64);\n",
            ),
        ),
        // The field is 9 at the call. A clause names a field of a
        // referent, and no element value [ENT-2].
        (
            "a-field-written-before-a-call",
            "struct Cell {
  count: u64;
}

fn small(cell: &Cell) -> result: unit pure contract {
  requires cell^.count <= 5_u64;
} {
  return unit;
}

fn probe(cell: &Cell) -> result: unit writes(cell) contract {
  requires cell^.count <= 5_u64;
} {
  set cell^.count = 9_u64;
  small(cell: cell);
  return unit;
}
"
            .to_owned(),
        ),
        // `fill` writes 9 into `second`, which its postcondition does not
        // bound.
        (
            "a-field-a-callee-writes",
            "struct Pair {
  first: u64;
  second: u64;
}

fn fill(pair: &Pair) -> result: unit writes(pair) contract {
  ensures pair^.first <= 5_u64;
} {
  set pair^.first = 1_u64;
  set pair^.second = 9_u64;
  return unit;
}

fn small(pair: &Pair) -> result: unit pure contract {
  requires pair^.second <= 5_u64;
} {
  return unit;
}

fn probe(pair: &Pair) -> result: unit writes(pair) contract {
  requires pair^.second <= 5_u64;
} {
  fill(pair: pair);
  small(pair: pair);
  return unit;
}
"
            .to_owned(),
        ),
    ];
    assert_refused(&cases);
}

/// [MSR-3, REL-6] a postcondition reads a rebound parameter at its entry
/// version, the referent of a written reference parameter at the selected
/// exit, and a routed result only where it holds the route's variant: each
/// case's postcondition is false at an exit, at the input its comment
/// names.
#[test]
fn a_postcondition_false_at_an_exit_is_rejected() {
    let slot = "enum Slot {\n  Empty();\n  Full(value: u64);\n}\n\n";
    let cases = [
        // x == 0 returns 1 != 0: `x` is the entry value.
        (
            "a-rebound-parameter-in-a-postcondition",
            "fn probe(x: u64) -> r: u64 pure contract {
  requires x < 100_u64;
  ensures r == x;
} {
  set x = x + 1_u64;
  return x;
}
"
            .to_owned(),
        ),
        // The field is 8 at the exit.
        (
            "a-referent-written-twice",
            "struct Cell {
  count: u64;
}

fn probe(cell: &Cell) -> result: unit writes(cell) contract {
  ensures cell^.count == 7_u64;
} {
  set cell^.count = 7_u64;
  set cell^.count = 8_u64;
  return unit;
}
"
            .to_owned(),
        ),
        // n == 9 returns Full(9) at the second exit; the first exit's
        // Empty() owes nothing.
        (
            "a-routed-postcondition-at-a-later-exit",
            format!(
                "{slot}fn probe(n: u64) -> s: Slot pure contract {{
  ensures when Full(value: v): v <= 5_u64;
}} {{
  if n <= 5_u64 {{
    return Slot::Empty();
  }}
  return Slot::Full(value: n);
}}
"
            ),
        ),
        // `maybe(9)` is Full(9), which no postcondition of `maybe` bounds.
        (
            "a-routed-postcondition-of-an-unbounded-call",
            format!(
                "{slot}fn maybe(n: u64) -> s: Slot pure {{
  return Slot::Full(value: n);
}}

fn probe(n: u64) -> s: Slot pure contract {{
  ensures when Full(value: v): v <= 5_u64;
}} {{
  let o = maybe(n: n);
  return o;
}}
"
            ),
        ),
    ];
    assert_refused(&cases);
}

/// [FN-2, OP-17] The symbolic instance must prove the division defined
/// for every admitted `n`. The first call uses 2, but the second shows
/// why the template itself must be rejected before concrete rechecking.
#[test]
fn a_generic_instance_dividing_by_zero_is_rejected() {
    let items = "fn halve<const n: u64>(x: u64) -> r: u64 pure {
  let q = x / n;
  return q;
}

fn probe(x: u64) -> result: unit pure {
  let a = halve::<2>(x: x);
  let b = halve::<0>(x: x);
  at_most_u(value: a, limit: a);
  at_most_u(value: b, limit: b);
  return unit;
}
";
    let source = format!("{items}{BOUNDS}{MAIN}");
    let ((failure, cited), decisions) = decisions(|| rejected(&source, RuleSet::Draft));
    let halves = decisions
        .iter()
        .filter(|(instance, _)| instance.starts_with("halve"))
        .map(|(instance, decision)| (instance.as_str(), decision))
        .collect::<Vec<_>>();
    assert_eq!(
        halves,
        [("halve::<n>", &Decision::Decided { accepted: false })],
        "{failure}\n{decisions:?}"
    );
    assert_eq!(failure.rule_id(), Some("OP-17"), "{failure}");
    assert_eq!(failure.kind_name(), Some("UnprovedObligation"), "{failure}");
    assert_eq!(cited, "x / n", "{failure}");
}

/// Temporary: what the active rules say of a combination whose parts are known.
#[test]
fn combinations_of_known_parts() {
    let head = "fn probe(p: Bool, q: Bool, x: u64, y: u64) -> result: u64 pure contract {\n  requires x < 8_u64;\n  requires y < 8_u64;\n} {\n";
    let cases = [
        ("band of two known flags", "  if p {\n    if q {\n      if band(p, q) {\n        return 1_u64;\n      }\n      return 2_u64;\n    }\n  }\n  return 0_u64;\n"),
        ("band of two known comparisons", "  let a = x < 9_u64;\n  let b = y < 9_u64;\n  if band(a, b) {\n    return 1_u64;\n  }\n  return 0_u64;\n"),
        ("bor of two false flags", "  if p {\n    return 1_u64;\n  }\n  if q {\n    return 2_u64;\n  }\n  if bor(p, q) {\n    return 3_u64;\n  }\n  return 0_u64;\n"),
        ("band tested twice", "  if band(p, q) {\n    if band(p, q) {\n      return 1_u64;\n    }\n    return 2_u64;\n  }\n  return 0_u64;\n"),
        ("one name tested twice", "  let both = band(p, q);\n  if both {\n    if both {\n      return 1_u64;\n    }\n    return 2_u64;\n  }\n  return 0_u64;\n"),
        ("band with one part false", "  if p {\n    return 1_u64;\n  }\n  if band(p, q) {\n    return 2_u64;\n  }\n  return 0_u64;\n"),
    ];
    for (name, body) in cases {
        let source = format!("{head}{body}}}\n{MAIN}");
        let (verdict, new) = crate::driver::tests::trial_conditions::decided(|| judge(&source, RuleSet::Active));
        println!("PROBE {name}: new {new:?}; active {}", verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned()));
    }
    panic!("the verdicts are printed above");
}
