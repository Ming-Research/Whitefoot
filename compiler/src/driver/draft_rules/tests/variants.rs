//! [CALL-6, STATE-3, STATE-4, STATE-5, REL-5, REL-6] routed postconditions
//! and constructed variants of values that joins, loops, result lists,
//! fields and elements give, judged under the draft's rules by the new
//! checker. A refused case names an input at which its relation is false; an
//! accepted case is one the draft derives with at most one join between the
//! value and the calls or constructions it came from [DER-1].

use super::refusals::{assert_refused, verdict_of};
use super::{MAIN, judge, rejected};
use crate::RuleSet;
use crate::semantic::DraftKept as Kept;
use crate::semantic::draft_decisions::{Decision, decisions};

/// The enum and the calls that give its values: `seven` and `nine` bound
/// what `Full` holds, `any` bounds nothing.
const SLOTS: &str = "enum Slot {
  Empty();
  Full(value: u64);
  Other(value: u64);
}

fn seven(n: u64) -> s: Slot pure contract {
  requires n <= 7_u64;
  ensures when Full(value: v): v <= 7_u64;
} {
  return Slot::Full(value: n);
}

fn nine(n: u64) -> s: Slot pure contract {
  requires n <= 9_u64;
  ensures when Full(value: v): v <= 9_u64;
} {
  return Slot::Full(value: n);
}

fn any(n: u64) -> s: Slot pure {
  if n == 0_u64 {
    return Slot::Empty();
  }
  return Slot::Full(value: n);
}

fn pair(a: u64, b: u64) -> (left: Slot, right: Slot) pure contract {
  requires a <= 7_u64;
  requires b <= 9_u64;
  ensures when left is Full(value: v): v <= 7_u64;
  ensures when right is Full(value: v): v <= 9_u64;
} {
  let first = Slot::Full(value: a);
  let second = Slot::Full(value: b);
  return first, second;
}

struct Holder {
  one: Slot;
  two: Slot;
}
";

/// `probe` returning a `Slot` whose `Full` is owed at most seven.
fn at_most_seven(parameters: &str, effects: &str, body: &str) -> String {
    format!(
        "{SLOTS}
fn probe({parameters}) -> s: Slot {effects} contract {{
  ensures when Full(value: v): v <= 7_u64;
}} {{
{body}}}
"
    )
}

/// `probe` returning `unit`, whose calls of `at_most_u` owe the bound.
fn using(parameters: &str, body: &str) -> String {
    format!("{SLOTS}\nfn probe({parameters}) -> result: unit pure {{\n{body}  return unit;\n}}\n")
}

/// Every case of `cases` the new checker does not accept, in one failure.
fn assert_derived(cases: &[(&str, String)]) {
    let missed = cases
        .iter()
        .filter_map(|(name, items)| {
            let (accepted, said) = verdict_of(items);
            println!("{name}: {said}");
            (!accepted).then(|| format!("{name}: {said}"))
        })
        .collect::<Vec<_>>();
    assert!(
        missed.is_empty(),
        "each case must be accepted by the new checker:\n{}",
        missed.join("\n")
    );
}

/// [STATE-5, REL-6] a loop's header value is any iteration's, and a value
/// the loop leaves with is the last one it was given.
#[test]
fn a_variant_a_loop_may_have_replaced_owes_its_bound() {
    assert_refused(&[
        // n == 0, wide == 9 returns Full(9).
        (
            "the-entry-value-of-a-loop-that-joins",
            at_most_seven(
                "n: u64, wide: u64",
                "pure",
                "  let kept = Slot::Full(value: wide);
  for (i in 0_u64..n) {
    let next = if i == 3_u64 {
      give seven(n: 1_u64);
    } else {
      give kept;
    }
    set kept = next;
  }
  return kept;
",
            ),
        ),
        // n == 4, wide == 9 returns Full(9).
        (
            "a-constructed-variant-a-loop-replaces",
            at_most_seven(
                "n: u64, wide: u64",
                "pure",
                "  let kept = Slot::Empty();
  for (i in 0_u64..n) {
    if i == 3_u64 {
      set kept = Slot::Full(value: wide);
    }
  }
  return kept;
",
            ),
        ),
        // The same input leaves at the `break` with Full(9).
        (
            "a-variant-written-before-a-break",
            at_most_seven(
                "n: u64, wide: u64",
                "pure",
                "  let kept = Slot::Empty();
  for (i in 0_u64..n) {
    if i == 3_u64 {
      set kept = Slot::Full(value: wide);
      break;
    }
  }
  return kept;
",
            ),
        ),
        // n == 10 returns Full(8), the value of the iteration before.
        (
            "a-join-of-the-previous-iteration-s-value",
            at_most_seven(
                "n: u64",
                "pure",
                "  let last = Slot::Empty();
  for (i in 0_u64..n) {
    let next = if i == 0_u64 {
      give Slot::Empty();
    } else {
      give last;
    }
    if i == 9_u64 {
      return next;
    }
    set last = Slot::Full(value: i);
  }
  return Slot::Empty();
",
            ),
        ),
    ]);
}

/// [CALL-6, STATE-3] a bound is of the value its call gave: another result,
/// field, element or variable has its own.
#[test]
fn a_routed_bound_of_another_place_does_not_serve() {
    assert_refused(&[
        // flag == false returns the right result, Full(9).
        (
            "the-other-result-of-a-list",
            at_most_seven(
                "flag: Bool",
                "pure",
                "  let (left, right) = pair(a: 7_u64, b: 9_u64);
  let chosen = if flag {
    give left;
  } else {
    give right;
  }
  return chosen;
",
            ),
        ),
        // flag == false returns the field that holds Full(9).
        (
            "the-other-field-of-a-joined-struct",
            at_most_seven(
                "flag: Bool",
                "pure",
                "  let small = seven(n: 7_u64);
  let large = nine(n: 9_u64);
  let holder = if flag {
    give Holder(one: small, two: large);
  } else {
    give Holder(one: large, two: small);
  }
  return holder.one;
",
            ),
        ),
        // After the exchange `small` holds Full(9).
        (
            "an-exchanged-variable",
            at_most_seven(
                "",
                "pure",
                "  let small = seven(n: 7_u64);
  let large = nine(n: 9_u64);
  let kept = small;
  set small = large;
  set large = kept;
  return small;
",
            ),
        ),
        // flag == false, and the arm is entered with 9.
        (
            "a-match-on-a-join-with-one-wider-input",
            using(
                "flag: Bool",
                "  let small = seven(n: 7_u64);
  let large = nine(n: 9_u64);
  let chosen = if flag {
    give small;
  } else {
    give large;
  }
  match chosen {
    Full(value: v) => {
      at_most_u(value: v, limit: 7_u64);
    }
    Empty() => {
    }
    Other(value: v) => {
    }
  }
",
            ),
        ),
        // cells[j] is Full(9) and j != i.
        (
            "an-element-beside-the-written-one",
            at_most_seven(
                "cells: &[Slot], i: u64, j: u64",
                "writes(cells)",
                "  if i < cells^.len {
    if j < cells^.len {
      set cells^[i] = seven(n: 7_u64);
      return cells^[j];
    }
  }
  return Slot::Empty();
",
            ),
        ),
    ]);
}

/// [REL-6] an exit is left out only where the returned value holds another
/// variant.
#[test]
fn an_exit_whose_value_may_hold_the_variant_owes_the_bound() {
    assert_refused(&[
        // n == 0 returns Full(9): the arm that knows `x` is Empty replaces it.
        (
            "a-variable-replaced-in-the-arm-that-tested-it",
            at_most_seven(
                "n: u64, wide: u64",
                "pure",
                "  let x = any(n: n);
  match x {
    Empty() => {
      set x = Slot::Full(value: wide);
    }
    Full(value: v) => {
      set x = Slot::Empty();
    }
    Other(value: v) => {
      set x = Slot::Empty();
    }
  }
  return x;
",
            ),
        ),
        // flag == true writes `y`, and `x` stays Full(9).
        (
            "a-write-through-a-reference-to-one-of-two",
            at_most_seven(
                "flag: Bool, wide: u64",
                "pure",
                "  let x = Slot::Full(value: wide);
  let y = Slot::Empty();
  let target = &x;
  if flag {
    set target = &y;
  }
  set target^ = Slot::Empty();
  return x;
",
            ),
        ),
        // j != i returns the element as it was, Full(9).
        (
            "an-element-that-an-empty-may-not-have-replaced",
            at_most_seven(
                "cells: &[Slot], i: u64, j: u64",
                "writes(cells)",
                "  if i < cells^.len {
    if j < cells^.len {
      set cells^[i] = Slot::Empty();
      return cells^[j];
    }
  }
  return Slot::Empty();
",
            ),
        ),
        // The right result is Full(9), beside a left one that is Empty.
        (
            "a-result-list-whose-other-result-is-empty",
            format!(
                "{SLOTS}
fn probe(flag: Bool, wide: u64) -> (left: Slot, right: Slot) pure contract {{
  ensures when right is Full(value: v): v <= 7_u64;
}} {{
  let empty = Slot::Empty();
  let full = if flag {{
    give Slot::Empty();
  }} else {{
    give Slot::Full(value: wide);
  }}
  return empty, full;
}}
"
            ),
        ),
        // flag == true: the inner join's Full(9) reaches the outer one.
        (
            "a-variant-two-joins-below",
            at_most_seven(
                "flag: Bool, other: Bool, wide: u64",
                "pure",
                "  let first = if flag {
    give Slot::Full(value: wide);
  } else {
    give Slot::Empty();
  }
  let second = if other {
    give Slot::Empty();
  } else {
    give first;
  }
  return second;
",
            ),
        ),
    ]);
}

/// [CALL-6, STATE-4] one join keeps each input's bound wherever the inputs
/// and the join stand.
#[test]
fn one_join_keeps_each_input_s_routed_bound() {
    let consumed = "  match chosen {
    Full(value: v) => {
      at_most_u(value: v, limit: 7_u64);
    }
    Empty() => {
    }
    Other(value: v) => {
    }
  }
";
    assert_derived(&[
        (
            "a-join-in-a-loop-body",
            using(
                "flag: Bool, n: u64",
                "  for (i in 0_u64..n) {
    let chosen = if flag {
      give seven(n: 7_u64);
    } else {
      give seven(n: 3_u64);
    }
    match chosen {
      Full(value: v) => {
        at_most_u(value: v, limit: 7_u64);
      }
      Empty() => {
      }
      Other(value: v) => {
      }
    }
  }
",
            ),
        ),
        (
            "a-loop-s-exits",
            at_most_seven(
                "n: u64",
                "pure",
                "  let kept = Slot::Empty();
  for (i in 0_u64..n) {
    if i == 3_u64 {
      set kept = seven(n: i);
      break;
    }
  }
  return kept;
",
            ),
        ),
        (
            "a-result-of-a-list",
            using(
                "flag: Bool",
                &format!(
                    "  let (left, right) = pair(a: 7_u64, b: 9_u64);
  let chosen = if flag {{
    give left;
  }} else {{
    give seven(n: 3_u64);
  }}
{consumed}"
                ),
            ),
        ),
        (
            "a-returned-list",
            format!(
                "{SLOTS}
fn probe(flag: Bool) -> (left: Slot, right: Slot) pure contract {{
  ensures when left is Full(value: v): v <= 7_u64;
  ensures when right is Full(value: v): v <= 9_u64;
}} {{
  let (a, b) = pair(a: 7_u64, b: 9_u64);
  let left = if flag {{
    give a;
  }} else {{
    give Slot::Empty();
  }}
  let right = if flag {{
    give b;
  }} else {{
    give nine(n: 8_u64);
  }}
  return left, right;
}}
"
            ),
        ),
        (
            "a-field-of-a-joined-struct",
            at_most_seven(
                "flag: Bool",
                "pure",
                "  let small = seven(n: 7_u64);
  let large = nine(n: 9_u64);
  let less = seven(n: 3_u64);
  let holder = if flag {
    give Holder(one: small, two: large);
  } else {
    give Holder(one: less, two: large);
  }
  return holder.one;
",
            ),
        ),
        (
            "the-written-element",
            at_most_seven(
                "cells: &[Slot], i: u64",
                "writes(cells)",
                "  if i < cells^.len {
    set cells^[i] = seven(n: 7_u64);
    return cells^[i];
  }
  return Slot::Empty();
",
            ),
        ),
    ]);
}

/// What went wrong with one case whose one exit returns a value that holds a
/// variant other than `Full`: the new checker found an exit that selects the
/// postcondition, or the draft's rules accepted what [REL-5] condition 7
/// rejects.
fn unselected(name: &str, items: &str) -> Option<String> {
    let source = format!("{items}{MAIN}");
    let (verdict, decisions) = decisions(|| judge(&source, RuleSet::Draft));
    let probe = decisions
        .iter()
        .filter(|(function, _)| function == "probe")
        .map(|(_, decision)| decision)
        .collect::<Vec<_>>();
    let found = matches!(
        probe.as_slice(),
        [Decision::Kept { why: Kept::Unselected(_), .. }]
    );
    let verdict = match verdict {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => format!("rejected: {failure}"),
    };
    println!("{name}: {verdict}; probe: {probe:?}");
    (!found || verdict == "accepted").then(|| format!("{name}: {verdict}; probe: {probe:?}"))
}

/// [REL-5, REL-6] a value every path gives another variant selects no
/// routed postcondition, however many joins or cases it passes.
#[test]
fn a_value_no_path_gives_the_variant_selects_no_postcondition() {
    let cases = [
        (
            "two-joins",
            at_most_seven(
                "flag: Bool, other: Bool",
                "pure",
                "  let first = if flag {
    give Slot::Other(value: 9_u64);
  } else {
    give Slot::Empty();
  }
  let second = if other {
    give Slot::Empty();
  } else {
    give first;
  }
  return second;
",
            ),
        ),
        (
            "an-input-its-arm-knows-empty",
            at_most_seven(
                "n: u64",
                "pure",
                "  let x = any(n: n);
  let chosen = match x {
    Empty() => {
      give x;
    }
    Full(value: v) => {
      give Slot::Empty();
    }
    Other(value: v) => {
      give x;
    }
  }
  return chosen;
",
            ),
        ),
    ];
    let missed = cases
        .iter()
        .filter_map(|(name, items)| unselected(name, items))
        .collect::<Vec<_>>();
    assert!(missed.is_empty(), "no exit selects the postcondition of a case:\n{}", missed.join("\n"));
}

/// [REL-5] condition 7 with bounds that hold: the calls bound every `Full`
/// at seven, and still no exit returns one, so the postcondition promises a
/// caller nothing and the function is rejected.
#[test]
fn a_bound_that_holds_of_a_variant_no_exit_returns_is_rejected() {
    let cases = [
        (
            "an-input-its-arm-knows-empty-of-a-bounded-call",
            at_most_seven(
                "",
                "pure",
                "  let x = seven(n: 7_u64);
  let chosen = match x {
    Empty() => {
      give x;
    }
    Full(value: v) => {
      give Slot::Empty();
    }
    Other(value: v) => {
      give x;
    }
  }
  return chosen;
",
            ),
        ),
        (
            "an-exit-in-an-arm-that-knows-empty",
            at_most_seven(
                "",
                "pure",
                "  let x = seven(n: 7_u64);
  match x {
    Empty() => {
      return x;
    }
    Full(value: v) => {
      return Slot::Empty();
    }
    Other(value: v) => {
      return x;
    }
  }
",
            ),
        ),
    ];
    let missed = cases
        .iter()
        .filter_map(|(name, items)| unselected(name, items))
        .collect::<Vec<_>>();
    assert!(missed.is_empty(), "each case is rejected at REL-5:\n{}", missed.join("\n"));
}

/// An exit in each arm of a match on a bounded call, none of which returns
/// a `Full`.
const NO_FULL: &str = "  let x = seven(n: 7_u64);
  match x {
    Empty() => {
      return x;
    }
    Full(value: v) => {
      return Slot::Empty();
    }
    Other(value: v) => {
      return x;
    }
  }
";

/// [REL-5] condition 7 is reported at the clause's route, whose repair
/// names the missing `return`.
#[test]
fn a_postcondition_no_exit_selects_is_cited_at_its_route() {
    let source = format!("{}{MAIN}", at_most_seven("", "pure", NO_FULL));
    let (failure, cited) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("REL-5"), "{failure}");
    assert_eq!(failure.kind_name(), Some("NoSelectedNormalExit"), "{failure}");
    assert!(cited.contains("Full(value: v)"), "{cited}: {failure}");
    let text = failure.to_string();
    assert!(text.contains("return such a value on some path, or delete the clause"), "{text}");
}

/// [REL-5] condition 7 is judged of a function with a local invariant, a
/// parameter's type invariant or a range clause too: the active checker
/// accepts each, and the draft's rules reject it. With an exit that returns a
/// `Full`, the new checker decides the first, and the other two keep the
/// active verdict.
#[test]
fn an_invariant_or_a_range_clause_does_not_keep_an_unselected_postcondition() {
    let index = "struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

";
    let local = "  let limit = 7_u64;\n  invariant small: limit <= 9_u64;\n";
    let range = "  requires forall small(k in 0_u64..cells^.len): cells^[k] < 10_u64;\n";
    let mut wrong = Vec::new();
    for (name, parameters, requirement, before) in [
        ("a-local-invariant", "", "", local),
        ("a-type-invariant", "index: Index", "", ""),
        ("a-range-clause", "cells: &[u64]", range, ""),
    ] {
        let items = |body: &str| {
            let probe = at_most_seven(parameters, "pure", &format!("{before}{body}"));
            let (calls, probe) = probe.split_once("fn probe(").expect("the function");
            let probe = probe.replacen("  ensures", &format!("{requirement}  ensures"), 1);
            format!("{index}{calls}fn probe({probe}")
        };
        let none = items(NO_FULL);
        if let Err(failure) = judge(&format!("{none}{MAIN}"), RuleSet::Active) {
            wrong.push(format!("{name}: the active checker rejects it: {failure}"));
        }
        wrong.extend(unselected(name, &none));
        let source = format!("{}{MAIN}", items("  return seven(n: 7_u64);\n"));
        let (verdict, decisions) = decisions(|| judge(&source, RuleSet::Draft));
        let probe = decisions.iter().filter(|(function, _)| function == "probe").collect::<Vec<_>>();
        let expected = match probe.as_slice() {
            [(_, Decision::Decided { accepted: true })] => name == "a-local-invariant",
            [(_, Decision::Kept { why: Kept::TypeInvariant(_), .. })] => name == "a-type-invariant",
            [(_, Decision::Kept { why: Kept::Range, .. })] => name == "a-range-clause",
            _ => false,
        };
        if verdict.is_err() || !expected {
            wrong.push(format!("{name}, with an exit that selects it: {verdict:?}; probe: {probe:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-5, STATE-1] condition 7 asks no exit of an instance whose entry
/// state is contradictory: two bodies it rejects otherwise, one whose exits
/// select nothing and one with no exit, are accepted under two requirements
/// no value meets.
#[test]
fn a_contradictory_entry_asks_for_no_selected_exit() {
    for body in [NO_FULL, "  loop {\n  }\n"] {
        let items = at_most_seven("n: u64", "pure", body);
        let (failure, _) = rejected(&format!("{items}{MAIN}"), RuleSet::Draft);
        assert_eq!(failure.kind_name(), Some("NoSelectedNormalExit"), "{failure}");
        let (before, probe) = items.split_once("fn probe(").expect("the function");
        let probe = probe.replacen("  ensures", "  requires n <= 4_u64;\n  requires n >= 6_u64;\n  ensures", 1);
        let source = format!("{before}fn probe({probe}{MAIN}");
        let (verdict, decisions) = decisions(|| judge(&source, RuleSet::Draft));
        assert!(verdict.is_ok(), "{verdict:?}");
        let probe = decisions.iter().filter(|(function, _)| function == "probe").collect::<Vec<_>>();
        assert!(matches!(probe.as_slice(), [(_, Decision::Decided { accepted: true })]), "{probe:?}");
    }
}

/// `items` with `requirements` written before `probe`'s postconditions.
fn requiring(requirements: &str, items: &str) -> String {
    let (before, probe) = items.split_once("fn probe(").expect("the function");
    format!("{before}fn probe({}", probe.replacen("  ensures", &format!("{requirements}  ensures"), 1))
}

/// A struct whose value is below sixteen.
const INDEX: &str = "struct Index {
  value: u64;
  invariant bounded(index): index.value < 16_u64;
}

";

/// [REL-5, REL-6] condition 7 asks for one exit whose value may hold the
/// variant: one such exit among others selects the postcondition, an error
/// exit that only `propagate` makes included, with a local invariant in the
/// body or not.
#[test]
fn one_exit_that_may_hold_the_variant_selects_the_postcondition() {
    let fails = "fn fail(n: u64) -> result: Result<u64, u64> pure contract {
  requires n <= 7_u64;
  ensures when Err(error: e): e <= 7_u64;
} {
  return Err<u64, u64>(error: n);
}

fn probe(n: u64) -> result: Result<u64, u64> pure contract {
  requires n <= 7_u64;
  ensures when Err(error: e): e <= 7_u64;
} {
";
    let invariant = "  invariant small: n <= 9_u64;\n";
    let propagated = "  let got = propagate fail(n: n);\n  return Ok<u64, u64>(value: got);\n}\n";
    let cases = [
        ("an-error-exit", format!("{fails}{propagated}")),
        ("an-error-exit-beside-an-invariant", format!("{fails}{invariant}{propagated}")),
        (
            "one-exit-of-a-loop",
            at_most_seven(
                "n: u64",
                "pure",
                "  for (i in 0_u64..n) {
    if i == 3_u64 {
      return Slot::Full(value: i);
    }
    if i == 2_u64 {
      return Slot::Other(value: i);
    }
  }
  return Slot::Empty();
",
            ),
        ),
        (
            "a-joined-value-in-the-arm-that-tested-it",
            at_most_seven(
                "flag: Bool, wide: u64",
                "pure",
                "  let first = if flag {
    give Slot::Full(value: wide);
  } else {
    give Slot::Empty();
  }
  match first {
    Full(value: v) => {
      if v <= 7_u64 {
        return first;
      }
    }
    Empty() => {
    }
    Other(value: v) => {
    }
  }
  return Slot::Empty();
",
            ),
        ),
    ];
    let mut wrong = Vec::new();
    for (name, items) in cases {
        let (verdict, decisions) = decisions(|| judge(&format!("{items}{MAIN}"), RuleSet::Draft));
        let probe = decisions.iter().filter(|(function, _)| function == "probe").collect::<Vec<_>>();
        println!("{name}: {verdict:?}; {probe:?}");
        if let Err(failure) = verdict {
            wrong.push(format!("{name}: {failure}; {probe:?}"));
        }
    }
    assert!(wrong.is_empty(), "each case has an exit that selects it:\n{}", wrong.join("\n"));
}

/// [REL-5, STATE-1] the entry state holds each requirement and each type
/// invariant a parameter carries [STATE-2], so a contradiction between any of
/// them asks for no exit. Each case without its last requirement is rejected.
#[test]
fn a_contradiction_from_any_entry_fact_asks_for_no_selected_exit() {
    let mut wrong = Vec::new();
    for (name, parameters, effects, met, unmet) in [
        ("a-type-invariant", "index: Index", "pure", "", "  requires index.value >= 16_u64;\n"),
        (
            "a-type-invariant-of-a-referent",
            "index: &Index",
            "reads(index)",
            "",
            "  requires index^.value >= 16_u64;\n",
        ),
        (
            "a-disequality",
            "n: u64",
            "pure",
            "  requires n >= 3_u64;\n  requires n <= 3_u64;\n",
            "  requires n != 3_u64;\n",
        ),
    ] {
        for (body_name, body) in [("other-variants", NO_FULL), ("no-exit", "  loop {\n  }\n")] {
            let name = format!("{name}, {body_name}");
            let read = match effects {
                "reads(index)" => "  let seen = index^.value;\n",
                _ => "",
            };
            let probe = at_most_seven(parameters, effects, &format!("{read}{body}"));
            let inhabited = format!("{INDEX}{}", requiring(met, &probe));
            wrong.extend(unselected(&format!("{name}, inhabited"), &inhabited));
            let empty = format!("{INDEX}{}", requiring(&format!("{met}{unmet}"), &probe));
            let (verdict, decisions) = decisions(|| judge(&format!("{empty}{MAIN}"), RuleSet::Draft));
            println!("{name}: {verdict:?}; {decisions:?}");
            if let Err(failure) = verdict {
                wrong.push(format!("{name}: {failure}; {decisions:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-5] condition 7 is judged of each clause and each result by itself,
/// of a success route beside an error exit, and of a type invariant a written
/// reference parameter owes at every exit [INV-2]. A range postcondition is no
/// record of the walk: its function keeps the active verdict, which rejects it.
#[test]
fn each_postcondition_of_a_function_needs_its_own_exit() {
    let both = "fn both(n: u64) -> s: Slot pure contract {
  requires n <= 7_u64;
  ensures when Full(value: v): v <= 7_u64;
  ensures when Other(value: v): v <= 7_u64;
} {
  if n == 3_u64 {
    return Slot::Other(value: n);
  }
  return Slot::Full(value: n);
}
";
    let cells = "fn small() -> r: Option<Array<u64, 4>> pure contract {
  ensures when Some(value: c): forall low(k in 0_u64..4_u64): c[k] <= 7_u64;
} {
  let cells = array_filled::<u64, 4>(value: 7_u64);
  return Some<Array<u64, 4>>(value: cells);
}

fn probe() -> r: Option<Array<u64, 4>> pure contract {
  ensures when Some(value: c): forall low(k in 0_u64..4_u64): c[k] <= 7_u64;
} {
  let x = small();
";
    let cases = [
        (
            "the-second-clause",
            format!(
                "{SLOTS}\n{both}
fn probe() -> s: Slot pure contract {{
  ensures when Full(value: v): v <= 7_u64;
  ensures when Other(value: v): v <= 7_u64;
}} {{
  let x = both(n: 7_u64);
  match x {{
    Other(value: v) => {{
      return Slot::Empty();
    }}
    Full(value: v) => {{
      return x;
    }}
    Empty() => {{
      return x;
    }}
  }}
}}
"
            ),
        ),
        (
            "the-right-result",
            format!(
                "{SLOTS}
fn probe() -> (left: Slot, right: Slot) pure contract {{
  ensures when left is Full(value: v): v <= 7_u64;
  ensures when right is Full(value: v): v <= 9_u64;
}} {{
  let (a, b) = pair(a: 7_u64, b: 9_u64);
  match b {{
    Full(value: v) => {{
      return a, Slot::Empty();
    }}
    Empty() => {{
      return a, b;
    }}
    Other(value: v) => {{
      return a, b;
    }}
  }}
}}
"
            ),
        ),
        (
            "a-success-route-beside-an-error-exit",
            "fn fail(n: u64) -> result: Result<u64, u64> pure {
  return Err<u64, u64>(error: n);
}

fn probe(n: u64) -> result: Result<u64, u64> pure contract {
  ensures when Ok(value: v): v <= 7_u64;
} {
  let got = propagate fail(n: n);
  return Err<u64, u64>(error: got);
}
"
            .to_owned(),
        ),
        (
            "a-type-invariant-with-no-exit",
            format!(
                "{INDEX}fn probe(index: &Index) -> result: unit writes(index) {{
  set index^ = Index(value: 3_u64);
  loop {{
  }}
}}
"
            ),
        ),
    ];
    let missed = cases
        .iter()
        .filter_map(|(name, items)| unselected(name, items))
        .collect::<Vec<_>>();
    assert!(missed.is_empty(), "no exit selects a postcondition of each case:\n{}", missed.join("\n"));
    let ranges = [
        (
            "a-range-clause-at-an-exit-in-an-arm",
            format!(
                "{cells}  match x {{
    None() => {{
      return x;
    }}
    Some(value: c) => {{
      return None<Array<u64, 4>>();
    }}
  }}
}}
"
            ),
        ),
        (
            "a-range-clause-at-a-join",
            format!(
                "{cells}  let chosen = match x {{
    None() => {{
      give x;
    }}
    Some(value: c) => {{
      give None<Array<u64, 4>>();
    }}
  }}
  return chosen;
}}
"
            ),
        ),
    ];
    for (name, items) in ranges {
        let (verdict, decisions) = decisions(|| judge(&format!("{items}{MAIN}"), RuleSet::Draft));
        let failure = verdict.expect_err(name);
        assert_eq!(failure.rule_id(), Some("RANGE-3"), "{name}: {failure}");
        assert_eq!(failure.kind_name(), Some("NoSelectedNormalExit"), "{name}: {failure}");
        let probe = decisions.iter().filter(|(function, _)| function == "probe").collect::<Vec<_>>();
        assert!(matches!(probe.as_slice(), [(_, Decision::Kept { why: Kept::Range, .. })]), "{name}: {probe:?}");
    }
}

/// [decision `checking-work-never-grows-exponentially`, REL-5] each joined
/// value of the chain takes the two before it, so over 10^8 paths lead to the
/// returned value: asking about each path's variant would not end.
#[test]
fn an_exit_of_a_long_chain_of_joined_variants_is_judged() {
    let mut body = "  let r0 = Slot::Empty();\n  let r1 = Slot::Other(value: 9_u64);\n".to_owned();
    for join in 2..=40 {
        body.push_str(&format!(
            "  let r{join} = if flag {{\n    give r{};\n  }} else {{\n    give r{};\n  }}\n",
            join - 1,
            join - 2
        ));
    }
    body.push_str("  return r40;\n");
    assert_eq!(unselected("a-chain-of-joins", &at_most_seven("flag: Bool", "pure", &body)), None);
}
