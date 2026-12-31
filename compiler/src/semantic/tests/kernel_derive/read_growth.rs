//! [STATE-3, STATE-1] what an exchange or a call through a reference of many
//! places leaves at one place, and what a value read back lets the later
//! statements know: tests that ask only what a state without the shared
//! reading could answer too, so each one also says what that state gave.

use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge};
use crate::semantic::kernel::sources::{ExitAnswer, Slot};
use crate::semantic::kernel::state::facts::Fact;

use super::reads::{Posed, descents, formed_with_work};

/// The items [`descents`] gives with an owned structure at the last level,
/// which an exchange may move, and a second place of that type.
fn owned_descents(levels: usize, names: &[&str], body: &str) -> String {
    let items = descents(levels, false, names, body)
        .replace("  a: u64;", "  a: Own;")
        .replace("  b: u64;", "  b: Own;")
        .replace("n: u64)", "other: &Own, n: u64)")
        .replace("unit writes(root)", "unit writes(root), writes(other)");
    format!(
        "nocopy struct Own {{\n  f: u64;\n}}\n\nfn renew(one: &Own) -> result: unit writes(one.f) {{\n  set one^.f = 9_u64;\n  return unit;\n}}\n\n{items}"
    )
}

/// [OP-11, EFF-5, STATE-3] one place read after an exchange or a call through
/// a descent asks only the arms that may name it, as after a write: at most
/// 2.5 times the work at two levels more.
#[test]
fn one_place_is_read_after_an_exchange_or_a_call_through_a_descent_with_work_that_grows_with_its_levels()
 {
    for (what, statement) in [
        ("an exchange", "swap(first: q0, second: other)"),
        ("a call", "renew(one: q0);\n  set other^.f = 1_u64"),
    ] {
        let mut before = None;
        for levels in [4, 6, 8] {
            let place = vec!["a"; levels].join(".");
            let body = format!(
                "  {statement};\n  let x = root^.{place}.f;\n  invariant same: x == 9_u64;\n"
            );
            let posed = Posed::of(&owned_descents(levels, &["q"], &body), "descents");
            let mut state = posed.kept.state().expect("the state forms");
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            eprintln!("{what}, {levels} levels: {work}");
            if let Some(before) = before {
                assert!(
                    2 * work <= 5 * before,
                    "{what}: {work} at {levels} levels, {before} at two fewer"
                );
            }
            before = Some(work);
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            assert!(
                matches!(outcome, Outcome::Open { .. }),
                "{what}, {levels} levels: {outcome:?}"
            );
        }
    }
}

/// [OP-17, CALL-6, STATE-3] what holds of a result where it is `Ok` holds of
/// it where it is read through a reference: the exact sum of a checked
/// addition, the operand of a checked conversion, the clauses "when G:" of a
/// checked remainder and quotient by a divisor that is no constant, and the
/// postcondition of a call routed by `Ok`. The result is written through a
/// reference both of whose arms name one place, or to one of two places that
/// hold it already or hold another result, so whichever arm was taken the
/// value matched is that result. A quotient's family is given as well; no
/// goal over the payload instantiates it, so its presence is asked.
#[test]
fn a_result_written_through_a_joined_reference_gives_its_facts_where_it_is_ok() {
    let results = [
        (
            "a checked addition",
            "k +checked 2_u64",
            "k +checked 1_u64",
            "x == k + 2_u64",
        ),
        (
            "a checked conversion",
            "cvt.checked::<u64, u8>(k)",
            "cvt.checked::<u64, u8>(n)",
            "x <= 7_u8",
        ),
        (
            "a checked remainder",
            "k %checked m",
            "n %checked m",
            "x < m",
        ),
        (
            "a checked quotient",
            "k /checked m",
            "n /checked m",
            "x <= k",
        ),
        (
            "a routed postcondition",
            "limited(value: k)",
            "limited(value: n)",
            "x <= 9_u64",
        ),
    ];
    let mut faults = Vec::new();
    for (what, given, other, goal) in results {
        for (where_, setup) in [
            ("no reference", "  let a = sum;\n  let q = &a;\n".to_owned()),
            (
                "two arms of one place",
                format!("  let a = {other};\n  let q = &a;\n  if n > 1_u64 {{\n    set q = &a;\n  }}\n  set q^ = sum;\n"),
            ),
            (
                "two places that hold it",
                "  let a = sum;\n  let b = sum;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = sum;\n".to_owned(),
            ),
            (
                "two places that hold another",
                format!("  let a = {other};\n  let b = {other};\n  let q = &a;\n  if n > 1_u64 {{\n    set q = &b;\n  }}\n  set q^ = sum;\n"),
            ),
        ] {
            let items = format!(
                "fn limited(value: u64) -> result: Result<u64, unit> pure contract {{\n  ensures when Ok(value: payload): payload <= 9_u64;\n}} {{\n  if value <= 9_u64 {{\n    return Ok<u64, unit>(value: value);\n  }}\n  return Err<u64, unit>(error: unit);\n}}\n\nfn probe(n: u64, k: u64, m: u64) -> result: unit pure contract {{\n  requires k < 8_u64;\n}} {{\n  let sum = {given};\n{setup}  match q^ {{\n    Ok(value: w) => {{\n      let x = w^;\n      invariant same: {goal};\n    }}\n    Err(error: e) => {{\n    }}\n  }}\n  return unit;\n}}\n"
            );
            let posed = Posed::of(&items, "probe");
            let mut state = posed.kept.state().expect("the state forms");
            let _ = posed.kept.judged(&mut state, Shortcuts::On).expect("the sources form");
            let (point, goal) = posed.goal(&mut state, "same");
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            if outcome != Outcome::Proved {
                faults.push(format!("{what}, {where_}: {outcome:?}"));
            }
            let families = state.facts(point).expect("the facts").iter().filter(|fact| matches!(fact, Fact::Family { .. })).count();
            if families != usize::from(what == "a checked quotient") {
                faults.push(format!("{what}, {where_}: {families} families"));
            }
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

/// The outcome, in a function that reads a result at `read` after `setup`, of
/// `goal` over the payload where the result is `Ok`: matched, or returned
/// under a postcondition routed by `Ok`.
fn where_ok(row: &Row, setup: &str, read: &str, returned: bool) -> Outcome {
    let Row {
        operand,
        result,
        one,
        other,
        goal,
    } = row;
    let (last, postcondition) = if returned {
        (
            String::new(),
            format!("  ensures when Ok(value: payload): payload {goal};\n"),
        )
    } else {
        (
            format!(
                "  match {read} {{\n    Ok(value: w) => {{\n      let x = w^;\n      invariant same: x {goal};\n    }}\n    Err(error: e) => {{\n    }}\n  }}\n"
            ),
            String::new(),
        )
    };
    let items = format!(
        "struct Both {{\n  l: {result};\n  r: {result};\n  pad: u64;\n}}\n\nfn probe(h: u64, k: {operand}, n: {operand}, m: {operand}) -> result: {result} pure contract {{\n  requires k < 8_{operand};\n  requires n < 8_{operand};\n  requires m > 0_{operand};\n{postcondition}}} {{\n  let one = {one};\n  let other = {other};\n{setup}{last}  return {read};\n}}\n"
    );
    if !returned {
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let _ = posed
            .kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        let (point, goal) = posed.goal(&mut state, "same");
        return judge(&mut state, point, &goal).expect("judged").outcome;
    }
    let (kept, _) = super::checked(&items, "probe");
    let mut state = kept.state().expect("the state forms");
    let (sources, _) = kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    let exits = sources
        .answers
        .iter()
        .find_map(|slot| match slot {
            Slot::Exits(exits) => Some(exits),
            _ => None,
        })
        .expect("the exit is judged");
    let [ExitAnswer::Judged { answer, .. }] = exits.as_slice() else {
        panic!("one exit, which may return an Ok");
    };
    answer.outcome.clone()
}

/// Two applications of a checked row, and what the exact row gives of either
/// result.
struct Row {
    operand: &'static str,
    result: &'static str,
    one: &'static str,
    other: &'static str,
    goal: &'static str,
}

/// [OP-17, STATE-3] a checked result read back says where it is `Ok` what the
/// same result says in a variable: written through a reference in both arms
/// of a branch, as a field of a structure written whole, and read through a
/// reference chosen among two fields after that; matched, and returned under
/// a routed postcondition. The variable is read through a reference that names
/// only it, which binds the payload the same way. Its program is the reference, so a goal
/// that is open there may be open here.
#[test]
fn a_checked_result_read_back_says_what_it_says_in_a_variable() {
    let rows = [
        Row {
            operand: "u64",
            result: "Result<u64, DivError>",
            one: "k %checked m",
            other: "n %checked m",
            goal: "< m",
        },
        Row {
            operand: "u64",
            result: "Result<u64, DivError>",
            one: "k /checked m",
            other: "n /checked m",
            goal: "<= 7_u64",
        },
        Row {
            operand: "u64",
            result: "Result<u8, NarrowError>",
            one: "cvt.checked::<u64, u8>(k)",
            other: "cvt.checked::<u64, u8>(n)",
            goal: "<= 7_u8",
        },
    ];
    let whole = "  let a = Both(l: other, r: other, pad: 1_u64);\n  let b = a;\n  let q = &a;\n  if h > 1_u64 {\n    set q = &b;\n  }\n  set q^ = Both(l: one, r: other, pad: 2_u64);\n";
    let later = format!(
        "{whole}  let r = &q^.l;\n  if h > 2_u64 {{\n    set r = &q^.r;\n    set a.pad = 3_u64;\n  }}\n"
    );
    let single = "  let d = &one;\n";
    let joined = "  let r = one;\n  if h > 2_u64 {\n    set r = other;\n  }\n  let d = &r;\n";
    let branch = "  let a = other;\n  let b = other;\n  let q = &a;\n  if h > 1_u64 {\n    set q = &b;\n  }\n  if h > 2_u64 {\n    set q^ = other;\n  } else {\n    set q^ = one;\n  }\n";
    let (mut faults, mut proved) = (Vec::new(), 0);
    for row in &rows {
        for (how, setup, read, direct) in [
            ("a branch", branch, "q^", joined),
            ("a field", whole, "q^.l", single),
            ("a later choice", later.as_str(), "r^", joined),
        ] {
            for returned in [false, true] {
                let expected = where_ok(row, direct, "d^", returned);
                let given = where_ok(row, setup, read, returned);
                proved += usize::from(expected == Outcome::Proved);
                if (expected == Outcome::Proved) != (given == Outcome::Proved) {
                    faults.push(format!("{} by {how}, returned {returned}: {expected:?} in a variable, {given:?} read back", row.one));
                }
            }
        }
    }
    eprintln!("{proved} of 18 are proved in a variable");
    assert!(faults.is_empty(), "{faults:#?}");
    assert!(proved >= 6, "{proved} are proved in a variable");
}
