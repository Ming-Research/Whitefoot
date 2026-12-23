//! [STATE-3, STATE-1] what an exchange or a call through a reference of many
//! places leaves at one place, and what a value read back lets the later
//! statements know: tests that ask only what a state without the shared
//! reading could answer too, so each one also says what that state gave.

use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge};

use super::reads::{Posed, descents, formed_with_work};

/// The items [`descents`] gives with an owned structure at the last level,
/// which an exchange may move, and a second place of that type.
fn owned_descents(levels: usize, names: &[&str], body: &str) -> String {
    let items = descents(levels, false, names, body)
        .replace("  a: u64;", "  a: Own;")
        .replace("  b: u64;", "  b: Own;")
        .replace("n: u64)", "other: &Own, n: u64)")
        .replace("unit writes(root)", "unit writes(root), writes(other)");
    format!("nocopy struct Own {{\n  f: u64;\n}}\n\nfn renew(one: &Own) -> result: unit writes(one.f) {{\n  set one^.f = 9_u64;\n  return unit;\n}}\n\n{items}")
}

/// [OP-11, EFF-5, STATE-3] one place read after an exchange or a call through
/// a descent asks only the arms that may name it, as after a write: at most
/// 2.5 times the work at two levels more.
#[test]
fn one_place_is_read_after_an_exchange_or_a_call_through_a_descent_with_work_that_grows_with_its_levels() {
    for (what, statement) in [("an exchange", "swap(first: q0, second: other)"), ("a call", "renew(one: q0)")] {
        let mut before = None;
        for levels in [4, 6, 8] {
            let place = vec!["a"; levels].join(".");
            let body = format!("  {statement};\n  let x = root^.{place}.f;\n  invariant same: x == 9_u64;\n");
            let posed = Posed::of(&owned_descents(levels, &["q"], &body), "descents");
            let mut state = posed.kept.state().expect("the state forms");
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            eprintln!("{what}, {levels} levels: {work}");
            if let Some(before) = before {
                assert!(2 * work <= 5 * before, "{what}: {work} at {levels} levels, {before} at two fewer");
            }
            before = Some(work);
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            assert!(matches!(outcome, Outcome::Open { .. }), "{what}, {levels} levels: {outcome:?}");
        }
    }
}

/// [OP-17, STATE-3] the `Ok` of a checked addition gives its exact sum. The
/// addition is written through a reference both of whose arms name one place,
/// or to one of two places that hold it already, so whichever arm was taken
/// the value matched is that addition's result and the goal holds.
#[test]
fn a_checked_result_written_through_a_joined_reference_gives_its_sum_where_it_is_ok() {
    let mut faults = Vec::new();
    for (what, setup) in [
        ("no reference", "  let sum = k +checked 2_u64;\n  let a = sum;\n  let q = &a;\n"),
        (
            "two arms of one place",
            "  let sum = k +checked 2_u64;\n  let a = k +checked 1_u64;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &a;\n  }\n  set q^ = sum;\n",
        ),
        (
            "two places that hold it",
            "  let sum = k +checked 2_u64;\n  let a = sum;\n  let b = sum;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = sum;\n",
        ),
    ] {
        let items = format!(
            "fn probe(n: u64, k: u64) -> result: unit pure {{\n{setup}  match q^ {{\n    Ok(value: w) => {{\n      let x = w^;\n      invariant same: x == k + 2_u64;\n    }}\n    Err(error: e) => {{\n    }}\n  }}\n  return unit;\n}}\n"
        );
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let _ = posed.kept.judged(&mut state, Shortcuts::On).expect("the sources form");
        let (point, goal) = posed.goal(&mut state, "same");
        let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
        if outcome != Outcome::Proved {
            faults.push(format!("{what}: {outcome:?}"));
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}
