//! [STATE-3, DER-2] which reads through a reference that may name several
//! places give what was written through it, and which name more values than a
//! problem holds atoms.

use std::fmt::Write as _;

use crate::IrOperation;
use crate::ir::IrConstant;
use crate::semantic::kernel::derive::instances::{ATOMS, Ceiling};
use crate::semantic::kernel::derive::{Outcome, Shortcuts, census, judge};
use crate::semantic::kernel::sources::{ExitAnswer, Slot};
use crate::semantic::kernel::state::values::{Node, ValueId};
use crate::semantic::kernel::state::{State, Trial};

use super::listed_reads::LISTS;
use super::reads::{Posed, descents, formed_with_work};
use super::{checked, only_value};

pub(super) const OVER: Outcome = Outcome::OverCeiling(Ceiling::Atoms);

/// The value the invariant `name` reads, and what the derivation says of it.
pub(super) fn judged(posed: &Posed, state: &mut State<'_>, name: &str) -> (ValueId, Outcome) {
    let (point, goal) = posed.goal(state, name);
    let outcome = judge(state, point, &goal).expect("judged").outcome;
    (only_value(&goal), outcome)
}

fn is_read_back(state: &State<'_>, value: ValueId) -> bool {
    matches!(state.node(value), Node::ReadBack { .. })
}

pub(super) fn is_over(state: &State<'_>, value: ValueId) -> bool {
    matches!(state.node(value), Node::OverCeiling(_))
}

/// The read's one definition is the written value, however many places the
/// reference may name.
#[test]
fn a_read_back_is_defined_as_the_written_value() {
    let body = "  set q0^ = 5_u64;\n  let x = q0^;\n  invariant same: x == 5_u64;\n";
    for levels in [4, 6, 8] {
        let posed = Posed::of(&descents(levels, false, &["q"], body), "descents");
        let mut state = posed.kept.state().expect("the state forms");
        let (value, _) = judged(&posed, &mut state, "same");
        let Node::ReadBack { written, .. } = state.node(value) else {
            panic!("{levels} levels: {:?}", state.node(value));
        };
        let Node::Operation { row, .. } = state.node(*written) else {
            panic!("{levels} levels: {:?}", state.node(*written));
        };
        assert!(
            matches!(
                state.operation_row(*row),
                Some(IrOperation::Constant(IrConstant::Integer { bits: 5, .. }))
            ),
            "{levels} levels: {:?}",
            state.operation_row(*row)
        );
    }
}

/// [DER-2] a write through one descent and a read through another past the
/// ceiling stop at it: their work grows with the levels, and a goal over the
/// value is over the atoms' ceiling. Nearly all of its time is the check of
/// the programs of 8 levels, which a lower ceiling leaves as it is.
#[test]
fn a_read_of_more_places_than_the_ceiling_stops_there() {
    let body = "  set q0^ = 5_u64;\n  let x = p0^;\n  invariant same: x == 5_u64;\n";
    for subscripts in [false, true] {
        let mut before = None;
        for levels in [6, 8] {
            let posed = Posed::of(&descents(levels, subscripts, &["q", "p"], body), "descents");
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(32, Trial::default());
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            eprintln!("subscripts {subscripts}, {levels} levels: {work}");
            assert_eq!(
                judge(&mut state, point, &goal).expect("judged").outcome,
                OVER
            );
            assert_eq!(state.validate(), Ok(()));
            if let Some(before) = before {
                assert!(
                    2 * work <= 5 * before,
                    "{work} at {levels} levels, {before} at two fewer"
                );
            }
            before = Some(work);
        }
    }
}

/// A function that writes a structure of `levels` levels through a two-way
/// reference and reads one field of it through a two-way choice at each level,
/// each made in a branch that also writes a field of the root apart from all
/// of them. The structure's fields hold 1 and 2.
fn padded(levels: usize) -> String {
    let mut types = "struct T1 {\n  a: u64;\n  b: u64;\n}\n\n".to_owned();
    let mut body = "  let v1 = T1(a: 1_u64, b: 2_u64);\n".to_owned();
    for level in 2..=levels {
        let below = level - 1;
        let _ = write!(
            types,
            "struct T{level} {{\n  a: T{below};\n  b: T{below};\n}}\n\n"
        );
        let _ = writeln!(body, "  let v{level} = T{level}(a: v{below}, b: v{below});");
    }
    let _ = write!(
        types,
        "struct Root {{\n  x: T{levels};\n  y: T{levels};\n  pad: u64;\n}}\n\n"
    );
    let _ = write!(
        body,
        "  let q{levels} = &root^.x;\n  if n > {levels}_u64 {{\n    set q{levels} = &root^.y;\n  }}\n  set q{levels}^ = v{levels};\n"
    );
    for below in (0..levels).rev() {
        let level = below + 1;
        let _ = write!(
            body,
            "  let q{below} = &q{level}^.a;\n  if n > {below}_u64 {{\n    set q{below} = &q{level}^.b;\n    set root^.pad = 1_u64;\n  }}\n"
        );
    }
    format!(
        "{types}fn probe(root: &Root, n: u64) -> result: unit writes(root) {{\n{body}  let x = q0^;\n  invariant same: x <= 2_u64;\n  return unit;\n}}\n"
    )
}

/// [STATE-3, DER-2] where each arm of a choice reads back a place of its own,
/// the places are counted as the arms are asked: the read is the written
/// value's part up to the ceiling, and past it the work stops, though the
/// parts hold two values in all. The small ceiling makes both depths
/// exercise the stop independently of the cost of a whole check.
#[test]
fn a_read_back_found_arm_by_arm_stops_at_the_ceiling() {
    let small = Posed::of(&padded(2), "probe");
    for (ceiling, over) in [(ATOMS, false), (4, false), (3, true)] {
        let mut state = small
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        let (_, goal) = small.goal(&mut state, "same");
        let value = only_value(&goal);
        assert_eq!(
            (is_read_back(&state, value), is_over(&state, value)),
            (!over, over),
            "under a ceiling of {ceiling}"
        );
        assert_eq!(state.validate(), Ok(()));
    }
    let mut state = small.kept.state().expect("the state forms");
    assert_eq!(judged(&small, &mut state, "same").1, Outcome::Proved);

    let works = [3, 5].map(|levels| {
        let posed = Posed::of(&padded(levels), "probe");
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(4, Trial::default());
        let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
        assert!(is_over(&state, only_value(&goal)), "{levels} levels");
        assert_eq!(
            judge(&mut state, point, &goal).expect("judged").outcome,
            OVER,
            "{levels} levels"
        );
        assert_eq!(state.validate(), Ok(()));
        work
    });
    eprintln!("3 and 5 levels: {works:?}");
    assert!(2 * works[1] <= 5 * works[0], "{works:?}");
}

/// [DER-2] the counts of a test list a problem over the ceiling,
/// whether its own atoms or a value's definition puts it there.
#[test]
fn the_counts_list_a_problem_over_the_ceiling() {
    let small = Posed::of(&padded(2), "probe");
    for (ceiling, over) in [(ATOMS, 0), (3, 1), (0, 1)] {
        let mut state = small
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        let (_, point, goal) = formed_with_work(&small, &mut state, "same");
        census::start();
        let judged = judge(&mut state, point, &goal).expect("judged");
        let counts = census::take();
        assert_eq!(
            judged.outcome == OVER,
            over == 1,
            "under a ceiling of {ceiling}"
        );
        let listed = counts.iter().filter(|problem| problem.over_ceiling).count();
        assert_eq!(listed, over, "under a ceiling of {ceiling}: {counts:?}");
    }
}

/// A function over `parameters` whose body is `body`.
fn function(parameters: &str, rest: &str, body: &str) -> String {
    format!(
        "struct Cell {{\n  f: u64;\n  g: u64;\n}}\n\nfn probe({parameters}) -> result: unit {rest}{{\n{body}  return unit;\n}}\n"
    )
}

/// Two-way references `q` and `p` to the variables `a` and `b`, a third
/// variable `c`, and `body`.
fn two_way(body: &str) -> String {
    function(
        "n: u64, k: u64",
        "pure ",
        &format!(
            "  let a = 1_u64;\n  let b = 2_u64;\n  let c = 3_u64;\n  let q = &a;\n  if n > 1_u64 {{\n    set q = &b;\n  }}\n  let p = &a;\n  if n > 2_u64 {{\n    set p = &b;\n  }}\n{body}"
        ),
    )
}

/// As [`two_way`], `q` to two variables of a structure.
fn two_way_cells(body: &str) -> String {
    function(
        "n: u64, k: u64",
        "pure ",
        &format!(
            "  let a = Cell(f: 1_u64, g: 1_u64);\n  let b = Cell(f: 2_u64, g: 2_u64);\n  let q = &a;\n  if n > 1_u64 {{\n    set q = &b;\n  }}\n{body}"
        ),
    )
}

/// As [`two_way`], `q` to two arrays, with subscripts `i` and `j`.
fn two_way_arrays(body: &str) -> String {
    function(
        "a: &Array<u64, 4>, b: &Array<u64, 4>, n: u64, k: u64, i: u64, j: u64",
        "writes(a), writes(b) contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n} ",
        &format!("  let q = a;\n  if n > 1_u64 {{\n    set q = b;\n  }}\n{body}"),
    )
}

/// [STATE-3] the same reference is one value: a copy, a reference formed
/// below it and one at the same subscript read what was written through it,
/// past writes that meet none of its places, and after a branch that wrote
/// through it in both arms. Each goal is proved.
#[test]
fn a_write_is_read_back_through_the_same_reference() {
    let same = "  invariant same: x == k;\n";
    for (what, items) in [
        (
            "a copy",
            two_way(&format!(
                "  set q^ = k;\n  let r = q;\n  let x = r^;\n{same}"
            )),
        ),
        (
            "a write apart",
            two_way(&format!(
                "  set q^ = k;\n  set c = 4_u64;\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a write apart in one arm",
            two_way(&format!(
                "  set q^ = k;\n  if n > 7_u64 {{\n    set c = 4_u64;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a loop that writes apart",
            two_way(&format!(
                "  set q^ = k;\n  for (t in 0_u64..n) {{\n    set c = t;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "one value written in both arms",
            two_way(&format!(
                "  if n > 7_u64 {{\n    set q^ = k;\n  }} else {{\n    set q^ = k;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "two values written in the arms",
            two_way(
                "  if n > 7_u64 {\n    set q^ = 7_u64;\n  } else {\n    set q^ = 9_u64;\n  }\n  let x = q^;\n  invariant same: x >= 7_u64;\n",
            ),
        ),
        (
            "a reference formed below it",
            two_way_cells(&format!(
                "  set q^.f = k;\n  let r = &q^.f;\n  let x = r^;\n{same}"
            )),
        ),
        (
            "a field of the written structure",
            two_way_cells(&format!(
                "  set q^ = Cell(f: k, g: 0_u64);\n  let x = q^.f;\n{same}"
            )),
        ),
        (
            "a relation's own read",
            two_way_cells("  set q^.f = k;\n  invariant same: q^.f == k;\n"),
        ),
        (
            "one subscript",
            two_way_arrays(&format!("  set q^[i] = k;\n  let x = q^[i];\n{same}")),
        ),
    ] {
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let (point, goal) = posed.goal(&mut state, "same");
        let read = super::values_of(&goal)
            .into_iter()
            .find(|value| is_read_back(&state, *value));
        assert!(read.is_some(), "{what}: {goal:?}");
        assert_eq!(
            judge(&mut state, point, &goal).expect("judged").outcome,
            Outcome::Proved,
            "{what}"
        );
        assert_eq!(state.validate(), Ok(()), "{what}");
    }
}

/// [STATE-3] a reference whose every arm names one place reads that place: the
/// two reads are one value, the one written.
#[test]
fn a_reference_to_one_place_reads_it() {
    let body = "  let a = 1_u64;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &a;\n  }\n  set q^ = k;\n  let x = q^;\n  let y = a;\n  invariant through: x == 5_u64;\n  invariant direct: y == 5_u64;\n";
    let posed = Posed::of(&function("n: u64, k: u64", "pure ", body), "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let [through, direct] =
        ["through", "direct"].map(|name| only_value(&posed.goal(&mut state, name).1));
    assert_eq!(through, direct);
    assert!(!is_read_back(&state, through), "{:?}", state.node(through));
}

/// [OP-17, OP-18, STATE-2] what a rule reads of a value read back. A truth
/// value and the `Ok` of a checked row state what the written value states,
/// also where the two arms of a branch wrote different ones and at an exit
/// that returns the value. A rule that reads an operand's interval gets none
/// from it: `*wrap` gives no bound and the domain of `*` stays open, where
/// reading every place by itself merges equal values to the constant, or to
/// the bounded value, that was written.
#[test]
fn a_value_read_back_states_what_the_written_value_does_but_has_no_interval() {
    let matched = |setup: &str, write: &str, goal: &str| {
        format!(
            "fn probe(n: u64, k: u64) -> result: unit pure {{\n{setup}  let q = &a;\n  if n > 1_u64 {{\n    set q = &b;\n  }}\n{write}{goal}  return unit;\n}}\n"
        )
    };
    let sums = "  let a = k +checked 1_u64;\n  let b = k +checked 4_u64;\n";
    let is_ok = |goal: &str| {
        format!(
            "  match q^ {{\n    Ok(value: w) => {{\n      let x = w^;\n      invariant same: {goal};\n    }}\n    Err(error: e) => {{\n    }}\n  }}\n"
        )
    };
    let programs = [
        (
            "a truth value",
            matched(
                "  let a = n > 5_u64;\n  let b = n > 6_u64;\n  let flag = k > 3_u64;\n",
                "  set q^ = flag;\n",
                "  if q^ {\n    let x = k;\n    invariant same: x > 3_u64;\n  }\n",
            ),
        ),
        (
            "a checked sum",
            matched(
                sums,
                "  set q^ = k +checked 2_u64;\n",
                &is_ok("x == k + 2_u64"),
            ),
        ),
        (
            "a sum of either arm",
            matched(
                sums,
                "  if n > 2_u64 {\n    set q^ = k +checked 2_u64;\n  } else {\n    set q^ = k +checked 3_u64;\n  }\n",
                &is_ok("x >= k + 2_u64"),
            ),
        ),
        (
            "a sum of either arm, matched in a third",
            matched(
                sums,
                "  let r = &b;\n  if n > 2_u64 {\n    set q^ = k +checked 2_u64;\n    set b = q^;\n  } else {\n    set b = k +checked 3_u64;\n  }\n  set q = r;\n",
                &is_ok("x >= k + 2_u64"),
            ),
        ),
    ];
    let mut faults = Vec::new();
    for (what, items) in programs {
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let _ = posed
            .kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        let (point, goal) = posed.goal(&mut state, "same");
        let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
        if outcome != Outcome::Proved {
            faults.push(format!("{what}: {outcome:?}"));
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");

    let conversion = "fn probe(n: u64, k: u64) -> result: Result<u8, NarrowError> pure contract {\n  requires k < 8_u64;\n  ensures when Ok(value: payload): payload <= 7_u8;\n} {\n  let a = cvt.checked::<u64, u8>(k);\n  let b = cvt.checked::<u64, u8>(3_u64);\n  let given = cvt.checked::<u64, u8>(k);\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = given;\n  let y = k;\n  invariant same: y < 8_u64;\n  return q^;\n}\n";
    let remainder = "fn probe(n: u64, k: u64, m: u64) -> result: Result<u64, DivError> pure contract {\n  ensures when Ok(value: payload): payload < m;\n} {\n  let a = n %checked m;\n  let b = n %checked m;\n  let given = k %checked m;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = given;\n  let y = n;\n  invariant same: y == n;\n  return q^;\n}\n";
    for exit in [conversion, remainder] {
        let posed = Posed::of(exit, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let (sources, _) = posed
            .kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        let exits = sources
            .answers
            .iter()
            .filter_map(|slot| match slot {
                Slot::Exits(exits) => Some(exits),
                _ => None,
            })
            .flatten()
            .map(|exit| match exit {
                ExitAnswer::Judged { answer, .. } => answer.outcome.clone(),
                ExitAnswer::NotSelected { .. } => panic!("the exit may return an Ok"),
            })
            .collect::<Vec<_>>();
        assert_eq!(exits, [Outcome::Proved]);
    }

    let product = "fn probe(n: u64, k: u64) -> result: unit pure contract {\n  requires k < 8_u64;\n} {\n  let a = 3_u64;\n  let b = 3_u64;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = 3_u64;\n  let z = q^;\n  let y = k *wrap z;\n  invariant same: y <= 21_u64;\n  return unit;\n}\n";
    let posed = Posed::of(product, "probe");
    for (trial, proved) in [(LISTS, true), (Trial::default(), false)] {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ATOMS, trial);
        let _ = posed
            .kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        assert_eq!(
            judged(&posed, &mut state, "same").1 == Outcome::Proved,
            proved,
            "{trial:?}"
        );
    }

    let domain = "fn probe(n: u64, k: u64, m: u64) -> result: unit pure contract {\n  requires k < 8_u64;\n  requires m < 8_u64;\n} {\n  let a = m;\n  let b = m;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = m;\n  let z = q^;\n  let y = k * z;\n  return unit;\n}\n";
    let (kept, _) = checked(domain, "probe");
    for (trial, proved) in [(LISTS, true), (Trial::default(), false)] {
        let mut state = kept.state().expect("the state forms").tried(ATOMS, trial);
        let (sources, _) = kept
            .judged(&mut state, Shortcuts::On)
            .expect("the sources form");
        // The product's domain is the one obligation the sources answer.
        let [Slot::Condition(None), Slot::One(answer)] = sources.answers.as_slice() else {
            panic!("{:?}", sources.answers);
        };
        if proved {
            assert_eq!(answer.outcome, Outcome::Proved);
        } else {
            assert!(
                matches!(answer.outcome, Outcome::Open { .. }),
                "{:?}",
                answer.outcome
            );
        }
    }
}

/// [DER-2] a value read back is one atom of a problem beside the written one.
/// Listing, which merges equal values, forms the written one alone here, so
/// its problem stays within a ceiling one lower.
#[test]
fn a_value_read_back_is_one_more_atom() {
    let body = "  let a = k;\n  let b = k;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = k;\n  let x = q^;\n  invariant same: x == 5_u64;\n";
    let posed = Posed::of(&function("n: u64, k: u64", "pure ", body), "probe");
    let least = |trial| {
        (1..32)
            .find(|ceiling| {
                let mut state = posed
                    .kept
                    .state()
                    .expect("the state forms")
                    .tried(*ceiling, trial);
                judged(&posed, &mut state, "same").1 != OVER
            })
            .expect("a ceiling the problem is within")
    };
    assert_eq!(least(Trial::default()), least(LISTS) + 1);
}

/// [STATE-3] a field read through a choice made after the structure was
/// written is read back in each arm.
#[test]
fn a_later_choice_reads_each_arm_back() {
    let posed = Posed::of(
        &two_way_cells(
            "  set q^ = Cell(f: k, g: k);\n  let r = &q^.f;\n  if n > 7_u64 {\n    set r = &q^.g;\n  }\n  let x = r^;\n  invariant same: x == k;\n",
        ),
        "probe",
    );
    let mut state = posed.kept.state().expect("the state forms");
    let (point, goal) = posed.goal(&mut state, "same");
    assert_eq!(
        judge(&mut state, point, &goal).expect("judged").outcome,
        Outcome::Proved
    );
}

/// [STATE-3] what may be another value is not read back: after a write that
/// may meet the place, through a reference rebound since, after a write in
/// one arm only or in a loop, and at another subscript.
#[test]
fn a_write_that_may_have_been_replaced_or_missed_is_not_read_back() {
    let same = "  invariant same: x == k;\n";
    for (what, items) in [
        (
            "a write between",
            two_way(&format!(
                "  set q^ = k;\n  set p^ = 3_u64;\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a write between in one arm",
            two_way(&format!(
                "  set q^ = k;\n  if n > 7_u64 {{\n    set a = 3_u64;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a rebinding between",
            two_way(&format!(
                "  set q^ = k;\n  if n > 7_u64 {{\n    set q = &c;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a write in one arm",
            two_way(&format!(
                "  if n > 7_u64 {{\n    set q^ = k;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "a write in a loop",
            two_way(&format!(
                "  for (t in 0_u64..n) {{\n    set q^ = k;\n  }}\n  let x = q^;\n{same}"
            )),
        ),
        (
            "another subscript",
            two_way_arrays(&format!("  set q^[i] = k;\n  let x = q^[j];\n{same}")),
        ),
        (
            "a write at another subscript between",
            two_way_arrays(&format!(
                "  set q^[i] = k;\n  set q^[j] = 3_u64;\n  let x = q^[i];\n{same}"
            )),
        ),
    ] {
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        let (point, goal) = posed.goal(&mut state, "same");
        assert!(
            super::values_of(&goal)
                .into_iter()
                .all(|value| !is_read_back(&state, value)),
            "{what}: {goal:?}"
        );
        let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
        assert!(
            matches!(outcome, Outcome::Open { .. }),
            "{what}: {outcome:?}"
        );
        assert_eq!(state.validate(), Ok(()), "{what}");
    }
}

/// [STATE-3, OP-10] a window written whole through a reference has the
/// written window's length, read as a value of its own.
#[test]
fn a_length_is_read_back_from_the_written_window() {
    let items = "fn probe(n: u64, k: u64) -> result: unit pure {\n  let a = slots_new::<u64, 4>();\n  let b = slots_new::<u64, 4>();\n  let w = slots_new::<u64, 4>();\n  place_back(window: &w, value: k);\n  let before = w.len;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = move w;\n  let x = q^.len;\n  invariant same: x == before;\n  return unit;\n}\n";
    let posed = Posed::of(items, "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let (point, goal) = posed.goal(&mut state, "same");
    assert!(
        super::values_of(&goal)
            .into_iter()
            .any(|value| is_read_back(&state, value)),
        "{goal:?}"
    );
    assert_eq!(
        judge(&mut state, point, &goal).expect("judged").outcome,
        Outcome::Proved
    );
}

/// [STATE-2, STATE-3] where one of the places is a named constant, the read
/// gives there what the constant's declaration gives.
#[test]
fn a_named_constant_is_read_through_a_joined_reference() {
    let items = "const fixed: u64 = 7_u64;\n\nfn probe(n: u64) -> result: unit pure {\n  let a = 3_u64;\n  let q = &fixed;\n  if n > 1_u64 {\n    set q = &a;\n  }\n  let x = q^;\n  invariant most: x <= 7_u64;\n  invariant least: x >= 3_u64;\n  return unit;\n}\n";
    let posed = Posed::of(items, "probe");
    let mut state = posed.kept.state().expect("the state forms");
    for name in ["most", "least"] {
        let (value, outcome) = judged(&posed, &mut state, name);
        assert_eq!(outcome, Outcome::Proved, "{name}: {:?}", state.node(value));
    }
    assert_eq!(state.validate(), Ok(()));
}

/// [DER-2] past the ceiling, a window's length, an element of it and the
/// elements `take_back` and `remove_at` hand over from it are values of
/// their own, each over the ceiling.
#[test]
fn each_part_read_past_the_ceiling_is_a_value_of_its_own() {
    let mut items = "fn probe(a: &Slots<u64, 4>, b: &Slots<u64, 4>, c: &Slots<u64, 4>, d: &Slots<u64, 4>, n: u64) -> result: unit writes(a), writes(b), writes(c), writes(d) contract {\n".to_owned();
    for window in ["a", "b", "c", "d"] {
        let _ = writeln!(items, "  requires 1_u64 < {window}^.len;");
    }
    items.push_str("} {\n  let q = a;\n");
    for (at, window) in ["b", "c", "d"].into_iter().enumerate() {
        let _ = write!(items, "  if n > {at}_u64 {{\n    set q = {window};\n  }}\n");
    }
    items.push_str("  let len = q^.len;\n  if 0_u64 < len {\n    let first = q^[0_u64];\n    invariant len: len == 5_u64;\n    invariant first: first == 5_u64;\n    if n > 7_u64 {\n      let back = take_back(window: q);\n      invariant back: back == 5_u64;\n    } else {\n      let gone = remove_at(window: q, index: 1_u64);\n      invariant gone: gone == 5_u64;\n    }\n  }\n  return unit;\n}\n");
    let posed = Posed::of(&items, "probe");
    let mut state = posed
        .kept
        .state()
        .expect("the state forms")
        .tried(3, Trial::default());
    let mut values = Vec::new();
    for name in ["len", "first", "back", "gone"] {
        let (value, outcome) = judged(&posed, &mut state, name);
        assert!(is_over(&state, value), "{name}: {:?}", state.node(value));
        assert_eq!(outcome, OVER, "{name}");
        values.push(value);
    }
    values.sort();
    values.dedup();
    assert_eq!(values.len(), 4, "the length and three elements");
    assert_eq!(state.validate(), Ok(()));
}

/// [DER-2] a place counts once however many arms name it, and so does an
/// element however its subscript is written.
#[test]
fn a_place_several_arms_name_counts_once() {
    let choice = "  let a = Cell(f: k, g: 1_u64);\n  let b = Cell(f: 2_u64, g: 2_u64);\n  let c = Cell(f: 3_u64, g: 3_u64);\n  let s = &a;\n  if n > 1_u64 {\n    set s = &b;\n  }\n  let t = &a;\n  if n > 2_u64 {\n    set t = &c;\n  }\n  let u = &s^.f;\n  if n > 3_u64 {\n    set u = &t^.f;\n  }\n  let x = u^;\n  invariant same: x == 5_u64;\n";
    let elements = "  let same = i;\n  let e = &a^[i];\n  if n > 1_u64 {\n    set e = &a^[same];\n  }\n  if n > 2_u64 {\n    set e = &b^[i];\n  }\n  let x = e^;\n  set a^[j] = 1_u64;\n  set b^[j] = 1_u64;\n  invariant same: x == 5_u64;\n";
    let repeated = (0..20)
        .map(|step| format!("  let t{step} = q;\n  if n > {}_u64 {{\n    set q = p;\n    set p = t{step};\n  }}\n", step + 10))
        .collect::<String>();
    for (what, items, places) in [
        (
            "three variables by four paths",
            function("n: u64, k: u64", "pure ", choice),
            3,
        ),
        ("two elements by three arms", two_way_arrays(elements), 2),
        (
            "two variables through 20 joins",
            two_way(&format!(
                "{repeated}  let x = q^;\n  invariant same: x == 5_u64;\n"
            )),
            2,
        ),
    ] {
        let posed = Posed::of(&items, "probe");
        for (ceiling, over) in [(places, false), (places - 1, true)] {
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let (_, goal) = posed.goal(&mut state, "same");
            assert_eq!(
                is_over(&state, only_value(&goal)),
                over,
                "{what} under a ceiling of {ceiling}"
            );
            assert_eq!(state.most_counted(), (!over).then_some(places), "{what}");
        }
    }
}

/// [DER-2] a read of exactly as many places as the ceiling is computed; a
/// problem that opens no value over it keeps its outcome; and two reads of
/// one place past it, with writes between them that meet none of its places,
/// are one value.
#[test]
fn a_value_past_the_ceiling_says_nothing_of_what_does_not_read_it() {
    let body = "  let c = 1_u64;\n  let x = q0^;\n  set c = 2_u64;\n  if n > 90_u64 {\n    set c = 3_u64;\n  }\n  let y = q0^;\n  invariant beside: c >= 2_u64;\n  invariant one: x == y;\n  invariant first: x == 5_u64;\n  invariant second: y == 5_u64;\n  set root^.a.a.a.a.a = 1_u64;\n";
    let posed = Posed::of(&descents(5, false, &["q"], body), "descents");
    for (ceiling, over) in [(32, false), (31, true)] {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        let [first, second] = ["first", "second"].map(|name| {
            let (_, goal) = posed.goal(&mut state, name);
            only_value(&goal)
        });
        assert_eq!(is_over(&state, first), over, "under a ceiling of {ceiling}");
        assert_eq!(
            first,
            second,
            "{:?} and {:?}",
            state.node(first),
            state.node(second)
        );
        for name in ["one", "beside"] {
            let (point, goal) = posed.goal(&mut state, name);
            assert_eq!(
                judge(&mut state, point, &goal).expect("judged").outcome,
                Outcome::Proved,
                "{name} under {ceiling}"
            );
        }
    }
}

/// [DER-2] the values a definition names are counted before equal ones
/// become one: a place that holds one value on every path is over the
/// ceiling where the reads that find it are.
#[test]
fn equal_values_count_apart() {
    let shared = "  let a = k;\n  let b = k;\n  let c = k;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  if n > 2_u64 {\n    set q = &c;\n  }\n  let x = q^;\n  invariant same: x == k;\n";
    let written = "  let e = &a^[i];\n  if n > 1_u64 {\n    set e = &a^[j];\n  }\n  if n > 2_u64 {\n    set e = &a^[l];\n  }\n  set a^[m] = k;\n  set b^[m] = k;\n  set e^ = k;\n  let x = a^[m];\n  invariant same: x == k;\n";
    let elements = function(
        "a: &Array<u64, 4>, b: &Array<u64, 4>, n: u64, k: u64, i: u64, j: u64, l: u64, m: u64",
        "writes(a), writes(b) contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n  requires l < 4_u64;\n  requires m < 4_u64;\n} ",
        written,
    );
    for (what, items) in [
        (
            "three places of one value",
            function("n: u64, k: u64", "pure ", shared),
        ),
        ("one element", elements),
    ] {
        let posed = Posed::of(&items, "probe");
        let mut within = posed.kept.state().expect("the state forms");
        let (point, goal) = posed.goal(&mut within, "same");
        assert_eq!(
            judge(&mut within, point, &goal).expect("judged").outcome,
            Outcome::Proved,
            "{what}"
        );
        let mut over = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(2, Trial::default());
        let (point, goal) = posed.goal(&mut over, "same");
        assert_eq!(
            judge(&mut over, point, &goal).expect("judged").outcome,
            OVER,
            "{what}"
        );
    }
}

/// [DER-2] a value counts all it is formed of and nothing else a call reads
/// or writes: after three writes through a reference that may name one place,
/// of the place whole or of its part, and then an exchange of the place or a
/// call that renews it, its part holds a value within a ceiling of two, and
/// the part of the place the exchange moved the old value to is over; and an
/// element between two such places stays within it past a row that shifts
/// another window of the root.
#[test]
fn a_value_counts_all_and_only_what_it_is_formed_of() {
    let own = "nocopy struct Own {\n  f: u64;\n}\n\nstruct Quin {\n  a: Own;\n  b: Own;\n  c: Own;\n  d: Own;\n  e: Own;\n}\n\nfn renew(one: &Own, other: &Own) -> result: unit writes(one.f), writes(other.f) {\n  set one^.f = 8_u64;\n  set other^.f = 9_u64;\n  return unit;\n}\n\n";
    let exchange = "  swap(first: &s^.a, second: &s^.b);\n";
    let mut faults = Vec::new();
    for (written, write) in [
        (
            "whole",
            [
                "q^ = Own(f: 3_u64)",
                "q^ = Own(f: 4_u64)",
                "q^ = Own(f: 6_u64)",
            ],
        ),
        ("in part", ["q^.f = 3_u64", "q^.f = 4_u64", "q^.f = 6_u64"]),
    ] {
        let [first, second, third] = write;
        let writes = format!(
            "  if n > 10_u64 {{\n    set {first};\n  }}\n  if n > 11_u64 {{\n    set {second};\n  }}\n  if n > 12_u64 {{\n    set {third};\n  }}\n"
        );
        let fields = |call: &str| {
            format!(
                "{own}fn probe(s: &Quin, n: u64) -> result: unit writes(s) {{\n  let q = &s^.a;\n  if n > 1_u64 {{\n    set q = &s^.c;\n  }}\n  let r = &s^.d;\n  if n > 2_u64 {{\n    set r = &s^.e;\n  }}\n{writes}  let before = s^.b.f;\n{call}  let x = s^.a.f;\n  let y = s^.b.f;\n  invariant moved: x == 5_u64;\n  invariant old: before == 5_u64;\n  invariant other: y == 5_u64;\n  return unit;\n}}\n"
            )
        };
        let elements = format!(
            "{own}fn probe(t: &Array<Own, 4>, n: u64) -> result: unit writes(t) {{\n  let q = &t^[0_u64];\n  if n > 1_u64 {{\n    set q = &t^[2_u64];\n  }}\n{writes}  let before = t^[1_u64].f;\n  swap(first: &t^[0_u64], second: &t^[1_u64]);\n  let x = t^[0_u64].f;\n  let y = t^[1_u64].f;\n  invariant moved: x == 5_u64;\n  invariant old: before == 5_u64;\n  invariant other: y == 5_u64;\n  return unit;\n}}\n"
        );
        // The row shifts one window; the element read lies in the other, both
        // of whose neighbours are written.
        let beside = |form: &str, call: &str| {
            format!(
                "{own}fn probe(t: &Array<{form}<Own, 8>, 2>, n: u64) -> result: unit writes(t) contract {{\n  requires t^[0_u64].len == 3_u64;\n  requires t^[1_u64].len == 3_u64;\n}} {{\n  let q = &t^[1_u64][0_u64];\n  if n > 1_u64 {{\n    set q = &t^[1_u64][2_u64];\n  }}\n{writes}  let before = t^[1_u64][1_u64].f;\n  let extra = Own(f: 5_u64);\n{call}  let x = t^[1_u64][1_u64].f;\n  let y = t^[1_u64][0_u64].f;\n  invariant moved: x == 5_u64;\n  invariant old: before == 5_u64;\n  invariant other: y == 5_u64;\n  return unit;\n}}\n"
            )
        };
        for (call, items, kept) in [
            ("an exchange of two fields", fields(exchange), true),
            ("an exchange of two elements at constants", elements, true),
            (
                "an exchange with one of two fields",
                fields("  swap(first: r, second: &s^.a);\n"),
                false,
            ),
            (
                "a call that renews the field last",
                fields("  renew(one: r, other: &s^.a);\n"),
                false,
            ),
            (
                "a call that renews the field first",
                fields("  renew(one: &s^.a, other: r);\n"),
                false,
            ),
            (
                "an insertion in another window",
                beside(
                    "Slots",
                    "  insert_at(window: &t^[0_u64], index: 0_u64, value: move extra);\n",
                ),
                true,
            ),
            (
                "a removal from another window",
                beside(
                    "Slots",
                    "  let gone = remove_at(window: &t^[0_u64], index: 0_u64);\n",
                ),
                true,
            ),
            (
                "a place_front in another window",
                beside(
                    "Ring",
                    "  place_front(window: &t^[0_u64], value: move extra);\n",
                ),
                true,
            ),
            (
                "a take_front from another window",
                beside("Ring", "  let gone = take_front(window: &t^[0_u64]);\n"),
                true,
            ),
        ] {
            let posed = Posed::of(&items, "probe");
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(2, Trial::default());
            let [moved, old, other] =
                ["moved", "old", "other"].map(|name| only_value(&posed.goal(&mut state, name).1));
            if is_over(&state, moved) {
                faults.push(format!("{written}, {call}: the place is over"));
            }
            if kept && moved != old {
                faults.push(format!(
                    "{written}, {call}: {moved:?} is not the old {old:?}"
                ));
            }
            if is_over(&state, other) != kept {
                faults.push(format!(
                    "{written}, {call}: the other place holds {:?}",
                    state.node(other)
                ));
            }
            assert_eq!(state.validate(), Ok(()), "{written}, {call}");
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

/// [DER-2] the values of a function formed in either order are over the
/// ceiling alike, and its goals have the same outcomes.
#[test]
fn the_order_values_are_formed_in_changes_no_outcome() {
    let body = "  set q0^ = 5_u64;\n  let x = p0^;\n  let y = root^.a.a.a;\n  set p0^ = 6_u64;\n  let z = q0^;\n  let w = root^.b.a.a;\n  invariant x: x == 5_u64;\n  invariant y: y == 5_u64;\n  invariant z: z >= 5_u64;\n  invariant w: w == 6_u64;\n";
    let posed = Posed::of(&descents(3, false, &["q", "p"], body), "descents");
    let mut kinds = std::collections::BTreeSet::new();
    // At each of these one more of the values or of the goals is within the
    // ceiling; under 2 none is.
    for ceiling in [2, 3, 7, 16, 20, 24] {
        let mut found = Vec::new();
        for reversed in [false, true] {
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let mut names = ["x", "y", "z", "w"];
            if reversed {
                names.reverse();
            }
            let mut outcomes = names.map(|name| {
                let (value, outcome) = judged(&posed, &mut state, name);
                kinds.insert(is_over(&state, value));
                (name, is_over(&state, value), outcome)
            });
            outcomes.sort_by_key(|(name, _, _)| *name);
            found.push(outcomes);
        }
        assert_eq!(found[0], found[1], "under a ceiling of {ceiling}");
    }
    assert_eq!(
        kinds.len(),
        2,
        "some values are over a ceiling and some are not"
    );
}

/// [DER-2] successive writes through a two-way reference, each on a branch,
/// and successive exchanges through two, name a number of values that grows
/// by the same few at each step, far below the ceiling, and their goals keep
/// the outcomes that reading each place by itself gives, at the most steps
/// that way of reading decides in about a second.
#[test]
fn successive_writes_name_a_few_more_values_each() {
    let writes = |count: usize| {
        let steps = (0..count)
            .map(|step| {
                format!(
                    "  if n > {}_u64 {{\n    set q^ = {}_u64;\n  }}\n",
                    step + 10,
                    step + 3
                )
            })
            .collect::<String>();
        two_way(&format!(
            "{steps}  let x = a;\n  invariant same: x <= 22_u64;\n  invariant other: x == 5_u64;\n"
        ))
    };
    let exchanges = |count: usize| {
        let steps = "  swap(first: q, second: r);\n".repeat(count);
        format!(
            "fn probe(a: &Box<Slots<u64>>, b: &Box<Slots<u64>>, c: &Box<Slots<u64>>, d: &Box<Slots<u64>>, n: u64) -> result: unit writes(a), writes(b), writes(c), writes(d) {{\n  let q = a;\n  if n > 1_u64 {{\n    set q = b;\n  }}\n  let r = c;\n  if n > 2_u64 {{\n    set r = d;\n  }}\n{steps}  let x = a^.inner.len;\n  invariant same: x <= 22_u64;\n  invariant other: x == 5_u64;\n  return unit;\n}}\n"
        )
    };
    for (what, source, decided) in [
        ("writes", &writes as &dyn Fn(usize) -> String, [1, 16]),
        ("exchanges", &exchanges, [1, 7]),
    ] {
        let counted = [5, 20].map(|count| {
            let posed = Posed::of(&source(count), "probe");
            let mut state = posed.kept.state().expect("the state forms");
            let (_, goal) = posed.goal(&mut state, "same");
            assert!(!is_over(&state, only_value(&goal)), "{what}: {count}");
            state
                .most_counted()
                .unwrap_or_else(|| panic!("{what}: {count} steps pass the ceiling"))
        });
        eprintln!("{what}: {counted:?} values at 5 and 20 steps");
        assert!(
            counted[0] > 0 && counted[1] <= 5 * counted[0],
            "{what}: {counted:?}"
        );
        for count in decided {
            let posed = Posed::of(&source(count), "probe");
            let outcomes = [false, true].map(|lists| {
                let trial = Trial {
                    lists,
                    ..Trial::default()
                };
                let mut state = posed
                    .kept
                    .state()
                    .expect("the state forms")
                    .tried(ATOMS, trial);
                ["same", "other"].map(|name| judged(&posed, &mut state, name).1)
            });
            assert_eq!(outcomes[0], outcomes[1], "{what}: {count} steps");
        }
    }
}
