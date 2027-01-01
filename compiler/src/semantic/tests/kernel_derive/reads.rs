//! [STATE-3, DER-1, DER-3] reads through a reference that takes one of two
//! places at each of several levels: what is written through it is read back
//! with work that grows with the levels and not with the places, and so is
//! one fixed place it may name; and the judgments that open no definition
//! say nothing of the value read back.

use std::fmt::Write as _;

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof};
use crate::semantic::kernel::derive::{Outcome, contradictory_with_no_case, interval, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::relation::recording::FormationRecord;
use crate::semantic::kernel::relation::{Read, Relation};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::kernel::tallies::{Counting, Tally};

use super::redundancy::judge_unit;
use super::{block_id, checked, formed, only_value, over_values, with_semantics};

/// A function and the relation each of its local invariants states, by name.
pub(super) struct Posed {
    pub(super) kept: KeptForm,
    pub(super) goals: Vec<(String, Point, Relation<Read>)>,
}

impl Posed {
    pub(super) fn of(items: &str, name: &str) -> Self {
        let (kept, records) = checked(items, name);
        Self::stated(kept, &records)
    }

    pub(super) fn stated(kept: KeptForm, records: &[FormationRecord]) -> Self {
        let mut goals = Vec::new();
        for (block, body) in kept.form.blocks.iter().enumerate() {
            for (index, instruction) in body.instructions.iter().enumerate() {
                if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(
                    IrProof::SourceProof(proof),
                )) = instruction
                {
                    let relation = formed(records, Site::LocalInvariant, &proof.node_path).clone();
                    goals.push((
                        proof.name.clone(),
                        Point {
                            block: block_id(block),
                            index,
                        },
                        relation,
                    ));
                }
            }
        }
        assert!(
            !goals.is_empty(),
            "{} has a local invariant",
            kept.function.name
        );
        Self { kept, goals }
    }

    /// The goal of the invariant `name`, over the values `state` gives its
    /// reads.
    pub(super) fn goal(&self, state: &mut State<'_>, name: &str) -> (Point, Relation<ValueId>) {
        let (_, point, relation) = self
            .goals
            .iter()
            .find(|(known, _, _)| known == name)
            .unwrap_or_else(|| panic!("{} states {name}", self.kept.function.name));
        (*point, over_values(state, *point, relation))
    }
}

/// The items and the body of a function whose references `names` each take,
/// at each of `levels` levels below `root`, one of two fields or, with
/// `subscripts`, one of two elements, and then do `body`.
pub(super) fn descents(levels: usize, subscripts: bool, names: &[&str], body: &str) -> String {
    let mut text = String::new();
    let mut parameters = String::new();
    let mut bounds = String::new();
    let mut root = "u64".to_owned();
    for level in 1..=levels {
        if subscripts {
            root = format!("Array<{root}, 2>");
            let _ = write!(parameters, ", x{level}: u64, y{level}: u64");
            let _ = write!(
                bounds,
                "  requires x{level} < 2_u64;\n  requires y{level} < 2_u64;\n"
            );
        } else {
            let _ = write!(
                text,
                "struct T{level} {{\n  a: {root};\n  b: {root};\n}}\n\n"
            );
            root = format!("T{level}");
        }
    }
    if subscripts {
        bounds = format!("contract {{\n{bounds}}} ");
    }
    let _ = writeln!(
        text,
        "fn descents(root: &{root}, n: u64{parameters}) -> result: unit writes(root) {bounds}{{"
    );
    for (order, name) in names.iter().enumerate() {
        let _ = writeln!(text, "  let {name}{levels} = root;");
        for below in (0..levels).rev() {
            let level = below + 1;
            let (one, other) = if subscripts {
                (format!("[x{level}]"), format!("[y{level}]"))
            } else {
                (".a".to_owned(), ".b".to_owned())
            };
            let bound = order * levels + below;
            let _ = write!(
                text,
                "  let {name}{below} = &{name}{level}^{one};\n  if n > {bound}_u64 {{\n    set {name}{below} = &{name}{level}^{other};\n  }}\n"
            );
        }
    }
    let _ = write!(text, "{body}  return unit;\n}}\n");
    text
}

/// The work of forming the values `goal` reads in `state`, its places
/// resolved, compared and formed, and the goal over them.
pub(super) fn formed_with_work(
    posed: &Posed,
    state: &mut State<'_>,
    goal: &str,
) -> (usize, Point, Relation<ValueId>) {
    let counting = Counting::start();
    let before = state.parts_resolved() + state.value_count();
    let (point, goal) = posed.goal(state, goal);
    let work = state.parts_resolved() + state.value_count() - before
        + counting.of(Tally::PlacePair) as usize;
    (work, point, goal)
}

/// Asserts that forming what the invariant `same` of `body` reads takes at
/// most 2.5 times the work at two levels more, and gives its outcome at each
/// size to `judged`. The work at a size is asserted before its goal is
/// judged.
fn grows_with_the_levels(body: impl Fn(usize) -> String, judged: impl Fn(&Outcome) -> bool) {
    let mut before = None;
    for levels in [4, 6, 8] {
        let posed = Posed::of(&descents(levels, false, &["q"], &body(levels)), "descents");
        let mut state = posed.kept.state().expect("the state forms");
        let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
        eprintln!("{levels} levels: {work}");
        assert!(work > 0, "the read is formed at {levels} levels");
        if let Some(before) = before {
            assert!(
                2 * work <= 5 * before,
                "{work} at {levels} levels, {before} at two fewer"
            );
        }
        before = Some(work);
        let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
        assert!(judged(&outcome), "{outcome:?} at {levels} levels");
        assert_eq!(state.validate(), Ok(()));
    }
}

/// [STATE-3] what a write left is read through the same reference without
/// the old value of any place it may name.
#[test]
fn what_was_written_through_a_descent_is_read_back_with_work_that_grows_with_its_levels() {
    grows_with_the_levels(
        |_| "  set q0^ = 5_u64;\n  let x = q0^;\n  invariant same: x == 5_u64;\n".to_owned(),
        |outcome| *outcome == Outcome::Proved,
    );
}

/// [STATE-3] one place read after a write through a descent asks only the
/// arms that may name it.
#[test]
fn one_place_is_read_after_a_write_through_a_descent_with_work_that_grows_with_its_levels() {
    grows_with_the_levels(
        |levels| {
            let place = vec!["a"; levels].join(".");
            format!("  set q0^ = 5_u64;\n  let x = root^.{place};\n  invariant same: x == 5_u64;\n")
        },
        |outcome| matches!(outcome, Outcome::Open { .. }),
    );
}

/// [OP-5, PRF-1, OP-18, DER-3] after a write through a two-way reference, the
/// value read back equals the written one only by a definition: a condition
/// that compares them is not redundant, nor is a certificate for it, and the
/// value's interval is its type's range.
#[test]
fn a_judgment_that_opens_no_definition_does_not_read_a_value_back() {
    let items = "fn probe(n: u64) -> result: u64 pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let q = &a;\n  if n > 1_u64 {\n    set q = &b;\n  }\n  set q^ = 5_u64;\n  let x = q^;\n  let y = 0_u64;\n  if x == 5_u64 {\n    set y = 1_u64;\n  }\n  invariant same: x == 5_u64 {\n    use (x >= 5_u64);\n    use (x <= 5_u64);\n  }\n  return y;\n}\n";
    let source = format!("{items}{}", super::MAIN);
    let judged = judge_unit(|| with_semantics(source.as_bytes(), |_| ())).expect("the states form");
    assert!(
        judged.stopped.is_empty() && judged.redundant.is_empty(),
        "{judged:?}"
    );
    assert_eq!(
        judged.admitted, 3,
        "two conditions and a certificate: {judged:?}"
    );
    let posed = Posed::of(items, "probe");
    let mut state = posed.kept.state().expect("the state forms");
    let (point, goal) = posed.goal(&mut state, "same");
    let range = (Some(Num::from(0)), Some(Num::from(i128::from(u64::MAX))));
    assert_eq!(
        interval(&mut state, point, only_value(&goal)).expect("an interval"),
        Some(range)
    );
    assert!(
        !contradictory_with_no_case(&mut state, point)
            .expect("the basis")
            .0
    );
    assert_eq!(
        judge(&mut state, point, &goal).expect("judged").outcome,
        Outcome::Proved
    );
}

/// [DER-1] a write through one reference that takes one of two places at
/// each of several levels, read through another: each level more doubles the
/// places either may name, which are values of the problem, and the literals
/// the theory step reads grow at most five times.
#[test]
fn a_write_through_one_descent_read_through_another_grows_with_the_places() {
    let body = "  set q0^ = 5_u64;\n  let x = r0^;\n  invariant same: x == 5_u64;\n";
    let read = [2, 3, 4, 5].map(|levels| {
        let posed = Posed::of(&descents(levels, false, &["q", "r"], body), "descents");
        let mut state = posed.kept.state().expect("the state forms");
        let (point, goal) = posed.goal(&mut state, "same");
        let judged = judge(&mut state, point, &goal).expect("judged");
        assert!(
            matches!(judged.outcome, Outcome::Open { .. }),
            "{:?} at {levels} levels",
            judged.outcome
        );
        judged.work.theory.literals
    });
    assert!(
        read[0] > 0 && read.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "literals read: {read:?}"
    );
}
