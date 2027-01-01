//! [DER-1, STATE-2, OP-16] a computed truth value is what it states: each
//! fixture hands truth values to `mark`, and the test asks the derivation at
//! each call for the argument's truth, over the facts the walk of the fact
//! sources publishes. The expected truth is the program's meaning.

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrRegionId, IrRegionKind};
use crate::semantic::kernel::derive::problem::{AtomKey, Former};
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, judge, judge_with, meeting};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::loops::Iterations;
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::{Condition, ValueId};
use crate::semantic::kernel::state::{Point, State, truth_tag};
use crate::semantic::kernel::truth;

use super::checked;
use super::invariants::walk;

const MARK: &str = "fn mark(flag: Bool) -> result: unit pure {\n  return unit;\n}\n\n";

/// Runs `run` over the state of `probe` in `items`, its fact sources walked,
/// with the argument of each call of `mark` and the call's point, in source
/// order.
pub(super) fn at_marks(items: &str, run: impl FnOnce(&mut State<'_>, &[(Point, ValueId)])) {
    let (kept, _) = checked(&format!("{MARK}{items}"), "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::On);
    let marks = marks(&kept, &mut state);
    run(&mut state, &marks);
}

fn marks(kept: &KeptForm, state: &mut State<'_>) -> Vec<(Point, ValueId)> {
    let mut marks = Vec::new();
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) = instruction {
                let value = state
                    .class(call.arguments[0].value)
                    .expect("the argument's value");
                let site = kept.form.analysis.nodes[call.site.0 as usize]
                    .components
                    .clone();
                marks.push((site, (Point::at(block, index).expect("a point"), value)));
            }
        }
    }
    marks.sort_by(|(left, _), (right, _)| left.cmp(right));
    marks.into_iter().map(|(_, mark)| mark).collect()
}

/// `value` is `holds`, as a relation over its tag.
pub(super) fn is(state: &mut State<'_>, value: ValueId, holds: bool) -> Relation<ValueId> {
    let tag = state.tag(value).expect("a truth value has a tag");
    let number = Sum::constant(Num::from(i128::from(truth_tag(holds))));
    compare(&Sum::term(tag), Written::Equal, &number)
}

/// Asserts that the marks of `items` have the truths `expected`: `None` for
/// one the program does not fix.
fn truths(items: &str, expected: &[Option<bool>]) {
    at_marks(items, |state, marks| {
        assert_eq!(marks.len(), expected.len(), "{items}");
        for (position, ((point, value), expected)) in marks.iter().zip(expected).enumerate() {
            let goal = is(state, *value, true);
            let outcome = judge(state, *point, &goal).expect("judged").outcome;
            let found = match outcome {
                Outcome::Proved => Some(true),
                Outcome::Refuted => Some(false),
                Outcome::Open { .. } => None,
                Outcome::OverCeiling(ceiling) => panic!("over {ceiling:?}"),
            };
            assert_eq!(found, *expected, "mark {position} of\n{items}");
        }
    });
}

#[test]
fn a_literal_and_an_edge_fix_the_truth_they_write() {
    truths(
        "fn probe(flag: Bool) -> result: unit pure {\n  let yes = True();\n  let no = False();\n  mark(flag: yes);\n  mark(flag: no);\n  mark(flag: flag);\n  if flag {\n    mark(flag: flag);\n  } else {\n    mark(flag: flag);\n  }\n  return unit;\n}\n",
        &[Some(true), Some(false), None, Some(true), Some(false)],
    );
}

/// Each truth row at the truths its operands have, with no test of the row's
/// own value.
#[test]
fn a_truth_row_is_the_combination_of_its_operands() {
    for (row, expected) in [
        ("band", [Some(true), Some(false), None, Some(false)]),
        ("bor", [Some(true), Some(true), Some(true), None]),
        ("bxor", [Some(false), Some(true), None, None]),
    ] {
        truths(
            &format!(
                "fn probe(x: u64, y: u64, c: Bool) -> result: unit pure {{\n  let a = x < 9_u64;\n  let b = y < 9_u64;\n  let both = {row}(a, b);\n  let one = {row}(a, c);\n  let other = {row}(b, c);\n  if x < 8_u64 {{\n    if y < 7_u64 {{\n      mark(flag: both);\n    }}\n    if y > 9_u64 {{\n      mark(flag: both);\n      mark(flag: one);\n      mark(flag: other);\n    }}\n  }}\n  return unit;\n}}\n"
            ),
            &expected,
        );
    }
    truths(
        "fn probe(x: u64) -> result: unit pure {\n  let a = x < 9_u64;\n  let flipped = bnot(a);\n  let same = bnot(flipped);\n  if x < 8_u64 {\n    mark(flag: flipped);\n    mark(flag: same);\n  } else {\n    mark(flag: same);\n  }\n  return unit;\n}\n",
        &[Some(false), Some(true), None],
    );
}

/// [DER-1] step 2: an exclusive or computed in one association is `True` where
/// the one computed in the other is, by the parities alone: no case is tried,
/// however many `Bool`s they combine.
#[test]
fn a_computed_exclusive_or_is_one_value_in_every_association() {
    for count in [4, 8, 16, 32] {
        let flags = (1..=count)
            .map(|at| format!("flag{at}: Bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let forward = (2..=count)
            .map(|at| format!("  let a{at} = bxor(a{}, flag{at});\n", at - 1))
            .collect::<String>();
        let backward = (1..count)
            .rev()
            .map(|at| format!("  let b{at} = bxor(flag{at}, b{});\n", at + 1))
            .collect::<String>();
        let items = format!(
            "fn probe({flags}) -> result: unit pure {{\n  let a1 = flag1;\n{forward}  let b{count} = flag{count};\n{backward}  if a{count} {{\n    mark(flag: b1);\n  }}\n  return unit;\n}}\n"
        );
        at_marks(&items, |state, marks| {
            let [(point, value)] = marks else {
                panic!("one mark: {marks:?}");
            };
            let goal = is(state, *value, true);
            let judged = judge_with(state, *point, &[], &goal, Shortcuts::Off).expect("judged");
            assert_eq!(
                (&judged.outcome, judged.work.trials),
                (&Outcome::Proved, 0),
                "{count} truth values"
            );
        });
    }
}

#[test]
fn a_joined_truth_value_is_each_input_s() {
    truths(
        "fn probe(x: u64, c: Bool) -> result: unit pure {\n  let t = if c {\n    give x < 9_u64;\n  } else {\n    give x < 10_u64;\n  }\n  mark(flag: t);\n  if x < 8_u64 {\n    mark(flag: t);\n  }\n  if x >= 9_u64 {\n    if c {\n      mark(flag: t);\n    }\n  }\n  return unit;\n}\n",
        &[None, Some(true), Some(false)],
    );
}

/// A write of the variable a truth value was tested at leaves the tested
/// value what it was, and the variable's new value is not it.
#[test]
fn a_write_after_a_test_gives_the_variable_another_truth() {
    truths(
        "fn probe(flag: Bool, next: Bool) -> result: unit pure {\n  let now = flag;\n  let kept = now;\n  if now {\n    set now = next;\n    mark(flag: kept);\n    mark(flag: now);\n  }\n  return unit;\n}\n",
        &[Some(true), None],
    );
}

const VALUES: &str = "struct Inner {\n  on: Bool;\n  size: u32;\n}\n\nstruct Outer {\n  inner: Inner;\n  code: u8;\n}\n\nenum Slot {\n  Empty();\n  Full(value: u64);\n}\n\n";

/// [OP-16] an equality holds where every part is equal and fails where one
/// is not, at a struct's nested fields.
#[test]
fn a_value_equality_is_its_parts() {
    truths(
        &format!(
            "{VALUES}fn probe(a: Outer, b: Outer) -> result: unit pure {{\n  let size = a.inner.size == b.inner.size;\n  let on = a.inner.on == b.inner.on;\n  let code = a.code == b.code;\n  let same = a == b;\n  let other = a != b;\n  if same {{\n    mark(flag: size);\n    mark(flag: on);\n    mark(flag: other);\n  }} else {{\n    mark(flag: size);\n    mark(flag: other);\n  }}\n  if size {{\n    if on {{\n      mark(flag: same);\n      if code {{\n        mark(flag: same);\n        mark(flag: other);\n      }}\n    }}\n  }} else {{\n    mark(flag: same);\n  }}\n  return unit;\n}}\n"
        ),
        &[
            Some(true),
            Some(true),
            Some(false),
            None,
            Some(true),
            None,
            Some(true),
            Some(false),
            Some(false),
        ],
    );
}

/// [OP-16] a payload is a part where both values hold its variant.
#[test]
fn an_enum_s_equality_reads_the_payloads_of_one_variant() {
    truths(
        &format!(
            "{VALUES}fn probe(a: Slot, b: Slot) -> result: unit pure {{\n  let same = a == b;\n  match a {{\n    Full(value: p) => {{\n      match b {{\n        Full(value: q) => {{\n          let payload = p == q;\n          if same {{\n            mark(flag: payload);\n          }} else {{\n            mark(flag: payload);\n          }}\n          if payload {{\n            mark(flag: same);\n          }}\n          mark(flag: same);\n        }}\n        Empty() => {{\n          mark(flag: same);\n        }}\n      }}\n    }}\n    Empty() => {{\n      match b {{\n        Full(value: size) => {{\n          mark(flag: same);\n        }}\n        Empty() => {{\n          mark(flag: same);\n        }}\n      }}\n    }}\n  }}\n  return unit;\n}}\n"
        ),
        &[
            Some(true),
            Some(false),
            Some(true),
            None,
            Some(false),
            Some(false),
            Some(true),
        ],
    );
}

/// [REL-3, OP-16] a value of a type parameter is taken as an integer, so its
/// equality is one part, as a value of its own and as a struct's field.
#[test]
fn a_type_parameter_s_equality_is_one_part() {
    truths(
        "struct Pair<T> {\n  value: T;\n  code: u8;\n}\n\nfn probe<T: Eq>(a: Pair<T>, b: Pair<T>) -> result: unit pure {\n  let value = a.value == b.value;\n  let code = a.code == b.code;\n  let same = a == b;\n  if same {\n    mark(flag: value);\n  } else {\n    mark(flag: value);\n  }\n  if value {\n    if code {\n      mark(flag: same);\n    }\n  } else {\n    mark(flag: same);\n  }\n  return unit;\n}\n",
        &[Some(true), None, Some(true), Some(false)],
    );
}

#[test]
fn an_array_s_equality_is_its_elements() {
    truths(
        "fn probe(a: Array<u64, 3>, b: Array<u64, 3>) -> result: unit pure {\n  let same = a == b;\n  let first = a[0_u64] == b[0_u64];\n  let second = a[1_u64] == b[1_u64];\n  let third = a[2_u64] == b[2_u64];\n  if same {\n    mark(flag: third);\n  } else {\n    mark(flag: third);\n  }\n  if first {\n    if second {\n      mark(flag: same);\n      if third {\n        mark(flag: same);\n      }\n    }\n  } else {\n    mark(flag: same);\n  }\n  return unit;\n}\n",
        &[Some(true), None, None, Some(true), Some(false)],
    );
}

/// [DER-3] the basis opens no definition, so it reads what the edge itself
/// states: each operand of a true `band`, and each part of a true equality;
/// on the other edge neither is fixed.
#[test]
fn an_edge_gives_the_basis_what_its_value_states() {
    let items = format!(
        "{VALUES}fn probe(flag: Bool, ok: Bool, a: Outer, b: Outer) -> result: unit pure {{\n  let size = a.inner.size == b.inner.size;\n  let both = band(flag, ok);\n  if both {{\n    mark(flag: flag);\n  }} else {{\n    mark(flag: flag);\n  }}\n  if a == b {{\n    mark(flag: size);\n  }} else {{\n    mark(flag: size);\n  }}\n  return unit;\n}}\n"
    );
    at_marks(&items, |state, marks| {
        let goals = marks
            .iter()
            .map(|(point, value)| {
                let goal = match truth::facts(state, *value, true)
                    .expect("what it states")
                    .as_slice()
                {
                    [Fact::Relation(relation)] => relation.clone(),
                    _ => is(state, *value, true),
                };
                (*point, goal)
            })
            .collect::<Vec<_>>();
        let decided = goals
            .iter()
            .map(|(point, goal)| basis(state, *point, Some(goal)).expect("a basis"))
            .collect::<Vec<_>>();
        assert_eq!(decided, [true, false, true, false]);
    });
}

/// [PAR-2] a truth value one iteration computes is that iteration's: over
/// two binders of `0..2`, `i < 1` is true in exactly one, so the two never
/// agree; over `0..3` they may. One atom for both would make them agree.
#[test]
fn a_truth_value_of_a_loop_is_each_iteration_s_own() {
    for (upper, apart) in [(2, true), (3, false)] {
        let items = format!(
            "{MARK}fn probe() -> result: unit pure {{\n  for (i in 0_u64..{upper}_u64) {{\n    let low = i < 1_u64;\n    mark(flag: low);\n  }}\n  return unit;\n}}\n"
        );
        let (kept, _) = checked(&items, "probe");
        let mut state = kept.state().expect("the state forms");
        state.note_sources();
        let region = kept
            .form
            .analysis
            .regions
            .iter()
            .position(|region| matches!(region.kind, IrRegionKind::CountedLoop(_)))
            .and_then(IrRegionId::from_index)
            .expect("a counted loop");
        let Iterations::Counted(counted) = state.counted_loop(region).expect("the loop forms")
        else {
            panic!("the loop has a backedge");
        };
        let [(point, low)] = marks(&kept, &mut state)[..] else {
            panic!("one mark");
        };
        let tag = state.tag(low).expect("a tag");
        let agree = (Condition::Equal(tag, tag), (1, 2));
        let (outcome, _) = meeting(&mut state, point, Some(&counted), &[], &agree).expect("judged");
        assert_eq!(
            outcome == Outcome::Proved,
            apart,
            "over 0..{upper}: {outcome:?}"
        );
        assert_ne!(outcome, Outcome::Refuted, "over 0..{upper}");
    }
}

/// The atoms and the choices, and their alternatives, of the problem of the
/// last mark's truth, and the theory step's calls and literals in judging it
/// with the shortcut off.
fn sizes(items: &str) -> ([usize; 3], [usize; 2]) {
    let mut sizes = None;
    at_marks(items, |state, marks| {
        let (point, value) = *marks.last().expect("a mark");
        let goal = is(state, value, true);
        let judged = judge_with(state, point, &[], &goal, Shortcuts::Off).expect("judged");
        assert_eq!(judged.outcome, Outcome::Proved, "{items}");
        let facts = state.facts(point).expect("facts");
        let tag = state.tag(value).expect("a tag");
        let mut former = Former::new(state, point);
        for fact in &facts {
            former.fact(fact).expect("the fact forms");
        }
        former.lin(AtomKey::Value(tag)).expect("the goal's atom");
        former.open().expect("the problem opens");
        let problem = &former.problem;
        let alternatives = problem
            .choices
            .iter()
            .map(|choice| choice.alternatives.len())
            .sum();
        sizes = Some((
            [problem.atoms.len(), problem.choices.len(), alternatives],
            [judged.work.theory.calls, judged.work.theory.literals],
        ));
    });
    sizes.expect("the probe ran")
}

/// A problem's size over a chain is linear in its length, and the theory
/// step's work grows at most five-fold when the length doubles.
fn grows_in_step(name: &str, chain: impl Fn(usize) -> String) {
    let [(short, first), (middle, second), (long, third)] = [8, 16, 32].map(|k| sizes(&chain(k)));
    for part in 0..3 {
        assert_eq!(
            long[part] - middle[part],
            2 * (middle[part] - short[part]),
            "{name}: atoms, choices and alternatives {short:?}, {middle:?}, {long:?}"
        );
    }
    for (before, after) in [(first, second), (second, third)] {
        assert!(
            after
                .iter()
                .zip(before)
                .all(|(after, before)| *after <= 5 * before.max(1)),
            "{name}: calls and literals {first:?}, {second:?}, {third:?}"
        );
    }
}

/// Nested `bxor` rows, whose expansion over the comparisons at their leaves
/// has two to the length alternatives, are one choice each over their
/// operands' truths, which are fixed here from the innermost out.
#[test]
fn a_chain_of_exclusive_ors_grows_in_step_with_its_length() {
    grows_in_step("bxor", |k| {
        let mut text =
            "fn probe(x: u64, c: Bool) -> result: unit pure {\n  let t0 = x < 9_u64;\n".to_owned();
        for row in 1..=k {
            text.push_str(&format!("  let t{row} = bxor(t{}, c);\n", row - 1));
        }
        text.push_str(&format!("  if x < 8_u64 {{\n    if c {{\n      mark(flag: t{k});\n    }}\n  }}\n  return unit;\n}}\n"));
        text
    });
}

/// An array's equality adds a choice for each element and one for the
/// complement.
#[test]
fn an_array_equality_grows_in_step_with_its_length() {
    grows_in_step("array", |k| {
        format!(
            "fn probe(a: Array<u64, {k}>, b: Array<u64, {k}>, c: Bool) -> result: unit pure {{\n  let same = a == b;\n  let either = bor(same, c);\n  let last = a[{}_u64] == b[{}_u64];\n  if either {{\n    if c {{\n    }} else {{\n      mark(flag: last);\n    }}\n  }}\n  return unit;\n}}\n",
            k - 1,
            k - 1
        )
    });
}
