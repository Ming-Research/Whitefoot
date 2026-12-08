//! [DER-1, DER-3, OP-18, STATE-4] the one derivation over the new checker's
//! state: each local invariant of a fixture, as the new formation forms it,
//! judged at its point, with the facts the state holds there, the type
//! ranges of its values, the definitions of its literals, and the bounds
//! each join records.
//!
//! Each fixture is checked by the ordinary checker, which stays the
//! acceptance path; a recording keeps the function's analysis-phase form and
//! the relations the new formation formed, and the test asks the state.

mod adversarial;
mod probes;
pub(crate) mod old_redundancy;
pub(crate) mod redundancy;

use std::collections::BTreeMap;

use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrConstant, IrFunction, IrInstruction, IrOperation, IrProof};
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::derive::join::{bounded_places, bounds};
use crate::semantic::kernel::derive::number::Num;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, interval, judge, judge_with};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations, Site};
use crate::semantic::kernel::relation::{Atom, Exact, Formed, Linear, Read, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::{Node, ValueId};
use crate::semantic::kernel::stand_in;
use crate::semantic::kernel::state::{Point, State};

use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The analysis-phase form of the function `name` of `items`, and every
/// relation the new formation formed in checking them.
fn checked(items: &str, name: &str) -> (KeptForm, Vec<FormationRecord>) {
    let source = format!("{items}{MAIN}");
    let states = Recording::keeping(&[name]);
    let relations = Relations::start();
    with_semantics(source.as_bytes(), |_| ());
    let records = relations.finish();
    let (_, kept) = states.finish();
    let kept = kept
        .into_iter()
        .find(|form| form.function.name == name)
        .unwrap_or_else(|| panic!("{name} builds an analysis phase"));
    (kept, records)
}

/// The plain relation the new formation last formed at `site` at a node at
/// or below `node`.
fn formed<'r>(records: &'r [FormationRecord], site: Site, node: &NodePath) -> &'r Relation<Read> {
    let record = records
        .iter()
        .rev()
        .find(|record| {
            record.site == site
                && record
                    .node
                    .as_ref()
                    .is_some_and(|formed| formed.components.starts_with(&node.components))
        })
        .unwrap_or_else(|| panic!("a {site:?} relation is formed at {node:?}"));
    let Ok(Formed::Plain(relation)) = &record.new else {
        panic!("{} forms a plain relation: {:?}", record.spelling, record.new);
    };
    relation
}

/// A relation over the values its reads name at `point`.
fn over_values(state: &mut State<'_>, point: Point, relation: &Relation<Read>) -> Relation<ValueId> {
    relation
        .map_keys(&mut |read| Linear {
            terms: vec![(
                state
                    .value_of(point, read)
                    .expect("a read")
                    .unwrap_or_else(|| panic!("the state names {read:?}")),
                1,
            )],
            constant: 0,
        })
        .expect("within i128")
}

fn block_id(block: usize) -> IrBlockId {
    IrBlockId(u32::try_from(block).expect("a block id"))
}

/// Runs `run` on the state of the function `name` of `items`, once for each
/// of its local invariants, with the invariant's point, name and relation
/// over the state's values.
fn each_invariant(
    items: &str,
    name: &str,
    mut run: impl FnMut(&IrFunction, &mut State<'_>, Point, &str, &Relation<ValueId>),
) {
    let (kept, records) = checked(items, name);
    let mut state = kept.state().expect("the state forms");
    let mut posed = 0;
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) = instruction else {
                continue;
            };
            let point = Point {
                block: block_id(block),
                index,
            };
            let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &proof.node_path));
            run(&kept.form, &mut state, point, &proof.name, &goal);
            posed += 1;
        }
    }
    assert!(posed > 0, "{name} has a local invariant");
}

/// The outcome of each local invariant of `name`, by name.
fn outcomes(items: &str, name: &str) -> BTreeMap<String, Outcome> {
    let mut found = BTreeMap::new();
    each_invariant(items, name, |_, state, point, invariant, goal| {
        found.insert(invariant.to_owned(), judge(state, point, goal).expect("judged").outcome);
    });
    found
}

/// The one value a relation of one term reads.
fn only_value(goal: &Relation<ValueId>) -> ValueId {
    let Relation::Atom(Atom::Compare(atom)) = goal else {
        panic!("one comparison: {goal:?}");
    };
    atom.terms()[0].0
}

/// [DER-1, REL-2] an integer literal is the integer it writes, at its type:
/// an invariant over a binding of a literal is proved with no fact, two
/// literals of one type and integer are one value, and literals of another
/// type or integer are values of their own; a storage row whose index is the
/// state's own zero, `take_front`'s, forms its state beside a `0_u8`.
#[test]
fn a_literal_is_the_integer_it_writes() {
    let items = "fn lit() -> r: u64 pure {\n  let a = 5_u64;\n  let b = 5_u64;\n  let c = 5_u8;\n  let d = 0_u8;\n  let cells = ring_new::<u64, 4>();\n  place_back(window: &cells, value: a);\n  let front = take_front(window: &cells);\n  invariant five: a == 5_u64;\n  invariant same: a == b;\n  return front;\n}\n";
    let outcomes = outcomes(items, "lit");
    assert_eq!(outcomes["five"], Outcome::Proved);
    assert_eq!(outcomes["same"], Outcome::Proved);
    each_invariant(items, "lit", |form, state, _, invariant, _| {
        if invariant != "five" {
            return;
        }
        let mut classes: BTreeMap<(String, u64), Vec<ValueId>> = BTreeMap::new();
        for body in &form.blocks {
            for instruction in &body.instructions {
                if let IrInstruction::Define {
                    result,
                    operation: IrOperation::Constant(IrConstant::Integer { ty, bits }),
                    ..
                } = instruction
                {
                    let class = state.class(*result).expect("a class");
                    classes.entry((format!("{ty:?}"), *bits)).or_default().push(class);
                }
            }
        }
        let distinct = classes
            .values()
            .map(|values| {
                assert!(values.windows(2).all(|pair| pair[0] == pair[1]), "{classes:?}");
                values[0]
            })
            .collect::<Vec<_>>();
        let mut unique = distinct.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), distinct.len(), "{classes:?}");
        assert!(classes.len() >= 3, "5_u64, 5_u8 and 0_u8 are written: {classes:?}");
    });
}

/// [OP-18, DER-1, DER-3] a value with no fact lies in its type's range: a
/// `u8` parameter's interval is [0, 255], and its bound is proved and
/// decided by the basis.
#[test]
fn a_value_with_no_fact_has_its_type_s_range() {
    let items = "fn wide(x: u8) -> r: u8 pure {\n  invariant top: x <= 255_u8;\n  return x;\n}\n";
    let mut seen = false;
    each_invariant(items, "wide", |_, state, point, invariant, goal| {
        if invariant != "top" {
            return;
        }
        let value = only_value(goal);
        assert_eq!(
            interval(state, point, value).expect("an interval"),
            Some((Some(Num::from(0)), Some(Num::from(255))))
        );
        assert_eq!(judge(state, point, goal).expect("judged").outcome, Outcome::Proved);
        assert!(basis(state, point, Some(goal)).expect("a basis"));
        seen = true;
    });
    assert!(seen);
}

const PICK: &str = "fn pick(n: u64) -> r: u64 pure {\n  let x = if n < 10_u64 {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  invariant above: x >= 1_u64;\n  invariant below: x <= 2_u64;\n  invariant one: x == 1_u64;\n  invariant three: x == 3_u64;\n  return x;\n}\n";

/// [STATE-4, DER-1, DER-3] a join records the bounds every input gives as
/// facts with no condition, so the basis decides them with no join probed;
/// a goal one input meets and the other does not stays open, and one no
/// input meets is refuted by probing the join's choice.
#[test]
fn a_join_records_the_bounds_every_input_gives() {
    let outcomes = outcomes(PICK, "pick");
    assert_eq!(outcomes["above"], Outcome::Proved, "{outcomes:?}");
    assert_eq!(outcomes["below"], Outcome::Proved, "{outcomes:?}");
    assert!(matches!(outcomes["one"], Outcome::Open { .. }), "{outcomes:?}");
    assert_eq!(outcomes["three"], Outcome::Refuted);
    each_invariant(PICK, "pick", |_, state, point, invariant, goal| {
        if invariant != "below" {
            return;
        }
        let facts = state.facts(point).expect("facts");
        let value = only_value(goal);
        assert!(
            facts.iter().any(|fact| matches!(fact, Fact::Bound { .. })),
            "{facts:?}; x is {:?}",
            state.node(value)
        );
        assert!(basis(state, point, Some(goal)).expect("a basis"));
        assert_eq!(
            interval(state, point, value).expect("an interval"),
            Some((Some(Num::from(1)), Some(Num::from(2))))
        );
    });
}

/// [DER-1, DIAG-1] a judgment carries what remains of its goal: nothing
/// where the goal is proved, the whole goal where it is open or refuted, and
/// of a conjunction only the conjuncts not proved.
#[test]
fn a_judgment_s_residual_is_what_it_leaves_unproved() {
    let mut goals = BTreeMap::new();
    let mut conjunctions = 0;
    each_invariant(PICK, "pick", |_, state, point, invariant, goal| {
        goals.insert(invariant.to_owned(), goal.clone());
        let judged = judge(state, point, goal).expect("judged");
        if judged.outcome == Outcome::Proved {
            assert_eq!(judged.residual, Vec::new(), "{invariant}");
        } else {
            assert_eq!(judged.residual, vec![goal.clone()], "{invariant}: {:?}", judged.outcome);
        }
        if invariant == "three" {
            let both = Relation::And(vec![goals["above"].clone(), goals["one"].clone()]);
            let judged = judge(state, point, &both).expect("judged");
            assert!(matches!(judged.outcome, Outcome::Open { .. }), "{:?}", judged.outcome);
            assert_eq!(judged.residual, vec![goals["one"].clone()]);
            conjunctions += 1;
        }
    });
    assert_eq!(conjunctions, 1);
}

/// [STATE-4] a join's bounds are computed once for the facts its inputs end
/// with: a fact added at or after the join leaves the derivation's work on
/// joins unchanged, and a fact added in one of its inputs computes them
/// again.
#[test]
fn an_add_after_a_join_does_not_recompute_it() {
    let mut seen = false;
    each_invariant(PICK, "pick", |form, state, point, invariant, goal| {
        if invariant != "below" {
            return;
        }
        state.facts(point).expect("facts");
        let before = state.join_work();
        assert!(before.theory.calls > 0, "{before:?}");
        state.add(point, Fact::Relation(goal.clone()));
        state.facts(point).expect("facts");
        assert_eq!(state.join_work(), before);
        let join = (0..form.blocks.len())
            .map(block_id)
            .find(|block| state.arm_sources(*block).len() >= 2)
            .expect("a join");
        let input = state.end(state.arm_sources(join)[0]);
        state.add(
            input,
            Fact::Selection {
                value: only_value(goal),
                selected: Selected::Integer(1),
            },
        );
        state.facts(point).expect("facts");
        assert!(state.join_work().theory.calls > before.theory.calls);
        seen = true;
    });
    assert!(seen);
}

/// The point of the local invariant `name` in `form`.
fn invariant_point(form: &IrFunction, name: &str) -> (Point, NodePath) {
    for (block, body) in form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) = instruction
                && proof.name == name
            {
                return (
                    Point {
                        block: block_id(block),
                        index,
                    },
                    proof.node_path.clone(),
                );
            }
        }
    }
    panic!("{name} is a local invariant of the form");
}

/// [STATE-4, DER-3] a join bounds a binding by v - E for an input whose
/// value E is affine over values at the fork and names x0: after `if flag {
/// let t = v + y; set v = t + 1; }` E is `x + y + 1` through two rows,
/// which no one fact of the input states over values at the fork, so no arm
/// form gives it; the join records `v - x - y <= 1`, the other input's `-y`
/// bounded by the requirement `y >= 1`, and the basis decides
/// `v - y <= x + 1` with no join probed.
/// The `+` rows' results are the stand-in's facts.
#[test]
fn a_join_bounds_a_binding_by_each_input_s_affine_value() {
    let items = "fn step(x: u64, y: u64, flag: Bool) -> r: u64 pure contract {\n  requires x <= 100_u64;\n  requires y >= 1_u64;\n  requires y <= 10_u64;\n} {\n  let v = x;\n  if flag {\n    let t = v + y;\n    set v = t + 1_u64;\n  }\n  invariant sum: v - y <= x + 1_u64;\n  return v;\n}\n";
    let (kept, records) = checked(items, "step");
    let mut state = kept.state().expect("the state forms");
    stand_in::walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept.form, "sum");
    let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
    assert!(basis(&mut state, point, Some(&goal)).expect("a basis"), "{:?}", state.facts(point));
}

/// [STATE-4, DER-3] a join bounds a measure the function reads of a
/// container its inputs leave at different values: after `swap` in one arm
/// `first.len` is `second`'s old length, each at most 3 by a branch, so the
/// join records `first.len <= 3` and the basis decides it with no join
/// probed. The branch conditions are the stand-in's facts.
#[test]
fn a_join_bounds_a_measure_its_inputs_change() {
    let items = "fn trade(flag: Bool) -> r: u64 pure {\n  let first = ring_new::<u64, 4>();\n  let second = ring_new::<u64, 4>();\n  let a = first.len;\n  let b = second.len;\n  if a <= 3_u64 {\n  } else {\n    return 0_u64;\n  }\n  if b <= 3_u64 {\n  } else {\n    return 0_u64;\n  }\n  if flag {\n    swap(first: &first, second: &second);\n  }\n  invariant small: first.len <= 3_u64;\n  return a;\n}\n";
    let (kept, records) = checked(items, "trade");
    let mut state = kept.state().expect("the state forms");
    stand_in::walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept.form, "small");
    let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
    assert!(basis(&mut state, point, Some(&goal)).expect("a basis"), "{:?}", state.facts(point));
    let join = the_join(&kept.form, &state);
    assert!(bounded_places(&mut state, join).expect("places").contains(&only_value(&goal)));
}

/// [STATE-4] a measure is a bounded place only where some input reads it,
/// a fact of a remaining input naming the value that input passes:
/// `first.len`, read only after the join, is a joined value and no place.
#[test]
fn a_measure_read_only_after_a_join_is_no_place_of_it() {
    let items = "fn trade(flag: Bool) -> r: u64 pure {\n  let first = ring_new::<u64, 4>();\n  let second = ring_new::<u64, 4>();\n  if flag {\n    swap(first: &first, second: &second);\n  }\n  invariant small: first.len <= 3_u64;\n  return 0_u64;\n}\n";
    let (kept, records) = checked(items, "trade");
    let mut state = kept.state().expect("the state forms");
    let (point, node) = invariant_point(&kept.form, "small");
    let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
    let length = only_value(&goal);
    assert!(matches!(state.node(length), Node::Select { .. }), "{:?}", state.node(length));
    let join = the_join(&kept.form, &state);
    assert!(!bounded_places(&mut state, join).expect("places").contains(&length));
}

/// The one join of `form`: the block two or more edges enter.
fn the_join(form: &IrFunction, state: &State<'_>) -> IrBlockId {
    let joins = (0..form.blocks.len())
        .map(block_id)
        .filter(|block| state.arm_sources(*block).len() >= 2)
        .collect::<Vec<_>>();
    assert_eq!(joins.len(), 1, "one join: {joins:?}");
    joins[0]
}

/// The values a comparison reads, in its terms' order.
fn values_of(goal: &Relation<ValueId>) -> Vec<ValueId> {
    let Relation::Atom(Atom::Compare(atom)) = goal else {
        panic!("one comparison: {goal:?}");
    };
    atom.terms().iter().map(|(value, _)| *value).collect()
}

/// `left <= right` over values and integers.
fn at_most(left: &Sum<ValueId>, right: &Sum<ValueId>) -> Relation<ValueId> {
    compare(left, Written::LessEqual, right).expect("within i128")
}

fn constant(value: i128) -> Sum<ValueId> {
    Sum::constant(Exact::from(value))
}

/// [STATE-4] an arm form is a comparison an input states over values that
/// all exist at the fork, taken as it is: the condition `m <= n` under which
/// one input passes `m` gives the form `m - n`, which the other input does
/// not bound, and no form over the joined `x`, so the basis does not decide
/// `x <= n`. Probing the join's choice proves it. The branch conditions are
/// the stand-in's facts.
#[test]
fn an_arm_form_is_over_fork_values_as_the_input_states_it() {
    let items = "fn chosen(m: u64, n: u64, flag: Bool) -> r: u64 pure {\n  let x = 0_u64;\n  if flag {\n    if m <= n {\n      set x = m;\n    } else {\n      return 0_u64;\n    }\n  } else {\n    set x = n;\n  }\n  invariant below: x <= n;\n  return x;\n}\n";
    let (kept, records) = checked(items, "chosen");
    let mut state = kept.state().expect("the state forms");
    stand_in::walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept.form, "below");
    let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
    assert!(!basis(&mut state, point, Some(&goal)).expect("a basis"), "{:?}", state.facts(point));
    assert_eq!(judge(&mut state, point, &goal).expect("judged").outcome, Outcome::Proved);
}

/// [STATE-2, STATE-4] an integer selection states that its scrutinee equals
/// the arm's literal, a comparison of each input: the arms `3` and `4` give
/// the join `t <= 4` and `t >= 3`, which the basis reads.
#[test]
fn an_integer_selection_is_an_arm_form() {
    let items = "fn chosen(t: u64) -> r: u64 pure {\n  let x = 0_u64;\n  match t {\n    3_u64 => {\n      set x = 1_u64;\n    }\n    4_u64 => {\n      set x = 2_u64;\n    }\n    else => {\n      return 0_u64;\n    }\n  }\n  invariant top: t <= 4_u64;\n  return x;\n}\n";
    let (kept, records) = checked(items, "chosen");
    let mut state = kept.state().expect("the state forms");
    let (point, node) = invariant_point(&kept.form, "top");
    let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
    assert!(basis(&mut state, point, Some(&goal)).expect("a basis"), "{:?}", state.facts(point));
}

const SPREAD: &str = "fn spread(n: u64, m: u64) -> r: u64 pure {\n  let x = if m < 10_u64 {\n    give n;\n  } else {\n    give 2_u64;\n  }\n  invariant first: x <= n;\n  invariant second: m <= n;\n  return x;\n}\n";

/// [STATE-4, DER-1, DER-2] a join leaves out an input contradictory to the
/// derivation, and only such an input, the facts each input ends with given
/// here. With one input stating `m <= 3` and `m >= 5` and the other `n <= 4`,
/// the first is left out, and `n <= 4`, a comparison over fork values that
/// the remaining input states and the left-out one does not, is recorded as
/// a bound. With an exclusion of 4097 members beside the first input's
/// facts, its problem is over the atoms' ceiling and not contradictory, so
/// it remains, and the `n` it passes, bounded by no fact of it, leaves
/// `n <= 4` unrecorded.
#[test]
fn a_join_leaves_out_an_input_only_where_the_derivation_finds_it_contradictory() {
    let mut first = Vec::new();
    let mut checked_join = false;
    each_invariant(SPREAD, "spread", |form, state, _, invariant, goal| {
        if invariant == "first" {
            first = values_of(goal);
            return;
        }
        let second = values_of(goal);
        let n = *first.iter().find(|value| second.contains(value)).expect("n in both");
        let x = *first.iter().find(|value| **value != n).expect("x");
        let m = *second.iter().find(|value| **value != n).expect("m");
        let join = the_join(form, state);
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let then = arms.iter().position(|arm| *arm == n).expect("one input passes n");
        let contradiction = vec![
            Fact::Relation(at_most(&Sum::term(m), &constant(3))),
            Fact::Relation(at_most(&constant(5), &Sum::term(m))),
        ];
        let mut over = contradiction.clone();
        over.push(Fact::Selection {
            value: m,
            selected: Selected::Other((100..100 + 4097).collect()),
        });
        let four = at_most(&Sum::term(n), &constant(4));
        let records_four = |state: &mut State<'_>, left: Vec<Fact>| {
            let mut inputs = vec![vec![Fact::Relation(four.clone())]; 2];
            inputs[then] = left;
            let (recorded, _) = bounds(state, join, &inputs).expect("bounds");
            recorded
                .iter()
                .any(|fact| matches!(fact, Fact::Bound { relation, .. } if *relation == four))
        };
        assert!(records_four(state, contradiction), "the contradictory input is left out");
        assert!(!records_four(state, over), "the input over a ceiling remains");
        checked_join = true;
    });
    assert!(checked_join);
}

const GAP: &str = "fn gap(x: u64, y: u64, z: u64) -> r: u64 pure {\n  invariant ox: x <= 100_u64;\n  invariant oy: y <= 100_u64;\n  invariant oz: z <= 7_u64;\n  invariant close: x <= y + 2_u64;\n  return x;\n}\n";

/// Runs `run` at the point of `gap`'s invariant `close`, `x <= y + 2`, with
/// the values x, y and z and the facts `x - y <= 3` and `x - y != 3` added
/// there, beside `beside`'s fact over z.
fn at_the_gap(beside: impl Fn(ValueId) -> Fact, run: impl Fn(&mut State<'_>, Point, &Relation<ValueId>)) {
    let mut values = BTreeMap::new();
    let mut ran = false;
    each_invariant(GAP, "gap", |_, state, point, invariant, goal| {
        if invariant != "close" {
            values.insert(invariant.to_owned(), only_value(goal));
            return;
        }
        let (x, y, z) = (values["ox"], values["oy"], values["oz"]);
        let mut difference = Sum::term(x);
        difference.add_term(y, &Exact::from(-1_i128));
        state.add(point, Fact::Relation(at_most(&difference, &constant(3))));
        let apart = compare(&difference, Written::NotEqual, &constant(3)).expect("within i128");
        state.add(point, Fact::Relation(apart));
        state.add(point, beside(z));
        run(state, point, goal);
        ran = true;
    });
    assert!(ran);
}

/// [DER-1, DER-3] the shortcut decides the part of a problem connected to
/// its goal by the derivation's own decision, splits included, and answers
/// no question of the basis. With `x - y <= 3` and `x - y != 3`, and
/// `z <= 7` on a value nothing connects to them, `x <= y + 2` is proved
/// with the shortcut on, by the shortcut, and with it off, by the search;
/// the basis, which splits no disequality, does not decide it.
#[test]
fn the_shortcut_proves_with_a_split_what_the_search_proves_and_the_basis_does_not() {
    let seven = |z| Fact::Relation(at_most(&Sum::term(z), &constant(7)));
    at_the_gap(seven, |state, point, goal| {
        let on = judge(state, point, goal).expect("judged");
        assert_eq!((on.outcome, on.work.shortcut), (Outcome::Proved, 1));
        let off = judge_with(state, point, &[], goal, Shortcuts::Off).expect("judged");
        assert_eq!((off.outcome, off.work.shortcut), (Outcome::Proved, 0));
        assert!(!basis(state, point, Some(goal)).expect("a basis"));
    });
}

/// [DER-2] an obligation whose problem is over a ceiling has that outcome
/// with the shortcut on and off, even where the literals connected to its
/// goal prove it: with an exclusion of 4097 members on z beside the facts
/// that prove `x <= y + 2`, both settings answer over the atoms' ceiling.
#[test]
fn a_problem_over_a_ceiling_is_over_it_with_the_shortcut_on_and_off() {
    let wide = |z| Fact::Selection {
        value: z,
        selected: Selected::Other((100..100 + 4097).collect()),
    };
    at_the_gap(wide, |state, point, goal| {
        for shortcuts in [Shortcuts::On, Shortcuts::Off] {
            let judged = judge_with(state, point, &[], goal, shortcuts).expect("judged");
            assert_eq!(judged.outcome, Outcome::OverCeiling(Ceiling::Atoms), "{shortcuts:?}");
        }
    });
}

/// Runs `run` at the point of `gap`'s invariant `close`, `x <= y + 2`, with
/// the facts `facts` gives over the values x, y and z added there.
fn at_close(facts: impl Fn(ValueId, ValueId, ValueId) -> Vec<Fact>, run: impl Fn(&mut State<'_>, Point, &Relation<ValueId>)) {
    let mut values = BTreeMap::new();
    let mut ran = false;
    each_invariant(GAP, "gap", |_, state, point, invariant, goal| {
        if invariant != "close" {
            values.insert(invariant.to_owned(), only_value(goal));
            return;
        }
        for fact in facts(values["ox"], values["oy"], values["oz"]) {
            state.add(point, fact);
        }
        run(state, point, goal);
        ran = true;
    });
    assert!(ran);
}

/// The facts a case adds at `close`, over the values x, y and z.
type FactsAtClose = dyn Fn(ValueId, ValueId, ValueId) -> Vec<Fact>;

/// `x - y` over the values x and y.
fn difference(x: ValueId, y: ValueId) -> Sum<ValueId> {
    let mut difference = Sum::term(x);
    difference.add_term(y, &Exact::from(-1_i128));
    difference
}

/// [DER-1] an obligation is proved where the problem with its goal's
/// negation is contradictory, refuted where the problem with its goal is,
/// and otherwise open; the shortcut answers only proved, so with it on and
/// off an obligation has one outcome and one residual. At `close`,
/// `x <= y + 2`: with the fact `x - y <= 1 || x - y == 2`, a choice whose
/// two cases the search refutes and the part, holding no choice, leaves out,
/// the search proves it after the shortcut's part is not refuted; with
/// `x - y >= 5` it is refuted; with no fact it is open. The goals `true`
/// and `false` are proved and refuted.
#[test]
fn an_obligation_has_one_outcome_with_the_shortcut_on_and_off() {
    let either = |x: ValueId, y: ValueId, _: ValueId| {
        let low = at_most(&difference(x, y), &constant(1));
        let two = compare(&difference(x, y), Written::Equal, &constant(2)).expect("within i128");
        vec![Fact::Relation(Relation::Or(vec![low, two]))]
    };
    let far = |x: ValueId, y: ValueId, _: ValueId| vec![Fact::Relation(at_most(&constant(5), &difference(x, y)))];
    let nothing = |_: ValueId, _: ValueId, _: ValueId| Vec::new();
    let cases: [(&str, &FactsAtClose); 3] = [("either", &either), ("far", &far), ("nothing", &nothing)];
    for (name, facts) in cases {
        let expected = |outcome: &Outcome| match name {
            "either" => *outcome == Outcome::Proved,
            "far" => *outcome == Outcome::Refuted,
            _ => matches!(outcome, Outcome::Open { .. }),
        };
        at_close(facts, |state, point, goal| {
            let on = judge(state, point, goal).expect("judged");
            let off = judge_with(state, point, &[], goal, Shortcuts::Off).expect("judged");
            assert!(expected(&off.outcome), "{name}: {:?}", off.outcome);
            assert_eq!((&on.outcome, &on.residual), (&off.outcome, &off.residual), "{name}");
            assert_eq!(on.work.shortcut, 0, "{name}: the shortcut proves only what it answers");
            for (fixed, outcome) in [(Relation::True, Outcome::Proved), (Relation::False, Outcome::Refuted)] {
                for shortcuts in [Shortcuts::On, Shortcuts::Off] {
                    let judged = judge_with(state, point, &[], &fixed, shortcuts).expect("judged");
                    assert_eq!(judged.outcome, outcome, "{name}: {fixed:?} with {shortcuts:?}");
                }
            }
        });
    }
}
