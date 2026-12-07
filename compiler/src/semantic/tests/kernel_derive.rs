//! [DER-1, DER-3, OP-18, STATE-4] the one derivation over the new checker's
//! state: each local invariant of a fixture, as the new formation forms it,
//! judged at its point, with the facts the state holds there, the type
//! ranges of its values, the definitions of its literals, and the bounds
//! each join records.
//!
//! Each fixture is checked by the ordinary checker, which stays the
//! acceptance path; a recording keeps the function's analysis-phase form and
//! the relations the new formation formed, and the test asks the state.

mod probes;
mod stand_in;

use std::collections::BTreeMap;

use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrConstant, IrFunction, IrInstruction, IrOperation, IrProof};
use crate::semantic::kernel::derive::number::Num;
use crate::semantic::kernel::derive::{Outcome, basis, interval, judge};
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations, Site};
use crate::semantic::kernel::relation::{Atom, Formed, Linear, Read, Relation};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::ValueId;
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
/// type or integer are values of their own.
#[test]
fn a_literal_is_the_integer_it_writes() {
    let items = "fn lit() -> r: u64 pure {\n  let a = 5_u64;\n  let b = 5_u64;\n  let c = 5_u8;\n  let d = 0_u8;\n  invariant five: a == 5_u64;\n  invariant same: a == b;\n  return a;\n}\n";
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
