//! [DER-1, DER-3, OP-18, STATE-4] the one derivation over the checker's state: each local invariant
//! of a fixture, as the formation forms it, judged at its point, with the facts the state holds
//! there, the type ranges of its values, the definitions of its literals, and the bounds each join
//! records.
//!
//! Each fixture is checked by the ordinary checker; a recording keeps the function's analysis-phase
//! form and the relations the formation formed, and the test asks the state.

mod adversarial;
mod combinations;
mod executed_exits;
mod held_values;
mod invariants;
mod join_choices;
mod joined_values;
mod left_out;
mod listed_reads;
mod measure_joins;
mod merged_facts;
mod nested_exits;
mod probes;
mod random_joins;
mod read_arms;
mod read_exchanges;
mod read_growth;
mod read_values;
mod reads;
pub(crate) mod redundancy;
mod reference_lengths;
mod search_growth;
mod shared_facts;
mod stopped_joins;
mod truth_tables;
mod truths;
mod window_measures;

use std::collections::BTreeMap;

use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrConstant, IrFunction, IrInstruction, IrOperation, IrProof,
};
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::derive::join::{Joined, bounded_places, bounds, contradictory_inputs};
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, interval, judge, judge_with};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::relation::recording::{FormationRecord, Recording as Relations};
use crate::semantic::kernel::relation::{
    Atom, CompareOp, Formed, Linear, Read, Relation, Sum, Written, compare,
};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::recording::{KeptForm, Recording};
use crate::semantic::kernel::state::values::{Node, Step, ValueId};
use crate::semantic::kernel::state::{Point, State, Trial};
use crate::semantic::model::CheckedType;

use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The analysis-phase form of the function `name` of `items`, and every
/// relation the formation formed in checking them.
fn checked(items: &str, name: &str) -> (KeptForm, Vec<FormationRecord>) {
    let source = format!("{items}{MAIN}");
    let states = Recording::keeping(&[name]);
    let relations = Relations::start();
    let outcome = with_semantics(source.as_bytes(), |outcome| format!("{outcome:?}"));
    let records = relations.finish();
    let (_, kept) = states.finish();
    let kept = kept
        .into_iter()
        .find(|form| form.function.name == name)
        .unwrap_or_else(|| {
            panic!(
                "{name} builds an analysis phase: {}\n{items}",
                outcome.chars().take(2000).collect::<String>()
            )
        });
    (kept, records)
}

/// The plain relation the formation last formed at `site` at a node at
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
        panic!(
            "{} forms a plain relation: {:?}",
            record.spelling, record.new
        );
    };
    relation
}

/// A relation over the values its reads name at `point`.
fn over_values(
    state: &mut State<'_>,
    point: Point,
    relation: &Relation<Read>,
) -> Relation<ValueId> {
    relation.map_keys(&mut |read| {
        Linear::term(
            state
                .value_of(point, read)
                .expect("a read")
                .unwrap_or_else(|| panic!("the state names {read:?}")),
        )
    })
}

/// What the join at `join` records, given the facts each of its inputs ends
/// with, those inputs the basis finds contradictory left out.
fn joined(state: &mut State<'_>, join: IrBlockId, inputs: &[Vec<Fact>]) -> Joined {
    let inputs = inputs
        .iter()
        .map(|facts| facts.iter().cloned().collect())
        .collect::<Vec<_>>();
    let (contradictory, _) =
        contradictory_inputs(state, join, &inputs).expect("the inputs are judged");
    bounds(state, join, &inputs, &contradictory).expect("bounds")
}

fn block_id(block: usize) -> IrBlockId {
    IrBlockId(u32::try_from(block).expect("a block id"))
}

#[test]
fn the_first_concurrent_program_refutes_a_zero_trip_loop() {
    use crate::ir::{IrRegionId, IrRegionKind};
    use crate::semantic::kernel::state::loops::Iterations;

    let first = include_str!("../../../../tests/programs/bound_context_block_end.wf");
    let empty = first.replacen("0_u64..1_u64", "0_u64..0_u64", 1);
    for (source, expected) in [(first, Outcome::Refuted), (empty.as_str(), Outcome::Proved)] {
        let recording = Recording::keeping(&["main"]);
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, super::SemanticOutcome::Complete(_)),
                "{outcome:?}"
            );
        });
        let (_, forms) = recording.finish();
        let [form] = forms.as_slice() else {
            panic!("one analysis form for main");
        };
        let mut regions =
            form.form
                .analysis
                .regions
                .iter()
                .enumerate()
                .filter_map(|(index, region)| {
                    matches!(region.kind, IrRegionKind::CountedLoop(_)).then_some(index)
                });
        let region =
            IrRegionId::from_index(regions.next().expect("a counted loop")).expect("its region id");
        assert!(regions.next().is_none(), "one counted loop in main");

        let mut state = form.state().expect("main's state forms");
        let Iterations::Counted(counted) = state.counted_loop(region).expect("the loop forms")
        else {
            panic!("the loop has a backedge");
        };
        // Only the first test sees the lower endpoint as the binder. The
        // same source exit is reachable after the loop body has run.
        let zero_trips = compare(
            &Sum::term(counted.lower),
            Written::GreaterEqual,
            &Sum::term(counted.upper),
        );
        let result =
            judge(&mut state, counted.entry, &zero_trips).expect("the comparison is judged");
        assert_eq!(result.outcome, expected);
    }
}

#[test]
fn the_first_concurrent_program_has_its_guard_at_atomic_body_entry() {
    use crate::semantic::kernel::{truth, wait_restoration::prepared_state};

    let source = include_bytes!("../../../../tests/programs/bound_context_block_end.wf");
    let recording = Recording::keeping(&["wait_until_set"]);
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, super::SemanticOutcome::Complete(_)),
            "{outcome:?}"
        );
    });
    let (_, forms) = recording.finish();
    let [kept] = forms.as_slice() else {
        panic!("one analysis form for the waiting context");
    };
    let (before, guard) = kept
        .form
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block, body)| {
            body.instructions
                .iter()
                .enumerate()
                .find_map(|(index, instruction)| {
                    let IrInstruction::Analysis(IrAnalysisInstruction::Await { guard }) =
                        instruction
                    else {
                        return None;
                    };
                    Some((Point::at(block, index).expect("the guard's point"), *guard))
                })
        })
        .expect("the program has an atomic guard");
    let mut state = prepared_state(kept).expect("the state and facts form");
    let guard = state.class(guard).expect("the guard has a value");
    let facts = truth::facts(&mut state, guard, true).expect("the guard forms a relation");
    let [Fact::Relation(condition)] = facts.as_slice() else {
        panic!("one condition for the guard: {facts:?}");
    };
    let after = Point {
        index: before.index + 1,
        ..before
    };
    assert_ne!(
        judge(&mut state, before, condition)
            .expect("entry query")
            .outcome,
        Outcome::Proved
    );
    assert_eq!(
        judge(&mut state, after, condition)
            .expect("body query")
            .outcome,
        Outcome::Proved
    );
}

#[test]
fn wait_restoration_reads_the_checked_bound_join_locations() {
    use crate::lowering::{WaitSite, WaitSiteKind, wait_sites};

    let source = include_str!("../../../../tests/programs/bound_context_block_end.wf").replace(
        "    atomic value = &cell {",
        "    let retained = shared_share::<u64>(shared: &cell);\n    atomic value = &cell {",
    );
    let early = source.replace(
        "    atomic value = &cell {",
        "    let observed = pending;\n    atomic value = &cell {",
    );
    let leaving = source.replace(
        "      set value^ = 1_u64;\n    }",
        "      set value^ = 1_u64;\n    }\n    break @once;",
    );
    let unreachable = source.replace(
        "      set value^ = 1_u64;\n    }",
        "      set value^ = 1_u64;\n    }\n    loop @forever {\n    }",
    );
    for (source, before) in [
        (source.as_str(), Some(None)),
        (early.as_str(), Some(Some(2))),
        (leaving.as_str(), Some(Some(3))),
        (unreachable.as_str(), None),
    ] {
        let recording = Recording::keeping(&["main"]);
        with_semantics(source.as_bytes(), |outcome| {
            assert!(
                matches!(outcome, super::SemanticOutcome::Complete(_)),
                "{outcome:?}"
            );
        });
        let (_, forms) = recording.finish();
        let [kept] = forms.as_slice() else {
            panic!("one analysis form for main")
        };
        let sites =
            wait_sites(&kept.form, &kept.function).expect("the checked join plan has locations");
        let joined = |kind| {
            sites
                .iter()
                .copied()
                .find(|site: &WaitSite| site.kind == kind)
                .expect("one site of this kind")
        };
        let start = joined(WaitSiteKind::Start { bound: true });
        let plan = &kept.function.waiting.context_awaits[0];
        assert_eq!(plan.before, before.flatten());
        let Some(statement) = before else {
            assert!(
                !sites
                    .iter()
                    .any(|site| site.kind == WaitSiteKind::JoinBound)
            );
            continue;
        };
        let join = joined(WaitSiteKind::JoinBound);
        let exit = sites
            .iter()
            .find(|site| matches!(site.kind, WaitSiteKind::AtomicExit { .. }))
            .expect("an atomic exit");
        assert_eq!(start.region, join.region);
        assert_eq!(join.block, exit.block);
        // [WAIT-3] The join is this start's own delivery. Its instructions
        // carry the starting statement's region, and the first instruction
        // after them is the one the plan joins before.
        let launch = &kept.form.blocks[start.block.index()].instructions[start.index];
        let body = &kept.form.blocks[join.block.index()];
        assert!(
            matches!((launch, body.instructions.get(join.index)), (
            IrInstruction::Analysis(IrAnalysisInstruction::ContextStart { start: launched, .. }),
            Some(IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { start: awaited, .. })),
        ) if launched == awaited),
            "the join site is the start's delivery"
        );
        let after = (join.index..body.instructions.len())
            .find(|&index| body.origins[index].statement != join.region)
            .expect("an instruction follows the delivery");
        if statement == Some(2) {
            let read = body
                .instructions
                .iter()
                .zip(&body.origins)
                .position(|(instruction, origin)| {
                    matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Read { .. })
                    ) && kept.names.nodes[origin.node.index()].as_deref() == Some("pending")
                })
                .expect("the first use reads pending");
            assert_eq!(after, read, "join before the first read of pending");
        } else {
            assert_eq!(join.index, exit.index);
            assert!(matches!(
                body.instructions.get(after),
                Some(IrInstruction::Analysis(
                    IrAnalysisInstruction::Release { .. }
                ))
            ));
        }
    }
}

/// Runs `run` on the state of the function `name` of `items`, once for each
/// of its local invariants, with the invariant's point, name and relation
/// over the state's values.
fn each_invariant(
    items: &str,
    name: &str,
    run: impl FnMut(&IrFunction, &mut State<'_>, Point, &str, &Relation<ValueId>),
) {
    let (kept, records) = checked(items, name);
    let mut state = kept.state().expect("the state forms");
    each_invariant_of(&kept, &records, &mut state, run);
}

/// [`each_invariant`] on a state already formed of `kept`.
fn each_invariant_of(
    kept: &KeptForm,
    records: &[FormationRecord],
    state: &mut State<'_>,
    mut run: impl FnMut(&IrFunction, &mut State<'_>, Point, &str, &Relation<ValueId>),
) {
    let mut posed = 0;
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) =
                instruction
            else {
                continue;
            };
            let point = Point {
                block: block_id(block),
                index,
            };
            let goal = over_values(
                state,
                point,
                formed(records, Site::LocalInvariant, &proof.node_path),
            );
            run(&kept.form, state, point, &proof.name, &goal);
            posed += 1;
        }
    }
    assert!(posed > 0, "{} has a local invariant", kept.form.name);
}

/// The outcome of each local invariant of `name`, by name.
fn outcomes(items: &str, name: &str) -> BTreeMap<String, Outcome> {
    let mut found = BTreeMap::new();
    each_invariant(items, name, |_, state, point, invariant, goal| {
        found.insert(
            invariant.to_owned(),
            judge(state, point, goal).expect("judged").outcome,
        );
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
                    classes
                        .entry((format!("{ty:?}"), *bits))
                        .or_default()
                        .push(class);
                }
            }
        }
        let distinct = classes
            .values()
            .map(|values| {
                assert!(
                    values.windows(2).all(|pair| pair[0] == pair[1]),
                    "{classes:?}"
                );
                values[0]
            })
            .collect::<Vec<_>>();
        let mut unique = distinct.clone();
        unique.sort();
        unique.dedup();
        assert_eq!(unique.len(), distinct.len(), "{classes:?}");
        assert!(
            classes.len() >= 3,
            "5_u64, 5_u8 and 0_u8 are written: {classes:?}"
        );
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
        assert_eq!(
            judge(state, point, goal).expect("judged").outcome,
            Outcome::Proved
        );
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
    assert!(
        matches!(outcomes["one"], Outcome::Open { .. }),
        "{outcomes:?}"
    );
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
            assert_eq!(
                judged.residual,
                vec![goal.clone()],
                "{invariant}: {:?}",
                judged.outcome
            );
        }
        if invariant == "three" {
            let both = Relation::And(vec![goals["above"].clone(), goals["one"].clone()]);
            let judged = judge(state, point, &both).expect("judged");
            assert!(
                matches!(judged.outcome, Outcome::Open { .. }),
                "{:?}",
                judged.outcome
            );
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

/// The point where the local invariant `name` of `kept` is owed, its
/// record's [REL-3], with its node: the state there holds the invariant only
/// where earlier facts give it, the walk publishing it from the next point
/// on once derived.
fn invariant_point(kept: &KeptForm, name: &str) -> (Point, NodePath) {
    for (block, body) in kept.form.blocks.iter().enumerate() {
        for instruction in &body.instructions {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) =
                instruction
            else {
                continue;
            };
            if proof.name != name {
                continue;
            }
            let owed = body.instructions.iter().position(|instruction| {
                matches!(
                    instruction,
                    IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record }))
                        if kept.function.obligations.get(*record as usize).is_some_and(|record| record.site == proof.node_path)
                )
            });
            let index = owed.unwrap_or_else(|| panic!("{name}'s record is owed in its block"));
            return (
                Point {
                    block: block_id(block),
                    index,
                },
                proof.node_path.clone(),
            );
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
/// The `+` rows' results are the operation table's facts.
#[test]
fn a_join_bounds_a_binding_by_each_input_s_affine_value() {
    let items = "fn step(x: u64, y: u64, flag: Bool) -> r: u64 pure contract {\n  requires x <= 100_u64;\n  requires y >= 1_u64;\n  requires y <= 10_u64;\n} {\n  let v = x;\n  if flag {\n    let t = v + y;\n    set v = t + 1_u64;\n  }\n  invariant sum: v - y <= x + 1_u64;\n  return v;\n}\n";
    let (kept, records) = checked(items, "step");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "sum");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    assert!(
        basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{:?}",
        state.facts(point)
    );
}

/// [STATE-4] the range of a type gives a join no form: each arm sets a `u8` to
/// a result that is at most the old value, and at most 5 or 7. As a state
/// form, `x <= 255` would have the margin 0 and stand in place of the interval
/// form; the join records `x <= 7`, which the basis decides with no join
/// probed, and not `x <= 6`.
#[test]
fn the_range_of_a_type_gives_a_join_no_form() {
    for (bound, decided) in [(7, true), (6, false)] {
        let items = format!(
            "fn five(v: u8) -> r: u8 pure contract {{\n  ensures r <= v;\n  ensures r <= 5_u8;\n}} {{\n  if v <= 5_u8 {{\n    return v;\n  }}\n  return 5_u8;\n}}\n\nfn seven(v: u8) -> r: u8 pure contract {{\n  ensures r <= v;\n  ensures r <= 7_u8;\n}} {{\n  if v <= 7_u8 {{\n    return v;\n  }}\n  return 7_u8;\n}}\n\nfn chosen(given: u8, flag: Bool) -> r: u8 pure {{\n  let x = given;\n  if flag {{\n    let low = five(v: x);\n    set x = low;\n  }} else {{\n    let high = seven(v: x);\n    set x = high;\n  }}\n  invariant small: x <= {bound}_u8;\n  return x;\n}}\n"
        );
        let (kept, records) = checked(&items, "chosen");
        let mut state = kept.state().expect("the state forms");
        invariants::walk(&kept, &mut state, Shortcuts::On);
        let (point, node) = invariant_point(&kept, "small");
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
        assert_eq!(
            basis(&mut state, point, Some(&goal)).expect("a basis"),
            decided,
            "{:?}",
            state.facts(point)
        );
    }
}

/// [STATE-4, DER-3] a join bounds a measure the function reads of a
/// container its inputs leave at different values: after `swap` in one arm
/// `first.len` is `second`'s old length, each at most 3 by a branch, so the
/// join records `first.len <= 3` and the basis decides it with no join
/// probed. The branch conditions are the fact sources'.
#[test]
fn a_join_bounds_a_measure_its_inputs_change() {
    let items = "fn trade(flag: Bool) -> r: u64 pure {\n  let first = ring_new::<u64, 4>();\n  let second = ring_new::<u64, 4>();\n  let a = first.len;\n  let b = second.len;\n  if a <= 3_u64 {\n  } else {\n    return 0_u64;\n  }\n  if b <= 3_u64 {\n  } else {\n    return 0_u64;\n  }\n  if flag {\n    swap(first: &first, second: &second);\n  }\n  invariant small: first.len <= 3_u64;\n  return a;\n}\n";
    let (kept, records) = checked(items, "trade");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "small");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    assert!(
        basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{:?}",
        state.facts(point)
    );
    let join = the_join(&kept.form, &state);
    assert!(
        bounded_places(&mut state, join)
            .expect("places")
            .contains(&only_value(&goal))
    );
}

/// [STATE-4, DER-3] a measure of what a reference names is a place of the
/// join too: each arm grows the box's window, to 8 or to 16, so the join
/// records `cell^.inner.cap >= 8` and the basis decides it with no join
/// probed, and does not decide a bound one arm misses.
#[test]
fn a_join_bounds_a_measure_of_a_part_its_inputs_change() {
    for (least, decided) in [(8, true), (9, false)] {
        let items = format!(
            "fn grown(cell: &Box<Slots<u64>>, given: Bool) -> r: unit writes(cell) contract {{\n  requires cell^.inner.cap <= 8_u64;\n}} {{\n  if given {{\n    grow(cell: cell, capacity: 8_u64);\n  }} else {{\n    grow(cell: cell, capacity: 16_u64);\n  }}\n  invariant room: cell^.inner.cap >= {least}_u64;\n  return unit;\n}}\n"
        );
        let (kept, records) = checked(&items, "grown");
        let mut state = kept.state().expect("the state forms");
        invariants::walk(&kept, &mut state, Shortcuts::On);
        let (point, node) = invariant_point(&kept, "room");
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
        assert_eq!(
            basis(&mut state, point, Some(&goal)).expect("a basis"),
            decided,
            "{least}: {:?}",
            state.facts(point)
        );
        let join = the_join(&kept.form, &state);
        assert!(
            bounded_places(&mut state, join)
                .expect("places")
                .contains(&only_value(&goal))
        );
    }
}

/// [STATE-4, DER-1] a join's bound is strict where an input's facts exclude
/// its end value: one input passes x, at least 4 and not 4, and the other 5,
/// so the join records `y >= 5`; without the disequality it records 4.
#[test]
fn a_join_s_bound_is_strict_where_its_end_value_is_excluded() {
    for (excluded, decided) in [("  requires x != 4_u64;\n", true), ("", false)] {
        let items = format!(
            "fn pick(x: u64, given: Bool) -> r: u64 pure contract {{\n  requires x >= 4_u64;\n{excluded}}} {{\n  let y = 5_u64;\n  if given {{\n    set y = x;\n  }}\n  invariant above: y >= 5_u64;\n  return y;\n}}\n"
        );
        let (kept, records) = checked(&items, "pick");
        let mut state = kept.state().expect("the state forms");
        invariants::walk(&kept, &mut state, Shortcuts::On);
        let (point, node) = invariant_point(&kept, "above");
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
        assert_eq!(
            basis(&mut state, point, Some(&goal)).expect("a basis"),
            decided,
            "{excluded:?}: {:?}",
            state.facts(point)
        );
    }
}

/// [STATE-4] a measure is a bounded place only where some input reads it,
/// a fact of a remaining input naming the value that input passes:
/// `first.len`, read only after the join, is a joined value and no place.
#[test]
fn a_measure_read_only_after_a_join_is_no_place_of_it() {
    let items = "fn trade(flag: Bool) -> r: u64 pure {\n  let first = ring_new::<u64, 4>();\n  let second = ring_new::<u64, 4>();\n  if flag {\n    swap(first: &first, second: &second);\n  }\n  invariant small: first.len <= 3_u64;\n  return 0_u64;\n}\n";
    let (kept, records) = checked(items, "trade");
    let mut state = kept.state().expect("the state forms");
    let (point, node) = invariant_point(&kept, "small");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    let length = only_value(&goal);
    assert!(
        matches!(state.node(length), Node::Select { .. }),
        "{:?}",
        state.node(length)
    );
    let join = the_join(&kept.form, &state);
    assert!(
        !bounded_places(&mut state, join)
            .expect("places")
            .contains(&length)
    );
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
    compare(left, Written::LessEqual, right)
}

fn constant(value: i128) -> Sum<ValueId> {
    Sum::constant(Num::from(value))
}

/// [STATE-4] an arm form is a comparison an input states over values that
/// all exist at the fork, taken as it is: the condition `m <= n` under which
/// one input passes `m` gives the form `m - n`, which the other input does
/// not bound, and no form over the joined `x`, so the basis does not decide
/// `x <= n`. Probing the join's choice proves it. The branch conditions are
/// the fact sources'.
#[test]
fn an_arm_form_is_over_fork_values_as_the_input_states_it() {
    let items = "fn chosen(m: u64, n: u64, flag: Bool) -> r: u64 pure {\n  let x = 0_u64;\n  if flag {\n    if m <= n {\n      set x = m;\n    } else {\n      return 0_u64;\n    }\n  } else {\n    set x = n;\n  }\n  invariant below: x <= n;\n  return x;\n}\n";
    let (kept, records) = checked(items, "chosen");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "below");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    assert!(
        !basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{:?}",
        state.facts(point)
    );
    assert_eq!(
        judge(&mut state, point, &goal).expect("judged").outcome,
        Outcome::Proved
    );
}

/// [STATE-2, STATE-4] a measure a relation reads is at most the one beside it
/// as one a statement reads is: with the length of a window read in one arm,
/// by an invariant alone or by a statement, the join has the arm form
/// `len - cap`, and with none read there it has not.
#[test]
fn a_relation_s_read_of_a_measure_gives_an_arm_form() {
    for (read, recorded) in [
        ("invariant seen: 0_u64 <= a^.len;", true),
        ("let seen = a^.len;", true),
        ("set x = 2_u64;", false),
    ] {
        let effects = if read.starts_with("let") {
            "reads(a.len)"
        } else {
            "pure"
        };
        let items = format!(
            "fn chosen(a: &Slots<u64>, flag: Bool) -> r: u64 {effects} {{\n  let x = 0_u64;\n  if flag {{\n    {read}\n  }} else {{\n    set x = 1_u64;\n  }}\n  invariant below: a^.len <= a^.cap;\n  return x;\n}}\n"
        );
        let (kept, records) = checked(&items, "chosen");
        let mut state = kept.state().expect("the state forms");
        invariants::walk(&kept, &mut state, Shortcuts::On);
        let (point, node) = invariant_point(&kept, "below");
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
        let Relation::Atom(Atom::Compare(atom)) = &goal else {
            panic!("one comparison: {goal:?}");
        };
        let terms = atom
            .terms()
            .iter()
            .map(|(value, coefficient)| (*value, if coefficient.is_positive() { 1 } else { -1 }))
            .collect::<Vec<_>>();
        let join = the_join(&kept.form, &state);
        let facts = state
            .facts(Point {
                block: join,
                index: 0,
            })
            .expect("facts");
        assert_eq!(
            facts.iter().any(|fact| states(fact, &terms, 0)),
            recorded,
            "{read}: {facts:?}"
        );
    }
}

/// [STATE-2, STATE-4] an integer selection states that its scrutinee equals
/// the arm's literal, a comparison of each input: the arms `3` and `4` give
/// the join `t <= 4` and `t >= 3`, which the basis reads.
#[test]
fn an_integer_selection_is_an_arm_form() {
    let items = "fn chosen(t: u64) -> r: u64 pure {\n  let x = 0_u64;\n  match t {\n    3_u64 => {\n      set x = 1_u64;\n    }\n    4_u64 => {\n      set x = 2_u64;\n    }\n    else => {\n      return 0_u64;\n    }\n  }\n  invariant top: t <= 4_u64;\n  return x;\n}\n";
    let (kept, records) = checked(items, "chosen");
    let mut state = kept.state().expect("the state forms");
    let (point, node) = invariant_point(&kept, "top");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    assert!(
        basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{:?}",
        state.facts(point)
    );
}

const SPREAD: &str = "fn spread(n: u64, m: u64) -> r: u64 pure {\n  let x = if m < 10_u64 {\n    give n;\n  } else {\n    give 2_u64;\n  }\n  invariant first: x <= n;\n  invariant second: m <= n;\n  return x;\n}\n";

/// Whether `fact` is a bound a join records stating `terms + constant <=
/// 0`, its terms in any order.
fn states(fact: &Fact, terms: &[(ValueId, i128)], constant: i128) -> bool {
    let Fact::Bound {
        relation: Relation::Atom(Atom::Compare(atom)),
    } = fact
    else {
        return false;
    };
    let mut held = atom.terms().to_vec();
    held.sort_unstable_by_key(|(value, _)| *value);
    let mut wanted = terms
        .iter()
        .map(|(value, c)| (*value, Num::from(*c)))
        .collect::<Vec<_>>();
    wanted.sort_unstable_by_key(|(value, _)| *value);
    held == wanted && *atom.constant() == Num::from(constant) && atom.op() == CompareOp::Le
}

/// [STATE-4, DER-3] a join leaves out an input only where the basis finds
/// its facts contradictory, the facts each input ends with given here. With
/// one input stating `m <= 3` and `m >= 5`, which the theory step refutes,
/// and the other `n <= 4`, the first is left out and `n <= 4`, an arm form,
/// is recorded. With the first stating `n + m <= 104`, `n + m >= 104`,
/// `n - m <= 96`, `n - m >= 96` and `m != 4`, no bound over `m` ends at the
/// excluded 4, and only the derivation's split of the disequality refutes
/// them, so the first remains, and the `n` it passes, at least 100, leaves
/// `n <= 4` unrecorded.
#[test]
fn a_join_leaves_out_an_input_only_where_the_basis_finds_it_contradictory() {
    let mut first = Vec::new();
    let mut checked_join = false;
    each_invariant(SPREAD, "spread", |form, state, _, invariant, goal| {
        if invariant == "first" {
            first = values_of(goal);
            return;
        }
        let second = values_of(goal);
        let n = *first
            .iter()
            .find(|value| second.contains(value))
            .expect("n in both");
        let x = *first.iter().find(|value| **value != n).expect("x");
        let m = *second.iter().find(|value| **value != n).expect("m");
        let join = the_join(form, state);
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let then = arms
            .iter()
            .position(|arm| *arm == n)
            .expect("one input passes n");
        let refuted = vec![
            Fact::Relation(at_most(&Sum::term(m), &constant(3))),
            Fact::Relation(at_most(&constant(5), &Sum::term(m))),
        ];
        let mut both = Sum::term(n);
        both.add_term(m, &Num::ONE);
        let split = vec![
            Fact::Relation(at_most(&both, &constant(104))),
            Fact::Relation(at_most(&constant(104), &both)),
            Fact::Relation(at_most(&difference(n, m), &constant(96))),
            Fact::Relation(at_most(&constant(96), &difference(n, m))),
            Fact::Relation(compare(&Sum::term(m), Written::NotEqual, &constant(4))),
        ];
        let four = at_most(&Sum::term(n), &constant(4));
        let records_four = |state: &mut State<'_>, left: Vec<Fact>| {
            let mut inputs = vec![vec![Fact::Relation(four.clone())]; 2];
            inputs[then] = left;
            let recorded = joined(state, join, &inputs).facts;
            recorded.iter().any(|fact| states(fact, &[(n, 1)], -4))
        };
        assert!(
            records_four(state, refuted),
            "the input the basis refutes is left out"
        );
        assert!(
            !records_four(state, split),
            "the input only a split refutes remains"
        );
        checked_join = true;
    });
    assert!(checked_join);
}

/// [STATE-4] a payload's integer is a part only where the remaining inputs
/// pass different values of it: each input bounds the payload it passes, so
/// the join of both records the payload's bound, and with one input left out
/// by the basis the one that remains passes one value and none is recorded.
#[test]
fn a_payload_one_remaining_input_passes_is_no_part() {
    let items = "enum Slot {\n  Found(index: u64);\n  Absent();\n}\n\nfn choose(flag: Bool, first: Slot, second: Slot) -> r: Slot pure {\n  let selected = if flag {\n    give first;\n  } else {\n    give second;\n  }\n  return selected;\n}\n";
    let (kept, _) = checked(items, "choose");
    let mut state = kept.state().expect("the state forms");
    let join = the_join(&kept.form, &state);
    let passed = state
        .parameter_values(join)
        .expect("the values")
        .into_iter()
        .find_map(|value| match state.node(value) {
            Node::Select { arms, .. } => Some(arms.clone()),
            _ => None,
        })
        .expect("a joined value");
    let mut inputs = Vec::new();
    let mut payloads = Vec::new();
    for value in passed {
        let payload = state
            .sub(
                value,
                vec![Step::Payload {
                    variant: 0,
                    field: 0,
                }],
            )
            .expect("the payload");
        payloads.push(payload);
        inputs.push(vec![Fact::When {
            guard: Box::new(Fact::Selection {
                value,
                selected: Selected::Tag(0),
            }),
            fact: Box::new(Fact::Relation(at_most(&Sum::term(payload), &constant(7)))),
        }]);
    }
    let recorded = |state: &mut State<'_>, inputs: &[Vec<Fact>]| {
        let facts = self::joined(state, join, inputs).facts;
        facts
            .iter()
            .filter(|fact| matches!(fact, Fact::When { .. }))
            .count()
    };
    assert_eq!(recorded(&mut state, &inputs), 1);
    inputs[0].push(Fact::Relation(at_most(
        &Sum::term(payloads[1]),
        &constant(3),
    )));
    inputs[0].push(Fact::Relation(at_most(
        &constant(5),
        &Sum::term(payloads[1]),
    )));
    assert_eq!(recorded(&mut state, &inputs), 0);
}

/// [STATE-4] an integer below a subscript of a joined value is no part: both
/// inputs bound an element and a field of the value they pass alike, and the
/// join records the field's bound alone.
#[test]
fn an_element_of_a_joined_value_is_no_part() {
    let items = "struct Digits {\n  values: Array<u64, 4>;\n  count: u64;\n}\n\nfn choose(flag: Bool, first: Digits, second: Digits) -> r: Digits pure {\n  let selected = if flag {\n    give first;\n  } else {\n    give second;\n  }\n  return selected;\n}\n";
    let (kept, _) = checked(items, "choose");
    let mut state = kept.state().expect("the state forms");
    let join = the_join(&kept.form, &state);
    let at = state.subscript_constant(1).expect("the index");
    let (joined, passed) = state
        .parameter_values(join)
        .expect("the values")
        .into_iter()
        .find_map(|value| match state.node(value) {
            Node::Select { arms, .. } => Some((value, arms.clone())),
            _ => None,
        })
        .expect("a joined value");
    let mut inputs = Vec::new();
    for value in passed {
        let element = state
            .sub(value, vec![Step::Field(0), Step::Index(at)])
            .expect("the element");
        let count = state.sub(value, vec![Step::Field(1)]).expect("the count");
        inputs.push(vec![
            Fact::Relation(at_most(&Sum::term(element), &constant(7))),
            Fact::Relation(at_most(&Sum::term(count), &constant(7))),
        ]);
    }
    let count = state
        .sub(joined, vec![Step::Field(1)])
        .expect("the joined count");
    let bounded = self::joined(&mut state, join, &inputs)
        .facts
        .iter()
        .filter_map(|fact| match fact {
            Fact::Bound { relation } => Some(values_of(relation)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(bounded, [vec![count]]);
}

/// [STATE-4] the second join's `width` has a bound, whose inputs are the value
/// from before the first join, which leaves the field alone, and 4. The third
/// join bounds the part by it: here no other fact speaks of the values the
/// second join chose from.
#[test]
fn a_part_an_earlier_join_leaves_alone_is_found_below_the_next() {
    let items = "struct Size {\n  width: u64;\n  other: u64;\n}\n\nfn choose(left: Bool, right: Bool, flag: Bool, given: Size, seed: u64) -> r: Size pure {\n  let size = given;\n  if left {\n    set size.other = seed;\n  }\n  if right {\n    set size.width = 4_u64;\n  }\n  let selected = if flag {\n    give size;\n  } else {\n    give Size(width: 7_u64, other: seed);\n  }\n  return selected;\n}\n";
    let (kept, _) = checked(items, "choose");
    let mut state = kept.state().expect("the state forms");
    let mut found = None;
    for join in (0..kept.form.blocks.len()).map(block_id) {
        if state.arm_sources(join).len() < 2 {
            continue;
        }
        for value in state.parameter_values(join).expect("the values") {
            if let Node::Select { arms, .. } = state.node(value)
                && let Some(built) = arms
                    .iter()
                    .position(|arm| matches!(state.node(*arm), Node::Construct { .. }))
            {
                found = Some((join, value, built, arms.clone()));
            }
        }
    }
    let (join, joined, built, passed) = found.expect("a join that passes a constructed value");
    let mut inputs = vec![Vec::new(); passed.len()];
    let earlier = state
        .sub(passed[1 - built], vec![Step::Field(0)])
        .expect("the earlier part");
    let Node::Select { arms, .. } = state.node(earlier) else {
        panic!("the second join gives the part a value of its own");
    };
    assert!(
        arms.iter()
            .any(|arm| matches!(state.node(*arm), Node::Entry { .. })),
        "{arms:?}"
    );
    inputs[1 - built].push(Fact::Relation(at_most(&Sum::term(earlier), &constant(9))));
    let width = state
        .sub(joined, vec![Step::Field(0)])
        .expect("the joined part");
    let bounded = self::joined(&mut state, join, &inputs)
        .facts
        .iter()
        .filter_map(|fact| match fact {
            Fact::Bound { relation } => Some(values_of(relation)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(bounded, [vec![width]]);
}

/// The parts of values the joins of `nested` resolve, whose body is `body` with
/// a value of a type of `depth` struct declarations, each with two fields of
/// the one before.
fn parts_a_nested_struct_s_joins_resolve(depth: usize, body: &str) -> usize {
    use std::fmt::Write as _;

    let name = |level: usize| {
        format!(
            "Level{}",
            char::from(b'a' + u8::try_from(level).expect("a letter"))
        )
    };
    let mut items = format!("struct {} {{\n  left: u64;\n  right: u64;\n}}\n\n", name(0));
    for level in 1..depth {
        let below = name(level - 1);
        let _ = write!(
            items,
            "struct {} {{\n  left: {below};\n  right: {below};\n}}\n\n",
            name(level)
        );
    }
    let top = name(depth - 1);
    let _ = write!(
        items,
        "fn nested(flag: Bool, other: Bool, first: {top}, second: {top}) -> r: {top} pure {{\n{body}}}\n"
    );
    let (kept, _) = checked(&items, "nested");
    let mut state = kept.state().expect("the state forms");
    let mut resolved = 0;
    for join in (0..kept.form.blocks.len()).map(block_id) {
        let sources = state.arm_sources(join);
        if sources.len() < 2 {
            continue;
        }
        let mut inputs = Vec::new();
        for source in sources {
            let end = state.end(source);
            inputs.push(state.facts(end).expect("the input's facts"));
        }
        let before = state.parts_resolved();
        self::joined(&mut state, join, &inputs);
        resolved += state.parts_resolved() - before;
    }
    resolved
}

fn grows_with_its_declarations(body: &str) {
    let work = [5, 10].map(|depth| parts_a_nested_struct_s_joins_resolve(depth, body));
    assert!(
        work[1] <= 5 * work[0].max(1),
        "parts resolved at 5 and 10 declarations: {work:?}"
    );
}

/// [STATE-4, decision `checking-work-never-grows-exponentially`] a struct type
/// of `n` declarations, each with two fields of the one before, has `2^n`
/// integers, of which no fact here speaks: the parts a join of such a value
/// resolves grow with the declarations, at most five-fold when they double,
/// and not with the integers. Here one input was read back through a
/// reference.
#[test]
fn a_nested_struct_read_back_at_a_join_grows_with_its_declarations() {
    grows_with_its_declarations(
        "  let a = first;\n  let b = first;\n  let q = &a;\n  if other {\n    set q = &b;\n  }\n  let kept = if flag {\n    set q^ = second;\n    let back = q^;\n    give back;\n  } else {\n    give first;\n  }\n  return kept;\n",
    );
}

/// [STATE-4, STATE-5, decision `checking-work-never-grows-exponentially`] as
/// above, where one input passes a loop header's value.
#[test]
fn a_nested_struct_a_loop_replaces_grows_with_its_declarations() {
    grows_with_its_declarations(
        "  let kept = first;\n  for (i in 0_u64..4_u64) {\n    if flag {\n      set kept = second;\n    }\n  }\n  return kept;\n",
    );
}

/// [STATE-4, decision `checking-work-never-grows-exponentially`] each struct built here holds the
/// one before twice, so the `2^n` integers of the value each input passes are one constant, and
/// those of the joined value one joined value, which is resolved once. Five-fold for a doubling is
/// three-fold from 3 declarations to 5, where the paths grow more than four-fold.
#[test]
fn a_nested_struct_that_shares_its_fields_grows_with_its_declarations() {
    let work = [3, 5].map(|depth| {
        let mut body = String::new();
        for (name, value) in [("s", 7), ("t", 9)] {
            body.push_str(&format!("  let {name}0 = Levela(left: {value}_u64, right: {value}_u64);\n"));
            for level in 1..depth {
                let below = level - 1;
                let letter = char::from(b'a' + u8::try_from(level).expect("a letter"));
                body.push_str(&format!("  let {name}{level} = Level{letter}(left: {name}{below}, right: {name}{below});\n"));
            }
        }
        let top = depth - 1;
        body.push_str(&format!(
            "  let kept = if flag {{\n    give s{top};\n  }} else {{\n    give t{top};\n  }}\n  return kept;\n"
        ));
        parts_a_nested_struct_s_joins_resolve(depth, &body)
    });
    assert!(
        work[1] <= 3 * work[0].max(1),
        "parts resolved at 3 and 5 declarations: {work:?}"
    );
}

/// `n` struct declarations, each with two fields of the one before, and `n`
/// inputs joined one after another whose integers are all 1 or 2: input `k`
/// chooses between them by the field entered at level `k` alone, so all but two
/// of the `2^n` integers differ from each other in what the inputs pass.
fn mixed_constants(depth: usize) -> String {
    use std::fmt::Write as _;
    let ty = |level: usize| {
        format!(
            "Level{}",
            char::from(b'a' + u8::try_from(level).expect("a letter"))
        )
    };
    let mut items = format!("struct {} {{\n  left: u64;\n  right: u64;\n}}\n\n", ty(0));
    for level in 1..depth {
        let below = ty(level - 1);
        let _ = writeln!(
            items,
            "struct {} {{\n  left: {below};\n  right: {below};\n}}\n",
            ty(level)
        );
    }
    let top = depth - 1;
    let flags = (1..depth)
        .map(|input| format!("flag{input}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(items, "fn nested({flags}) -> r: {} pure {{", ty(top));
    for (name, value) in [("one", 1), ("two", 2)] {
        let _ = writeln!(
            items,
            "  let {name}0 = {}(left: {value}_u64, right: {value}_u64);",
            ty(0)
        );
        for level in 1..depth.saturating_sub(1) {
            let below = level - 1;
            let _ = writeln!(
                items,
                "  let {name}{level} = {}(left: {name}{below}, right: {name}{below});",
                ty(level)
            );
        }
    }
    for input in 0..depth {
        let (left, right) = match input {
            0 => ("1_u64".to_owned(), "2_u64".to_owned()),
            _ => (format!("one{}", input - 1), format!("two{}", input - 1)),
        };
        let _ = writeln!(
            items,
            "  let split{input}at{input} = {}(left: {left}, right: {right});",
            ty(input)
        );
        for level in input + 1..depth {
            let below = level - 1;
            let _ = writeln!(
                items,
                "  let split{input}at{level} = {}(left: split{input}at{below}, right: split{input}at{below});",
                ty(level)
            );
        }
    }
    let _ = writeln!(items, "  let kept0 = split0at{top};");
    for input in 1..depth {
        let _ = writeln!(
            items,
            "  let kept{input} = if flag{input} {{\n    give split{input}at{top};\n  }} else {{\n    give kept{};\n  }}",
            input - 1
        );
    }
    let _ = writeln!(items, "  return kept{top};\n}}");
    items
}

/// [STATE-4, decision `checking-work-never-grows-exponentially`] a join bounds
/// no more parts of a value than the ceiling, here 8, however many its type has:
/// at 3 declarations 6 parts have a bound above and one below, and at 4, where
/// 14 would, only those among the first 8 do.
#[test]
fn a_join_bounds_no_more_parts_than_the_ceiling() {
    let bounds = [3, 4].map(|depth| {
        let (kept, _) = checked(&mixed_constants(depth), "nested");
        let mut state = kept.state().expect("the state forms").bounding(8);
        let mut last = 0;
        for join in (0..kept.form.blocks.len()).map(block_id) {
            let sources = state.arm_sources(join);
            if sources.len() < 2 {
                continue;
            }
            let mut inputs = Vec::new();
            for source in sources {
                let end = state.end(source);
                inputs.push(state.facts(end).expect("the input's facts"));
            }
            last = self::joined(&mut state, join, &inputs).facts.len();
        }
        last
    });
    assert_eq!(
        bounds[0], 12,
        "each of the 6 differing parts of 8 is bounded on both sides"
    );
    assert!(
        bounds[1] <= 16,
        "bounds at the last join of 4 declarations: {}",
        bounds[1]
    );
    assert!(bounds[1] > 0, "the parts within the ceiling are bounded");
}

/// [STATE-4, DER-2] a value read through a reference that may name more places
/// than a problem holds atoms has its parts too, and they exist at a fork after
/// the read: the join of two such values bounds both fields by the constant
/// each input states, and one of them by the field read before the fork.
#[test]
fn a_value_read_over_the_ceiling_has_parts_and_exists_at_the_fork() {
    let items = "struct Size {\n  width: u64;\n  height: u64;\n}\n\nfn choose(left: Bool, flag: Bool, x: Size, y: Size, z: Size, w: Size) -> r: Size pure {\n  let a = x;\n  let b = y;\n  let c = z;\n  let d = w;\n  let p = &a;\n  let q = &c;\n  if left {\n    set p = &b;\n    set q = &d;\n  }\n  let first = p^;\n  let second = q^;\n  let selected = if flag {\n    give first;\n  } else {\n    give second;\n  }\n  return selected;\n}\n";
    let (kept, _) = checked(items, "choose");
    let mut state = kept
        .state()
        .expect("the state forms")
        .tried(1, Trial::default());
    let mut found = None;
    for join in (0..kept.form.blocks.len()).map(block_id) {
        if state.arm_sources(join).len() < 2 {
            continue;
        }
        for value in state.parameter_values(join).expect("the values") {
            if let Node::Select { arms, .. } = state.node(value)
                && arms
                    .iter()
                    .all(|arm| matches!(state.node(*arm), Node::OverCeiling(_)))
            {
                found = Some((join, value, arms.clone()));
            }
        }
    }
    let (join, joined, passed) = found.expect("a join of two values over the ceiling");
    let mut field = |value: ValueId, field: u32| {
        state
            .sub(value, vec![Step::Field(field)])
            .expect("the field")
    };
    let limit = field(passed[0], 1);
    let parts = [field(joined, 0), field(joined, 1)];
    let mut inputs = Vec::new();
    for value in passed {
        let (width, height) = (field(value, 0), field(value, 1));
        inputs.push(vec![
            Fact::Relation(at_most(&Sum::term(width), &constant(7))),
            Fact::Relation(at_most(&Sum::term(height), &constant(7))),
            Fact::Relation(at_most(&Sum::term(width), &Sum::term(limit))),
        ]);
    }
    let bounded = self::joined(&mut state, join, &inputs)
        .facts
        .iter()
        .filter_map(|fact| match fact {
            Fact::Bound { relation } => Some(values_of(relation)),
            _ => None,
        })
        .collect::<Vec<_>>();
    for part in parts {
        assert!(
            bounded.contains(&vec![part]),
            "{part:?} has a bound: {bounded:?}"
        );
    }
    let related = |values: &Vec<ValueId>| {
        values.len() == 2 && values.contains(&parts[0]) && values.contains(&limit)
    };
    assert!(
        bounded.iter().any(related),
        "the first field is below the one read before the fork: {bounded:?}"
    );
}

/// [STATE-4] an arm form is taken from each comparison an input states that
/// the fork's state does not, though every input states it: at `spread`'s
/// join each input newly states `n + m <= 4`, one with `n <= 0` and
/// `m <= 2`, the other with `n <= 2` and `m <= 0`, so each gives the form
/// `n + m` the supremum 2 and the join records `n + m <= 2`, which the
/// one-place forms `n` and `m` give no bound as tight as.
#[test]
fn an_arm_form_comes_from_a_fact_the_fork_does_not_hold() {
    let mut first = Vec::new();
    let mut checked_join = false;
    each_invariant(SPREAD, "spread", |form, state, _, invariant, goal| {
        if invariant == "first" {
            first = values_of(goal);
            return;
        }
        let second = values_of(goal);
        let n = *first
            .iter()
            .find(|value| second.contains(value))
            .expect("n in both");
        let m = *second.iter().find(|value| **value != n).expect("m");
        let join = the_join(form, state);
        let mut sum = Sum::term(n);
        sum.add_term(m, &Num::from(1));
        let shared = Fact::Relation(at_most(&sum, &constant(4)));
        let inputs = vec![
            vec![
                shared.clone(),
                Fact::Relation(at_most(&Sum::term(n), &constant(0))),
                Fact::Relation(at_most(&Sum::term(m), &constant(2))),
            ],
            vec![
                shared,
                Fact::Relation(at_most(&Sum::term(n), &constant(2))),
                Fact::Relation(at_most(&Sum::term(m), &constant(0))),
            ],
        ];
        let recorded = joined(state, join, &inputs).facts;
        assert!(
            recorded
                .iter()
                .any(|fact| states(fact, &[(n, 1), (m, 1)], -2)),
            "n + m <= 2 is recorded: {recorded:?}"
        );
        checked_join = true;
    });
    assert!(checked_join);
}

/// [STATE-4] a join records no bound of an enum's tag that its variants
/// already give: with one input stating `tag <= 0` and the other `tag == 1`,
/// the join of a function over a two-variant enum records no `tag <= 1`, and
/// over a three-variant one records it.
#[test]
fn a_join_records_no_bound_the_variants_of_an_enum_give() {
    for (variants, narrower) in [
        ("Low();\n  High();", false),
        ("Low();\n  High();\n  Top();", true),
    ] {
        let items = format!(
            "enum Level {{\n  {variants}\n}}\n\nfn probe(level: Level, flag: Bool) -> r: u64 pure {{\n  let x = 0_u64;\n  if flag {{\n    set x = 1_u64;\n  }}\n  return x;\n}}\n"
        );
        let (kept, _) = checked(&items, "probe");
        let mut state = kept.state().expect("the state forms");
        let join = the_join(&kept.form, &state);
        let mut tags = Vec::new();
        for root in state.binding_roots() {
            let value = state
                .value_at(
                    Point {
                        block: join,
                        index: 0,
                    },
                    root,
                    &[],
                )
                .expect("a value");
            if let Some(value) = value
                && matches!(state.type_of(value), Some(CheckedType::Nominal(_)))
            {
                tags.push(state.tag(value).expect("a tag"));
            }
        }
        let [tag] = tags[..] else {
            panic!("one enum value: {tags:?}");
        };
        let inputs = [
            vec![Fact::Relation(at_most(&Sum::term(tag), &constant(0)))],
            vec![
                Fact::Relation(at_most(&Sum::term(tag), &constant(1))),
                Fact::Relation(at_most(&constant(1), &Sum::term(tag))),
            ],
        ];
        let recorded = joined(&mut state, join, &inputs).facts;
        let named = recorded.iter().any(|fact| states(fact, &[(tag, 1)], -1));
        assert_eq!(named, narrower, "{variants}: {recorded:?}");
    }
}

/// [STATE-4] a join reads another join's bound where it names a connected
/// value and follows it no further, and reads the type ranges of the values
/// connected. In `reach`, the first join records `x - x0 <= 1` and the fact
/// `x0 <= 10` comes after it; the second join's supremum of `y` in the input
/// passing `x` reaches `x` and reads that bound, but does not reach `x0`, so
/// `y <= 11` is not recorded and the basis does not decide it. In `diff`,
/// `x - a <= 0` needs `b >= 0`, the range of `b`'s type: it is recorded and
/// the basis decides `x <= a`, while no bound the type ranges alone give,
/// `-x <= 0` among them, is recorded.
#[test]
fn a_join_reads_another_join_s_bound_without_following_it_and_reads_type_ranges() {
    let items = "fn reach(x0: u64, flag: Bool, other: Bool) -> r: u64 pure contract {\n  requires x0 <= 1000_u64;\n} {\n  let x = x0;\n  if flag {\n    set x = x + 1_u64;\n  }\n  if x0 <= 10_u64 {\n    let y = if other {\n      give x;\n    } else {\n      give 0_u64;\n    }\n    invariant small: y <= 11_u64;\n    return y;\n  }\n  return 0_u64;\n}\n";
    let (kept, records) = checked(items, "reach");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "small");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    assert!(
        !basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{:?}",
        state.facts(point)
    );
    let items = "fn diff(a: u64, b: u64, flag: Bool) -> r: u64 pure contract {\n  requires b <= a;\n} {\n  let x = a;\n  if flag {\n    set x = a - b;\n  }\n  invariant below: x <= a;\n  return x;\n}\n";
    let (kept, records) = checked(items, "diff");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "below");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    let facts = state.facts(point).expect("facts");
    assert!(
        basis(&mut state, point, Some(&goal)).expect("a basis"),
        "{facts:?}"
    );
    let x = *values_of(&goal)
        .iter()
        .find(|value| matches!(state.node(**value), Node::Select { .. }))
        .expect("x is joined");
    assert!(
        !facts.iter().any(|fact| states(fact, &[(x, -1)], 0)),
        "no bound the type range gives alone: {facts:?}"
    );
}

/// [STATE-4] a state form that a join's moves keep is carried, not bounded:
/// in `down`, x only moves down at the first join, so its form `x <= 10`,
/// from `x0 <= 10`, has the margin 0: the join carries it, and records
/// `x <= 10`, its constant plus its margin, since x is the one value it
/// names and a value the join joins. The second join moves x up by
/// one, reads the carried form as a state form and as a fact of each input,
/// and records `x <= 11`.
#[test]
fn a_kept_state_form_is_carried_and_read_by_the_next_join() {
    let items = "fn down(x0: u64, flag: Bool, other: Bool) -> r: u64 pure contract {\n  requires x0 >= 1_u64;\n  requires x0 <= 10_u64;\n} {\n  let x = x0;\n  if flag {\n    set x = x - 1_u64;\n  }\n  if other {\n    set x = x + 1_u64;\n  }\n  invariant below: x <= 11_u64;\n  return x;\n}\n";
    let (kept, records) = checked(items, "down");
    let mut state = kept.state().expect("the state forms");
    invariants::walk(&kept, &mut state, Shortcuts::On);
    let (point, node) = invariant_point(&kept, "below");
    let goal = over_values(
        &mut state,
        point,
        formed(&records, Site::LocalInvariant, &node),
    );
    let facts = state.facts(point).expect("facts");
    let x2 = values_of(&goal)[0];
    let Node::Select { join: second, arms } = state.node(x2).clone() else {
        panic!("x is joined: {:?}", state.node(x2));
    };
    let x1 = *arms
        .iter()
        .find(|arm| matches!(state.node(**arm), Node::Select { .. }))
        .expect("one input passes the first join's x");
    assert!(
        facts.iter().any(|fact| states(fact, &[(x2, 1)], -11)),
        "the second join records x <= 11: {facts:?}"
    );
    assert!(
        facts.iter().any(|fact| states(fact, &[(x1, 1)], -10)),
        "the first join records the kept form at its constant plus its margin: {facts:?}"
    );
    let carried = state.carried_at(&[x1], state.fork(second));
    assert!(
        carried
            .iter()
            .any(|form| form.form == [(x1, Num::ONE)] && form.bound == Num::from(10)),
        "the first join carries x <= 10: {carried:?}"
    );
}

const GAP: &str = "fn gap(x: u64, y: u64, z: u64) -> r: u64 pure {\n  invariant ox: x <= 100_u64;\n  invariant oy: y <= 100_u64;\n  invariant oz: z <= 7_u64;\n  invariant close: x <= y + 2_u64;\n  return x;\n}\n";

/// Runs `run` at the point of `gap`'s invariant `close`, `x <= y + 2`, with
/// the values x, y and z and the facts `2 * x - y <= 13`, `x >= 10` and
/// `x + y != 17` added there, beside `beside`'s fact over z.
fn at_the_gap(
    beside: impl Fn(ValueId) -> Fact,
    run: impl Fn(&mut State<'_>, Point, &Relation<ValueId>),
) {
    let mut values = BTreeMap::new();
    let mut ran = false;
    each_invariant(GAP, "gap", |_, state, point, invariant, goal| {
        if invariant != "close" {
            values.insert(invariant.to_owned(), only_value(goal));
            return;
        }
        let (x, y, z) = (values["ox"], values["oy"], values["oz"]);
        let mut twice = difference(x, y);
        twice.add_term(x, &Num::ONE);
        state.add(point, Fact::Relation(at_most(&twice, &constant(13))));
        state.add(point, Fact::Relation(at_most(&constant(10), &Sum::term(x))));
        let mut both = Sum::term(x);
        both.add_term(y, &Num::ONE);
        let apart = compare(&both, Written::NotEqual, &constant(17));
        state.add(point, Fact::Relation(apart));
        state.add(point, beside(z));
        run(state, point, goal);
        ran = true;
    });
    assert!(ran);
}

/// [DER-1, DER-3] the shortcut decides the part of a problem connected to
/// its goal by the derivation's own decision, splits included, and answers
/// no question of the basis. With `2 * x - y <= 13`, `x >= 10` and
/// `x + y != 17`, and `z <= 7` on a value nothing connects to them,
/// `x <= y + 2` is proved with the shortcut on, by the shortcut, and with it
/// off, by the search: `x - y >= 3` leaves only x = 10 and y = 7, which the
/// disequality excludes. The basis, which splits no disequality, does not
/// decide it, no bound over `x + y` ending at the excluded 17.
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
            assert_eq!(
                judged.outcome,
                Outcome::OverCeiling(Ceiling::Atoms),
                "{shortcuts:?}"
            );
        }
    });
}

/// Runs `run` at the point of `gap`'s invariant `close`, `x <= y + 2`, with
/// the facts `facts` gives over the values x, y and z added there.
fn at_close(
    facts: impl Fn(ValueId, ValueId, ValueId) -> Vec<Fact>,
    run: impl Fn(&mut State<'_>, Point, &Relation<ValueId>),
) {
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
    difference.add_term(y, &Num::from(-1_i128));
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
        let two = compare(&difference(x, y), Written::Equal, &constant(2));
        vec![Fact::Relation(Relation::Or(vec![low, two]))]
    };
    let far = |x: ValueId, y: ValueId, _: ValueId| {
        vec![Fact::Relation(at_most(&constant(5), &difference(x, y)))]
    };
    let nothing = |_: ValueId, _: ValueId, _: ValueId| Vec::new();
    let cases: [(&str, &FactsAtClose); 3] =
        [("either", &either), ("far", &far), ("nothing", &nothing)];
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
            assert_eq!(
                (&on.outcome, &on.residual),
                (&off.outcome, &off.residual),
                "{name}"
            );
            assert_eq!(
                on.work.shortcut, 0,
                "{name}: the shortcut proves only what it answers"
            );
            for (fixed, outcome) in [
                (Relation::True, Outcome::Proved),
                (Relation::False, Outcome::Refuted),
            ] {
                for shortcuts in [Shortcuts::On, Shortcuts::Off] {
                    let judged = judge_with(state, point, &[], &fixed, shortcuts).expect("judged");
                    assert_eq!(
                        judged.outcome, outcome,
                        "{name}: {fixed:?} with {shortcuts:?}"
                    );
                }
            }
        });
    }
}

/// A singleton obtained from two bounds must simplify the known disjunction
/// before search, even when both bounds follow the disjunction in the state.
/// The negated goal alone cannot supply those bounds [OP-17].
#[test]
fn domain_values_come_from_the_complete_state_before_the_goal() {
    use crate::semantic::kernel::derive::negated_problem;
    use crate::semantic::kernel::sources::operations::domain_atom;
    use crate::semantic::model::IntegerType;

    for fixed in [false, true] {
        for reverse in [false, true] {
            let divisor = std::cell::Cell::new(None);
            let facts = |x, y, z| {
                divisor.set(Some(y));
                let query = domain_atom(
                    "%defined",
                    vec![CheckedType::Integer(IntegerType::U64)],
                    &[z, y],
                    false,
                );
                let mut facts = vec![
                    Fact::Relation(Relation::Or(vec![
                        query,
                        at_most(&Sum::term(x), &constant(4)),
                    ])),
                    Fact::Relation(compare(&Sum::term(z), Written::Equal, &constant(5))),
                ];
                if fixed {
                    facts.push(Fact::Relation(at_most(&Sum::term(y), &constant(2))));
                    facts.push(Fact::Relation(at_most(&constant(2), &Sum::term(y))));
                }
                if reverse {
                    facts.reverse();
                }
                facts
            };
            at_close(facts, |state, point, goal| {
                let problem = negated_problem(state, point, goal).expect("formed");
                assert_eq!(problem.named.is_empty(), fixed);
                let y = divisor.get().expect("the second parameter");
                let unequal = compare(&Sum::term(y), Written::NotEqual, &constant(2));
                let with_equality = negated_problem(state, point, &unequal).expect("formed");
                assert_eq!(with_equality.named.is_empty(), fixed);
                for shortcuts in [Shortcuts::Off, Shortcuts::On] {
                    let result = judge_with(state, point, &[], goal, shortcuts).expect("judged");
                    if fixed {
                        assert_eq!(result.outcome, Outcome::Proved);
                    } else {
                        assert!(matches!(result.outcome, Outcome::Open { .. }));
                    }
                }
            });
        }
    }
}

/// [OP-17, DER-3] The ordinary goal sees both equalities. A subsequent
/// support calculation at that same point must respect each exclusion,
/// even when the complete problem has already been cached.
#[test]
fn domain_support_uses_only_the_included_operand_equalities() {
    use crate::semantic::kernel::derive::constant_atom;
    use crate::semantic::kernel::derive::theory::Tags;
    use crate::semantic::kernel::sources::operations::domain_atom;
    use crate::semantic::model::IntegerType;

    for (divisor, defined) in [(2, true), (0, false)] {
        let operands = std::cell::Cell::new(None);
        let equalities = |y, z| {
            [
                Fact::Relation(compare(&Sum::term(y), Written::Equal, &constant(divisor))),
                Fact::Relation(compare(&Sum::term(z), Written::Equal, &constant(5))),
            ]
        };
        at_close(
            |_, y, z| {
                operands.set(Some((y, z)));
                equalities(y, z).to_vec()
            },
            |state, point, _| {
                let (y, z) = operands.get().expect("parameters at close");
                let known = equalities(y, z);
                let facts = [&known[0], &known[1]];
                for positive in [true, false] {
                    let query = domain_atom(
                        "%defined",
                        vec![CheckedType::Integer(IntegerType::U64)],
                        &[z, y],
                        positive,
                    );
                    let expected = if defined == positive {
                        Outcome::Proved
                    } else {
                        Outcome::Refuted
                    };
                    let result =
                        judge_with(state, point, &[], &query, Shortcuts::Off).expect("domain goal");
                    assert_eq!(result.outcome, expected);
                    let Relation::Atom(Atom::Domain(atom)) = query else {
                        panic!("expected a domain atom");
                    };
                    let (holds, support) =
                        constant_atom(state, point, &facts, &Tags::default(), &atom)
                            .expect("intervals")
                            .expect("two fixed operands");
                    assert_eq!(holds, defined);
                    for omitted in 0..2 {
                        assert!(support.contains(omitted));
                        assert!(
                            constant_atom(state, point, &facts, &Tags::single(omitted), &atom)
                                .expect("restricted intervals")
                                .is_none()
                        );
                    }
                }
            },
        );
    }
}
