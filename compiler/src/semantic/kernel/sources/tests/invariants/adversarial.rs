//! [INV-2, REL-3] corners of the carried set and of the generated contracts
//! the invariant tests above leave out: several invariants on one path and
//! several payloads, a result routed through an enum payload, a formation
//! whose parts carry invariants, a written reference at every exit, a
//! propagated one included, and a range type invariant at entry. Each
//! outcome is a double's, so these tests check what is posed and given.

use super::super::{
    Scripted, forms_of, kept, next, proved, return_point, storage_root, with_sources_of,
};
use super::{
    LEAVES, NEED, RUNS, at_most, at_most_claim, call_of, carried_goals, nominal, records_of,
    returned,
};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrTerminator};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::invariant::limit::carried;
use crate::semantic::kernel::relation::{Formed, Root, Step as ReadStep};
use crate::semantic::kernel::sources::obligations::{OwnKind, RecordKind};
use crate::semantic::kernel::sources::{Claim, ExitAnswer, Slot};
use crate::semantic::kernel::state::facts::{ClauseRoot, Fact, Selected};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::{Step, ValueId};
use crate::semantic::kernel::state::{Point, State};

/// A type with two invariants, and an enum whose two variants hold parts
/// that carry invariants, the second variant two of them.
const TWICE: &str = "struct Twice {\n  a: u64;\n  b: u64;\n  invariant first(t): t.a <= 3_u64;\n  invariant second(t): t.b <= 5_u64;\n}\n\nenum Either {\n  Left(one: Leaf);\n  Right(two: Twice, three: Leaf);\n}\n\nfn hold(either: &Either) -> r: unit pure {\n  return unit;\n}\n";

/// A result routed through an enum payload that holds a `Leaf`: one exit
/// returns the variant, one the other.
const CHOICE: &str = "enum Choice {\n  Neither();\n  Picked(leaf: Leaf);\n}\n\nfn pick(seed: u64) -> made: Choice pure contract {\n  requires seed <= 9_u64;\n} {\n  if seed < 5_u64 {\n    let leaf = Leaf(v: seed);\n    return Choice::Picked(leaf: leaf);\n  }\n  return Choice::Neither();\n}\n";

/// A `Mid` formed around a `Leaf` formed just before it.
const NESTED: &str = "fn build(seed: u64) -> made: Mid pure contract {\n  requires seed <= 4_u64;\n} {\n  let leaf = Leaf(v: seed);\n  let made = Mid(pad: seed, leaf: leaf);\n  return made;\n}\n";

/// A function that writes a `Leaf` through a reference and leaves by a
/// propagated error exit as well as by its return, and a caller.
const MEND: &str = "fn mend(leaf: &Leaf, outcome: Result<u8, unit>) -> result: Result<u8, unit> writes(leaf.v) {\n  set leaf^.v = 99_u64;\n  let inner = propagate outcome;\n  set leaf^.v = 0_u64;\n  return Ok<u8, unit>(value: inner);\n}\n\nfn user(seed: u64) -> r: u64 pure contract {\n  requires seed <= 9_u64;\n} {\n  let l = Leaf(v: seed);\n  let good = Ok<u8, unit>(value: 1_u8);\n  let got = mend(leaf: &l, outcome: good);\n  return l.v;\n}\n";

/// A function given a type with a range invariant and one that carries it
/// to its elements.
const LOOK: &str = "fn look(strip: &Strip, runs: &Runs) -> r: unit pure {\n  return unit;\n}\n";

/// The spelling of each invariant `ty` carries, with its path.
fn spelled(form: &KeptForm, ty: &str) -> Vec<(Vec<ReadStep>, String)> {
    carried(nominal(form, ty), form.types(), &form.contracts)
        .into_iter()
        .map(|carried| (carried.path, carried.invariant.spelling))
        .collect()
}

/// [INV-2] within one path the carried set keeps the declaring type's
/// order, and paths of one length follow the declaration order of their
/// steps: a payload of an earlier variant before one of a later variant,
/// and within one variant its fields in order.
#[test]
fn one_paths_invariants_keep_their_types_order_and_payloads_their_declaration_order() {
    let items = format!("{LEAVES}{TWICE}");
    let forms = forms_of(&items, &["hold"]);
    let form = kept(&forms, "hold");
    let state = form.state().expect("the state forms");
    let either = nominal(form, "Either");
    let left = state.variant_tag(either, "Left").expect("a Left variant");
    let right = state.variant_tag(either, "Right").expect("a Right variant");
    drop(state);
    let small = "leaf.v <= 9_u64".to_owned();
    let (first, second) = ("t.a <= 3_u64".to_owned(), "t.b <= 5_u64".to_owned());
    assert_eq!(
        spelled(form, "Twice"),
        vec![(Vec::new(), first.clone()), (Vec::new(), second.clone())],
        "a type's own invariants in its declaration order"
    );
    let payload = |variant: u32, field: u32| vec![ReadStep::Payload { variant, field }];
    assert_eq!(
        spelled(form, "Either"),
        vec![
            (payload(left, 0), small.clone()),
            (payload(right, 0), first),
            (payload(right, 0), second),
            (payload(right, 1), small),
        ],
        "by the steps' declaration order, then by the declaring type's"
    );
}

/// The value the exit at the end of `block` returns.
fn returned_at(form: &KeptForm, state: &mut State<'_>, point: Point) -> ValueId {
    let IrTerminator::Return { value, .. } = &form.form.blocks[point.block.index()].terminator
    else {
        panic!("block {:?} returns", point.block);
    };
    state.class(*value).expect("a class")
}

/// [REL-3, INV-2] a result whose type carries a payload's invariant owes it at each exit only where
/// the exit returns the payload's variant: judged at the exit that returns `Picked`, over that
/// payload's field, assuming the variant, and not selected at the exit that returns `Neither`; no
/// own goal stands beside the record at either exit.
#[test]
fn a_routed_result_owes_its_payloads_invariant_only_at_the_variants_exit() {
    let items = format!("{LEAVES}{CHOICE}");
    with_sources_of(&items, "pick", &mut proved(), |kept, state, sources| {
        let choice = nominal(kept, "Choice");
        let picked = state
            .variant_tag(choice, "Picked")
            .expect("a Picked variant");
        let records = records_of(kept, RecordKind::CarriedPostcondition);
        let [record] = records.as_slice() else {
            panic!("one generated postcondition: {records:?}");
        };
        let Slot::Exits(exits) = &sources.answers[*record as usize] else {
            panic!("exits: {:?}", sources.answers[*record as usize]);
        };
        let [
            ExitAnswer::Judged { point, answer, .. },
            ExitAnswer::NotSelected { point: other },
        ] = exits.as_slice()
        else {
            panic!("judged where Picked is returned, not selected where Neither is: {exits:?}");
        };
        let value = returned_at(
            kept,
            state,
            Point {
                block: point.block,
                index: 0,
            },
        );
        assert_eq!(
            answer.goal.assuming,
            vec![Fact::Selection {
                value,
                selected: Selected::Tag(picked),
            }],
            "the goal assumes the returned value holds Picked"
        );
        let Claim::Clause { clause, roots, .. } = &answer.goal.claim else {
            panic!("a payload's invariant is a clause: {:?}", answer.goal);
        };
        assert!(
            clause.binders.is_empty(),
            "a payload adds no bound variable: {clause:?}"
        );
        let reads = super::reads_of(&Formed::Forall(clause.clone()));
        assert!(
            reads.iter().any(|read| read.root == Root::Result(0)
                && read.steps
                    == vec![
                        ReadStep::Payload {
                            variant: picked,
                            field: 0
                        },
                        ReadStep::Field(0)
                    ]),
            "the invariant reads the payload's field: {reads:?}"
        );
        assert!(
            roots.iter().any(
                |(root, _, held)| *root == Root::Result(0) && *held == ClauseRoot::Value(value)
            ),
            "the result stands for the returned value: {roots:?}"
        );
        for block in [point.block, other.block] {
            let end = Point {
                block,
                index: kept.form.blocks[block.index()].instructions.len(),
            };
            assert!(
                carried_goals(sources, end).is_empty(),
                "the record owes it at {end:?}"
            );
        }
    });
}

/// The result of each formation of the function, with its point.
fn formations(form: &KeptForm) -> Vec<(Point, crate::ir::IrValueId)> {
    super::super::instructions(&form.form)
        .into_iter()
        .filter_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Construct { result, .. }) => {
                Some((at, *result))
            }
            _ => None,
        })
        .collect()
}

/// [REL-3, INV-2] each formation owes the invariants its type carries over
/// the value it forms: a `Leaf` formed inside a `Mid` its own, the `Mid`
/// its own and its `leaf` part's over its field; and the exit that returns
/// the `Mid` owes both.
#[test]
fn a_formation_owes_its_parts_invariants_over_the_formed_value() {
    let items = format!("{LEAVES}{NESTED}");
    with_sources_of(&items, "build", &mut proved(), |kept, state, sources| {
        let built = formations(kept);
        let [(_, inner), (outer_at, outer)] = built.as_slice() else {
            panic!("two formations, the inner first: {built:?}");
        };
        let inner = state.class(*inner).expect("a class");
        let outer = state.class(*outer).expect("a class");
        let mut sub =
            |value: ValueId, path: &[Step]| state.sub(value, path.to_vec()).expect("a part");
        let leaf_v = sub(inner, &[Step::Field(0)]);
        let pad = sub(outer, &[Step::Field(0)]);
        let part_v = sub(outer, &[Step::Field(1), Step::Field(0)]);
        let mut claims = records_of(kept, RecordKind::Construction)
            .into_iter()
            .map(|record| match &sources.answers[record as usize] {
                Slot::One(answer) => answer.goal.claim.clone(),
                other => panic!("record {record} answered: {other:?}"),
            })
            .collect::<Vec<_>>();
        claims.sort_by_key(|claim| format!("{claim:?}"));
        let mut expected = vec![at_most_claim(leaf_v, 9), at_most_claim(pad, 4)];
        expected.sort_by_key(|claim| format!("{claim:?}"));
        assert_eq!(
            claims, expected,
            "each record over the value its own formation forms"
        );
        assert_eq!(
            carried_goals(sources, *outer_at),
            vec![at_most_claim(part_v, 9)],
            "the Mid's formation owes its leaf part's invariant over its field"
        );
        let result = returned(kept, state);
        let part_v = state
            .sub(result, vec![Step::Field(1), Step::Field(0)])
            .expect("a part");
        assert_eq!(
            carried_goals(sources, return_point(&kept.form)),
            vec![at_most_claim(part_v, 9)],
            "the exit owes the result's leaf part's invariant"
        );
    });
}

/// [REL-3] a written reference's carried invariant is a postcondition over
/// its referent's exit version, owed at every exit: the propagated error
/// exit [REL-3] and the return alike; a reference the function only reads
/// owes nothing at its exit. After a call, the caller holds it of the
/// referent's new version.
#[test]
fn a_written_references_invariant_is_owed_at_every_exit_and_given_after_the_call() {
    let items = format!("{LEAVES}{MEND}");
    let forms = forms_of(&items, &["mend", "user"]);
    let form = kept(&forms, "mend");
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut Scripted::all(Outcome::Proved))
        .expect("the sources form");
    let leaf = storage_root(form, "leaf");
    let mut judged = records_of(form, RecordKind::CarriedPostcondition)
        .into_iter()
        .flat_map(|record| match &sources.answers[record as usize] {
            Slot::Exits(exits) => exits
                .iter()
                .filter_map(|exit| match exit {
                    ExitAnswer::Judged { point, answer, .. } => {
                        Some((point.block, answer.goal.claim.clone()))
                    }
                    ExitAnswer::NotSelected { .. } => None,
                })
                .collect::<Vec<_>>(),
            other => panic!("exits: {other:?}"),
        })
        .collect::<Vec<_>>();
    let ends = form
        .form
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, block)| matches!(block.terminator, IrTerminator::Return { .. }))
        .map(|(block, ir)| super::super::point(block, ir.instructions.len()))
        .collect::<Vec<_>>();
    assert_eq!(ends.len(), 2, "the propagated exit and the return");
    for end in ends {
        judged.extend(
            carried_goals(&sources, end)
                .into_iter()
                .map(|claim| (end.block, claim)),
        );
        let exit_v = state
            .value_at(end, leaf, &[Step::Field(0)])
            .expect("a value")
            .expect("leaf's referent holds a value");
        assert!(
            judged.contains(&(end.block, at_most_claim(exit_v, 9))),
            "Leaf's invariant over the referent's value at the exit {end:?}: {judged:?}"
        );
    }

    let form = kept(&forms, "user");
    let mut state = form.state().expect("the state forms");
    form.sources(&mut state, &mut proved())
        .expect("the sources form");
    let (at, _, call) = call_of(form, "mend");
    let (window, path) = state.window(call, 0).expect("a window").expect("one place");
    let mut field = path.clone();
    field.push(Step::Field(0));
    let before = state
        .value_at(at, window, &field)
        .expect("a value")
        .expect("l.v holds a value");
    let after = state
        .value_at(next(at), window, &field)
        .expect("a value")
        .expect("l.v holds a value");
    assert_ne!(before, after, "the call writes l.v");
    let facts = state.facts(next(at)).expect("facts");
    assert!(
        facts.contains(&at_most(after, 9)),
        "Leaf's invariant over l's new version: {facts:?}"
    );

    let items = format!("{LEAVES}{NEED}");
    with_sources_of(&items, "need", &mut proved(), |kept, _, sources| {
        assert!(
            records_of(kept, RecordKind::CarriedPostcondition).is_empty()
                && carried_goals(sources, return_point(&kept.form)).is_empty(),
            "a reference only read owes nothing at the exit: {:?}",
            sources.own_answers
        );
    });
}

/// [REL-3, INV-2] a parameter's referent whose type declares a range
/// invariant, and one whose elements' type does, hold it from the entry as
/// a clause: with the invariant's own bound variable, and with the
/// element's subscript before it. Neither is left unformed.
#[test]
fn a_range_type_invariant_holds_from_the_entry_as_a_clause() {
    let items = format!("{RUNS}\n{LOOK}");
    with_sources_of(&items, "look", &mut proved(), |kept, state, sources| {
        let facts = state.facts(return_point(&kept.form)).expect("facts");
        let widths = facts
            .iter()
            .filter_map(|fact| match fact {
                Fact::Clause { clause, .. } => Some(clause.binders.len()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(
            widths.contains(&1) && widths.contains(&2),
            "Strip's invariant and Runs.one's elements' hold from the entry: {facts:?}"
        );
        assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
        assert!(
            sources
                .own_goals()
                .all(|own_goal| own_goal.kind != OwnKind::CarriedInvariant),
            "the entry owes nothing: {:?}",
            sources.own_answers
        );
    });
}

/// An enum both of whose variants hold a `Leaf`, handed to a call: the call
/// owes `Leaf`'s one invariant once for each variant.
const SIDES: &str = "enum Sides {\n  Left(leaf: Leaf);\n  Right(leaf: Leaf);\n}\n\nfn need(sides: Sides) -> r: unit pure {\n  return unit;\n}\n\nfn caller(sides: Sides) -> r: unit pure {\n  need(sides: sides);\n  return unit;\n}\n";

/// [REL-3, INV-2] one invariant owed at one call through two paths is two
/// obligations, and each has its own key.
#[test]
fn an_invariant_owed_through_two_payloads_has_two_keys() {
    let items = format!("{LEAVES}{SIDES}");
    with_sources_of(&items, "caller", &mut proved(), |kept, _, sources| {
        let records = records_of(kept, RecordKind::CarriedRequirement);
        let [left, right] = records.as_slice() else {
            panic!("one record for each variant: {records:?}");
        };
        assert_ne!(
            sources.keys[*left as usize], sources.keys[*right as usize],
            "the two variants' obligations"
        );
    });
}
