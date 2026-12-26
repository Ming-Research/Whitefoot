//! [STATE-5, REL-3] a loop's header invariants, owed as one batch at each
//! input of the header: at the base input, with the values on entering the
//! loop and a counted loop's binder at its lower endpoint's value, and at
//! each next-header input, with the values on that input and the binder at
//! b + 1. Each member is derived in its input's state, and no member adds a
//! fact for another member or another input. They are facts of the header's
//! values once the base batch is derived, and no next-header input's fact
//! enters the header, whose state takes only what holds where the loop is
//! entered.
//!
//! The bound of each subscript a member reads is owed at the same inputs,
//! with the same values, before the member, and none of the batch's
//! relations is assumed for it [REL-3, REL-4, REL-6].
//!
//! In an iteration judged alone [PAR-1] the loop's own invariants are no
//! facts of its body, and each the walk is told of is one again on the edge
//! that ends the loop, which every iteration has then completed. One of a
//! loop inside a member judged alone is a fact only where it and its bounds are derived there as
//! well at each input: the walk lists each it added and did not derive at a
//! next-header input, and is made again without them.
//!
//! The base batch is judged as the walk enters the header, every entering
//! arm's block walked before it. Once the last next input has been
//! walked, judge those inputs in source order, before any shared update.
//!
//! The active checker records a loop's affine header invariants; one
//! written as a range clause its range judgment judges with no record, and one
//! it has no form of nothing of it judges, so the walk owes each as a
//! record of the checker's own ([`super::super::sources::own`]) in the same
//! batch.

use crate::ir::analysis::LoopInputs;
use crate::semantic::model::{BindingId, CheckedType};
use super::super::number::Num;
use super::super::sources::operations::{relation, sum};
use super::super::sources::contracts::{Contract, clause_measures, clause_roots, owed_reads, selection_goal};
use super::super::relation::{DomainSide, Root, Selection, Version, Written};

use super::super::derive::Outcome;
use super::super::relation::{Formed as FormedRelation, Read};
use super::super::sources::contracts::Binder;
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{self, Formed, RecordKind};
use super::super::sources::own::{OwnKey, OwnSlot};
use super::super::sources::{Answer, Claim, Goal, Slot, Unsupported, Walk, payloads};
use super::super::state::facts::{ClauseName, Fact};
use super::super::state::{EdgeId, Point, State, StateFailure};
use crate::NodePath;
use crate::semantic::RelationPlace;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrProof, IrTerminator};
use crate::semantic::model::CheckedLoopId;

/// One member of a loop's batch: its record, where the active checker
/// forms one, the node it is owed at, the contract that writes it, its
/// relation, and each subscript it reads with its record, where it has one.
#[derive(Clone, Debug)]
pub(crate) struct Member<'c> {
    record: Option<u32>,
    site: &'c NodePath,
    contract: &'c Contract,
    relation: &'c FormedRelation<Read>,
    bounds: Vec<(Option<u32>, Selection<'c>)>,
}

/// The inputs of one batch are the cleaned-up, unmerged predecessors
/// in source order. They each end with an unconditional jump.
pub(crate) struct Batch<'c> {
    members: Vec<Member<'c>>,
    inputs: Vec<EdgeId>,
    binder: Option<BindingId>,
    /// Whether the loop is inside a member judged alone.
    alone: bool,
}

/// The header invariants the header `header` of the loop `id` owes, in
/// written order: each record's, and each range or moved invariant's, which
/// has none. One whose relation the walk cannot form is stopped with why, or
/// counted as unformed where it has no record.
fn members<'c>(walk: &mut Walk<'c>, state: &State<'_>, header: IrBlockId, id: CheckedLoopId) -> Vec<Member<'c>> {
    let (function, contracts) = (walk.context.function, walk.context.contracts);
    let Some(ir) = state.form().blocks.get(header.index()) else {
        return Vec::new();
    };
    let mut members = Vec::new();
    for instruction in &ir.instructions {
        let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record })) = instruction else {
            continue;
        };
        let Some(entry) = function.obligations.get(*record as usize) else {
            continue;
        };
        if obligations::kind(function, entry) != RecordKind::HeaderInvariant {
            continue;
        }
        match contracts.header_invariant(function.id, &entry.site) {
            None => walk.stop(*record, Unsupported::NoContract),
            Some(contract) => match &contract.formed {
                Err(why) => walk.stop(*record, Unsupported::Unformed(why.clone())),
                Ok(relation) => members.push(Member {
                    record: Some(*record),
                    site: &entry.site,
                    contract,
                    relation,
                    bounds: owed_reads(function, contract, RelationPlace::LoopHeaderInvariant, &entry.site)
                        .into_iter()
                        .map(|(record, subscript)| (Some(record), Selection::Subscript(subscript)))
                        .collect(),
                }),
            },
        }
    }
    let at = Point { block: header, index: 0 };
    let unrecorded = function.range_facts.loops.get(&id);
    let nodes = unrecorded
        .into_iter()
        .flat_map(|counted| counted.invariants.iter().map(|clause| &clause.node).chain(&counted.moved));
    for node in nodes {
        match contracts.header_invariant(function.id, node) {
            None => open(walk, at, node, Unsupported::NoContract),
            Some(contract) => match &contract.formed {
                Err(why) => open(walk, at, node, Unsupported::Unformed(why.clone())),
                Ok(relation) => members.push(Member {
                    record: None,
                    site: node,
                    contract,
                    relation,
                    // A range clause's reads owe nothing beside its own claim
                    // [REL-4].
                    bounds: match relation {
                        FormedRelation::Plain(_) => contract.selections().into_iter().map(|selection| (None, selection)).collect(),
                        FormedRelation::Forall(_) => Vec::new(),
                    },
                }),
            },
        }
    }
    members.sort_by(|left, right| left.site.components().cmp(right.site.components()));
    members
}

/// Lists the header invariant written at `node`, which has no shared record
/// and no relation, as not formed for `why`, at each input that owes it.
fn open(walk: &mut Walk<'_>, at: Point, node: &NodePath, why: Unsupported) {
    walk.settle_everywhere(node, &OwnSlot::Unanswered(why.clone()));
    walk.open(at, Some(node), why.clone());
    walk.unformed(why, Some(node));
}

/// The facts `members` are of the values at the start of `header`; a relation
/// the walk cannot form is listed as unformed.
fn facts(walk: &mut Walk<'_>, state: &mut State<'_>, header: IrBlockId, members: &[Member<'_>]) -> Result<Vec<Fact>, StateFailure> {
    let at = Point { block: header, index: 0 };
    let binder = Binder::Body { at, results: None };
    let mut facts = Vec::new();
    for member in members {
        match member.relation {
            FormedRelation::Plain(relation) => match binder.instance(state, relation)? {
                Ok(instance) => facts.push(Fact::Relation(instance)),
                Err(unsupported) => walk.unformed(unsupported, Some(member.site)),
            },
            FormedRelation::Forall(clause) => {
                binder.state_measures(state, clause_measures(clause))?;
                facts.push(Fact::Clause {
                    name: ClauseName::Lexical(member.site.clone()),
                    clause: clause.clone(),
                    at,
                    roots: Vec::new(),
                });
            }
        }
    }
    Ok(facts)
}

/// Adds the invariants of the loop `id`, whose iterations are judged alone,
/// that hold after it on the edge of its header that ends it [PAR-1].
fn after<'c>(
    walk: &mut Walk<'c>,
    state: &mut State<'_>,
    header: IrBlockId,
    id: CheckedLoopId,
    kept: &[NodePath],
) -> Result<(), StateFailure> {
    if kept.is_empty() {
        return Ok(());
    }
    let mut members = members(walk, state, header, id);
    members.retain(|member| kept.contains(member.site));
    let ends = state.form().blocks.get(header.index()).and_then(|block| match &block.terminator {
        IrTerminator::Match { targets, .. } => targets.iter().position(|target| target.tag == 0),
        _ => None,
    });
    let Some(slot) = ends else {
        return Err(StateFailure(format!("the counted loop's header {} has no edge that ends it", header.0)));
    };
    let facts = facts(walk, state, header, &members)?;
    Walk::publish_on_edge(state, EdgeId { from: header, slot }, facts)
}

/// The goal of `member` on the input whose state is the one at `point`,
/// where the edge's own facts `assuming` hold too.
fn input_goal(
    state: &mut State<'_>,
    member: &Member<'_>,
    point: Point,
    assuming: &[Fact],
    binder: &Binder<'_>,
) -> Result<Result<Goal, Unsupported>, StateFailure> {
    let claim = match member.relation {
        FormedRelation::Plain(relation) => match binder.instance(state, relation)? {
            Ok(instance) => Claim::Relation(instance),
            Err(unsupported) => return Ok(Err(unsupported)),
        },
        FormedRelation::Forall(clause) => Claim::Clause {
            clause: clause.clone(),
            at: point,
            roots: match clause_roots(state, binder, clause)? {
                Ok(roots) => roots,
                Err(why) => return Ok(Err(why)),
            },
        },
    };
    Ok(Ok(Goal {
        claim,
        assuming: assuming.to_vec(),
    }))
}

/// Adds `answer`, given at the input whose state ends at `point`, to the
/// record `record`.
fn input_answer(walk: &mut Walk<'_>, record: u32, point: Point, answer: Answer) -> Result<(), StateFailure> {
    let Some(slot) = walk.sources.answers.get_mut(record as usize) else {
        return Err(StateFailure(format!("record {record} is not the function's")));
    };
    match slot {
        Slot::Inputs(inputs) => inputs.push((point, answer)),
        _ => *slot = Slot::Inputs(vec![(point, answer)]),
    }
    Ok(())
}

/// Judges every member of `batch` on the input `edge`, in written order,
/// each after the bounds of the subscripts it reads, and answers each
/// record with the input's answer; whether each member is proved there, its
/// bounds included.
fn judge_input(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    members: &[Member<'_>],
    edge: EdgeId,
    counter: Option<BindingId>,
) -> Result<Vec<bool>, StateFailure> {
    let point = state.end(edge.from);
    let mut assuming = state.edge_facts(edge)?;
    let binder = if let Some(id) = counter {
        // The body edge gives b < upper, so this is an exact successor.
        // Keep the defining equality local to this input.
        let read = Read {
            root: Root::Local(id),
            steps: Vec::new(),
            version: Version::AtPoint,
            domain: DomainSide::ProvedBefore,
        };
        let current = state.value_of(point, &read)?.ok_or_else(|| StateFailure("missing loop binder".to_owned()))?;
        let value = state.affine(&[(current, Num::ONE)], &Num::ONE)?.ok_or_else(|| StateFailure("missing successor".to_owned()))?;
        let equality = relation(&sum(&[(value, 1)], 0), Written::Equal, &sum(&[(current, 1)], 1));
        assuming.push(Fact::Relation(equality));
        // The payload of a goal at b + 1 names it by the binder.
        let mut reads = members.iter().flat_map(|member| &member.contract.reads);
        if let Some((_, name)) = reads.find(|(noted, _)| noted.root == read.root && noted.steps.is_empty()) {
            let ty = match state.type_of(current) {
                Some(CheckedType::Integer(ty)) => Some(ty),
                _ => None,
            };
            walk.spelled
                .entry((value, point))
                .or_insert_with(|| format!("{name} + {}", payloads::literal(ty, &Num::ONE)));
        }
        Binder::Next { at: point, binder: id, value }
    } else {
        Binder::Body { at: point, results: None }
    };
    let mut proved = Vec::with_capacity(members.len());
    for member in members {
        let mut bounded = true;
        for (read, (record, selection)) in member.bounds.iter().enumerate() {
            let place = RelationPlace::LoopHeaderInvariant;
            let formed = selection_goal(walk, state, &binder, place, member.contract, *selection, &assuming)?;
            let Some(record) = record else {
                bounded &= walk.draft_bound(state, derivation, OwnKey::read(point, member.site, read), formed)?;
                continue;
            };
            let answer = walk.answered(state, derivation, point, *record, formed)?;
            bounded &= answer.as_ref().is_some_and(|answer| answer.outcome == Outcome::Proved);
            if let Some(answer) = answer {
                input_answer(walk, *record, point, answer)?;
            }
        }
        let goal = match input_goal(state, member, point, &assuming, &binder)? {
            Ok(goal) => goal,
            Err(unsupported) => {
                match member.record {
                    Some(record) => walk.stop(record, unsupported),
                    None => walk.open_own(&OwnKey::clause(point, member.site), unsupported),
                }
                proved.push(false);
                continue;
            }
        };
        if matches!(member.relation, FormedRelation::Plain(_)) {
            payloads::name_reads(walk, state, point, &member.contract.reads)?;
        }
        let formed = Formed {
            kind: RecordKind::HeaderInvariant,
            goal,
            guarded: None,
            site: Some(member.site.clone()),
            clause: Some(member.contract.spelling.clone()),
            relation: Some(member.site.clone()),
            stated: None,
        };
        let Some(record) = member.record else {
            let outcome = walk.draft(state, derivation, OwnKey::clause(point, member.site), formed)?;
            proved.push(bounded && outcome == Some(Outcome::Proved));
            continue;
        };
        let answer = walk.answered(state, derivation, point, record, Ok(formed))?;
        proved.push(bounded && answer.as_ref().is_some_and(|answer| answer.outcome == Outcome::Proved));
        if let Some(answer) = answer {
            input_answer(walk, record, point, answer)?;
        }
    }
    Ok(proved)
}

/// [STATE-5] the base batch of the header `header`, judged on each input
/// that enters the loop; once every member is derived there, each is a
/// fact of the header's values. Inside a member judged alone each of the batch
/// derived there is one by itself, and the others are left out.
pub(crate) fn base(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    header: IrBlockId,
    plan: &LoopInputs,
) -> Result<(), StateFailure> {
    let context = walk.context;
    let alone = context.judged_alone(state, Point { block: header, index: 0 });
    if let Some(judged) = context.alone.as_ref().filter(|judged| judged.headers.contains(&header)) {
        return after(walk, state, header, plan.id, &judged.kept_after);
    }
    let mut members = members(walk, state, header, plan.id);
    if let Some(judged) = &context.alone {
        members.retain(|member| !judged.withheld.contains(member.site));
    }
    if members.is_empty() {
        return Ok(());
    }
    let arms = state.arm_edges(header);
    let mut derived = vec![true; members.len()];
    for edge in arms {
        let proved = judge_input(walk, state, derivation, &members, edge, None)?;
        for (derived, proved) in derived.iter_mut().zip(proved) {
            *derived &= proved;
        }
    }
    if alone {
        let mut each = derived.iter();
        members.retain(|_| each.next().copied().unwrap_or(false));
    }
    if alone || derived.iter().all(|derived| *derived) {
        let facts = facts(walk, state, header, &members)?;
        Walk::publish(state, Point { block: header, index: 0 }, facts);
    }
    let inputs = plan.next.iter()
        .filter(|(from, _)| state.reachable(*from))
        .map(|(from, _)| EdgeId { from: *from, slot: 0 })
        .collect::<Vec<_>>();
    if let Some(last) = inputs.iter().max_by_key(|edge| state.rank(edge.from)) {
        walk.batches.entry(last.from.index()).or_default().push(Batch { members, inputs, binder: plan.binder, alone });
    }
    Ok(())
}

/// Every predecessor now has its facts. No judgment adds to another input.
pub(crate) fn next(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    block: IrBlockId,
) -> Result<(), StateFailure> {
    if let Some(batches) = walk.batches.remove(&block.index()) {
        for batch in batches {
            for edge in batch.inputs {
                let proved = judge_input(walk, state, derivation, &batch.members, edge, batch.binder)?;
                if batch.alone {
                    let failed = batch.members.iter().zip(proved).filter(|(_, proved)| !proved);
                    walk.sources.underived.extend(failed.map(|(member, _)| member.site.clone()));
                }
            }
        }
    }
    Ok(())
}
