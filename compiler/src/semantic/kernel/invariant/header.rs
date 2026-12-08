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
//! The base batch is judged as the walk enters the header, every entering
//! arm's block walked before it; each next-header batch as the walk ends a
//! block with a backedge to the header, in the order the walk reaches them.

use super::super::derive::Outcome;
use super::super::relation::{Formed as FormedRelation, Read};
use super::super::sources::contracts::Binder;
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{self, Formed, RecordKind};
use super::super::sources::{Answer, Claim, Goal, Slot, Unsupported, Walk, payloads};
use super::super::state::facts::Fact;
use super::super::state::{EdgeId, Point, State, StateFailure};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrProof};

/// One member of a loop's batch: its record, the node it is owed at, its
/// clause as written and its relation.
#[derive(Clone, Debug)]
pub(crate) struct Member {
    record: u32,
    site: crate::NodePath,
    spelling: String,
    relation: FormedRelation<Read>,
}

/// A loop's header invariants, in written order.
#[derive(Clone, Debug, Default)]
pub(crate) struct Batch {
    members: Vec<Member>,
}

/// The header invariants the header `header` owes, each record whose
/// relation the walk cannot form stopped with why.
fn members(walk: &mut Walk<'_>, state: &State<'_>, header: IrBlockId) -> Vec<Member> {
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
                    record: *record,
                    site: entry.site.clone(),
                    spelling: contract.spelling.clone(),
                    relation: relation.clone(),
                }),
            },
        }
    }
    members
}

/// The goal of `member` on the input whose state is the one at `point`,
/// where the edge's own facts `assuming` hold too.
fn input_goal(
    state: &mut State<'_>,
    member: &Member,
    point: Point,
    assuming: &[Fact],
) -> Result<Result<Goal, Unsupported>, StateFailure> {
    let claim = match &member.relation {
        FormedRelation::Plain(relation) => match (Binder::Body { at: point, results: None }).instance(state, relation)? {
            Ok(instance) => Claim::Relation(instance),
            Err(unsupported) => return Ok(Err(unsupported)),
        },
        FormedRelation::Forall(clause) => Claim::Clause {
            clause: clause.clone(),
            at: point,
            roots: Vec::new(),
        },
    };
    Ok(Ok(Goal {
        claim,
        assuming: assuming.to_vec(),
    }))
}

/// Judges every member of `batch` on the input `edge`, in written order,
/// and answers each member's record with the input's answer; whether every
/// member is proved there.
fn judge_input(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    batch: &Batch,
    edge: EdgeId,
) -> Result<bool, StateFailure> {
    let point = state.end(edge.from);
    let assuming = state.edge_facts(edge)?;
    let mut proved = true;
    for member in &batch.members {
        let goal = match input_goal(state, member, point, &assuming)? {
            Ok(goal) => goal,
            Err(unsupported) => {
                walk.stop(member.record, unsupported);
                proved = false;
                continue;
            }
        };
        let formed = Formed {
            kind: RecordKind::HeaderInvariant,
            goal,
            guarded: None,
            site: Some(member.site.clone()),
            clause: Some(member.spelling.clone()),
            drafts: Vec::new(),
        };
        let judged = derivation.judge(state, point, &formed.goal)?;
        let payload = payloads::payload(walk, state, point, &formed, &judged)?;
        proved &= judged.outcome == Outcome::Proved;
        let answer = Answer {
            goal: formed.goal,
            outcome: judged.outcome,
            payload,
        };
        let Some(slot) = walk.sources.answers.get_mut(member.record as usize) else {
            return Err(StateFailure(format!("record {} is not the function's", member.record)));
        };
        match slot {
            Slot::Inputs(inputs) => inputs.push((point, answer)),
            _ => *slot = Slot::Inputs(vec![(point, answer)]),
        }
    }
    Ok(proved)
}

/// [STATE-5] the base batch of the header `header`, judged on each input
/// that enters the loop; once every member is derived there, each is a
/// fact of the header's values.
pub(crate) fn base(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    header: IrBlockId,
) -> Result<(), StateFailure> {
    let batch = Batch {
        members: members(walk, state, header),
    };
    if batch.members.is_empty() {
        return Ok(());
    }
    let mut derived = true;
    for edge in state.arm_edges(header) {
        derived &= judge_input(walk, state, derivation, &batch, edge)?;
    }
    if derived {
        let at = Point { block: header, index: 0 };
        let mut facts = Vec::new();
        for member in &batch.members {
            match &member.relation {
                FormedRelation::Plain(relation) => {
                    match (Binder::Body { at, results: None }).instance(state, relation)? {
                        Ok(instance) => facts.push(Fact::Relation(instance)),
                        Err(unsupported) => walk.sources.unformed.push(unsupported),
                    }
                }
                FormedRelation::Forall(clause) => facts.push(Fact::Clause {
                    clause: clause.clone(),
                    at,
                    roots: Vec::new(),
                }),
            }
        }
        Walk::publish(state, derivation, at, at, facts)?;
    }
    walk.batches.insert(header.index(), batch);
    Ok(())
}

/// [STATE-5] the batch of each header whose next-header input `block`
/// ends with, judged on that input; it adds no fact.
pub(crate) fn next(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut dyn Derivation,
    block: IrBlockId,
) -> Result<(), StateFailure> {
    let mut headers = walk.batches.keys().copied().collect::<Vec<_>>();
    headers.sort_unstable();
    for header in headers {
        let Some(id) = IrBlockId::from_index(header) else {
            continue;
        };
        let edges = state
            .back_edges(id)
            .into_iter()
            .filter(|edge| edge.from == block)
            .collect::<Vec<_>>();
        if edges.is_empty() {
            continue;
        }
        let Some(batch) = walk.batches.get(&header).cloned() else {
            continue;
        };
        for edge in edges {
            judge_input(walk, state, derivation, &batch, edge)?;
        }
    }
    Ok(())
}
