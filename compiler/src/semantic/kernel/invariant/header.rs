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
//! block with a backedge to the header. The answers are put in the header's
//! input order once the walk ends: the base input, then each next-header
//! input in source order.
//!
//! The active checker records a loop's affine header invariants; one
//! written as a range clause its range judgment judges with no record, so
//! the walk owes it as a draft-only goal ([`DraftKind::RangeHeaderInvariant`])
//! in the same batch.

use std::cmp::Ordering;

use super::super::derive::Outcome;
use super::super::relation::{Formed as FormedRelation, Read};
use super::super::sources::contracts::Binder;
use super::super::sources::derivation::Derivation;
use super::super::sources::obligations::{self, DraftKind, Formed, RecordKind};
use super::super::sources::{Claim, Goal, Slot, Unsupported, Walk, payloads};
use super::super::state::facts::Fact;
use super::super::state::{EdgeId, Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrProof, IrRegionKind};
use crate::semantic::model::{CheckedLoopId, CheckedStatement};

/// One member of a loop's batch: its record, where the active checker
/// forms one, the node it is owed at, its clause as written and its
/// relation.
#[derive(Clone, Debug)]
pub(crate) struct Member {
    record: Option<u32>,
    site: NodePath,
    spelling: String,
    relation: FormedRelation<Read>,
}

/// A loop's header invariants, in written order, and the points of its
/// header's inputs in the order their answers are given: each base input,
/// then each next-header input in source order.
#[derive(Clone, Debug, Default)]
pub(crate) struct Batch {
    members: Vec<Member>,
    inputs: Vec<Point>,
}

/// The loop whose header is `header`: the innermost loop region whose
/// blocks hold it.
fn loop_of(state: &State<'_>, header: IrBlockId) -> Option<CheckedLoopId> {
    state
        .form()
        .analysis
        .regions
        .iter()
        .filter_map(|region| match region.kind {
            IrRegionKind::Loop(id) | IrRegionKind::CountedLoop(id) if region.blocks.contains(&header.0) => {
                Some((region.blocks.start, id))
            }
            _ => None,
        })
        .max_by_key(|(start, _)| *start)
        .map(|(_, id)| id)
}

/// The `continue` statements of `statements` to the loop `target`, in
/// source order.
fn continues_to(statements: &[CheckedStatement], target: CheckedLoopId, found: &mut Vec<NodePath>) {
    for statement in statements {
        match statement {
            CheckedStatement::Continue { node_path, target: to, .. } if *to == target => found.push(node_path.clone()),
            CheckedStatement::Match { arms, .. } | CheckedStatement::ValueMatchLet { arms, .. } => {
                for arm in arms {
                    continues_to(&arm.body, target, found);
                }
            }
            CheckedStatement::Loop { body, .. }
            | CheckedStatement::CountedRange { body, .. }
            | CheckedStatement::Atomic { body, .. } => continues_to(body, target, found),
            _ => {}
        }
    }
}

/// [STATE-5] the next-header inputs of the loop `id` whose header is
/// `header`, in source order: each `continue` to the loop as written, then
/// the end of its body. A backedge is a `continue`'s where the statement
/// region of that `continue` starts in the backedge's block, which the
/// `continue` ends.
fn next_inputs(walk: &Walk<'_>, state: &State<'_>, header: IrBlockId, id: Option<CheckedLoopId>) -> Vec<EdgeId> {
    let mut continues = Vec::new();
    if let (Some(id), Some(body)) = (id, &walk.context.function.body) {
        continues_to(body, id, &mut continues);
    }
    let form = state.form();
    let position = |edge: &EdgeId| -> Option<&NodePath> {
        form.analysis
            .regions
            .iter()
            .filter(|region| region.kind == IrRegionKind::Statement && region.entry == edge.from)
            .filter_map(|region| form.analysis.nodes.get(region.node?.index()))
            .find(|node| continues.contains(*node))
    };
    let mut edges = state.back_edges(header);
    edges.sort_by(|left, right| match (position(left), position(right)) {
        (Some(left), Some(right)) => left.components().cmp(right.components()),
        (Some(_), None) => Ordering::Less,
        (None, Some(_)) => Ordering::Greater,
        (None, None) => Ordering::Equal,
    });
    edges
}

/// The header invariants the header `header` of the loop `id` owes, in
/// written order: each record's, and each range invariant's, which has
/// none. One whose relation the walk cannot form is stopped with why, or
/// counted as unformed where it has no record.
fn members(walk: &mut Walk<'_>, state: &State<'_>, header: IrBlockId, id: Option<CheckedLoopId>) -> Vec<Member> {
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
                    site: entry.site.clone(),
                    spelling: contract.spelling.clone(),
                    relation: relation.clone(),
                }),
            },
        }
    }
    let ranges = id.and_then(|id| function.range_facts.loops.get(&id));
    for clause in ranges.into_iter().flat_map(|range| &range.invariants) {
        match contracts.header_invariant(function.id, &clause.node) {
            None => walk.sources.unformed.push(Unsupported::NoContract),
            Some(contract) => match &contract.formed {
                Err(why) => walk.sources.unformed.push(Unsupported::Unformed(why.clone())),
                Ok(relation) => members.push(Member {
                    record: None,
                    site: clause.node.clone(),
                    spelling: contract.spelling.clone(),
                    relation: relation.clone(),
                }),
            },
        }
    }
    members.sort_by(|left, right| left.site.components().cmp(right.site.components()));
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
                match member.record {
                    Some(record) => walk.stop(record, unsupported),
                    None => walk.sources.unformed.push(unsupported),
                }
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
        let Some(record) = member.record else {
            let outcome = walk.draft(state, derivation, point, DraftKind::RangeHeaderInvariant, formed)?;
            proved &= outcome == Some(Outcome::Proved);
            continue;
        };
        let Some(judged) = derivation.judge(state, point, &formed.goal)? else {
            walk.stop(record, Unsupported::RangeClause);
            proved = false;
            continue;
        };
        let payload = payloads::payload(walk, state, point, &formed, &judged)?;
        proved &= judged.outcome == Outcome::Proved;
        let answer = walk.answer(state, derivation, point, formed.goal, judged.outcome, payload)?;
        let Some(slot) = walk.sources.answers.get_mut(record as usize) else {
            return Err(StateFailure(format!("record {record} is not the function's")));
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
    let id = loop_of(state, header);
    let members = members(walk, state, header, id);
    if members.is_empty() {
        return Ok(());
    }
    let arms = state.arm_edges(header);
    let inputs = arms
        .iter()
        .chain(&next_inputs(walk, state, header, id))
        .map(|edge| state.end(edge.from))
        .collect();
    let batch = Batch { members, inputs };
    let mut derived = true;
    for edge in arms {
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

/// [STATE-5, REL-3] puts each header invariant record's answers in its
/// header's input order: each base input, then each next-header input in
/// source order, whatever order the walk reached them in.
pub(crate) fn order_answers(walk: &mut Walk<'_>) {
    for batch in walk.batches.values() {
        for record in batch.members.iter().filter_map(|member| member.record) {
            if let Some(Slot::Inputs(inputs)) = walk.sources.answers.get_mut(record as usize) {
                inputs.sort_by_key(|(point, _)| {
                    batch
                        .inputs
                        .iter()
                        .position(|input| input == point)
                        .unwrap_or(usize::MAX)
                });
            }
        }
    }
}
