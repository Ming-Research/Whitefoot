//! What an unproved goal lost on the way to it [DIAG-1]: the header relation
//! a join did not keep, and the calls whose rows removed what was known of a
//! subscript's bound. Each is a supposition judged beside the facts of the
//! goal's own point: the relation at the join's values, or that a measure is
//! what it was before the calls. A supposition that proves the goal without
//! contradicting the point is what the repair restores (decisions
//! `lost-header-relation-named-at-the-join` and
//! `lost-subscript-facts-name-the-writing-call`). No supposition is a fact of
//! the state, so nothing judged after reads one.

use std::collections::HashSet;

use super::super::derive::{Outcome, Shortcuts};
use super::super::relation::{Formed as FormedRelation, Relation, Written};
use super::super::state::facts::{Fact, relation_keys};
use super::super::state::values::{Node, Step, ValueId};
use super::super::state::{EdgeId, Point, State, StateFailure};
use super::contracts::{Binder, Contract};
use super::derivation::{Derivation, One};
use super::obligations::{self, Formed, RecordKind};
use super::operations::{relation, sum};
use super::payloads::{name_reads, node_text, spell, spell_relation};
use super::{Claim, Goal, Walk, range_text};
use crate::NodePath;
use crate::diagnostic_repairs::DESCRIBED_OPEN;
use crate::ir::{IrBlockId, IrRegionId, IrRegionKind};
use crate::semantic::explanations::MeasureKillNote;
use crate::semantic::model::CheckedLoopId;

/// What the repair of an unproved goal restores.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Lost {
    /// A header relation a join did not keep.
    Header(LostHeader),
    /// What was known of a subscript's bound before these calls.
    Calls(Vec<MeasureKillNote>),
}

/// A loop header's relation that one arm of a join did not keep.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LostHeader {
    /// The node of the header invariant.
    pub(crate) invariant: NodePath,
    /// The part of the relation the arm does not prove.
    pub(crate) conjunct: String,
    /// The last thing the arm evaluates.
    pub(crate) incoming: NodePath,
    /// The calls of the arm that wrote a measure the relation reads.
    pub(crate) calls: Vec<MeasureKillNote>,
}

/// What `formed`, not proved at `point`, lost on the way there, where putting
/// it back proves it.
pub(super) fn lost(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    formed: &Formed,
) -> Result<Option<Lost>, StateFailure> {
    // A header's batch is judged at its own inputs, whose failure is the
    // failure of the path itself.
    if !matches!(formed.goal.claim, Claim::Relation(_))
        || formed.kind == RecordKind::HeaderInvariant
    {
        return Ok(None);
    }
    let mut derivation = One::new(Shortcuts::On);
    if let Some(header) = lost_header(walk, state, &mut derivation, point, &formed.goal)? {
        return Ok(Some(Lost::Header(header)));
    }
    if formed.kind != RecordKind::Bounds {
        return Ok(None);
    }
    let calls = killed(walk, state, &mut derivation, point, &formed.goal)?;
    Ok((!calls.is_empty()).then_some(Lost::Calls(calls)))
}

/// Whether `goal` is proved at `point` with `supposed` beside its facts, in a
/// state they do not contradict.
fn restores(
    state: &mut State<'_>,
    derivation: &mut One,
    point: Point,
    goal: &Goal,
    supposed: Vec<Fact>,
) -> Result<bool, StateFailure> {
    let mut assuming = goal.assuming.clone();
    assuming.extend(supposed);
    let mut proves = |claim: Claim| -> Result<bool, StateFailure> {
        let goal = Goal {
            claim,
            assuming: assuming.clone(),
        };
        Ok(derivation
            .judge(state, point, &goal)?
            .is_some_and(|judged| judged.outcome == Outcome::Proved))
    };
    Ok(proves(goal.claim.clone())? && !proves(Claim::Relation(Relation::False))?)
}

/// Whether `value` is a measure of what some storage holds, or one of several
/// values of which one is.
fn is_measure(state: &State<'_>, value: ValueId) -> bool {
    let mut pending = vec![value];
    let mut walked = HashSet::new();
    while let Some(value) = pending.pop() {
        if !walked.insert(value) {
            continue;
        }
        match state.node(value) {
            Node::Entry { path, .. } | Node::Fresh { path, .. } | Node::Header { path, .. } => {
                if matches!(path.last(), Some(Step::Measure(_))) {
                    return true;
                }
            }
            Node::Select { arms, .. } => pending.extend(arms),
            Node::Cond {
                then, otherwise, ..
            } => pending.extend([then, otherwise]),
            _ => {}
        }
    }
    false
}

/// The calls that left a measure `goal` reads, where the goal is proved once
/// each such measure is what it was before them.
fn killed(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut One,
    point: Point,
    goal: &Goal,
) -> Result<Vec<MeasureKillNote>, StateFailure> {
    let mut read = goal.claim.named();
    read.retain(|value| is_measure(state, *value));
    let before = state.before_calls(&read, None)?;
    let supposed = read
        .iter()
        .map(|value| (*value, before.base(*value)))
        .filter(|(value, base)| value != base)
        .map(|(value, base)| {
            Fact::Relation(relation(
                &sum(&[(value, 1)], 0),
                Written::Equal,
                &sum(&[(base, 1)], 0),
            ))
        })
        .collect::<Vec<_>>();
    if supposed.is_empty() || !restores(state, derivation, point, goal, supposed)? {
        return Ok(Vec::new());
    }
    notes(walk, state, point, &read, None)
}

/// The calls that left a measure among `read`, in source order, each with the
/// measure as `point` reads it; no call whose block dominates `since`. Empty
/// where the source gives one of them no text.
fn notes(
    walk: &Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    read: &[ValueId],
    since: Option<IrBlockId>,
) -> Result<Vec<MeasureKillNote>, StateFailure> {
    let mut notes: Vec<MeasureKillNote> = Vec::new();
    for value in read {
        if !is_measure(state, *value) {
            continue;
        }
        let before = state.before_calls(&[*value], since)?;
        let calls = before.calls(&[*value]);
        if calls.is_empty() {
            continue;
        }
        let measure = spell(walk, state, point, *value)?;
        if measure.contains(DESCRIBED_OPEN) {
            return Ok(Vec::new());
        }
        for overwritten in calls {
            let source = state
                .form()
                .analysis
                .nodes
                .get(overwritten.call.site.index());
            let written = source
                .and_then(|source| node_text(walk, state, source))
                .and_then(|text| {
                    let arguments = range_text::arguments(&text)?;
                    let (_, argument) = arguments.get(overwritten.position)?;
                    // A place borrowed in the call is written in it; any other
                    // argument is a reference, whose referent is.
                    Some(match argument.strip_prefix('&') {
                        Some(place) => format!("{place}{}", overwritten.written),
                        None => format!("{argument}^{}", overwritten.written),
                    })
                });
            let (Some(source), Some(written)) = (source, written) else {
                return Ok(Vec::new());
            };
            if !notes.iter().any(|note| note.source == *source) {
                notes.push(MeasureKillNote {
                    source: source.clone(),
                    written,
                    measure: measure.clone(),
                    narrowable: overwritten.narrowable,
                });
            }
        }
    }
    notes.sort_by(|left, right| left.source.components().cmp(right.source.components()));
    Ok(notes)
}

/// The header relation a join before `point` did not keep, where it would
/// prove `goal`: of the joins every path to the point passes, the nearest
/// one with such a relation. Some arm keeps the relation and another does
/// not, so that the repair has one path to change.
fn lost_header(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut One,
    point: Point,
    goal: &Goal,
) -> Result<Option<LostHeader>, StateFailure> {
    let mut block = Some(point.block);
    while let Some(join) = block {
        block = state.immediate_dominator(join);
        let arms = state.arm_edges(join);
        if arms.len() < 2 || state.is_header(join) {
            continue;
        }
        for (header, id) in loops_around(state, join, &arms) {
            for contract in written(walk, state, header, id) {
                let Ok(FormedRelation::Plain(relation)) = &contract.formed else {
                    continue;
                };
                let at = Point {
                    block: join,
                    index: 0,
                };
                let Ok(kept) = (Binder::Body { at, results: None }).instance(state, relation)?
                else {
                    continue;
                };
                if !restores(state, derivation, point, goal, vec![Fact::Relation(kept)])? {
                    continue;
                }
                if let Some(lost) = losing_arm(walk, state, derivation, join, &arms, contract)? {
                    return Ok(Some(lost));
                }
            }
        }
    }
    Ok(None)
}

/// The loops whose bodies, or whose exits, meet at `join`, innermost first.
fn loops_around(
    state: &State<'_>,
    join: IrBlockId,
    arms: &[EdgeId],
) -> Vec<(IrBlockId, CheckedLoopId)> {
    let analysis = &state.form().analysis;
    let mut around = Vec::new();
    for (header, inputs) in &analysis.loops {
        let header = IrBlockId(*header);
        let region = analysis.regions.iter().position(|region| {
            matches!(region.kind, IrRegionKind::Loop(id) | IrRegionKind::CountedLoop(id) if id == inputs.id)
        });
        // The block after a loop may be an arm of a later join, and is of the
        // loop only by where it was built: what it evaluates last tells.
        let inside = |arm: &EdgeId| {
            let last = state.end(arm.from).index.saturating_sub(1);
            region
                .and_then(IrRegionId::from_index)
                .is_some_and(|region| {
                    state.in_region(
                        region,
                        Point {
                            block: arm.from,
                            index: last,
                        },
                    )
                })
        };
        if header != join && state.dominates(header, join) && arms.iter().any(inside) {
            around.push((header, inputs.id));
        }
    }
    around.sort_by_key(|(header, _)| std::cmp::Reverse(state.rank(*header)));
    around
}

/// The header invariants the loop `id` writes at `header`, in written order.
fn written<'c>(
    walk: &Walk<'c>,
    state: &State<'_>,
    header: IrBlockId,
    id: CheckedLoopId,
) -> Vec<&'c Contract> {
    let (function, contracts) = (walk.context.function, walk.context.contracts);
    let recorded = state
        .form()
        .blocks
        .get(header.index())
        .into_iter()
        .flat_map(|header| obligations::header_records(function, header))
        .map(|(_, site)| site);
    let unrecorded = function
        .range_facts
        .loops
        .get(&id)
        .into_iter()
        .flat_map(|stated| &stated.invariants);
    let mut written = recorded
        .chain(unrecorded)
        .filter_map(|node| contracts.header_invariant(function.id, node))
        .filter(|contract| !contract.range)
        .collect::<Vec<_>>();
    written.sort_by(|left, right| left.node.components().cmp(right.node.components()));
    written
}

/// The first arm of `join` that does not prove the header invariant
/// `contract`, where another does.
fn losing_arm(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    derivation: &mut One,
    join: IrBlockId,
    arms: &[EdgeId],
    contract: &Contract,
) -> Result<Option<LostHeader>, StateFailure> {
    let Ok(FormedRelation::Plain(relation)) = &contract.formed else {
        return Ok(None);
    };
    let (mut kept, mut losing) = (false, None);
    for arm in arms {
        let point = state.end(arm.from);
        let Ok(instance) = (Binder::Body {
            at: point,
            results: None,
        })
        .instance(state, relation)?
        else {
            return Ok(None);
        };
        let goal = Goal {
            claim: Claim::Relation(instance.clone()),
            assuming: state.edge_facts(*arm)?,
        };
        let Some(judged) = derivation.judge(state, point, &goal)? else {
            return Ok(None);
        };
        if judged.outcome == Outcome::Proved {
            kept = true;
        } else if losing.is_none() {
            losing = Some((*arm, point, instance, judged));
        }
    }
    let Some((arm, point, instance, judged)) = losing.filter(|_| kept) else {
        return Ok(None);
    };
    name_reads(walk, state, point, &contract.reads)?;
    let conjunct = match judged.residual.first() {
        Some(first) => spell_relation(walk, state, point, first)?,
        None => contract.spelling.clone(),
    };
    let mut read = Vec::new();
    relation_keys(judged.residual.first().unwrap_or(&instance), &mut read);
    read.sort_unstable();
    read.dedup();
    let calls = notes(walk, state, point, &read, Some(join))?;
    let Some(incoming) = last_evaluated(state, arm.from) else {
        return Ok(None);
    };
    Ok(Some(LostHeader {
        invariant: contract.node.clone(),
        conjunct: if conjunct.contains(DESCRIBED_OPEN) {
            contract.spelling.clone()
        } else {
            conjunct
        },
        incoming,
        calls,
    }))
}

/// The node of the last instruction every path that ends with `block`
/// evaluates.
fn last_evaluated(state: &State<'_>, block: IrBlockId) -> Option<NodePath> {
    let mut at = Some(block);
    while let Some(block) = at {
        let form = state.form();
        if let Some(origin) = form
            .blocks
            .get(block.index())
            .and_then(|block| block.origins.last())
        {
            return form.analysis.nodes.get(origin.node.index()).cloned();
        }
        at = state.immediate_dominator(block);
    }
    None
}
