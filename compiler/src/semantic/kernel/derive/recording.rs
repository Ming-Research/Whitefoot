//! What the corpus test reads of the derivation over one function's state,
//! beside the active checker: the bounds every join records, whether each
//! block's entry state is contradictory, the interval of each integer
//! operand of each operation row at its instruction [OP-18], the outcome of
//! each local invariant at its point, and the outcome of each postcondition
//! at each return, with the relation the new formation formed. Each is
//! computed twice, the second time on a state formed again, and a
//! difference is a failure. Each obligation is judged with the shortcut on,
//! so each answer the shortcut gives is judged again by the whole problem's
//! search in a build with debug assertions (`derive::decide_with`).
//!
//! A local invariant with a certificate is judged with its certificate
//! [PRF-1] on the facts the stand-in gives, for every function with one;
//! its target alone is posed as any other invariant's.
//!
//! A postcondition is posed where it needs no fact source to form its goal:
//! an unrouted clause, at every return of a function with one result, its
//! result read as the returned value with no step below it and its
//! parameters read at entry or at the return. Any other clause is counted as
//! not posed.

use super::super::certificate::over_values;
use super::super::certificate::recording::{self as certificates, Records};
use super::super::relation::recording::{self as relations, FormationRecord, Site, formed_at, formed_below};
use super::super::relation::{Formed, Relation, Root};
use super::super::stand_in::{self, Certified, Mode, Sources};
use super::super::state::facts::Fact;
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure, Types};
use super::{Interval, Outcome, Shortcuts, contradictory, interval, judge};
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrProof, IrTerminator};
use crate::semantic::entailment::EntailmentCallee;
use crate::semantic::model::{CheckedFunction, CheckedSourceProof, CheckedType};
use crate::semantic::postcondition::CheckedPostcondition;

/// What the derivation found over one function.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Summary {
    /// Reachable blocks that two or more edges enter.
    pub(crate) joins: usize,
    /// Bounds among the facts where each block begins.
    pub(crate) bounds: usize,
    /// Blocks whose entry state is contradictory.
    pub(crate) contradictory: usize,
    pub(crate) intervals: Vec<Option<Interval>>,
    pub(crate) invariants: Vec<Posed>,
    /// Each postcondition clause, in source order, with its outcome at each
    /// return whose state is not contradictory.
    pub(crate) postconditions: Vec<Clause>,
    /// Each local invariant with a certificate, in program order, judged
    /// with it on the stand-in's facts.
    pub(crate) certified: Vec<Certified>,
    /// The stand-in's facts the certificates' walk skipped.
    pub(crate) skipped: usize,
    /// The judgments the shortcut proved, of every obligation judged.
    pub(crate) shortcut: usize,
}

/// One local invariant posed at its point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Posed {
    pub(crate) name: String,
    pub(crate) node: crate::NodePath,
    /// Whether a certificate is written after it: its outcome then is the
    /// target's with no step, and its verdict is among the certified.
    pub(crate) certificate: bool,
    /// `None` where the new formation formed no plain relation, or the state
    /// names no value for one of its reads.
    pub(crate) outcome: Option<Outcome>,
}

/// One postcondition clause posed at the returns.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Clause {
    /// Whether the clause is posed: unrouted, of a function with one result,
    /// formed as a plain relation whose every read names a value.
    pub(crate) posed: bool,
    /// The outcome at each return posed, in block order.
    pub(crate) outcomes: Vec<Outcome>,
}

/// The derivation over one function, judged twice.
pub(crate) fn exercise(
    form: &IrFunction,
    function: &CheckedFunction,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<Summary, StateFailure> {
    let first = summarize(form, function, callees, types)?;
    let second = summarize(form, function, callees, types)?;
    if first != second {
        return Err(StateFailure(format!(
            "a second judgment differs: {first:?} against {second:?}"
        )));
    }
    Ok(first)
}

fn summarize(
    form: &IrFunction,
    function: &CheckedFunction,
    callees: &[EntailmentCallee],
    types: Types<'_>,
) -> Result<Summary, StateFailure> {
    let mut state = State::new(form, function.id, callees, types)?;
    let mut summary = Summary {
        postconditions: function
            .postconditions
            .iter()
            .map(|clause| Clause {
                posed: formable(clause),
                outcomes: Vec::new(),
            })
            .collect(),
        ..Summary::default()
    };
    for (block, body) in form.blocks.iter().enumerate() {
        let block = IrBlockId(u32::try_from(block).map_err(|_| StateFailure("too many blocks".to_owned()))?);
        let entry = Point { block, index: 0 };
        if !state.reachable(block) {
            continue;
        }
        if state.arm_sources(block).len() >= 2 {
            summary.joins += 1;
        }
        let facts = state.facts(entry)?;
        summary.bounds += facts.iter().filter(|fact| matches!(fact, Fact::Bound { .. })).count();
        if contradictory(&mut state, entry)?.0 {
            summary.contradictory += 1;
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let point = Point { block, index };
            match instruction {
                IrInstruction::Define { operation, .. } => {
                    for operand in operation.operands() {
                        let value = state.class(operand)?;
                        if matches!(state.type_of(value), Some(CheckedType::Integer(_))) {
                            summary.intervals.push(interval(&mut state, point, value)?);
                        }
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let posed = pose(&mut state, point, proof, &mut summary.shortcut)?;
                    summary.invariants.push(posed);
                }
                _ => {}
            }
        }
        if let IrTerminator::Return { value, .. } = &body.terminator {
            let returned = state.class(*value)?;
            let point = state.end(block);
            if contradictory(&mut state, point)?.0 {
                continue;
            }
            for (clause, posed) in function.postconditions.iter().zip(&mut summary.postconditions) {
                if !posed.posed {
                    continue;
                }
                match ensure(&mut state, point, clause, returned, &mut summary.shortcut)? {
                    Some(outcome) => posed.outcomes.push(outcome),
                    None => {
                        posed.posed = false;
                        posed.outcomes.clear();
                    }
                }
            }
        }
    }
    (summary.certified, summary.skipped) = certified(form, function, &mut State::new(form, function.id, callees, types)?);
    Ok(summary)
}

/// Each local invariant of `form` with a certificate, judged with it on the
/// stand-in's facts, in its lenient mode, and the facts it skipped.
fn certified(form: &IrFunction, function: &CheckedFunction, state: &mut State<'_>) -> (Vec<Certified>, usize) {
    let mut walk = |relations: &[FormationRecord], certificates: &Records| {
        let has_certificate = form.blocks.iter().flat_map(|body| &body.instructions).any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof)))
                    if certificates.certificate(&proof.node_path).is_some()
            )
        });
        if !has_certificate {
            return (Vec::new(), 0);
        }
        let sources = Sources {
            relations,
            certificates,
        };
        let walked = stand_in::walk_with(form, function, sources, state, Mode::Lenient, Shortcuts::On);
        (walked.certified, walked.skipped)
    };
    relations::with_records(|relations| certificates::with_records(|certificates| walk(relations, certificates)))
        .flatten()
        .unwrap_or_default()
}

/// Whether a postcondition clause can be posed with no fact source: an
/// unrouted clause selected at some return, of one result.
fn formable(clause: &CheckedPostcondition) -> bool {
    clause.selector.variant.is_none()
        && clause.selector.route.is_none()
        && !clause.selected_returns.is_empty()
        && clause.selected_returns.iter().all(|selected| selected.values.len() == 1)
}

/// The outcome of `goal` at `point`, counting it in `shortcut` where the
/// shortcut proved it.
fn judged(
    state: &mut State<'_>,
    point: Point,
    goal: &Relation<ValueId>,
    shortcut: &mut usize,
) -> Result<Outcome, StateFailure> {
    let judgment = judge(state, point, goal)?;
    *shortcut += judgment.work.shortcut;
    Ok(judgment.outcome)
}

/// A local invariant's relation, as the new formation formed it, judged at
/// its point.
fn pose(
    state: &mut State<'_>,
    point: Point,
    proof: &CheckedSourceProof,
    shortcut: &mut usize,
) -> Result<Posed, StateFailure> {
    let name = proof.name.clone();
    let node = proof.node_path.clone();
    let certificate =
        certificates::with_records(|records| records.certificate(&proof.node_path).is_some()).unwrap_or(false);
    let Some(Formed::Plain(relation)) = formed_at(Site::LocalInvariant, &proof.node_path) else {
        return Ok(Posed {
            name,
            node,
            certificate,
            outcome: None,
        });
    };
    let goal = over_values(&relation, &mut |read| state.value_of(point, read))?;
    Ok(Posed {
        name,
        node,
        certificate,
        outcome: match goal {
            Some(goal) => Some(judged(state, point, &goal, shortcut)?),
            None => None,
        },
    })
}

/// A postcondition's relation, as the new formation formed it, judged at a
/// return whose returned value is `returned`; `None` where it cannot be
/// posed.
fn ensure(
    state: &mut State<'_>,
    point: Point,
    clause: &CheckedPostcondition,
    returned: ValueId,
    shortcut: &mut usize,
) -> Result<Option<Outcome>, StateFailure> {
    let Some(Formed::Plain(relation)) = formed_below(Site::Ensures, &clause.selector.block) else {
        return Ok(None);
    };
    let goal = over_values(&relation, &mut |read| match &read.root {
        Root::Result(0) if read.steps.is_empty() => Ok(Some(returned)),
        Root::Result(_) => Ok(None),
        _ => state.value_of(point, read),
    })?;
    match goal {
        Some(goal) => Ok(Some(judged(state, point, &goal, shortcut)?)),
        None => Ok(None),
    }
}
