//! A stand-in, for the compiler's tests alone, for the fact sources the
//! derivation's probes need. #471's fact sources and #474's local invariant
//! facts replace it, and it is deleted when they merge.
//!
//! It walks one function in program order and gives four kinds of fact:
//! each requirement of the function at its entry, over the parameters'
//! entry values; at the first point of each arm of a branch on a comparison
//! row, the comparison that arm selects; after each exact `+` or `-` row
//! whose domain the derivation proves at the point before it, its result as
//! the sum or difference of its operands; and after each local invariant
//! the derivation proves at its point, its relation. Nothing else is a fact.
//! Each obligation is judged with the shortcut on or off, as the walk is
//! asked.

use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrIntegerOperation, IrOperation, IrProof, IrTerminator,
    IrValueId,
};
use crate::semantic::kernel::derive::problem::integer_range;
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, add, judge_with};
use crate::semantic::kernel::redundancy::EdgeRelations;
use crate::semantic::kernel::relation::recording::{FormationRecord, Site};
use crate::semantic::kernel::relation::{Exact, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedFunction, CheckedType};

use super::block_id;
use crate::NodePath;
use crate::semantic::kernel::relation::{Formed, Linear, Read};

/// What one walk found.
pub(crate) struct Walked {
    /// Each local invariant's outcome at its point, in program order.
    pub(crate) invariants: Vec<(String, Outcome)>,
    /// The derivation's work over the walk, the joins' bounds included.
    pub(crate) work: Work,
    /// The joins' share of it.
    pub(crate) joins: Work,
    /// Requirements and local invariants the stand-in could not pose: the
    /// new formation formed no plain relation, or the state names no value
    /// for one of its reads.
    pub(crate) unposed: usize,
}

/// Walks `form`, the analysis phase of `function`, adding the stand-in's
/// facts in program order and judging each local invariant at its point,
/// with the shortcut as `shortcuts` says. Every requirement and local
/// invariant must be posed: a test whose premise or goal went missing would
/// judge a weaker state than it states.
pub(crate) fn walk(
    form: &IrFunction,
    function: &CheckedFunction,
    records: &[FormationRecord],
    state: &mut State<'_>,
    shortcuts: Shortcuts,
) -> Walked {
    let walked = try_walk(form, function, records, state, shortcuts).expect("the stand-in walks");
    assert_eq!(walked.unposed, 0, "the stand-in poses every requirement and local invariant");
    walked
}

/// [`walk`], or the state's failure, counting the requirements and local
/// invariants it cannot pose instead of refusing them, as a walk over the
/// whole corpus needs.
pub(crate) fn try_walk(
    form: &IrFunction,
    function: &CheckedFunction,
    records: &[FormationRecord],
    state: &mut State<'_>,
    shortcuts: Shortcuts,
) -> Result<Walked, StateFailure> {
    let mut blocks = (0..form.blocks.len())
        .map(block_id)
        .filter(|block| state.reachable(*block))
        .collect::<Vec<_>>();
    blocks.sort_by_key(|block| state.rank(*block));
    let mut walked = Walked {
        invariants: Vec::new(),
        work: Work::default(),
        joins: Work::default(),
        unposed: 0,
    };
    let entry = Point {
        block: blocks[0],
        index: 0,
    };
    for requirement in function.requirements.iter().filter(|requirement| requirement.subject.is_none()) {
        match posed(state, entry, records, Site::Requires, &requirement.clause) {
            Some(relation) => state.add(entry, Fact::Relation(relation)),
            None => walked.unposed += 1,
        }
    }
    for block in blocks {
        let body = &form.blocks[block.index()];
        for (index, instruction) in body.instructions.iter().enumerate() {
            let point = Point { block, index };
            let after = Point { block, index: index + 1 };
            match instruction {
                IrInstruction::Define {
                    result,
                    operation:
                        IrOperation::Integer {
                            operation: operation @ (IrIntegerOperation::AddExact | IrIntegerOperation::SubtractExact),
                            arguments,
                            ..
                        },
                    ..
                } => {
                    let [left, right] = arguments.as_slice() else {
                        continue;
                    };
                    let result = state.class(*result)?;
                    let Some(CheckedType::Integer(ty)) = state.type_of(result) else {
                        continue;
                    };
                    let mut sum = Sum::term(state.class(*left)?);
                    let sign = if *operation == IrIntegerOperation::AddExact { 1 } else { -1 };
                    sum.add_term(state.class(*right)?, &Exact::from(sign));
                    let (low, high) = integer_range(ty);
                    let domain = Relation::And(vec![
                        relation(&sum, Written::LessEqual, &Sum::constant(high.exact()))?,
                        relation(&sum, Written::GreaterEqual, &Sum::constant(low.exact()))?,
                    ]);
                    let judgment = judge_with(state, point, &domain, shortcuts)?;
                    walked.work = add(walked.work, judgment.work);
                    if judgment.outcome == Outcome::Proved {
                        let fact = relation(&Sum::term(result), Written::Equal, &sum)?;
                        state.add(after, Fact::Relation(fact));
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let Some(goal) = posed(state, point, records, Site::LocalInvariant, &proof.node_path)
                        .filter(|_| !proof.uses.is_empty())
                    else {
                        walked.unposed += 1;
                        continue;
                    };
                    let judgment = judge_with(state, point, &goal, shortcuts)?;
                    walked.work = add(walked.work, judgment.work);
                    if judgment.outcome == Outcome::Proved {
                        state.add(after, Fact::Relation(goal));
                    }
                    walked.invariants.push((proof.name.clone(), judgment.outcome));
                }
                _ => {}
            }
        }
        if let IrTerminator::Match { scrutinee, targets, .. } = &body.terminator {
            for target in targets {
                if state.arm_sources(target.block).len() != 1 {
                    continue;
                }
                let Some(fact) = edge_relation(form, state, *scrutinee, target.tag)? else {
                    continue;
                };
                state.add(
                    Point {
                        block: target.block,
                        index: 0,
                    },
                    Fact::Relation(fact),
                );
            }
        }
    }
    walked.joins = state.join_work();
    walked.work = add(walked.work, walked.joins);
    Ok(walked)
}

/// The plain relation the new formation last formed at `site` at a node at
/// or below `node`, over the values its reads name at `point`; `None` where
/// it formed none or the state names no value for a read.
pub(crate) fn posed(
    state: &mut State<'_>,
    point: Point,
    records: &[FormationRecord],
    site: Site,
    node: &NodePath,
) -> Option<Relation<ValueId>> {
    let record = records.iter().rev().find(|record| {
        record.site == site
            && record
                .node
                .as_ref()
                .is_some_and(|formed| formed.components.starts_with(&node.components))
    })?;
    let Ok(Formed::Plain(relation)) = &record.new else {
        return None;
    };
    let mut missing = false;
    let mapped = relation.map_keys(&mut |read: &Read| match state.value_of(point, read) {
        Ok(Some(value)) => Linear {
            terms: vec![(value, 1)],
            constant: 0,
        },
        _ => {
            missing = true;
            Linear::constant(0)
        }
    });
    match mapped {
        Ok(relation) if !missing => Some(relation),
        _ => None,
    }
}

/// The stand-in's edge relations: the comparison an integer comparison
/// row's match selects on each edge [STATE-2], and none for any other
/// condition.
pub(crate) struct Edges<'f> {
    pub(crate) form: &'f IrFunction,
}

impl EdgeRelations for Edges<'_> {
    fn edge(&mut self, state: &mut State<'_>, block: IrBlockId, tag: u32) -> Result<Option<Relation<ValueId>>, StateFailure> {
        let IrTerminator::Match { scrutinee, .. } = &self.form.blocks[block.index()].terminator else {
            return Ok(None);
        };
        edge_relation(self.form, state, *scrutinee, tag)
    }
}

/// The relation the edge that selects `tag` of a match on `scrutinee`
/// publishes, where an integer comparison row defines the scrutinee: the
/// comparison on the true edge and its negation on the false edge.
fn edge_relation(
    form: &IrFunction,
    state: &mut State<'_>,
    scrutinee: IrValueId,
    tag: u32,
) -> Result<Option<Relation<ValueId>>, StateFailure> {
    let Some((written, left, right)) = comparison(form, scrutinee) else {
        return Ok(None);
    };
    let (left, right) = (Sum::term(state.class(left)?), Sum::term(state.class(right)?));
    let selected = if tag == 1 { written } else { negation(written) };
    relation(&left, selected, &right).map(Some)
}

fn relation(left: &Sum<ValueId>, written: Written, right: &Sum<ValueId>) -> Result<Relation<ValueId>, StateFailure> {
    compare(left, written, right).map_err(|_| StateFailure("a comparison leaves i128".to_owned()))
}

/// The comparison an integer comparison row defining `value` states, with
/// its operands.
fn comparison(form: &IrFunction, value: IrValueId) -> Option<(Written, IrValueId, IrValueId)> {
    form.blocks.iter().flat_map(|body| &body.instructions).find_map(|instruction| {
        let IrInstruction::Define {
            result,
            operation: IrOperation::Integer {
                operation, arguments, ..
            },
            ..
        } = instruction
        else {
            return None;
        };
        let [left, right] = arguments.as_slice() else {
            return None;
        };
        let written = match operation {
            IrIntegerOperation::Equal => Written::Equal,
            IrIntegerOperation::NotEqual => Written::NotEqual,
            IrIntegerOperation::Less => Written::Less,
            IrIntegerOperation::LessEqual => Written::LessEqual,
            IrIntegerOperation::Greater => Written::Greater,
            IrIntegerOperation::GreaterEqual => Written::GreaterEqual,
            _ => return None,
        };
        (*result == value).then_some((written, *left, *right))
    })
}

const fn negation(written: Written) -> Written {
    match written {
        Written::Equal => Written::NotEqual,
        Written::NotEqual => Written::Equal,
        Written::Less => Written::GreaterEqual,
        Written::LessEqual => Written::Greater,
        Written::Greater => Written::LessEqual,
        Written::GreaterEqual => Written::Less,
    }
}
