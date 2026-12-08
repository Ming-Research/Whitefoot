//! A stand-in, for the compiler's tests alone, for the fact sources the
//! derivation's probes need. The fact sources, once #796 answers them by
//! the one derivation, and #474's local invariant facts replace it, and it
//! is deleted when both have merged.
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
    IrAnalysisInstruction, IrFunction, IrInstruction, IrIntegerOperation, IrOperation, IrProof, IrTerminator, IrValueId,
};
use crate::semantic::kernel::derive::problem::integer_range;
use crate::semantic::kernel::derive::search::Work;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, add, judge_with};
use crate::semantic::kernel::relation::recording::{FormationRecord, Site};
use crate::semantic::kernel::relation::{Exact, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedFunction, CheckedType};

use super::{block_id, formed, over_values};

/// What one walk found.
pub(super) struct Walked {
    /// Each local invariant's outcome at its point, in program order.
    pub(super) invariants: Vec<(String, Outcome)>,
    /// The derivation's work over the walk, the joins' bounds included.
    pub(super) work: Work,
    /// The joins' share of it.
    pub(super) joins: Work,
}

/// Walks `form`, the analysis phase of `function`, adding the stand-in's
/// facts in program order and judging each local invariant at its point,
/// with the shortcut as `shortcuts` says.
pub(super) fn walk(
    form: &IrFunction,
    function: &CheckedFunction,
    records: &[FormationRecord],
    state: &mut State<'_>,
    shortcuts: Shortcuts,
) -> Walked {
    let mut blocks = (0..form.blocks.len())
        .map(block_id)
        .filter(|block| state.reachable(*block))
        .collect::<Vec<_>>();
    blocks.sort_by_key(|block| state.rank(*block));
    let mut walked = Walked {
        invariants: Vec::new(),
        work: Work::default(),
        joins: Work::default(),
    };
    let entry = Point {
        block: blocks[0],
        index: 0,
    };
    for requirement in function.requirements.iter().filter(|requirement| requirement.subject.is_none()) {
        let relation = over_values(state, entry, formed(records, Site::Requires, &requirement.clause));
        state.add(entry, Fact::Relation(relation));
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
                    let result = class(state, *result);
                    let Some(CheckedType::Integer(ty)) = state.type_of(result) else {
                        continue;
                    };
                    let mut sum = Sum::term(class(state, *left));
                    let sign = if *operation == IrIntegerOperation::AddExact { 1 } else { -1 };
                    sum.add_term(class(state, *right), &Exact::from(sign));
                    let (low, high) = integer_range(ty);
                    let domain = Relation::And(vec![
                        relation(&sum, Written::LessEqual, &Sum::constant(high.exact())),
                        relation(&sum, Written::GreaterEqual, &Sum::constant(low.exact())),
                    ]);
                    let judgment = judge_with(state, point, &domain, shortcuts).expect("judged");
                    walked.work = add(walked.work, judgment.work);
                    if judgment.outcome == Outcome::Proved {
                        let fact = relation(&Sum::term(result), Written::Equal, &sum);
                        state.add(after, Fact::Relation(fact));
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let goal = over_values(state, point, formed(records, Site::LocalInvariant, &proof.node_path));
                    let judgment = judge_with(state, point, &goal, shortcuts).expect("judged");
                    walked.work = add(walked.work, judgment.work);
                    if judgment.outcome == Outcome::Proved {
                        state.add(after, Fact::Relation(goal));
                    }
                    walked.invariants.push((proof.name.clone(), judgment.outcome));
                }
                _ => {}
            }
        }
        if let IrTerminator::Match { scrutinee, targets, .. } = &body.terminator
            && let Some((written, left, right)) = comparison(form, *scrutinee)
        {
            let (left, right) = (Sum::term(class(state, left)), Sum::term(class(state, right)));
            for target in targets {
                if state.arm_sources(target.block).len() != 1 {
                    continue;
                }
                let selected = if target.tag == 1 { written } else { negation(written) };
                let fact = relation(&left, selected, &right);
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
    walked
}

fn class(state: &mut State<'_>, value: IrValueId) -> ValueId {
    state.class(value).expect("a class")
}

fn relation(left: &Sum<ValueId>, written: Written, right: &Sum<ValueId>) -> Relation<ValueId> {
    compare(left, written, right).expect("within i128")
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
