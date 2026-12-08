//! A stand-in, for the compiler's tests alone, for the fact sources the
//! derivation's probes and the certificate comparison need. The fact
//! sources, once #796 answers them by the one derivation, and #474's local
//! invariant facts replace it, and it is deleted when both have merged.
//!
//! It walks one function in program order and gives four kinds of fact:
//! each requirement of the function at its entry, over the parameters'
//! entry values; at the first point of each arm of a branch on a comparison
//! row, the comparison that arm selects; after each exact `+` or `-` row
//! whose domain the derivation proves at the point before it, its result as
//! the sum or difference of its operands; and after each local invariant
//! that holds at its point, its relation. A local invariant with no
//! certificate holds where the derivation proves it, and one with a
//! certificate where the certificate holds [PRF-1]. Nothing else is a fact.
//!
//! Each obligation the walk poses itself is judged with the shortcut on or
//! off, as the walk is asked; a certificate is judged as the certificate
//! block judges it, with the shortcut on, which changes no outcome.
//!
//! In its strict mode, for a fixture, a relation the new formation did not
//! form or a read the state names no value for is a test failure. In its
//! lenient mode, for the corpus, it skips that fact and counts it.
//!
//! The redundancy judgments [OP-5] ask it, through [`Edges`], for the
//! relation each edge of a branch on a comparison row publishes [STATE-2]:
//! the same comparison the walk adds there.

use super::certificate::recording::{NotPosed, Records};
use super::certificate::{self, Target};
use super::derive::problem::integer_range;
use super::derive::search::Work;
use super::derive::{Outcome, Shortcuts, add, judge_with};
use super::redundancy::EdgeRelations;
use super::relation::recording::{FormationRecord, Site};
use super::relation::{Exact, Formed, Read, Relation, Sum, Written, compare};
use super::state::facts::Fact;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure};
use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrFunction, IrInstruction, IrIntegerOperation, IrOperation, IrProof,
    IrTerminator, IrValueId,
};
use crate::semantic::model::{CheckedFunction, CheckedType};

/// Whether a fact the stand-in cannot form fails the test or is skipped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Mode {
    Strict,
    Lenient,
}

/// What the stand-in reads the written relations and certificates from.
#[derive(Clone, Copy)]
pub(crate) struct Sources<'r> {
    pub(crate) relations: &'r [FormationRecord],
    pub(crate) certificates: &'r Records,
}

/// One local invariant with a certificate, as the walk judged it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Certified {
    pub(crate) name: String,
    pub(crate) node: NodePath,
    pub(crate) verdict: Result<certificate::Outcome, NotPosed>,
}

/// What one walk found.
pub(crate) struct Walked {
    /// Each local invariant with no certificate, with its outcome at its
    /// point, in program order.
    pub(crate) invariants: Vec<(String, Outcome)>,
    /// Each local invariant with a certificate, in program order.
    pub(crate) certified: Vec<Certified>,
    /// The facts the lenient mode skipped.
    pub(crate) skipped: usize,
    /// The derivation's work over the walk, the joins' bounds included.
    pub(crate) work: Work,
    /// The joins' share of it.
    pub(crate) joins: Work,
}

/// Walks `form`, the analysis phase of `function`, in the strict mode with
/// no certificate, with the shortcut as `shortcuts` says.
pub(crate) fn walk(
    form: &IrFunction,
    function: &CheckedFunction,
    records: &[FormationRecord],
    state: &mut State<'_>,
    shortcuts: Shortcuts,
) -> Walked {
    walk_with(
        form,
        function,
        Sources {
            relations: records,
            certificates: &Records::default(),
        },
        state,
        Mode::Strict,
        shortcuts,
    )
}

/// Walks `form`, the analysis phase of `function`, adding the stand-in's
/// facts in program order and judging each local invariant at its point,
/// with the shortcut as `shortcuts` says.
pub(crate) fn walk_with(
    form: &IrFunction,
    function: &CheckedFunction,
    sources: Sources<'_>,
    state: &mut State<'_>,
    mode: Mode,
    shortcuts: Shortcuts,
) -> Walked {
    try_walk_with(form, function, sources, state, mode, shortcuts).expect("the stand-in walks")
}

/// [`walk_with`], or the state's failure where the state stops: a walk over
/// every function of the corpus records the stop and goes on.
pub(crate) fn try_walk_with(
    form: &IrFunction,
    function: &CheckedFunction,
    sources: Sources<'_>,
    state: &mut State<'_>,
    mode: Mode,
    shortcuts: Shortcuts,
) -> Result<Walked, StateFailure> {
    let mut blocks = (0..form.blocks.len())
        .map(block_id)
        .filter(|block| state.reachable(*block))
        .collect::<Vec<_>>();
    blocks.sort_by_key(|block| state.rank(*block));
    let mut walked = Walked {
        invariants: Vec::new(),
        certified: Vec::new(),
        skipped: 0,
        work: Work::default(),
        joins: Work::default(),
    };
    let entry = Point {
        block: blocks[0],
        index: 0,
    };
    for requirement in function.requirements.iter().filter(|requirement| requirement.subject.is_none()) {
        match relation_at(sources.relations, Site::Requires, &requirement.clause, state, entry, mode)? {
            Some(relation) => state.add(entry, Fact::Relation(relation)),
            None => walked.skipped += 1,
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
                    let judgment = judge_with(state, point, &[], &domain, shortcuts)?;
                    walked.work = add(walked.work, judgment.work);
                    if judgment.outcome == Outcome::Proved {
                        let fact = relation(&Sum::term(result), Written::Equal, &sum)?;
                        state.add(after, Fact::Relation(fact));
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let Some(goal) = relation_at(sources.relations, Site::LocalInvariant, &proof.node_path, state, point, mode)?
                    else {
                        walked.skipped += 1;
                        continue;
                    };
                    let steps = sources.certificates.steps(&proof.node_path, sources.relations);
                    if matches!(&steps, Ok(steps) if steps.is_empty()) {
                        let judgment = judge_with(state, point, &[], &goal, shortcuts)?;
                        walked.work = add(walked.work, judgment.work);
                        if judgment.outcome == Outcome::Proved {
                            state.add(after, Fact::Relation(goal));
                        }
                        walked.invariants.push((proof.name.clone(), judgment.outcome));
                        continue;
                    }
                    let verdict = match steps {
                        Ok(steps) => {
                            let target = target(sources.relations, &proof.node_path, goal.clone());
                            Ok(certificate::judge(state, point, &target, &steps)?)
                        }
                        Err(not_posed) => Err(not_posed),
                    };
                    if verdict == Ok(certificate::Outcome::Holds) {
                        state.add(after, Fact::Relation(goal));
                    }
                    walked.certified.push(Certified {
                        name: proof.name.clone(),
                        node: proof.node_path.clone(),
                        verdict,
                    });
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

fn block_id(block: usize) -> IrBlockId {
    IrBlockId(u32::try_from(block).expect("a block id"))
}

/// The plain relation the new formation formed at `site` at a node at or
/// below `node`, over the values its reads name at `point`; in the lenient
/// mode `None` where there is none.
pub(crate) fn relation_at(
    records: &[FormationRecord],
    site: Site,
    node: &NodePath,
    state: &mut State<'_>,
    point: Point,
    mode: Mode,
) -> Result<Option<Relation<ValueId>>, StateFailure> {
    let formed = records.iter().rev().find(|record| {
        record.site == site
            && record
                .node
                .as_ref()
                .is_some_and(|formed| formed.components.starts_with(&node.components))
    });
    let relation: &Relation<Read> = match formed.map(|record| &record.new) {
        Some(Ok(Formed::Plain(relation))) => relation,
        other => {
            assert!(mode == Mode::Lenient, "a plain {site:?} relation is formed at {node:?}: {other:?}");
            return Ok(None);
        }
    };
    let over = certificate::over_values(relation, &mut |read| state.value_of(point, read))?;
    assert!(
        over.is_some() || mode == Mode::Lenient,
        "the state names every read of the {site:?} relation at {node:?}"
    );
    Ok(over)
}

/// The target of the local invariant at `node`, as the stand-in spells it:
/// the written relation, and each part of a conjunction described in words
/// between marks, since the stand-in renders no value; the place that owes
/// the target spells each part with the one renderer of relations.
pub(crate) fn target(records: &[FormationRecord], node: &NodePath, goal: Relation<ValueId>) -> Target {
    let spelling = spelling(records, node);
    let parts = match &goal {
        Relation::And(parts) => (1..=parts.len())
            .map(|ordinal| format!("\u{ab}part {ordinal} of `{spelling}`\u{bb}"))
            .collect(),
        _ => vec![spelling.clone()],
    };
    Target {
        node: node.clone(),
        spelling,
        parts,
        goal,
    }
}

/// The local invariant at `node` as written.
fn spelling(records: &[FormationRecord], node: &NodePath) -> String {
    records
        .iter()
        .rev()
        .find(|record| record.site == Site::LocalInvariant && record.node.as_ref() == Some(node))
        .map(|record| record.spelling.clone())
        .unwrap_or_default()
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
