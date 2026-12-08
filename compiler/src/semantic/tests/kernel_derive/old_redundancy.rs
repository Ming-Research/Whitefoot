//! Temporary, for one differential run and reverted after it: the branch's
//! redundancy judge as it stood before the merge of main at `95d111a64`,
//! whose walk proves each local invariant by the derivation alone and which
//! judges a certificate redundant where the basis decides its target.

use crate::NodePath;
use crate::ir::{
    IrAnalysisInstruction, IrBlockId, IrInstruction, IrIntegerOperation, IrOperation, IrProof, IrTerminator,
};
use crate::semantic::kernel::derive::problem::integer_range;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, contradictory, judge, judge_with};
use crate::semantic::kernel::redundancy::{
    self, Decided, Deletion, EdgeRelations, Instance, NotPosed, Posed, Redundant, Repair,
};
use crate::semantic::kernel::relation::recording::{FormationRecord, Site};
use crate::semantic::kernel::relation::{Exact, Formed, Linear, Read, Relation, Sum, Written, compare};
use crate::semantic::kernel::stand_in::Edges;
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure};
use crate::semantic::model::{CheckedFunction, CheckedType};

use super::redundancy::{Judged, instance};

fn block_id(block: usize) -> IrBlockId {
    IrBlockId(u32::try_from(block).expect("a block id"))
}

fn posed(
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

fn relation(left: &Sum<ValueId>, written: Written, right: &Sum<ValueId>) -> Result<Relation<ValueId>, StateFailure> {
    compare(left, written, right).map_err(|_| StateFailure("a comparison leaves i128".to_owned()))
}

/// The branch's walk: requirements, exact `+`/`-` results, each local
/// invariant the derivation proves, and the edges of comparison rows.
fn old_walk(
    form: &crate::ir::IrFunction,
    function: &CheckedFunction,
    records: &[FormationRecord],
    state: &mut State<'_>,
) -> Result<(usize, Vec<String>), StateFailure> {
    let mut blocks = (0..form.blocks.len())
        .map(block_id)
        .filter(|block| state.reachable(*block))
        .collect::<Vec<_>>();
    blocks.sort_by_key(|block| state.rank(*block));
    let mut unposed = 0;
    let mut unproved = Vec::new();
    let entry = Point {
        block: blocks[0],
        index: 0,
    };
    for requirement in function.requirements.iter().filter(|requirement| requirement.subject.is_none()) {
        match posed(state, entry, records, Site::Requires, &requirement.clause) {
            Some(relation) => state.add(entry, Fact::Relation(relation)),
            None => unposed += 1,
        }
    }
    let mut edges = Edges { form };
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
                    let judgment = judge_with(state, point, &[], &domain, Shortcuts::On)?;
                    if judgment.outcome == Outcome::Proved {
                        let fact = relation(&Sum::term(result), Written::Equal, &sum)?;
                        state.add(after, Fact::Relation(fact));
                    }
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) => {
                    let Some(goal) = posed(state, point, records, Site::LocalInvariant, &proof.node_path) else {
                        unposed += 1;
                        continue;
                    };
                    let judgment = judge_with(state, point, &[], &goal, Shortcuts::On)?;
                    if judgment.outcome == Outcome::Proved {
                        state.add(after, Fact::Relation(goal));
                    } else {
                        unproved.push(proof.name.clone());
                    }
                }
                _ => {}
            }
        }
        if let IrTerminator::Match { targets, .. } = &body.terminator {
            for target in targets {
                if state.arm_sources(target.block).len() != 1 {
                    continue;
                }
                let Some(fact) = edges.edge(state, block, target.tag)? else {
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
    Ok((unposed, unproved))
}

/// The branch's judgment of every form `kept`, once.
pub(crate) fn old_judge_forms(kept: &[KeptForm], records: &[FormationRecord]) -> Judged {
    let mut forms: Vec<&KeptForm> = Vec::new();
    for form in kept {
        if !forms.iter().any(|known| known.function.id == form.function.id) {
            forms.push(form);
        }
    }
    let mut judged = Judged::default();
    for form in &forms {
        if let Err(stop) = old_judge_form(form, instance(&forms, form), records, &mut judged) {
            judged.stopped.push(format!("{}: {}", form.function.name, stop.0));
        }
    }
    judged
}

fn old_judge_form(
    kept: &KeptForm,
    instance: Instance,
    records: &[FormationRecord],
    judged: &mut Judged,
) -> Result<(), StateFailure> {
    let name = &kept.function.name;
    let mut state = kept.state()?;
    let (unposed, unproved) = old_walk(&kept.form, &kept.function, records, &mut state)?;
    judged.unposed += unposed;
    judged.unproved.extend(unproved.into_iter().map(|invariant| format!("{name}: {invariant}")));
    let mut edges = Edges { form: &kept.form };
    for condition in redundancy::conditions(&kept.form, &kept.function) {
        if !state.reachable(condition.block) {
            continue;
        }
        match redundancy::condition(&mut state, &kept.form, &kept.function, &condition, instance, &mut edges)? {
            Posed::NotPosed(reason) => judged.not_posed.push((name.clone(), reason)),
            Posed::Judged(None) => judged.admitted += 1,
            Posed::Judged(Some(found)) => judged.redundant.push((name.clone(), found)),
        }
    }
    for (block, body) in kept.form.blocks.iter().enumerate() {
        let block = block_id(block);
        if !state.reachable(block) {
            continue;
        }
        for (index, instruction) in body.instructions.iter().enumerate() {
            let IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::SourceProof(proof))) = instruction else {
                continue;
            };
            let point = Point { block, index };
            let Some(goal) = posed(&mut state, point, records, Site::LocalInvariant, &proof.node_path) else {
                if !proof.uses.is_empty() {
                    judged.not_posed.push((name.clone(), NotPosed::NoTarget));
                }
                continue;
            };
            if contradictory(&mut state, point)?.0 && judge(&mut state, point, &goal)?.outcome == Outcome::Proved {
                judged.contradictory_successes.push(format!("{name}: {}", proof.name));
            }
            if proof.uses.is_empty() {
                continue;
            }
            if instance == Instance::Concrete {
                judged.not_posed.push((name.clone(), NotPosed::ConcreteInstance));
                continue;
            }
            if basis(&mut state, point, Some(&goal))? {
                judged.redundant.push((
                    name.clone(),
                    Redundant {
                        rule: "PRF-1",
                        site: proof.node_path.clone(),
                        decided: Decided::Target,
                        deciding_facts: Vec::new(),
                        repair: Repair {
                            deletion: Deletion::RemoveUseBlock {
                                invariant: proof.node_path.clone(),
                            },
                            then_unreachable: Vec::new(),
                        },
                    },
                ));
            } else {
                judged.admitted += 1;
            }
        }
    }
    Ok(())
}

/// What the corpus comparison reads of a judgment, the deciding facts aside.
pub(crate) fn summary(judged: &Judged) -> String {
    let mut redundant = judged
        .redundant
        .iter()
        .map(|(function, found)| format!("{function}:{}:{:?}", found.rule, found.decided))
        .collect::<Vec<_>>();
    redundant.sort();
    let mut not_posed = judged
        .not_posed
        .iter()
        .map(|(function, reason)| format!("{function}:{reason:?}"))
        .collect::<Vec<_>>();
    not_posed.sort();
    format!(
        "redundant [{}] admitted {} not posed [{}] stopped {} contradictory successes {}",
        redundant.join(","),
        judged.admitted,
        not_posed.join(","),
        judged.stopped.len(),
        judged.contradictory_successes.len()
    )
}
