use std::collections::{BTreeSet, HashMap};

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrNodeId, IrType};
use crate::lowering::wait_sites;
use crate::semantic::model::CheckedType;

use super::condition::{Condition, atomics, guard_predicate};
use super::flow::{Disposition, Protocol, Signature, judge};
use super::super::state::recording::{KeptForm, WaitSummary};

#[derive(Default)]
pub(crate) struct Assessment {
    pub(crate) rejected: BTreeSet<String>,
    pub(crate) undetermined: BTreeSet<String>,
    pub(crate) annotations: BTreeSet<String>,
    pub(crate) guards: usize,
}

/// Form a reproducible, type-wide trial declaration from every representable
/// guard in the checked program. This describes the annotations used in the
/// trial. Signature obligations default to empty so the trial can show where
/// an existing program needs an explicit handoff or another protocol.
pub(crate) fn assess(forms: &[KeptForm], summaries: impl IntoIterator<Item = WaitSummary>) -> Assessment {
    let mut result = Assessment::default();
    let mut protocol = Protocol::default();
    let mut calls = HashMap::new();
    for summary in summaries {
        result.guards += summary.guards;
        calls.insert(summary.function, summary.callees);
        protocol.signatures.insert(summary.function, Signature {
            may_guard_or_join: summary.guards != 0 || summary.has_start,
            ..Signature::default()
        });
    }
    for form in forms {
        if !form.form.blocks.iter().flat_map(|block| &block.instructions).any(|instruction| {
            matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }))
        }) { continue }
        let patterns = (|| {
            let mut state = form.state().map_err(|error| error.0)?;
            let sites = wait_sites(&form.form, &form.function).map_err(|error| format!("{error:?}"))?;
            atomics(&mut state, &sites).map_err(|error| error.0)?.into_iter().filter(|atomic| atomic.guard.is_some())
                .map(|atomic| {
                    let node = form.form.analysis.regions[atomic.region.index()].node.unwrap_or(IrNodeId(0));
                    let predicate = guard_predicate(&mut state, &atomic).map_err(|error| error.0)?;
                    Ok((atomic.ty, node, predicate))
                }).collect::<Result<Vec<_>, String>>()
        })();
        match patterns {
            Ok(patterns) => for (ty, node, predicate) in patterns {
                if let Some(predicate) = predicate {
                    let name = format!("{} {:?}", type_name(form, ty), predicate);
                    result.annotations.insert(format!("{}\t{name}", site(form, node)));
                    if !protocol.conditions.iter().any(|decl| decl.state == ty && decl.predicate == predicate) {
                        protocol.conditions.push(Condition { state: ty, name, predicate });
                    }
                }
            },
            Err(reason) => {
                result.undetermined.insert(format!("{}\tguard formation: {reason}", site(form, IrNodeId(0))));
            }
        }
    }
    loop {
        let new = calls.iter().filter(|(id, callees)| {
            !protocol.signatures[*id].may_guard_or_join && callees.iter().any(|callee| {
                protocol.signatures.get(callee).is_some_and(|sig| sig.may_guard_or_join)
            })
        }).map(|(id, _)| *id).collect::<Vec<_>>();
        if new.is_empty() { break }
        for id in new { protocol.signatures.entry(id).or_default().may_guard_or_join = true; }
    }
    if result.guards == 0 { return result }
    for form in forms {
        let ir = &form.form;
        let applicable = |ty| protocol.conditions.iter().any(|condition| condition.state == ty);
        let has_shared_work = ir.blocks.iter().any(|block| block.instructions.iter().any(|instruction| {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => true,
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, .. }) => {
                    applicable(ir.analysis.types[ir.analysis.roots[root.index()].ty.index()])
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) if form.names.supplied.contains(&call.callee) => {
                    match form.names.functions.get(&call.callee).and_then(|name| name.rsplit("::").next()) {
                        Some("shared_new") => {
                            let [initial] = call.arguments.as_slice() else { return false };
                            let Some(IrType::Checked(ty)) = ir.value_type(initial.value) else { return false };
                            applicable(ir.analysis.types[ty.index()])
                        }
                        Some("cancel_fire") => protocol.conditions.iter().any(|condition| type_name(form, condition.state) == "CancelState"),
                        _ => false,
                    }
                }
                _ => false,
            }
        }));
        if !has_shared_work { continue }
        match judge(form, &protocol) {
            Ok(findings) => for finding in findings {
                let mut line = format!("{}\t{}", site(form, finding.site), finding.reason);
                if let Some(condition) = finding.condition.and_then(|index| protocol.conditions.get(index)) {
                    line.push_str(&format!("\t{}", condition.name));
                }
                if let Some(origin) = finding.origin {
                    line.push_str(&format!("\t{}", site(form, origin)));
                }
                match finding.disposition {
                    Disposition::Rejected => result.rejected.insert(line),
                    Disposition::Undetermined => result.undetermined.insert(line),
                };
            },
            Err(error) => { result.undetermined.insert(format!("{}\t{}", site(form, IrNodeId(0)), error.0)); }
        }
    }
    result
}

fn type_name(form: &KeptForm, ty: CheckedType) -> String {
    match ty {
        CheckedType::Nominal(nominal) => form.nominals.get(nominal.0 as usize).map_or_else(|| format!("{ty:?}"), |ty| ty.name.clone()),
        _ => format!("{ty:?}"),
    }
}

fn site(form: &KeptForm, node: IrNodeId) -> String {
    let path = form.form.analysis.nodes.get(node.index());
    let location = form.locations.get(node.index()).and_then(Option::as_ref)
        .map_or_else(|| form.names.module.clone(), |(path, line)| format!("{path}:{line}"));
    format!("{location}\t{}\t{:?}", form.function.name, path.map(|path| path.components()))
}
