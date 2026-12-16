use std::collections::{BTreeSet, HashMap};

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrNodeId};
use crate::lowering::wait_sites;
use crate::semantic::model::CheckedType;

use super::condition::{Condition, atomics, guard_predicate};
use super::flow::{Disposition, Protocol, Signature, judge};
use super::super::state::recording::KeptForm;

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
pub(crate) fn assess(forms: &[KeptForm]) -> Assessment {
    let mut result = Assessment::default();
    let mut protocol = Protocol::default();
    let mut summaries = HashMap::new();
    for form in forms {
        let nodes = &form.form.analysis.nodes;
        let mut guarded = 0;
        let mut callees = Vec::new();
        for block in &form.form.blocks {
            for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
                match instruction {
                    IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => guarded += 1,
                    IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                        let start = form.form.analysis.regions[origin.statement.index()].node
                            .is_some_and(|node| form.function.waiting.context_starts.contains(&nodes[node.index()]));
                        if !start { callees.push(call.callee); }
                    }
                    _ => {}
                }
            }
        }
        result.guards += guarded;
        summaries.insert(form.function.id, callees);
        protocol.signatures.insert(form.function.id, Signature {
            may_guard_or_join: guarded != 0 || !form.function.waiting.context_starts.is_empty(),
            ..Signature::default()
        });
        if guarded == 0 { continue }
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
        let new = summaries.iter().filter(|(id, callees)| {
            !protocol.signatures[*id].may_guard_or_join && callees.iter().any(|callee| {
                protocol.signatures.get(callee).is_some_and(|sig| sig.may_guard_or_join)
            })
        }).map(|(id, _)| *id).collect::<Vec<_>>();
        if new.is_empty() { break }
        for id in new { protocol.signatures.entry(id).or_default().may_guard_or_join = true; }
    }
    if result.guards == 0 { return result }
    for form in forms {
        let has_shared_work = form.form.blocks.iter().any(|block| block.instructions.iter().any(|instruction| {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { .. } | IrAnalysisInstruction::Await { .. }) => true,
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => form.names.functions.get(&call.callee)
                    .is_some_and(|name| matches!(name.as_str(), "shared_new" | "cancel_fire")),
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
