use std::collections::{BTreeSet, HashMap};

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrNodeId, IrType};
use crate::lowering::wait_sites;
use crate::semantic::model::CheckedType;

use super::condition::{Condition, Guard, atomics, read_guard};
use super::flow::{Disposition, GuardCheck, Protocol, Signature, judge_with_guards};
use super::super::state::recording::{KeptForm, WaitGuard, WaitSummary};

#[derive(Default)]
pub(crate) struct Assessment {
    pub(crate) rejected: BTreeSet<String>,
    pub(crate) undetermined: BTreeSet<String>,
    pub(crate) annotations: BTreeSet<String>,
    pub(crate) signatures: BTreeSet<String>,
    pub(crate) guards: usize,
    pub(crate) guard_coverage: Vec<(&'static str, String)>,
}

/// A test signature referring to a guard in the original source. The
/// census resolves both names before it checks the caller or callee.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RestorationAnnotation {
    pub(crate) callable: &'static str,
    pub(crate) parameter: &'static str,
    pub(crate) guard_function: &'static str,
    pub(crate) guard_line: u64,
}

/// Form a reproducible, type-wide trial declaration from every representable
/// guard in the checked program. This describes the annotations used in the
/// trial. Signature obligations default to empty so the trial can show where
/// an existing program needs an explicit handoff or another protocol.
pub(crate) fn assess(forms: &[KeptForm], summaries: impl IntoIterator<Item = WaitSummary>) -> Assessment {
    assess_annotated(forms, summaries, &[])
}

pub(crate) fn assess_annotated(
    forms: &[KeptForm], summaries: impl IntoIterator<Item = WaitSummary>, annotations: &[RestorationAnnotation],
) -> Assessment {
    let mut result = Assessment::default();
    let mut protocol = Protocol::default();
    let mut calls = HashMap::new();
    let mut inventory = HashMap::<_, Vec<WaitGuard>>::new();
    for summary in summaries {
        result.guards += summary.guards.len();
        calls.insert(summary.function, summary.callees);
        protocol.signatures.insert(summary.function, Signature {
            may_guard_or_join: !summary.guards.is_empty() || summary.has_start,
            ..Signature::default()
        });
        inventory.entry(summary.function).or_default().extend(summary.guards);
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
                    let (point, _) = atomic.guard.expect("a guarded atomic");
                    let node = form.form.blocks[point.block.index()].origins[point.index].node;
                    let predicate = read_guard(&mut state, &atomic).map_err(|error| error.0)?;
                    Ok((atomic.ty, node, predicate))
                }).collect::<Result<Vec<_>, String>>()
        })();
        match patterns {
            Ok(patterns) => for (ty, node, predicate) in patterns {
                if let Some(Guard::Predicate(predicate)) = predicate {
                    let name = format!("{} {:?}", type_name(form, ty), predicate);
                    result.annotations.insert(format!("{}\t{name}", site(form, node)));
                    let index = protocol.conditions.iter().position(|decl| decl.state == ty && decl.predicate == predicate)
                        .unwrap_or_else(|| {
                            let index = protocol.conditions.len();
                            protocol.conditions.push(Condition { state: ty, name, predicate });
                            index
                        });
                    protocol.guards.entry((form.function.id, node)).or_insert(index);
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
    for annotation in annotations {
        let candidates = forms.iter().filter(|form| form.function.name == annotation.callable).collect::<Vec<_>>();
        let mut selected = std::collections::BTreeSet::new();
        for form in forms.iter().filter(|form| form.function.name == annotation.guard_function) {
            for (node, location) in form.locations.iter().enumerate() {
                if location.as_ref().is_some_and(|(_, line)| *line == annotation.guard_line)
                    && let Some(node) = IrNodeId::from_index(node)
                    && let Some(&condition) = protocol.guards.get(&(form.function.id, node))
                { selected.insert(condition); }
            }
        }
        if let ([form], Some(&condition)) = (candidates.as_slice(), selected.first())
            && selected.len() == 1
            && let Some(parameter) = form.function.parameters.iter().position(|parameter| parameter.name == annotation.parameter)
        {
            protocol.signatures.entry(form.function.id).or_default().enters.push((parameter, condition));
            result.signatures.insert(format!("{}\tparameter {} owes {}\tguard {}:{}", site(form, IrNodeId(0)),
                annotation.parameter, protocol.conditions[condition].name, annotation.guard_function, annotation.guard_line));
        } else {
            result.undetermined.insert(format!("cannot resolve signature test declaration {annotation:?}"));
        }
    }
    if result.guards == 0 { return result }
    for form in forms {
        let ir = &form.form;
        let applicable = |ty| protocol.conditions.iter().any(|condition| condition.state == ty);
        let checks_cancellation = protocol.checks_cancellation(form);
        let has_obligations = |id| protocol.signatures.get(&id).is_some_and(|signature| !signature.enters.is_empty() || !signature.exits.is_empty());
        let has_shared_work = has_obligations(form.function.id)
            || inventory.get(&form.function.id).is_some_and(|guards| !guards.is_empty())
            || ir.blocks.iter().any(|block| block.instructions.iter().any(|instruction| {
            match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => true,
                IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, .. }) => {
                    applicable(ir.analysis.types[ir.analysis.roots[root.index()].ty.index()])
                }
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) if has_obligations(call.callee) => true,
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) if form.names.supplied.contains(&call.callee) => {
                    match form.names.functions.get(&call.callee).and_then(|name| name.rsplit("::").next()) {
                        Some("shared_new") => {
                            let [initial] = call.arguments.as_slice() else { return false };
                            let Some(IrType::Checked(ty)) = ir.value_type(initial.value) else { return false };
                            applicable(ir.analysis.types[ty.index()])
                        }
                        Some("cancel_source" | "cancel_state" | "cancel_fire") => checks_cancellation,
                        _ => false,
                    }
                }
                _ => false,
            }
        }));
        if !has_shared_work { continue }
        let expected = inventory.remove(&form.function.id).unwrap_or_default();
        match judge_with_guards(form, &protocol) {
            Ok((findings, checked)) => {
                for guard in expected {
                    let (node, check) = checked_guard(form, &guard, &checked);
                    let (status, explanation) = match check {
                        GuardCheck::Declared(condition) => ("Declared", protocol.conditions[condition].name.as_str()),
                        GuardCheck::Rejected(reason) => ("Rejected", reason),
                        GuardCheck::Undetermined(reason) => ("Undetermined", reason),
                    };
                    result.guard_coverage.push((status, format!("{}\t{explanation}", site(form, node))));
                }
                for finding in findings {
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
                }
            },
            Err(error) => {
                result.undetermined.insert(format!("{}\t{}", site(form, IrNodeId(0)), error.0));
                for guard in expected { blocked_guard(&mut result, guard, &error.0); }
            }
        }
    }
    for guard in inventory.into_values().flatten() {
        blocked_guard(&mut result, guard, "the recorder did not provide the prototype analysis form for this function");
    }
    assert_eq!(result.guard_coverage.len(), result.guards, "each recorded guard has a coverage row");
    result.guard_coverage.sort();
    result
}

fn checked_guard(form: &KeptForm, guard: &WaitGuard, checked: &HashMap<IrNodeId, GuardCheck>) -> (IrNodeId, GuardCheck) {
    form.form.analysis.nodes.iter().position(|path| path == &guard.path).and_then(IrNodeId::from_index)
        .and_then(|node| checked.get(&node).copied().map(|check| (node, check)))
        .unwrap_or_else(|| panic!("{} has no judgment for its recorded guard {:?} at {:?}",
            guard.callable, guard.path.components(), guard.location))
}

fn blocked_guard(result: &mut Assessment, guard: WaitGuard, reason: &str) {
    let location = guard.location.map_or_else(|| "source location unavailable".to_owned(), |(file, line)| format!("{file}:{line}"));
    let finding = format!("{location}\t{}\t{:?}\t{reason}", guard.callable, guard.path.components());
    result.undetermined.insert(finding.clone());
    result.guard_coverage.push(("Undetermined", finding));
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

#[test]
#[should_panic(expected = "has no judgment for its recorded guard")]
fn the_census_detects_a_missing_guard_judgment_in_a_repeated_analysis() {
    use super::super::state::recording::{Recording, wait_summary};

    let recording = Recording::wait_restoration(&["wait_until_set"]);
    let source = include_bytes!("../../../../../tests/programs/bound_context_block_end.wf");
    let input = crate::SourceInput::new("guard_coverage.wf", source);
    crate::check(&[input], crate::CompilerLimits::default()).expect("the fixture checks");
    let (_, mut forms) = recording.finish();
    let [form] = forms.as_slice() else { panic!("one waiting function forms") };
    let summary = wait_summary(&form.function, &form.form);
    forms.push(form.clone());
    let repeated = assess(&forms, [summary.clone(), summary.clone()]);
    assert_eq!(repeated.guard_coverage.len(), 2);
    let form = &mut forms[1];
    let await_instruction = form.form.blocks.iter_mut().flat_map(|block| &mut block.instructions).find(|instruction| {
        matches!(instruction, IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }))
    }).expect("the guard to remove");
    let IrInstruction::Analysis(IrAnalysisInstruction::Await { guard }) = *await_instruction else { unreachable!() };
    *await_instruction = IrInstruction::Analysis(IrAnalysisInstruction::Discard { value: guard, drops: Vec::new() });
    assess(&forms, [summary.clone(), summary]);
}
