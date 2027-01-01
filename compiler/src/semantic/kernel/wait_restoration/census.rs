use std::collections::{BTreeSet, HashMap};

use crate::ir::{IrAnalysisInstruction, IrInstruction, IrNodeId, IrType};
use crate::lowering::wait_sites;
use crate::semantic::model::CheckedType;

use super::super::state::recording::{KeptForm, WaitGuard, WaitObservation};
use super::condition::{Condition, Guard, atomics, read_guard};
use super::flow::{Disposition, GuardCheck, Protocol, judge_with_guards};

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
pub(crate) fn assess(observations: &[WaitObservation]) -> Assessment {
    assess_annotated(observations, &[])
}

pub(crate) fn assess_annotated(
    observations: &[WaitObservation],
    annotations: &[RestorationAnnotation],
) -> Assessment {
    let mut result = Assessment::default();
    let mut protocol = Protocol::default();
    let mut calls = HashMap::<_, Vec<_>>::new();
    for observation in observations {
        let summary = &observation.summary;
        result.guards += summary.guards.len();
        calls
            .entry(summary.function)
            .or_default()
            .extend(summary.callees.iter().copied());
        protocol
            .signatures
            .entry(summary.function)
            .or_default()
            .may_guard_or_join |= !summary.guards.is_empty() || summary.has_start;
    }
    // IR node IDs describe one form, so each observation selects its own
    // declarations even when the checked callable's ID occurs again.
    let selections = observations
        .iter()
        .map(|observation| {
            let mut selected = HashMap::new();
            if observation.summary.guards.is_empty() {
                return selected;
            }
            let Some(form) = observation.form() else {
                return selected;
            };
            let patterns = (|| {
                let mut state = form.state().map_err(|error| error.0)?;
                let sites =
                    wait_sites(&form.form, &form.function).map_err(|error| format!("{error:?}"))?;
                atomics(&mut state, &sites)
                    .map_err(|error| error.0)?
                    .into_iter()
                    .filter(|atomic| atomic.guard.is_some())
                    .map(|atomic| {
                        let (point, _) = atomic.guard.expect("a guarded atomic");
                        let node = form.form.blocks[point.block.index()].origins[point.index].node;
                        let predicate = read_guard(&mut state, &atomic).map_err(|error| error.0)?;
                        Ok((atomic.ty, node, predicate))
                    })
                    .collect::<Result<Vec<_>, String>>()
            })();
            match patterns {
                Ok(patterns) => {
                    for (ty, node, predicate) in patterns {
                        if let Some(Guard::Predicate(predicate)) = predicate {
                            let name = format!("{} {:?}", type_name(form, ty), predicate);
                            result
                                .annotations
                                .insert(format!("{}\t{name}", site(form, node)));
                            let index = protocol
                                .conditions
                                .iter()
                                .position(|decl| decl.state == ty && decl.predicate == predicate)
                                .unwrap_or_else(|| {
                                    let index = protocol.conditions.len();
                                    protocol.conditions.push(Condition {
                                        state: ty,
                                        name,
                                        predicate,
                                    });
                                    index
                                });
                            selected.entry((form.function.id, node)).or_insert(index);
                        }
                    }
                }
                Err(reason) => {
                    result.undetermined.insert(format!(
                        "{}\tguard formation: {reason}",
                        site(form, IrNodeId(0))
                    ));
                }
            }
            selected
        })
        .collect::<Vec<_>>();
    loop {
        let new = calls
            .iter()
            .filter(|(id, callees)| {
                !protocol.signatures[*id].may_guard_or_join
                    && callees.iter().any(|callee| {
                        protocol
                            .signatures
                            .get(callee)
                            .is_some_and(|sig| sig.may_guard_or_join)
                    })
            })
            .map(|(id, _)| *id)
            .collect::<Vec<_>>();
        if new.is_empty() {
            break;
        }
        for id in new {
            protocol.signatures.entry(id).or_default().may_guard_or_join = true;
        }
    }
    for annotation in annotations {
        let mut candidates = observations
            .iter()
            .filter_map(WaitObservation::form)
            .filter(|form| form.function.name == annotation.callable);
        let mut selected = BTreeSet::new();
        for (observation, selection) in observations.iter().zip(&selections) {
            let Some(form) = observation
                .form()
                .filter(|form| form.function.name == annotation.guard_function)
            else {
                continue;
            };
            for (node, location) in form.locations.iter().enumerate() {
                if location
                    .as_ref()
                    .is_some_and(|(_, line)| *line == annotation.guard_line)
                    && let Some(node) = IrNodeId::from_index(node)
                    && let Some(&condition) = selection.get(&(form.function.id, node))
                {
                    selected.insert(condition);
                }
            }
        }
        if let (Some(form), Some(&condition)) = (candidates.next(), selected.first())
            && selected.len() == 1
            && candidates.all(|other| {
                other.function.id == form.function.id
                    && other.function.symbol == form.function.symbol
            })
            && let Some(parameter) = form
                .function
                .parameters
                .iter()
                .position(|parameter| parameter.name == annotation.parameter)
        {
            protocol
                .signatures
                .entry(form.function.id)
                .or_default()
                .enters
                .push((parameter, condition));
            result.signatures.insert(format!(
                "{}\tparameter {} owes {}\tguard {}:{}",
                site(form, IrNodeId(0)),
                annotation.parameter,
                protocol.conditions[condition].name,
                annotation.guard_function,
                annotation.guard_line
            ));
        } else {
            result.undetermined.insert(format!(
                "cannot resolve signature test declaration {annotation:?}"
            ));
        }
    }
    for (observation, selected) in observations.iter().zip(selections) {
        let WaitObservation { summary, prototype } = observation;
        let form = match prototype {
            Ok(Some(form)) => form,
            Ok(None) => {
                for guard in &summary.guards {
                    blocked_guard(
                        &mut result,
                        &summary.callable,
                        guard,
                        "the recorder did not provide the prototype analysis form for this analysis",
                    );
                }
                continue;
            }
            Err(error) => {
                result
                    .undetermined
                    .insert(format!("{}: {}", summary.callable, error.0));
                for guard in &summary.guards {
                    blocked_guard(&mut result, &summary.callable, guard, &error.0);
                }
                continue;
            }
        };
        if result.guards == 0 {
            continue;
        }
        protocol.guards = selected;
        let ir = &form.form;
        let applicable = |ty| {
            protocol
                .conditions
                .iter()
                .any(|condition| condition.state == ty)
        };
        let checks_cancellation = protocol.checks_cancellation(form);
        let has_obligations = |id| {
            protocol.signatures.get(&id).is_some_and(|signature| {
                !signature.enters.is_empty() || !signature.exits.is_empty()
            })
        };
        let has_shared_work = has_obligations(form.function.id)
            || !summary.guards.is_empty()
            || ir.blocks.iter().any(|block| {
                block
                    .instructions
                    .iter()
                    .any(|instruction| match instruction {
                        IrInstruction::Analysis(IrAnalysisInstruction::Await { .. }) => true,
                        IrInstruction::Analysis(IrAnalysisInstruction::Hold { root, .. }) => {
                            applicable(
                                ir.analysis.types[ir.analysis.roots[root.index()].ty.index()],
                            )
                        }
                        IrInstruction::Analysis(
                            IrAnalysisInstruction::Call { call, .. }
                            | IrAnalysisInstruction::ContextStart { call, .. },
                        ) if has_obligations(call.callee) => true,
                        IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. })
                            if form.names.supplied.contains(&call.callee) =>
                        {
                            match form
                                .names
                                .functions
                                .get(&call.callee)
                                .and_then(|name| name.rsplit("::").next())
                            {
                                Some("shared_new") => {
                                    let [initial] = call.arguments.as_slice() else {
                                        return false;
                                    };
                                    let Some(IrType::Checked(ty)) = ir.value_type(initial.value)
                                    else {
                                        return false;
                                    };
                                    applicable(ir.analysis.types[ty.index()])
                                }
                                Some("cancel_source" | "cancel_state" | "cancel_fire") => {
                                    checks_cancellation
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    })
            });
        if !has_shared_work {
            continue;
        }
        match judge_with_guards(form, &protocol) {
            Ok((findings, checked)) => {
                for guard in &summary.guards {
                    let (node, check) = checked_guard(form, guard, &checked);
                    let (status, explanation) = match check {
                        GuardCheck::Declared(condition) => {
                            ("Declared", protocol.conditions[condition].name.as_str())
                        }
                        GuardCheck::Rejected(reason) => ("Rejected", reason),
                        GuardCheck::Undetermined(reason) => ("Undetermined", reason),
                    };
                    result
                        .guard_coverage
                        .push((status, format!("{}\t{explanation}", site(form, node))));
                }
                for finding in findings {
                    let mut line = format!("{}\t{}", site(form, finding.site), finding.reason);
                    if let Some(condition) = finding
                        .condition
                        .and_then(|index| protocol.conditions.get(index))
                    {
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
            }
            Err(error) => {
                result
                    .undetermined
                    .insert(format!("{}\t{}", site(form, IrNodeId(0)), error.0));
                for guard in &summary.guards {
                    blocked_guard(&mut result, &summary.callable, guard, &error.0);
                }
            }
        }
    }
    assert_eq!(
        result.guard_coverage.len(),
        result.guards,
        "each recorded guard has a coverage row"
    );
    result.guard_coverage.sort();
    result
}

fn checked_guard(
    form: &KeptForm,
    guard: &WaitGuard,
    checked: &HashMap<IrNodeId, GuardCheck>,
) -> (IrNodeId, GuardCheck) {
    form.form
        .analysis
        .nodes
        .iter()
        .position(|path| path == &guard.path)
        .and_then(IrNodeId::from_index)
        .and_then(|node| checked.get(&node).copied().map(|check| (node, check)))
        .unwrap_or_else(|| {
            panic!(
                "{} has no judgment for its recorded guard {:?} at {:?}",
                form.function.name,
                guard.path.components(),
                guard.location
            )
        })
}

fn blocked_guard(result: &mut Assessment, callable: &str, guard: &WaitGuard, reason: &str) {
    let location = guard.location.as_ref().map_or_else(
        || "source location unavailable".to_owned(),
        |(file, line)| format!("{file}:{line}"),
    );
    let finding = format!(
        "{location}\t{callable}\t{:?}\t{reason}",
        guard.path.components()
    );
    result.undetermined.insert(finding.clone());
    result.guard_coverage.push(("Undetermined", finding));
}

fn type_name(form: &KeptForm, ty: CheckedType) -> String {
    match ty {
        CheckedType::Nominal(nominal) => form
            .nominals
            .get(nominal.0 as usize)
            .map_or_else(|| format!("{ty:?}"), |ty| ty.name.clone()),
        _ => format!("{ty:?}"),
    }
}

fn site(form: &KeptForm, node: IrNodeId) -> String {
    let path = form.form.analysis.nodes.get(node.index());
    let location = form
        .locations
        .get(node.index())
        .and_then(Option::as_ref)
        .map_or_else(
            || form.names.module.clone(),
            |(path, line)| format!("{path}:{line}"),
        );
    format!(
        "{location}\t{}\t{:?}",
        form.function.name,
        path.map(|path| path.components())
    )
}

pub(crate) fn check_repeated_guard_coverage() {
    use super::super::state::recording::{Recording, wait_summary};

    let recording = Recording::wait_restoration(&["wait_until_set"]);
    let source = include_bytes!("../../../../../tests/programs/bound_context_block_end.wf");
    let input = crate::SourceInput::new("guard_coverage.wf", source);
    crate::check(&[input], crate::CompilerLimits::default()).expect("the fixture checks");
    let (_, forms) = recording.finish();
    let [form] = forms.as_slice() else {
        panic!("one waiting function forms")
    };
    let summary = wait_summary(&form.function, &form.form);
    let mut observations = [summary.clone(), summary].map(|summary| WaitObservation {
        summary,
        prototype: Ok(Some(Box::new(form.clone()))),
    });
    let repeated = assess(&observations);
    assert!(
        matches!(
            repeated.guard_coverage.as_slice(),
            [("Declared", _), ("Declared", _)]
        ),
        "{:?}",
        repeated.guard_coverage
    );
    let unavailable =
        super::super::state::StateFailure("the second prototype form failed to build".to_owned());
    let second = std::mem::replace(&mut observations[1].prototype, Err(unavailable));
    let blocked = assess(&observations);
    assert!(
        matches!(blocked.guard_coverage.as_slice(), [("Declared", _), ("Undetermined", detail)]
        if detail.ends_with("the second prototype form failed to build")),
        "{:?}",
        blocked.guard_coverage
    );
    observations[1].prototype = second;
    let form = observations[1]
        .prototype
        .as_mut()
        .expect("the form built")
        .as_deref_mut()
        .expect("a waiting form");
    let await_instruction = form
        .form
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.instructions)
        .find(|instruction| {
            matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. })
            )
        })
        .expect("the guard to remove");
    let IrInstruction::Analysis(IrAnalysisInstruction::Await { guard }) = *await_instruction else {
        unreachable!()
    };
    *await_instruction = IrInstruction::Analysis(IrAnalysisInstruction::Discard {
        value: guard,
        drops: Vec::new(),
    });
    let Err(payload) = std::panic::catch_unwind(|| assess(&observations)) else {
        panic!("the second analysis lost a guard judgment");
    };
    let message = payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .expect("coverage panic message");
    assert!(
        message.contains("wait_until_set has no judgment for its recorded guard"),
        "{message}"
    );
}
