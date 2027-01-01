use crate::ir::{IrAnalysisInstruction, IrInstruction, IrNodeId};
use crate::lowering::wait_sites;
use crate::semantic::model::{CheckedType, IntegerType};

use super::super::relation::Written;
use super::super::state::Point;
use super::super::state::recording::{KeptForm, Recording, WaitObservation, wait_summary};
use super::condition::{
    Condition, Operand, Predicate, Proof, atomics, guard_predicate, prove_block, prove_initial,
};
use super::flow::{Disposition, Protocol, Signature, judge};
use super::prepared_state;

const FIRST: &str = include_str!("../../../../../tests/programs/bound_context_block_end.wf");

fn forms(source: &str, names: &[&str]) -> Vec<KeptForm> {
    let recording = Recording::wait_restoration(names);
    let input = crate::SourceInput::new("wait_restoration.wf", source.as_bytes());
    crate::check(&[input], crate::CompilerLimits::default())
        .expect("the fixture passes the ordinary checker");
    recording.finish().1
}

fn assess_forms(forms: Vec<KeptForm>) -> super::Assessment {
    let observations = forms
        .into_iter()
        .map(|form| WaitObservation {
            summary: wait_summary(&form.function, &form.form),
            prototype: Ok(Some(Box::new(form))),
        })
        .collect::<Vec<_>>();
    super::assess(&observations)
}

fn select_guards(form: &KeptForm, protocol: &mut Protocol, condition: usize) {
    for block in &form.form.blocks {
        for (instruction, origin) in block.instructions.iter().zip(&block.origins) {
            if matches!(
                instruction,
                IrInstruction::Analysis(IrAnalysisInstruction::Await { .. })
            ) {
                protocol
                    .guards
                    .insert((form.function.id, origin.node), condition);
            }
        }
    }
}

fn source_line(form: &KeptForm, node: IrNodeId) -> u64 {
    form.locations[node.index()]
        .as_ref()
        .expect("source location for the finding")
        .1
}

/// [WAIT-3] Restoration sees the actual delivery before the local proofs
/// and cites the executable statement that caused it.
#[test]
fn a_bound_join_uses_the_delivery_before_local_proofs() {
    use crate::lowering::WaitSiteKind;
    let source =
        include_str!("../../../../../tests/conformance/cases/wait3-pos-joined-proof-sequence.wf");
    let forms = forms(source, &["start"]);
    let [form] = forms.as_slice() else {
        panic!("one starting function")
    };
    let sites = wait_sites(&form.form, &form.function).expect("the program's wait sites");
    let starts = sites
        .iter()
        .filter(|site| site.kind == WaitSiteKind::Start { bound: true })
        .collect::<Vec<_>>();
    let joins = sites
        .iter()
        .filter(|site| site.kind == WaitSiteKind::JoinBound)
        .collect::<Vec<_>>();
    let ([start], [join]) = (starts.as_slice(), joins.as_slice()) else {
        panic!("{sites:?}")
    };
    assert_eq!(start.region, join.region);
    let launch = &form.form.blocks[start.block.index()].instructions[start.index];
    let body = &form.form.blocks[join.block.index()];
    let delivery = &body.instructions[join.index];
    assert!(matches!((launch, delivery), (
        IrInstruction::Analysis(IrAnalysisInstruction::ContextStart { start: id, .. }),
        IrInstruction::Analysis(IrAnalysisInstruction::ContextAwait { start: awaited, .. }),
    ) if id == awaited));
    let proof = body
        .instructions
        .iter()
        .position(|inst| {
            matches!(
                inst,
                IrInstruction::Analysis(IrAnalysisInstruction::Proof(crate::IrProof::SourceProof(
                    _
                )))
            )
        })
        .expect("a local proof after delivery");
    assert!(join.index < proof);
    assert_eq!(
        form.names.nodes[join.node.index()].as_deref(),
        Some("let seen = pending;")
    );
}

#[test]
fn restoration_uses_the_held_value_and_distinguishes_preserving_from_establishing() {
    let condition = Condition {
        name: "set".to_owned(),
        state: CheckedType::Integer(IntegerType::U64),
        predicate: Predicate::Compare {
            left: Operand::State(Vec::new()),
            op: Written::NotEqual,
            right: Operand::Integer(0),
        },
    };
    let keep_only = FIRST
        .replace(" when value^ != 0_u64", "")
        .replace("    set value^ = 2_u64;", "    let seen = value^;");
    let breaking = FIRST.replace("2_u64;", "0_u64;");
    for (source, expected) in [
        (
            FIRST,
            Proof {
                keeps: true,
                establishes: true,
            },
        ),
        (
            keep_only.as_str(),
            Proof {
                keeps: true,
                establishes: false,
            },
        ),
        (
            breaking.as_str(),
            Proof {
                keeps: false,
                establishes: false,
            },
        ),
    ] {
        let forms = forms(source, &["wait_until_set"]);
        let [form] = forms.as_slice() else {
            panic!("one waiting function")
        };
        let sites = wait_sites(&form.form, &form.function).expect("the program's wait sites");
        let mut state = prepared_state(form).expect("the fact state forms");
        let atomics = atomics(&mut state, &sites).expect("the program's atomic statements");
        let [atomic] = atomics.as_slice() else {
            panic!("one atomic statement")
        };
        assert_eq!(atomic.ty, condition.state);
        let expected_guard = atomic.guard.map(|_| condition.predicate.clone());
        assert_eq!(
            guard_predicate(&mut state, atomic).expect("the guard forms"),
            expected_guard
        );
        assert_eq!(atomic.exits.len(), 1, "the test checks one exit");
        assert_eq!(
            prove_block(&mut state, atomic, &condition).expect("the atomic block is judged"),
            expected
        );
    }
    let forms = forms(FIRST, &["main"]);
    let [form] = forms.as_slice() else {
        panic!("one main function")
    };
    let mut state = prepared_state(form).expect("the fact state forms");
    for (block, body) in form.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) = instruction
                && form.names.functions[&call.callee].ends_with("shared_new")
            {
                assert!(
                    !prove_initial(
                        &mut state,
                        Point::at(block, index).expect("the constructor point"),
                        call.arguments[0].value,
                        &condition
                    )
                    .expect("the initial condition is judged")
                );
                return;
            }
        }
    }
    panic!("the constructor is reached by the test");
}

/// [SHARE-2, STATE-2] a block is entered only where its guard is True, so
/// one whose guard a literal makes False has no arrival and restores every
/// condition; one whose guard a literal makes True is judged by its writes.
#[test]
fn a_block_a_literal_guard_never_enters_restores_every_condition() {
    let condition = integer_condition(Written::NotEqual, 0);
    for (guard, enters) in [
        ("no", false),
        ("bnot(yes)", false),
        ("band(yes, no)", false),
        ("yes", true),
        ("bor(yes, no)", true),
    ] {
        let source = FIRST
            .replace(
                "  atomic value = &cell when",
                "  let yes = True();\n  let no = False();\n  atomic value = &cell when",
            )
            .replace("value^ != 0_u64", guard)
            .replace("2_u64;", "0_u64;");
        let forms = forms(&source, &["wait_until_set"]);
        let [form] = forms.as_slice() else {
            panic!("one waiting function")
        };
        let sites = wait_sites(&form.form, &form.function).expect("the program's wait sites");
        let mut state = prepared_state(form).expect("the fact state forms");
        let atomics = atomics(&mut state, &sites).expect("the program's atomic statements");
        let [atomic] = atomics.as_slice() else {
            panic!("one atomic statement")
        };
        assert!(atomic.guard.is_some(), "the statement has a guard");
        assert_eq!(
            prove_block(&mut state, atomic, &condition).expect("the atomic block is judged"),
            Proof {
                keeps: !enters,
                establishes: !enters
            },
            "{guard}"
        );
    }
}

#[test]
fn obligations_reach_the_first_cases_join_on_the_paths_that_still_owe_them() {
    let protocol = Protocol {
        conditions: vec![Condition {
            name: "set".to_owned(),
            state: CheckedType::Integer(IntegerType::U64),
            predicate: Predicate::Compare {
                left: Operand::State(Vec::new()),
                op: Written::NotEqual,
                right: Operand::Integer(0),
            },
        }],
        ..Protocol::default()
    };
    let early = FIRST.replace(
        "    atomic value = &cell {",
        "    let observed = pending;\n    atomic value = &cell {",
    );
    let empty = FIRST.replace("0_u64..1_u64", "0_u64..0_u64");
    for (source, expected) in [
        (FIRST, None),
        (early.as_str(), Some(("bound context join", 15))),
        (
            empty.as_str(),
            Some(("activation exits while restoration is owed", 19)),
        ),
    ] {
        let forms = forms(source, &["main"]);
        let [form] = forms.as_slice() else {
            panic!("one starting function")
        };
        let findings = judge(form, &protocol).expect("the program's obligations are judged");
        match expected {
            Some((reason, line)) => {
                let finding = findings
                    .iter()
                    .find(|finding| {
                        finding.disposition == Disposition::Rejected && finding.reason == reason
                    })
                    .unwrap_or_else(|| panic!("missing {reason} in {findings:?}"));
                assert_eq!(source_line(form, finding.site), line);
                assert_eq!(finding.condition, Some(0));
                assert_eq!(
                    source_line(form, finding.origin.expect("the original debt")),
                    11
                );
            }
            None => assert!(findings.is_empty(), "{findings:?}"),
        }
    }
}

fn integer_condition(op: Written, value: i128) -> Condition {
    Condition {
        name: "ready".to_owned(),
        state: CheckedType::Integer(IntegerType::U64),
        predicate: Predicate::Compare {
            left: Operand::State(Vec::new()),
            op,
            right: Operand::Integer(value),
        },
    }
}

#[test]
fn a_guard_must_match_a_condition_declared_for_its_state() {
    let forms = forms(FIRST, &["wait_until_set"]);
    let [form] = forms.as_slice() else {
        panic!("one waiting function")
    };
    let mut other = integer_condition(Written::NotEqual, 1);
    other.name = "other".to_owned();
    let mut protocol = Protocol {
        conditions: vec![other, integer_condition(Written::NotEqual, 0)],
        ..Protocol::default()
    };
    for (selected, rejects) in [(0, true), (1, false)] {
        select_guards(form, &mut protocol, selected);
        let findings =
            judge(form, &protocol).expect("the guard is checked against its selected condition");
        assert_eq!(
            findings.iter().any(|finding| {
                finding.disposition == Disposition::Rejected
                    && finding.reason == "guard does not match its selected condition"
            }),
            rejects,
            "{findings:?}"
        );
    }
}

#[test]
fn each_condition_is_checked_at_construction_and_atomic_exit() {
    let source = r#"fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 2_u64);
  atomic value = &cell when value^ != 0_u64 {
    set value^ = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let bad_creation = source.replace("value: 2_u64", "value: 1_u64");
    let bad_exit = source.replace("set value^ = 2_u64;", "set value^ = 1_u64;");
    let mut other = integer_condition(Written::NotEqual, 1);
    other.name = "avoids_one".to_owned();
    let mut protocol = Protocol {
        conditions: vec![integer_condition(Written::NotEqual, 0), other],
        ..Protocol::default()
    };
    let observed = [
        (source, None),
        (bad_creation.as_str(), Some("guarded wait")),
        (
            bad_exit.as_str(),
            Some("activation exits while restoration is owed"),
        ),
    ]
    .map(|(source, expected)| {
        let forms = forms(source, &["main"]);
        let [form] = forms.as_slice() else {
            panic!("one function forms")
        };
        select_guards(form, &mut protocol, 0);
        let findings = judge(form, &protocol).expect("both type conditions are checked");
        if let Some(reason) = expected {
            assert!(
                findings.iter().all(|finding| finding.condition == Some(1)),
                "{findings:?}"
            );
            findings
                .iter()
                .find(|finding| {
                    finding.reason == reason && finding.disposition == Disposition::Rejected
                })
                .map(|finding| {
                    (
                        source_line(form, finding.site),
                        source_line(form, finding.origin.expect("the original debt")),
                    )
                })
        } else {
            assert!(findings.is_empty(), "{findings:?}");
            None
        }
    });
    assert_eq!(
        observed,
        [None, Some((3, 2)), Some((6, 3))],
        "guard and exit locations with their separate debt origins"
    );
}

#[test]
fn a_helper_guard_is_refused_and_an_unannotated_guard_is_undetermined() {
    let helper = include_str!("../../../../../tests/programs/helper_guard_wake.wf");
    let forms = forms(helper, &[]);
    let assessment = assess_forms(forms);
    assert!(
        assessment.rejected.iter().any(|finding| {
            finding.contains("wait_restoration.wf:39") && finding.contains("guard contains a call")
        }),
        "{:?}",
        assessment.rejected
    );
    let unannotated = self::forms(FIRST, &["wait_until_set"]);
    let findings =
        judge(&unannotated[0], &Protocol::default()).expect("the direct guard can be read");
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].disposition, Disposition::Undetermined);
    assert_eq!(findings[0].reason, "guard has no selected test condition");
}

#[test]
fn host_pipe_operations_create_no_guard_restoration_obligation() {
    let pipe = include_str!("../../../../../tests/programs/pipe_contexts.wf");
    let forms = forms(pipe, &["consume", "produce", "relay", "main"]);
    assert_eq!(forms.len(), 4);
    let assessment = assess_forms(forms);
    assert_eq!(assessment.guards, 0);
    assert!(assessment.rejected.is_empty() && assessment.undetermined.is_empty());
}

#[test]
fn an_unfired_cancellation_source_is_reported_at_creation() {
    let source = include_str!(
        "../../../../../tests/conformance/cases/cancel-guard-run-fired-before-entry.wf"
    )
    .replace("  std::time::cancel_fire(source: &source);\n", "");
    let forms = forms(&source, &[]);
    let assessment = assess_forms(forms);
    assert!(
        assessment.undetermined.iter().any(|finding| {
            finding.starts_with("wait_restoration.wf:2\t")
                && finding.contains("cancellation declaration creates")
        }),
        "{:?}",
        assessment.undetermined
    );
}

#[test]
fn a_programs_cancel_state_has_its_own_type_identity() {
    let source = r#"struct CancelState {
  ready: Bool;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let source = std::time::cancel_source();
  std::time::close_cancel_source(source: move source);
  let ready = True();
  let initial = CancelState(ready: ready);
  let cell = shared_new::<CancelState>(value: initial);
  atomic state = &cell when state^.ready {
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    let forms = forms(source, &[]);
    let assessment = assess_forms(forms);
    assert_eq!(assessment.annotations.len(), 1);
    assert!(
        assessment.rejected.is_empty() && assessment.undetermined.is_empty(),
        "{:?} {:?}",
        assessment.rejected,
        assessment.undetermined
    );
}

#[test]
fn a_boolean_guard_with_no_prototype_predicate_is_undetermined() {
    let source = "fn wait(cell: Shared<Bool>) -> result: unit pure waits {\n  atomic value = &cell when bnot(value^) {\n  }\n  return unit;\n}\n";
    let forms = forms(source, &["wait"]);
    let findings = judge(&forms[0], &Protocol::default()).expect("the guard is examined");
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(
        findings[0].disposition,
        Disposition::Undetermined,
        "{findings:?}"
    );
    assert!(findings[0].reason.contains("Boolean"), "{findings:?}");
}

#[test]
fn a_fixed_turn_cannot_establish_progress_for_every_waiter() {
    let source = include_str!("../../../../../tests/programs/busy_contexts.wf");
    let keep = source.replace("      set turns^.turn = next;\n", "");
    let fixed = source.replace("set turns^.turn = next;", "set turns^.turn = 1_u64;");
    for (source, keeps) in [(keep, true), (fixed, false)] {
        let forms = forms(&source, &["play"]);
        let [form] = forms.as_slice() else {
            panic!("one player function")
        };
        let sites = wait_sites(&form.form, &form.function).expect("the player's wait sites");
        let mut state = prepared_state(form).expect("the player's fact state");
        let atomics = atomics(&mut state, &sites).expect("the player has a guarded atomic");
        let [atomic] = atomics.as_slice() else {
            panic!("one atomic in the player")
        };
        let predicate = guard_predicate(&mut state, atomic)
            .expect("the guard forms")
            .expect("the guard can be declared");
        assert!(
            matches!(
                predicate,
                Predicate::Compare {
                    left: Operand::State(_),
                    op: Written::Equal,
                    right: Operand::Waiter {
                        index: 0,
                        ty: IntegerType::U64
                    },
                }
            ),
            "{predicate:?}"
        );
        let condition = Condition {
            name: "my_turn".to_owned(),
            state: atomic.ty,
            predicate,
        };
        assert_eq!(
            prove_block(&mut state, atomic, &condition).expect("the block is judged"),
            Proof {
                keeps,
                establishes: false
            }
        );
    }
}

#[test]
fn a_queue_obligation_reaches_the_join_inside_the_starting_loop() {
    let source = include_str!("../../../../../tests/programs/deadlock_loop_join.wf");
    let forms = forms(source, &[]);
    let assessment = assess_forms(forms);
    assert!(assessment.rejected.iter().any(|finding| {
        let fields = finding.split('\t').collect::<Vec<_>>();
        matches!(fields.as_slice(), ["wait_restoration.wf:24", "main", _, "bound context join", condition, "wait_restoration.wf:21", ..]
            if condition.contains("left: State([Measure(Length)]), op: Greater, right: Integer(0)"))
    }), "{:?}", assessment.rejected);
}

#[test]
fn a_frozen_value_supplies_the_initial_fact_as_a_scalar_field_does() {
    let source =
        include_str!("../../../../../tests/conformance/cases/share1-pos-frozen-read-in-guard.wf");
    let scalar = source
        .replace("root: Frozen<u8>;", "root: u8;")
        .replace("  let root = frozen_new::<u8>(value: 7_u8);\n", "")
        .replace("root: move root", "root: 7_u8")
        .replace("value: move state", "value: state")
        .replace("registry^.root.inner", "registry^.root");
    let rewritten = crate::SourceInput::new("frozen_guard_rewrite.wf", scalar.as_bytes());
    crate::check(&[rewritten], crate::CompilerLimits::default())
        .expect("the scalar rewrite also passes the front end");
    let other = source.replace("value: 7_u8", "value: 8_u8");
    for (source, rejects) in [
        (source, false),
        (scalar.as_str(), false),
        (other.as_str(), true),
    ] {
        let forms = forms(source, &[]);
        let assessment = assess_forms(forms);
        assert_eq!(assessment.annotations.len(), 1);
        assert!(
            assessment.undetermined.is_empty(),
            "{:?}",
            assessment.undetermined
        );
        if rejects {
            assert!(assessment.rejected.iter().any(|finding| {
                let fields = finding.split('\t').collect::<Vec<_>>();
                matches!(fields.as_slice(), ["wait_restoration.wf:10", "main", _, "guarded wait", condition, "wait_restoration.wf:8", ..]
                    if condition.contains("left: State([Field(0), Deref]), op: Equal, right: Integer(7)"))
            }), "{:?}", assessment.rejected);
        } else {
            assert!(assessment.rejected.is_empty(), "{:?}", assessment.rejected);
        }
    }
}

#[test]
fn a_guard_on_one_target_does_not_declare_a_condition_on_another_target() {
    let source = "fn caller() -> result: unit pure waits {
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  let initial = False();
  let ready = shared_new::<Bool>(value: initial);
  atomic work = &ready, state = &stop when work^ {
    set work^ = state^.fired;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let forms = forms(source, &["caller"]);
    let [form] = forms.as_slice() else {
        panic!("one caller")
    };
    let sites = wait_sites(&form.form, &form.function).expect("the caller's wait sites");
    let mut state = form.state().expect("the caller's state");
    let atomics = atomics(&mut state, &sites).expect("the caller's atomic targets");
    let [a, b] = atomics.as_slice() else {
        panic!("two held targets")
    };
    let first = guard_predicate(&mut state, a).expect("the first target's predicate");
    let second = guard_predicate(&mut state, b).expect("the second target's predicate");
    assert!(first.is_some());
    assert_eq!(second, None);
}

#[test]
fn the_relay_condition_applies_to_both_bare_objects_until_their_types_differ() {
    let source = include_str!(
        "../../../../../tests/conformance/cases/share-pos-guard-progress-through-relay.wf"
    );
    let rewrite = format!(
        "struct Ready {{\n  number: u8;\n}}\n\nstruct Total {{\n  number: u8;\n}}\n\n{source}"
    )
        .replace("cell: Shared<u8>", "cell: Shared<Ready>")
        .replace("cell: &Shared<u8>", "cell: &Shared<Ready>")
        .replace("total: Shared<u8>", "total: Shared<Total>")
        .replace("total: &Shared<u8>", "total: &Shared<Total>")
        .replace("shared_share::<u8>(shared: cell)", "shared_share::<Ready>(shared: cell)")
        .replace("shared_share::<u8>(shared: total)", "shared_share::<Total>(shared: total)")
        .replace("let cell = shared_new::<u8>(value: 0_u8);", "let initial = Ready(number: 0_u8);\n  let cell = shared_new::<Ready>(value: initial);")
        .replace("let total = shared_new::<u8>(value: 0_u8);", "let initial_total = Total(number: 0_u8);\n  let total = shared_new::<Total>(value: initial_total);")
        .replace("value^", "value^.number")
        .replace("sum^", "sum^.number");
    for (source, shared_type) in [(source, true), (rewrite.as_str(), false)] {
        let forms = forms(source, &["consume", "relay", "run", "main"]);
        let consume = forms
            .iter()
            .find(|form| form.function.name == "consume")
            .expect("consume forms");
        let sites =
            wait_sites(&consume.form, &consume.function).expect("the consumer's wait sites");
        let mut state = consume.state().expect("the consumer's state");
        let atomics = atomics(&mut state, &sites).expect("the consumer's atomic targets");
        let [cell, total] = atomics.as_slice() else {
            panic!("one read of cell and one update of total")
        };
        assert_eq!(cell.ty == total.ty, shared_type);
        let predicate = guard_predicate(&mut state, cell)
            .expect("the condition forms")
            .expect("the guard reads cell");
        let mut protocol = Protocol {
            conditions: vec![Condition {
                name: "ready".to_owned(),
                state: cell.ty,
                predicate,
            }],
            signatures: forms
                .iter()
                .map(|form| {
                    (
                        form.function.id,
                        Signature {
                            enters: if form.function.name == "run" {
                                vec![(0, 0)]
                            } else {
                                Vec::new()
                            },
                            may_guard_or_join: true,
                            ..Signature::default()
                        },
                    )
                })
                .collect(),
            ..Protocol::default()
        };
        select_guards(consume, &mut protocol, 0);
        for form in &forms {
            let findings = judge(form, &protocol).expect("the relay protocol is checked");
            if shared_type && form.function.name == "main" {
                let calls = findings
                    .iter()
                    .filter(|finding| finding.reason == "call may reach a guarded wait or join")
                    .collect::<Vec<_>>();
                let [call] = calls.as_slice() else {
                    panic!("exactly one untransferred obligation reaches the call: {findings:?}");
                };
                assert_eq!(call.condition, Some(0));
                let origin = call.origin.expect("the obligation has an originating site");
                assert_eq!(
                    form.locations[origin.index()]
                        .as_ref()
                        .map(|(_, line)| *line),
                    Some(29),
                    "the untransferred obligation comes from the construction of total"
                );
            } else if !shared_type {
                assert!(findings.is_empty(), "{}: {findings:?}", form.function.name);
            }
        }
    }
}

#[test]
fn a_rebound_target_does_not_hide_the_held_state_on_an_early_exit() {
    let source = r#"fn update(cell: Shared<u64>, early: Bool) -> result: unit pure waits {
  let local = 7_u64;
  atomic value = &cell {
    if early {
      set value^ = 0_u64;
      set value = &local;
      let seen = value^;
      return unit;
    }
    set value^ = 2_u64;
  }
  return unit;
}
"#;
    let restored = source.replace("set value^ = 0_u64;", "set value^ = 1_u64;");
    for (source, establishes) in [(source, false), (restored.as_str(), true)] {
        let forms = forms(source, &["update"]);
        let [form] = forms.as_slice() else {
            panic!("one update function")
        };
        let sites =
            wait_sites(&form.form, &form.function).expect("return and fallthrough have sites");
        let mut state = prepared_state(form).expect("the update's state forms");
        let atomics = atomics(&mut state, &sites).expect("the update has one atomic");
        let [atomic] = atomics.as_slice() else {
            panic!("one held state")
        };
        assert_eq!(atomic.exits.len(), 2);
        assert_eq!(
            prove_block(&mut state, atomic, &integer_condition(Written::NotEqual, 0))
                .expect("the held object is read on both exits"),
            Proof {
                keeps: establishes,
                establishes
            }
        );
    }
}

#[test]
fn restoration_is_checked_on_loop_value_and_error_transfers() {
    let loop_exit = r#"fn update(cell: Shared<u64>) -> result: unit pure waits {
  for @turn (index in 0_u64..1_u64) {
    atomic value = &cell {
      set value^ = 2_u64;
      break @turn;
    }
  }
  return unit;
}
"#;
    let next = loop_exit.replace("break @turn;", "continue @turn;");
    let give = r#"fn update(cell: Shared<u64>, transfer: Bool) -> result: u64 pure waits {
  let answer = if transfer {
    atomic value = &cell {
      set value^ = 2_u64;
      give 1_u64;
    }
  } else {
    give 1_u64;
  }
  return answer;
}
"#;
    let propagate = r#"fn update(cell: Shared<u64>, outcome: Result<u8, unit>) -> result: Result<u8, unit> pure waits {
  atomic value = &cell {
    set value^ = 2_u64;
    let inner = propagate outcome;
    set value^ = 1_u64;
  }
  return Ok<u8, unit>(value: 3_u8);
}
"#;
    for (source, exits) in [
        (loop_exit, 1),
        (next.as_str(), 1),
        (give, 1),
        (propagate, 2),
    ] {
        for (value, restores) in [("0_u64", false), ("2_u64", true)] {
            let source = source.replace("set value^ = 2_u64;", &format!("set value^ = {value};"));
            let forms = forms(&source, &["update"]);
            let [form] = forms.as_slice() else {
                panic!("one update function")
            };
            let sites =
                wait_sites(&form.form, &form.function).expect("the transfer has an exit site");
            let mut state = prepared_state(form).expect("the update's facts form");
            let atomics = atomics(&mut state, &sites).expect("the update's atomic forms");
            let [atomic] = atomics.as_slice() else {
                panic!("one atomic target")
            };
            assert_eq!(atomic.exits.len(), exits, "{source}");
            assert_eq!(
                prove_block(&mut state, atomic, &integer_condition(Written::NotEqual, 0))
                    .expect("the transfer's held value is judged"),
                Proof {
                    keeps: restores,
                    establishes: restores
                },
                "{source}"
            );
        }
    }
}

#[test]
fn unpaid_paths_survive_a_branch_and_a_counted_loops_later_exhaustion() {
    let source = r#"fn run(cell: Shared<u64>, restore: Bool) -> result: unit pure waits {
  for @once (index in 0_u64..1_u64) {
    atomic value = &cell {
      set value^ = 0_u64;
    }
  }
  if restore {
    atomic value = &cell {
      set value^ = 1_u64;
    }
  }
  atomic value = &cell when value^ != 0_u64 {
  }
  return unit;
}
"#;
    let skip = source.replace("0_u64..1_u64", "0_u64..0_u64");
    let forget = source.replace(
        "  atomic value = &cell when value^ != 0_u64 {\n  }",
        "  let moved = move cell;",
    );
    let protocol = Protocol {
        conditions: vec![integer_condition(Written::NotEqual, 0)],
        ..Protocol::default()
    };
    for (source, refusal) in [
        (source, Some("guarded wait")),
        (skip.as_str(), None),
        (
            forget.as_str(),
            Some("handle is consumed while restoration is owed"),
        ),
    ] {
        let forms = forms(source, &["run"]);
        let [form] = forms.as_slice() else {
            panic!("one function forms")
        };
        let mut protocol = protocol.clone();
        select_guards(form, &mut protocol, 0);
        let findings = judge(form, &protocol).expect("the branch and loop are checked");
        if let Some(reason) = refusal {
            assert!(
                findings.iter().any(|finding| finding.reason == reason
                    && finding.condition == Some(0)
                    && finding.origin.is_some()),
                "{findings:?}"
            );
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }
}

const WHOLE_START: &str = r#"fn waiter(cell: Shared<u64>) -> result: unit pure waits {
  atomic v = &cell when v^ != 1_u64 {
  }
  return unit;
}

fn use_cell(cell: &Shared<u64>) -> result: unit reads(cell) waits {
  let other = shared_share::<u64>(shared: cell);
  spawn waiter(cell: move other);
  atomic v = &cell^ {
    set v^ = 1_u64;
  }
  atomic v = &cell^ {
    set v^ = 0_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 0_u64);
  use_cell(cell: &cell);
  atomic v = &cell {
    set v^ = 0_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn an_activation_joins_whole_starts_before_the_caller_can_restore() {
    let protocol = Protocol {
        conditions: vec![integer_condition(Written::NotEqual, 1)],
        ..Protocol::default()
    };
    let broken = WHOLE_START.replace("  atomic v = &cell^ {\n    set v^ = 0_u64;\n  }\n", "");
    for (text, rejects) in [(WHOLE_START, false), (broken.as_str(), true)] {
        let forms = forms(text, &["use_cell"]);
        let [form] = forms.as_slice() else {
            panic!("the spawned activation forms")
        };
        let findings = judge(form, &protocol).expect("the activation is judged");
        if rejects {
            let finding = findings
                .iter()
                .find(|finding| finding.reason == "activation exit join")
                .expect("a whole-statement start joins at return");
            assert_eq!(
                form.names.nodes[finding.site.index()].as_deref(),
                Some("return unit;")
            );
            assert_eq!(source_line(form, finding.site), 13);
            assert_eq!(finding.condition, Some(0));
            assert_eq!(
                source_line(form, finding.origin.expect("the original debt")),
                10
            );
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }
}

const HANDOFF: &str = r#"fn open(cell: Shared<u64>) -> result: unit pure waits {
  atomic value = &cell {
    set value^ = 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure waits {
  let cell = shared_new::<u64>(value: 0_u64);
  let different = shared_new::<u64>(value: 1_u64);
  let other = shared_share::<u64>(shared: &cell);
  spawn open(cell: move other);
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn a_start_transfers_an_obligation_only_with_the_same_object() {
    let wrong = HANDOFF.replace("shared: &cell", "shared: &different");
    for (text, rejects) in [(HANDOFF, false), (wrong.as_str(), true)] {
        let forms = forms(text, &["main", "open"]);
        let child = forms
            .iter()
            .find(|form| form.function.name == "open")
            .expect("the child forms");
        let parent = forms
            .iter()
            .find(|form| form.function.name == "main")
            .expect("the parent forms");
        let protocol = Protocol {
            conditions: vec![integer_condition(Written::NotEqual, 0)],
            signatures: [(
                child.function.id,
                Signature {
                    enters: vec![(0, 0)],
                    ..Signature::default()
                },
            )]
            .into(),
            ..Protocol::default()
        };
        let child_result = judge(child, &protocol).expect("the child signature is checked");
        assert!(child_result.is_empty(), "{child_result:?}");
        let parent_result = judge(parent, &protocol).expect("the transfer is checked");
        if rejects {
            assert!(
                parent_result.iter().any(|finding| finding.reason
                    == "callee requires a restoration obligation for this handle"),
                "{parent_result:?}"
            );
        } else {
            assert!(parent_result.is_empty(), "{parent_result:?}");
        }
    }
}

#[test]
fn a_start_requires_the_transferred_obligation_on_every_path() {
    let source = HANDOFF.replace("fn main() -> status: std::process::ExitStatus", "fn main(repair: Bool) -> result: unit")
        .replace("  let other =", "  if repair {\n    atomic value = &cell {\n      set value^ = 1_u64;\n    }\n  }\n  let other =")
        .replace("return std::process::exit_status(code: 0_u8);", "return unit;")
        .replace("fn main(repair", "fn launch(repair");
    let both = source.replace("  let cell = shared_new::<u64>(value: 0_u64);", "  let cell = shared_new::<u64>(value: 1_u64);")
        .replace("      set value^ = 1_u64;\n    }\n  }", "      set value^ = 0_u64;\n    }\n  } else {\n    atomic value = &cell {\n      set value^ = 0_u64;\n    }\n  }");
    for (source, rejects) in [(source, true), (both, false)] {
        let forms = forms(&source, &["launch", "open"]);
        let child = forms
            .iter()
            .find(|form| form.function.name == "open")
            .expect("child form");
        let parent = forms
            .iter()
            .find(|form| form.function.name == "launch")
            .expect("parent form");
        let protocol = Protocol {
            conditions: vec![integer_condition(Written::NotEqual, 0)],
            signatures: [(
                child.function.id,
                Signature {
                    enters: vec![(0, 0)],
                    ..Signature::default()
                },
            )]
            .into(),
            ..Protocol::default()
        };
        let findings = judge(parent, &protocol).expect("the transfer is checked");
        if rejects {
            assert!(
                findings.iter().any(|finding| finding.reason
                    == "callee requires a restoration obligation for this handle"),
                "{findings:?}"
            );
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }
}

#[test]
fn call_effects_distinguish_the_obligated_field_from_its_sibling() {
    let source = r#"struct Frame {
  cell: Shared<u64>;
  scratch: u64;
}

fn mark(frame: &Frame) -> result: unit writes(frame.scratch) {
  set frame^.scratch = 1_u64;
  return unit;
}

fn action() -> result: unit pure waits {
  let cell = shared_new::<u64>(value: 1_u64);
  let frame = Frame(cell: move cell, scratch: 0_u64);
  atomic value = &frame.cell {
    set value^ = 0_u64;
  }
  mark(frame: &frame);
  atomic value = &frame.cell {
    set value^ = 1_u64;
  }
  return unit;
}
"#;
    let ambiguous = source.replace("fn mark(frame: &Frame) -> result: unit writes(frame.scratch)",
        "fn mark(frame: &Frame) -> result: unit writes(frame.cell)")
        .replace("  set frame^.scratch = 1_u64;", "  let replacement = shared_new::<u64>(value: 1_u64);\n  set frame^.cell = move replacement;")
        .replace("fn action()", "fn action(which: Bool)")
        .replace("  mark(frame: &frame);", "  let spare = shared_new::<u64>(value: 1_u64);\n  let unrelated = Frame(cell: move spare, scratch: 0_u64);\n  let chosen = &frame;\n  if which {\n    set chosen = &unrelated;\n  }\n  mark(frame: chosen);");
    for (source, overlaps) in [(source, false), (ambiguous.as_str(), true)] {
        let forms = forms(source, &["action"]);
        let protocol = Protocol {
            conditions: vec![integer_condition(Written::NotEqual, 0)],
            ..Protocol::default()
        };
        let findings = judge(&forms[0], &protocol).expect("the call is checked");
        if overlaps {
            assert!(
                findings.iter().any(|finding| finding.reason
                    == "call writes a handle while restoration is owed"
                    || finding.reason
                        == "unresolved call write may reach a handle while restoration is owed"),
                "{findings:?}"
            );
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }
}

pub(crate) fn check_annotated_forwarder() {
    let source = r#"fn finish(cell: Shared<u64>) -> result: unit pure waits {
  atomic value = &cell {
    set value^ = 1_u64;
  }
  return unit;
}

fn forward(cell: Shared<u64>) -> result: unit pure waits {
  finish(cell: move cell);
  return unit;
}

fn waiter(cell: Shared<u64>) -> result: unit pure waits {
  atomic value = &cell when value^ != 0_u64 {
  }
  return unit;
}
"#;
    let broken = source.replace("  finish(cell: move cell);", "  let skipped = 0_u64;");
    let guard_line = source
        .lines()
        .position(|line| line.contains(" when "))
        .expect("guard line") as u64
        + 1;
    let annotations = ["finish", "forward"].map(|callable| super::RestorationAnnotation {
        callable,
        parameter: "cell",
        guard_function: "waiter",
        guard_line,
    });
    for (source, rejects) in [(source, false), (broken.as_str(), true)] {
        let recording = Recording::wait_restoration_census(&["finish", "forward"]);
        let input = crate::SourceInput::new("wait_restoration.wf", source.as_bytes());
        crate::check(&[input], crate::CompilerLimits::default()).expect("the fixture checks");
        let observations = recording.finish_wait_restoration();
        let result = super::assess_annotated(&observations, &annotations);
        assert_eq!(result.signatures.len(), 2, "{:?}", result.undetermined);
        if rejects {
            assert!(
                result
                    .rejected
                    .iter()
                    .any(|finding| finding.contains("\tforward\t")
                        && finding.contains("activation exits while restoration is owed")),
                "{:?}",
                result.rejected
            );
        } else {
            assert!(
                result.rejected.is_empty() && result.undetermined.is_empty(),
                "{:?} {:?}",
                result.rejected,
                result.undetermined
            );
        }
    }
}

const WAIT_WITH_DEBT: &str = r#"fn other(cell: &Shared<u64>) -> result: unit reads(cell) waits {
  atomic value = &cell^ when value^ != 0_u64 {
  }
  return unit;
}

fn relay(cell: &Shared<u64>) -> result: unit reads(cell) waits {
  other(cell: cell);
  return unit;
}

fn lease(cell: &Shared<u64>, separate: &Shared<u64>, wake: std::time::Instant) -> result: unit reads(cell), reads(separate) waits {
  atomic value = &cell^ when value^ != 0_u64 {
    set value^ = 0_u64;
  }
  relay(cell: separate);
  atomic value = &cell^ {
    set value^ = 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn a_host_wait_and_a_guarded_wait_have_different_obligation_boundaries() {
    let host = WAIT_WITH_DEBT.replace("  relay(cell: separate);", "  let never = std::time::cancel_never();\n  std::time::sleep_until(deadline: wake, cancel: &never);\n  std::time::close_cancel_watch(watch: move never);")
        .replace(" reads(cell), reads(separate) waits {", " reads(cell) waits {");
    let direct = WAIT_WITH_DEBT.replace(
        "  relay(cell: separate);",
        "  atomic value = &separate^ when value^ != 0_u64 {\n  }",
    );
    let direct_call =
        WAIT_WITH_DEBT.replace("  relay(cell: separate);", "  other(cell: separate);");
    for (text, why) in [
        (
            WAIT_WITH_DEBT,
            Some("call may reach a guarded wait or join"),
        ),
        (
            direct_call.as_str(),
            Some("call may reach a guarded wait or join"),
        ),
        (direct.as_str(), Some("guarded wait")),
        (host.as_str(), None),
    ] {
        let forms = forms(text, &["lease", "relay", "other"]);
        let function = |name| {
            forms
                .iter()
                .find(|form| form.function.name == name)
                .expect("the fixture function forms")
        };
        let mut protocol = Protocol {
            conditions: vec![integer_condition(Written::NotEqual, 0)],
            ..Protocol::default()
        };
        for form in &forms {
            select_guards(form, &mut protocol, 0);
        }
        protocol.signatures.insert(
            function("other").function.id,
            Signature {
                may_guard_or_join: true,
                ..Signature::default()
            },
        );
        protocol
            .signatures
            .insert(function("relay").function.id, Signature::default());
        let hidden_wait =
            judge(function("relay"), &protocol).expect("the relay summary is checked");
        assert!(hidden_wait.iter().any(|finding| finding.reason
            == "body can reach a guarded wait or join forbidden by its signature"));
        protocol
            .signatures
            .get_mut(&function("relay").function.id)
            .expect("relay is declared")
            .may_guard_or_join = true;
        let findings = judge(function("lease"), &protocol).expect("the lease is checked");
        if let Some(reason) = why {
            assert!(
                findings
                    .iter()
                    .any(|finding| finding.condition == Some(0) && finding.reason == reason),
                "{findings:?}"
            );
        } else {
            assert!(findings.is_empty(), "{findings:?}");
        }
    }
}
