use crate::ir::{IrAnalysisInstruction, IrInstruction};
use crate::lowering::wait_sites;
use crate::semantic::model::{CheckedType, IntegerType};

use super::condition::{Condition, Operand, Predicate, Proof, atomics, guard_predicate, prove_block, prove_initial};
use super::prepared_state;
use super::flow::{Disposition, Protocol, judge};
use super::super::relation::Written;
use super::super::state::Point;
use super::super::state::recording::{KeptForm, Recording};

const FIRST: &str = include_str!("../../../../../tests/programs/bound_context_block_end.wf");

fn forms(source: &str, names: &[&str]) -> Vec<KeptForm> {
    let recording = Recording::wait_restoration(names);
    let input = crate::SourceInput::new("wait_restoration.wf", source.as_bytes());
    crate::check(&[input], crate::CompilerLimits::default()).expect("the fixture passes the ordinary checker");
    recording.finish().1
}

#[test]
fn restoration_uses_the_held_value_and_distinguishes_preserving_from_establishing() {
    let condition = Condition {
        name: "set".to_owned(),
        state: CheckedType::Integer(IntegerType::U64),
        predicate: Predicate::Compare { left: Operand::State(Vec::new()), op: Written::NotEqual, right: Operand::Integer(0) },
    };
    let keep_only = FIRST.replace(" when value^ != 0_u64", "").replace("    set value^ = 2_u64;", "    let seen = value^;");
    let breaking = FIRST.replace("2_u64;", "0_u64;");
    for (source, expected) in [
        (FIRST, Proof { keeps: true, establishes: true }),
        (keep_only.as_str(), Proof { keeps: true, establishes: false }),
        (breaking.as_str(), Proof { keeps: false, establishes: false }),
    ] {
        let forms = forms(source, &["wait_until_set"]);
        let [form] = forms.as_slice() else { panic!("one waiting function") };
        let sites = wait_sites(&form.form, &form.function).expect("the program's wait sites");
        let mut state = prepared_state(form).expect("the fact state forms");
        let atomics = atomics(&mut state, &sites).expect("the program's atomic statements");
        let [atomic] = atomics.as_slice() else { panic!("one atomic statement") };
        assert_eq!(atomic.ty, condition.state);
        let expected_guard = atomic.guard.map(|_| condition.predicate.clone());
        assert_eq!(guard_predicate(&mut state, atomic).expect("the guard forms"), expected_guard);
        assert_eq!(atomic.exits.len(), 1, "the test checks one exit");
        assert_eq!(prove_block(&mut state, atomic, &condition).expect("the atomic block is judged"), expected);
    }
    let forms = forms(FIRST, &["main"]);
    let [form] = forms.as_slice() else { panic!("one main function") };
    let mut state = prepared_state(form).expect("the fact state forms");
    for (block, body) in form.form.blocks.iter().enumerate() {
        for (index, instruction) in body.instructions.iter().enumerate() {
            if let IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) = instruction
                && form.names.functions[&call.callee].ends_with("shared_new")
            {
                assert!(!prove_initial(&mut state, Point::at(block, index).expect("the constructor point"),
                    call.arguments[0].value, &condition).expect("the initial condition is judged"));
                return;
            }
        }
    }
    panic!("the constructor is reached by the test");
}

#[test]
fn obligations_reach_the_first_cases_join_on_the_paths_that_still_owe_them() {
    let protocol = Protocol {
        conditions: vec![Condition {
            name: "set".to_owned(),
            state: CheckedType::Integer(IntegerType::U64),
            predicate: Predicate::Compare { left: Operand::State(Vec::new()), op: Written::NotEqual, right: Operand::Integer(0) },
        }],
        ..Protocol::default()
    };
    let early = FIRST.replace("    atomic value = &cell {", "    let observed = pending;\n    atomic value = &cell {");
    let empty = FIRST.replace("0_u64..1_u64", "0_u64..0_u64");
    for (source, expected) in [
        (FIRST, None),
        (early.as_str(), Some("bound context join")),
        (empty.as_str(), Some("activation exits while restoration is owed")),
    ] {
        let forms = forms(source, &["main"]);
        let [form] = forms.as_slice() else { panic!("one starting function") };
        let findings = judge(form, &protocol).expect("the program's obligations are judged");
        match expected {
            Some(reason) => assert!(findings.iter().any(|finding| finding.disposition == Disposition::Rejected
                && finding.reason == reason && finding.condition == Some(0) && finding.origin.is_some()), "{findings:?}"),
            None => assert!(findings.is_empty(), "{findings:?}"),
        }
    }
}
