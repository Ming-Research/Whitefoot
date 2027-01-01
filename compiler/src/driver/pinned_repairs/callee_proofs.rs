//! A call gives what its callee's contract states, whether or not the callee
//! keeps it: a callee that does not is rejected at its own proof, and no
//! caller that relies on it is.

use super::{CompilerLimits, SourceInput, compile};
use crate::CompilationFailure;

macro_rules! scanner_source {
    ($header:literal) => {
        concat!(
            "struct Budget {\n  end: u64;\n  popped: u64;\n}\n\n",
            "fn batch(budget: &Budget) -> result: unit reads(budget.popped), writes(budget.end) contract {\n",
            "  ensures budget^.end <= budget^.popped;\n",
            "} {\n",
            "  let end = 0_u64;\n",
            $header,
            "    if budget^.popped <= end {\n      break;\n    }\n",
            "    set end = end + 1_u64;\n",
            "  }\n",
            "  loop (\n    invariant upper: end <= budget^.popped\n  ) {\n    break;\n  }\n",
            "  set budget^.end = budget^.popped;\n",
            "  return unit;\n",
            "}\n",
        )
        .as_bytes()
    };
}

macro_rules! replay_source {
    ($contract:literal, $body:literal) => {
        concat!(
            "fn caller(budget: &Budget) -> result: unit reads(budget.popped), writes(budget.end)",
            $contract,
            " {\n",
            $body,
            "  return unit;\n",
            "}\n\n",
            "fn main() -> status: std::process::ExitStatus pure {\n",
            "  let budget = Budget(end: 0_u64, popped: 4_u64);\n",
            "  caller(budget: &budget);\n",
            "  return std::process::exit_status(code: 0_u8);\n",
            "}\n",
        )
        .as_bytes()
    };
}

const UNPROVED_SCANNER: &[u8] = scanner_source!("  loop {\n");
const PROVED_SCANNER: &[u8] =
    scanner_source!("  loop (\n    invariant bounded: end <= budget^.popped\n  ) {\n");

/// Compiles `caller` with `scanner`, which comes after it.
fn unit(name: &str, caller: &[u8], scanner: &[u8]) -> Result<(), CompilationFailure> {
    compile(
        &[
            SourceInput::new(name, caller),
            SourceInput::new("z-scanner.wf", scanner),
        ],
        CompilerLimits::default(),
    )
    .map(drop)
}

/// The line a failure cites, in which file, and under which rule.
fn cited(failure: &CompilationFailure) -> (Option<&str>, String, u64) {
    let location = failure
        .location()
        .expect("a source rejection has a location");
    (
        failure.rule_id(),
        location.path().to_owned(),
        location.line(),
    )
}

#[test]
fn a_failed_proof_is_reported_in_the_callee_and_not_where_its_contract_is_used() {
    let callers: &[(&str, &[u8])] = &[
        (
            "a-loop-replay.wf",
            replay_source!(
                " contract {\n  requires budget^.end <= budget^.popped;\n}",
                "  loop (\n    invariant window: budget^.end <= budget^.popped\n  ) {\n    batch(budget: budget);\n    if budget^.popped == 0_u64 {\n      break;\n    }\n  }\n"
            ),
        ),
        (
            "a-local-replay.wf",
            replay_source!(
                "",
                "  batch(budget: budget);\n  invariant available: budget^.end <= budget^.popped;\n"
            ),
        ),
        (
            "a-bounds-replay.wf",
            replay_source!(
                " contract {\n  requires budget^.popped < 8_u64;\n}",
                "  batch(budget: budget);\n  let window = array_filled::<u64, 8>(value: 0_u64);\n  set window[budget^.end] = 1_u64;\n"
            ),
        ),
        (
            "a-postcondition-replay.wf",
            replay_source!(
                " contract {\n  ensures budget^.end <= budget^.popped;\n}",
                "  batch(budget: budget);\n  let marker = 0_u64;\n  set marker = 1_u64;\n"
            ),
        ),
    ];
    for (name, caller) in callers {
        let failure = unit(name, caller, UNPROVED_SCANNER).expect_err(name);
        assert_eq!(
            cited(&failure),
            (Some("REL-6"), "z-scanner.wf".to_owned(), 17),
            "{name}: {failure}"
        );
        if let Err(failure) = unit(name, caller, PROVED_SCANNER) {
            panic!("{name}: the repaired callee repairs the unit: {failure}");
        }
    }
}

#[test]
fn a_contract_too_weak_for_its_caller_is_reported_in_the_caller() {
    let callers: &[(&str, &[u8], &str)] = &[
        (
            "a-insufficient-loop-summary.wf",
            replay_source!(
                " contract {\n  requires budget^.end < budget^.popped;\n}",
                "  loop (\n    invariant strict: budget^.end < budget^.popped\n  ) {\n    batch(budget: budget);\n    if budget^.popped == 5_u64 {\n      break;\n    }\n  }\n"
            ),
            "REL-6",
        ),
        (
            "a-insufficient-bounds-summary.wf",
            replay_source!(
                " contract {\n  requires budget^.popped <= 8_u64;\n}",
                "  batch(budget: budget);\n  let window = array_filled::<u64, 8>(value: 0_u64);\n  set window[budget^.end] = 1_u64;\n"
            ),
            "OP-4",
        ),
        (
            "a-insufficient-postcondition-summary.wf",
            replay_source!(
                " contract {\n  ensures budget^.end < budget^.popped;\n}",
                "  batch(budget: budget);\n"
            ),
            "REL-6",
        ),
    ];
    for (name, caller, rule) in callers {
        for scanner in [UNPROVED_SCANNER, PROVED_SCANNER] {
            let failure = unit(name, caller, scanner).expect_err(name);
            let (cited, path, _) = cited(&failure);
            assert_eq!((cited, path.as_str()), (Some(*rule), *name), "{failure}");
        }
    }
}
