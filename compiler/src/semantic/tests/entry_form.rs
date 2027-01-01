//! [FN-7] ordinary function declarations and build-selected entry points.
//!
//! Entry names, arguments and results confer no source acceptance privilege.
//! Removed kind/label assertions are recorded in the C2 CASES register.

use super::{assert_rule, assert_rule_kind, with_semantics};
use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

fn assert_complete(source: &[u8]) {
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{outcome:?}"
        );
    });
}

#[test]
fn ordinary_prelude_calls_are_named_in_declared_order() {
    let declared = |callee: &str, parameters: &[&str]| SemanticIssueKind::InvalidNamedArguments {
        callee: callee.to_owned(),
        declared_parameters: parameters.iter().map(|name| (*name).to_owned()).collect(),
    };
    assert_rule(
        b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(value: 0_u8);\n}\n",
        SemanticRule::Gram8,
        declared("std::process::exit_status", &["code"]),
    );
    assert_rule(
        b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(0_u8);\n}\n",
        SemanticRule::Gram8,
        declared("std::process::exit_status", &["code"]),
    );
    assert_rule(
        b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status();\n}\n",
        SemanticRule::Gram8,
        declared("std::process::exit_status", &["code"]),
    );
    assert_rule(
        b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8, extra: 0_u8);\n}\n",
        SemanticRule::Gram8,
        declared("std::process::exit_status", &["code"]),
    );
    with_semantics(
        b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        |outcome| {
            assert!(
                matches!(outcome, SemanticOutcome::Complete(_)),
                "the ordinary named call must check: {outcome:?}"
            );
        },
    );
}

#[test]
fn arg_get_calls_are_checked_by_the_same_general_rule() {
    let declared = SemanticIssueKind::InvalidNamedArguments {
        callee: "std::text::arg_get".to_owned(),
        declared_parameters: vec!["args".to_owned(), "position".to_owned()],
    };
    assert_rule(
        b"fn probe(args: &std::text::Args) -> result: unit reads(args) {\n  let value = std::text::arg_get(args: args);\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        SemanticRule::Gram8,
        declared.clone(),
    );
    assert_rule(
        b"fn probe(args: &std::text::Args) -> result: unit reads(args) {\n  let value = std::text::arg_get(args: args, offset: 0_u64);\n  return unit;\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n",
        SemanticRule::Gram8,
        declared,
    );
}

#[test]
fn a_bundle_without_a_build_selected_entry_is_ordinary_source() {
    assert_complete(b"fn helper() -> result: unit pure {\n  return unit;\n}\n");
}

#[test]
fn helpers_have_ordinary_parameters_results_and_generics() {
    for source in [
        &b"fn helper() -> result: unit pure {\n  return unit;\n}\n"[..],
        &b"fn helper(value: i32) -> result: i32 pure {\n  return value;\n}\n"[..],
        &b"fn helper<T: drop>(value: T) -> result: T pure {\n  return move value;\n}\n"[..],
        // v0.59 also wrote a region-parameterized `main['s](heap: Heap<'s>)`
        // here. Region parameters retired with [FORM-8] and the store retired
        // with [PROV-1]; the ordinary-parameter subject survives through the
        // owned-handle row below, and [STOR-8]'s one heap is not a parameter.
        &b"fn helper(cell: Box<u64>) -> result: unit pure {\n  let value = cell.inner;\n  return unit;\n}\n"[..],
        &b"fn helper(env: std::text::Args, again: std::text::Args) -> result: unit pure {\n  return unit;\n}\n"[..],
        &b"fn helper(args: std::fs::DirectoryRead) -> result: std::fs::DirectoryRead pure {\n  return move args;\n}\n"[..],
    ] {
        assert_complete(source);
    }
}

#[test]
fn a_main_requirement_is_an_ordinary_contract_not_a_launcher_promise() {
    assert_complete(include_bytes!(
        "../../../../tests/conformance/cases/fn8-neg-entry-contract.wf"
    ));
    let source = b"fn main() -> status: std::process::ExitStatus pure contract {\n  requires 1_u64 <= 0_u64;\n} {\n  return std::process::exit_status(code: 0_u8);\n}\n\nfn call() -> status: std::process::ExitStatus pure {\n  return main();\n}\n";
    assert_rule_kind(source, SemanticRule::Rel6, |_| true);
}

#[test]
fn a_source_call_to_main_uses_the_ordinary_function_contract() {
    assert_complete(b"fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 7_u8);\n}\n\nfn helper() -> status: std::process::ExitStatus pure {\n  return main();\n}\n");
    assert_complete(include_bytes!(
        "../../../../tests/conformance/cases/reject-sysentry-call-to-kind-entry.wf"
    ));
}

#[test]
fn unexhibited_helper_effects_are_still_rejected_by_eff2() {
    // v0.59's first source was `main['s](heap: Heap<'s>) ... allocates(heap)`.
    // The `allocates` category retired with [STOR-8], which gives allocation
    // and release no effect entry at all, and the store retired with
    // [PROV-1]; a by-value parameter now carries no entry either [EFF-1], so
    // that row is refused one rule earlier. The surviving [EFF-2] subject is
    // an unexhibited entry on a reference parameter.
    assert_rule_kind(
        b"fn helper(handle: &std::io::HandleFactory) -> result: unit writes(handle) {\n  return unit;\n}\n",
        SemanticRule::Eff2,
        |kind| matches!(kind, SemanticIssueKind::EffectMismatch { .. }),
    );
    assert_rule_kind(
        b"fn probe(args: std::text::Args) -> result: unit reads(args) {\n  return unit;\n}\n",
        SemanticRule::Eff1,
        |kind| matches!(kind, SemanticIssueKind::InvalidEffectRow { .. }),
    );
}

#[test]
fn library_inputs_are_a_normal_linear_struct() {
    assert_complete(
        b"fn relay(inputs: std::process::Inputs) -> result: std::process::Inputs pure {\n  return move inputs;\n}\n",
    );
    assert_rule_kind(
        b"fn discard(inputs: std::process::Inputs) -> result: unit pure {\n  return unit;\n}\n",
        SemanticRule::Prov6,
        |_| true,
    );
}

#[test]
fn bundle_main_requires_the_process_signature() {
    // Vary one part at a time. In particular a generic main with a unit
    // result would not detect a missing check of the generic list.
    let status = "std::process::ExitStatus";
    let zero = "std::process::exit_status(code: 0_u8)";
    let nullary = format!("fn main() -> status: {status} pure {{\n  return {zero};\n}}\n");
    assert_complete(nullary.as_bytes());
    let mut admitted = Vec::new();
    for source in [
        nullary.replace("main()", "main<T: drop>()"),
        nullary.replace("main()", "main(value: u64)"),
        nullary.replace("main()", "main(input: &std::process::Inputs)"),
        nullary.replace(
            "main()",
            "main(a: std::process::Inputs, b: std::process::Inputs)",
        ),
        format!(
            "struct Inputs {{\n  drivers: u64;\n}}\n\n{}",
            nullary.replace("main()", "main(input: Inputs)")
        ),
        "fn main() -> result: unit pure {\n  return unit;\n}\n".to_owned(),
        "fn main() -> result: u64 pure {\n  return 0_u64;\n}\n".to_owned(),
        format!("fn main() -> (a: {status}, b: {status}) pure {{\n  return {zero}, {zero};\n}}\n"),
    ] {
        with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::Complete(_) => admitted.push(source.clone()),
            SemanticOutcome::SourceIssue { issue, .. } => {
                assert_eq!(issue.rule().id(), "PROG-3", "{source}: {issue:?}");
            }
            other => panic!("{source}: {other:?}"),
        });
    }
    assert!(
        admitted.is_empty(),
        "accepted incompatible entries: {admitted:#?}"
    );
}

/// [DIAG-4] A wrong entry yields to a fault of an earlier stage and comes
/// before a fault of a later one. Each fault is also judged beside a fitting
/// entry, which shows that it is a fault of its own.
#[test]
fn an_entry_signature_is_judged_between_resolution_and_the_bodies() {
    let fitting = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let wrong = "fn main() -> status: unit pure {\n  return unit;\n}\n";
    let rule = |helper: &str, entry: &str| {
        let source = format!("{helper}\n{entry}");
        crate::check(
            &[crate::SourceInput::new("entry.wf", source.as_bytes())],
            crate::CompilerLimits::default(),
        )
        .expect_err("the source has a fault")
        .rule_id()
        .expect("a source rejection names its rule")
        .to_owned()
    };
    for (helper, earlier) in [
        // Canonical rendering.
        (
            "fn helper() -> result: unit pure {\n    return unit;\n}\n",
            true,
        ),
        // Resolution.
        (
            "fn helper() -> result: unit pure {\n  return missing;\n}\n",
            true,
        ),
        // The body's types, then its proof obligation.
        (
            "fn helper() -> result: unit pure {\n  return 1_u8;\n}\n",
            false,
        ),
        (
            "fn helper(x: u8) -> result: u8 pure {\n  return x + 1_u8;\n}\n",
            false,
        ),
    ] {
        let alone = rule(helper, fitting);
        assert_ne!(alone, "PROG-3", "{helper}");
        let expected = if earlier { alone.as_str() } else { "PROG-3" };
        assert_eq!(rule(helper, wrong), expected, "{helper}");
    }
}

/// [DIAG-4] PROG-3 is judged in the signature closure stage, and each rule
/// below says that its fault is judged in the semantic stage, which begins
/// only once signature closure has succeeded over the whole unit. So a wrong
/// entry is the rejection whichever of them the unit also has, before or
/// after it. Beside a fitting entry each fault is rejected by its own rule.
#[test]
fn a_wrong_entry_precedes_every_semantic_fault_of_a_declaration() {
    let fitting = "fn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let wrong = "fn main() -> status: unit pure {\n  return unit;\n}\n";
    let reported = |source: &str| {
        let failure = crate::check(
            &[crate::SourceInput::new("entry.wf", source.as_bytes())],
            crate::CompilerLimits::default(),
        )
        .expect_err("the source has a fault");
        failure.rule_id().unwrap_or("no rule").to_owned()
    };
    let mut misplaced = Vec::new();
    for (rule, fault) in [
        // An effect entry whose root is a by-value parameter.
        (
            "EFF-1",
            "fn helper(args: std::text::Args) -> result: unit reads(args) {\n  return unit;\n}\n",
        ),
        // A nominal type among its own owned parts.
        ("TYPE-2", "struct Loop {\n  next: Loop;\n}\n"),
        // A constant whose value has another type.
        ("CONST-2", "const wide: u8 = 1_u16;\n"),
        // A binding with no entry for a member of its interface.
        (
            "FN-3",
            "interface Single {\n  fn value() -> result: i32 pure;\n}\n\nbinding First : Single {\n}\n",
        ),
        // A tail call that is not the sole expression of its return.
        (
            "FN-10",
            "fn walk(n: u64) -> result: u64 pure {\n  let next = musttail walk(n: n);\n  return next;\n}\n",
        ),
    ] {
        assert_eq!(reported(&format!("{fault}\n{fitting}")), rule, "{fault}");
        for (place, found) in [
            ("before", reported(&format!("{fault}\n{wrong}"))),
            ("after", reported(&format!("{wrong}\n{fault}"))),
        ] {
            if found != "PROG-3" {
                misplaced.push(format!("{rule} written {place} the entry: {found}"));
            }
        }
    }
    // One header with both faults: its row is judged after its signature.
    let found = reported(
        "fn main(args: std::text::Args) -> status: std::process::ExitStatus reads(args) {\n  return std::process::exit_status(code: 0_u8);\n}\n",
    );
    if found != "PROG-3" {
        misplaced.push(format!("the entry's own row: {found}"));
    }
    assert!(
        misplaced.is_empty(),
        "a semantic fault was reported in place of PROG-3: {misplaced:#?}"
    );
}
