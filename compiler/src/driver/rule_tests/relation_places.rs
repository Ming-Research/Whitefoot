//! [REL-5] a relation that is not formed is rejected with the place it is
//! written at and the ordinal of the condition it fails, whichever judgment
//! finds it.

use super::check;
use super::expansion::Modules;
use crate::{CompilationFailure, CompilerLimits, SourceInput, check_module_program};

/// A case, and the place and the condition its rejection names.
type Row = (&'static str, &'static str, u32);

const NOT_FORMED: &[Row] = &[
    // A definition's value, which the clauses that name it read [REL-3].
    ("cases/fn8-neg-partial-cvt-definition", "Requirement", 1),
    ("cases/fn8-neg-requires-move-operand", "Requirement", 1),
    ("cases/fn8-neg-requires-noncopy-local", "Requirement", 1),
    ("cases/fn8-neg-requires-user-call", "Requirement", 1),
    // A clause's own form.
    ("cases/fn8-neg-requires-non-bool-check", "Requirement", 1),
    (
        "cases/type11-neg-clause-judged-as-requirement",
        "TypeInvariant",
        1,
    ),
    // A range clause's bound variable as an operand of an operation table row.
    (
        "cases/rel5-neg-range-bound-variable-conversion-operand",
        "Requirement",
        1,
    ),
    // A root its place does not admit.
    (
        "cases/inv1-neg-header-refers-to-body-local",
        "LoopHeaderInvariant",
        1,
    ),
    // A route.
    (
        "cases/call4-neg-ambiguous-route-over-two-enum-ordinals",
        "Postcondition",
        3,
    ),
    ("cases/call4-neg-enum-ambiguous-ordinal", "Postcondition", 3),
    ("cases/fn9-neg-enum-foreign-variant", "Postcondition", 3),
    ("cases/fn9-neg-enum-missing-field", "Postcondition", 3),
    ("cases/fn9-neg-none-route", "Postcondition", 3),
    (
        "cases/rel5-neg-a-route-binds-an-undeclared-second-field",
        "Postcondition",
        3,
    ),
    (
        "cases/rel5-neg-a-route-binds-another-results-name",
        "Postcondition",
        3,
    ),
    (
        "cases/rel5-neg-a-route-binds-one-field-twice",
        "Postcondition",
        3,
    ),
    (
        "cases/rel5-neg-a-route-binds-two-fields-to-one-name",
        "Postcondition",
        3,
    ),
    // The type that declares an invariant, and the invariant's name.
    ("cases/type11-neg-opaque-struct", "TypeInvariant", 4),
    ("cases/type11-neg-repeated-name", "TypeInvariant", 4),
    ("cases/type11-neg-writable-public-field", "TypeInvariant", 4),
    // A contract block with no requirement or postcondition.
    ("cases/fn8-neg-empty-contract", "ContractBlock", 6),
    ("cases/fn8-neg-requires-no-check", "ContractBlock", 6),
    // A postcondition no exit selects.
    ("cases/fn9-neg-no-selected-normal-exit", "Postcondition", 7),
    ("cases/fn9-neg-result-empty-forward", "Postcondition", 7),
    (
        "cases/fn9-neg-some-route-only-none-returns",
        "Postcondition",
        7,
    ),
    (
        "cases/rel5-neg-a-body-with-no-exit-owes-a-postcondition",
        "Postcondition",
        7,
    ),
    (
        "cases/rel5-neg-a-generic-postcondition-no-exit-selects",
        "Postcondition",
        7,
    ),
    (
        "cases/rel5-neg-every-joined-input-holds-another-variant",
        "Postcondition",
        7,
    ),
];

/// The verdict of the case at `path` under `rules`.
fn judged(path: &str) -> Result<(), CompilationFailure> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/conformance")
        .join(path);
    let read = |file: &std::path::Path| {
        std::fs::read_to_string(file).unwrap_or_else(|error| panic!("{file:?}: {error}"))
    };
    if root.is_dir() {
        let files = ["pairs/module.wfm", "main.wf"].map(|file| (file, read(&root.join(file))));
        let files: Vec<_> = files
            .iter()
            .map(|(file, text)| (*file, text.as_str()))
            .collect();
        Modules::new(&read(&root.join("modules.wfg")), &files)
            .with(|graph, inputs| check_module_program(graph, inputs, CompilerLimits::default()))
    } else {
        let source = read(&root.with_extension("wf"));
        check(
            &[SourceInput::new("case.wf", source.as_bytes())],
            CompilerLimits::default(),
        )
    }
}

#[test]
fn a_relation_not_formed_is_rejected_with_its_place_and_condition() {
    let mut wrong = Vec::new();
    for &(path, place, condition) in NOT_FORMED {
        let verdict = judged(path);
        let rule = verdict.as_ref().err().and_then(CompilationFailure::rule_id);
        let text =
            verdict.map_or_else(|failure| format!("{failure}\n"), |()| "accepted".to_owned());
        if rule != Some("REL-5")
            || !text.contains(&format!("\n  place: {place}\n  condition: {condition}\n"))
        {
            wrong.push(format!("{path}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
