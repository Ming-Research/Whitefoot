//! [REL-5] a relation that is not formed is rejected with the place it is
//! written at and the ordinal of the condition it fails, whichever judgment
//! finds it: the new formation, which says why, or one the active rules make
//! under an id of their own, which keep that id and their text.

use super::expansion::Modules;
use super::check_under;
use crate::{CompilationFailure, CompilerLimits, RuleSet, SourceInput, check_module_program_under};

/// A case, the rule the active rules reject it by, `None` where they accept
/// it, and the place and the condition the draft's rejection names.
type Row = (&'static str, Option<&'static str>, &'static str, u32);

const NOT_FORMED: &[Row] = &[
    // A definition's value, which the clauses that name it read [REL-3].
    ("cases/fn8-neg-partial-cvt-definition", Some("FN-8"), "Requirement", 1),
    ("cases/fn8-neg-requires-move-operand", Some("FN-8"), "Requirement", 1),
    ("cases/fn8-neg-requires-noncopy-local", Some("FN-8"), "Requirement", 1),
    ("cases/fn8-neg-requires-user-call", Some("FN-8"), "Requirement", 1),
    // A clause's own form.
    ("cases/fn8-neg-requires-non-bool-check", Some("OP-5"), "Requirement", 1),
    ("cases/type11-neg-clause-judged-as-requirement", Some("FN-8"), "TypeInvariant", 1),
    // A range clause's bound variable as an operand of an operation table row.
    ("next/cases/rel5-neg-range-bound-variable-conversion-operand", Some("RANGE-1"), "Requirement", 1),
    // A root its place does not admit.
    ("cases/inv1-neg-header-refers-to-body-local", Some("INV-1"), "LoopHeaderInvariant", 1),
    // A route.
    ("cases/call4-neg-ambiguous-route-over-two-enum-ordinals", Some("CALL-4"), "Postcondition", 3),
    ("cases/call4-neg-enum-ambiguous-ordinal", Some("CALL-4"), "Postcondition", 3),
    ("cases/fn9-neg-enum-foreign-variant", Some("FN-9"), "Postcondition", 3),
    ("cases/fn9-neg-enum-missing-field", Some("FN-9"), "Postcondition", 3),
    ("cases/fn9-neg-none-route", Some("FN-9"), "Postcondition", 3),
    ("next/cases/rel5-neg-a-route-binds-an-undeclared-second-field", Some("GRAM-2"), "Postcondition", 3),
    ("next/cases/rel5-neg-a-route-binds-another-results-name", None, "Postcondition", 3),
    ("next/cases/rel5-neg-a-route-binds-one-field-twice", Some("GRAM-2"), "Postcondition", 3),
    ("next/cases/rel5-neg-a-route-binds-two-fields-to-one-name", Some("GRAM-2"), "Postcondition", 3),
    // The type that declares an invariant, and the invariant's name.
    ("cases/type11-neg-opaque-struct", Some("TYPE-11"), "TypeInvariant", 4),
    ("cases/type11-neg-repeated-name", Some("TYPE-11"), "TypeInvariant", 4),
    ("cases/type11-neg-writable-public-field", Some("TYPE-11"), "TypeInvariant", 4),
    // A contract block with no requirement or postcondition.
    ("cases/fn8-neg-empty-contract", Some("FN-8"), "ContractBlock", 6),
    ("cases/fn8-neg-requires-no-check", Some("FN-8"), "ContractBlock", 6),
    // A postcondition no exit selects.
    ("cases/fn9-neg-no-selected-normal-exit", Some("FN-9"), "Postcondition", 7),
    ("cases/fn9-neg-result-empty-forward", Some("FN-9"), "Postcondition", 7),
    ("cases/fn9-neg-some-route-only-none-returns", Some("FN-9"), "Postcondition", 7),
    ("next/cases/rel5-neg-a-body-with-no-exit-owes-a-postcondition", Some("FN-9"), "Postcondition", 7),
    ("next/cases/rel5-neg-a-generic-postcondition-no-exit-selects", Some("FN-9"), "Postcondition", 7),
    ("next/cases/rel5-neg-every-joined-input-holds-another-variant", Some("FN-9"), "Postcondition", 7),
];

/// The verdict of the case at `path` under `rules`.
fn judged(path: &str, rules: RuleSet) -> Result<(), CompilationFailure> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance").join(path);
    let read = |file: &std::path::Path| std::fs::read_to_string(file).unwrap_or_else(|error| panic!("{file:?}: {error}"));
    if root.is_dir() {
        let files = ["pairs/module.wfm", "main.wf"].map(|file| (file, read(&root.join(file))));
        let files: Vec<_> = files.iter().map(|(file, text)| (*file, text.as_str())).collect();
        Modules::new(&read(&root.join("modules.wfg")), &files)
            .with(|graph, inputs| check_module_program_under(graph, inputs, CompilerLimits::default(), rules))
    } else {
        let source = read(&root.with_extension("wf"));
        check_under(&[SourceInput::new("case.wf", source.as_bytes())], CompilerLimits::default(), rules)
    }
}

#[test]
fn a_relation_not_formed_is_rejected_with_its_place_and_condition() {
    let mut wrong = Vec::new();
    for &(path, active, place, condition) in NOT_FORMED {
        let verdict = judged(path, RuleSet::Active);
        let rule = verdict.as_ref().err().and_then(CompilationFailure::rule_id);
        let text = verdict.map_or_else(|failure| format!("{failure}\n"), |()| "accepted".to_owned());
        if rule != active || text.contains("\n  condition: ") {
            wrong.push(format!("{path}, active: {text}"));
        }
        let verdict = judged(path, RuleSet::Draft);
        let rule = verdict.as_ref().err().and_then(CompilationFailure::rule_id);
        let text = verdict.map_or_else(|failure| format!("{failure}\n"), |()| "accepted".to_owned());
        if rule != Some("REL-5") || !text.contains(&format!("\n  place: {place}\n  condition: {condition}\n")) {
            wrong.push(format!("{path}, draft: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
