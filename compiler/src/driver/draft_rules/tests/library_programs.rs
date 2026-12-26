//! The programs over the standard library's containers whose operations carry
//! written certificates, under both rule sets.

use super::check_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

fn accepted_under_both(name: &str, source: &[u8]) {
    for rule_set in [RuleSet::Active, RuleSet::Draft] {
        let inputs = [SourceInput::new(name, source)];
        if let Err(failure) = check_under(&inputs, CompilerLimits::default(), rule_set) {
            panic!("{name} under {rule_set:?}:\n{failure}");
        }
    }
}

/// Truncation proves with written steps that a removed pair lies in the
/// removed suffix.
#[test]
fn the_vector_program_is_accepted_under_both_rule_sets() {
    accepted_under_both(
        "grow-vector-program.wf",
        include_bytes!("../../../../../tests/programs/containers/grow-vector-program.wf"),
    );
}

/// Sifting proves with written steps that a parent's two children lie below
/// the count.
#[test]
fn the_priority_queue_program_is_accepted_under_both_rule_sets() {
    accepted_under_both(
        "priority-queue-program.wf",
        include_bytes!("../../../../../tests/programs/containers/priority-queue-program.wf"),
    );
}
