//! Programs over maps as ordinary values, compiled under the draft's rules,
//! linked and run. Each reports the first wrong observation as its exit
//! status, or 0.

use super::compile_under;
use crate::{CompilerLimits, RuleSet, SourceInput};

/// The LLVM text `source` compiles to under the draft's rules.
fn draft_module(source: &str) -> String {
    let inputs = [SourceInput::new("draft.wf", source.as_bytes())];
    match compile_under(&inputs, CompilerLimits::default(), RuleSet::Draft) {
        Ok(module) => module.into_string(),
        Err(failure) => panic!("the draft's rules compile the program: {failure}"),
    }
}

/// Runs `source` compiled under the draft's rules and expects exit 0 with
/// nothing on either stream.
fn runs(source: &str) {
    let output = crate::backend::tests::compile_and_run_with(&draft_module(source), &[]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{output:?}"
    );
    assert!(output.stderr.is_empty(), "{output:?}");
}

/// [TYPE-12, SHARE-1] a map in every position the draft allows.
#[test]
fn a_map_in_every_position_runs() {
    runs(include_str!("../map_values.wf"));
}

/// [OP-12, SET-1] maps and states updated in place and assigned to a local
/// that was moved from, beside entry statements of another context.
#[test]
fn maps_are_updated_in_place_beside_entry_statements() {
    runs(include_str!("../programs/map_updated_in_place.wf"));
}

/// [SHARE-3] a key whose storage one path of the statement releases.
#[test]
fn a_key_released_on_one_path_is_not_read_after_it() {
    runs(include_str!("../programs/key_released_on_one_path.wf"));
}

/// [SHARE-3] statements on two maps of one object hold them at once.
#[test]
fn statements_on_two_maps_of_one_object_are_inside_together() {
    runs(include_str!("../programs/two_maps_held_at_once.wf"));
}

/// [REF-1, REF-2] references to entries of a map no other context reaches
/// name them while other entries are made and removed.
#[test]
fn references_to_entries_stay_on_them_through_other_writes() {
    runs(include_str!("../programs/map_references_held.wf"));
}
