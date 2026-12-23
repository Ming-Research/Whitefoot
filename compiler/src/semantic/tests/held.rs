//! Structural observation contracts retain proof metadata and no executable token.
use crate::{SemanticOutcome, SemanticRule};
use super::{assert_accepts, assert_rule_kind, with_semantics};

#[test]
fn a_program_capture_export_item_has_no_snapshot_type_graph_constraint() {
    assert_accepts(b"fn capture_export<T: drop>(value: T) -> result: T pure {\n  return move value;\n}\n\nfn ordinary(value: Shared<u64>) -> result: Shared<u64> pure {\n  return capture_export::<Shared<u64>>(value: move value);\n}\n");
}

#[test]
fn forwarded_observations_retain_symbolic_and_concrete_origins() {
    let source = b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn forward(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return observe(value: value);\n}\n\nfn sample(state: &Shared<u64>) -> result: u64 reads(state) waits {\n  atomic current = &state^ {\n    return forward(value: current);\n  }\n}\n";
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(checked) = outcome else { panic!("the observation must check: {outcome:?}"); };
        let forward = checked.data.functions.iter().find(|function| function.name == "forward").expect("forward");
        assert_eq!(forward.held_parameters, [0]);
        assert_eq!(forward.held_calls.len(), 1);
        assert!(forward.held_calls[0].atomic.is_none());
        let sample = checked.data.functions.iter().find(|function| function.name == "sample").expect("sample");
        assert!(sample.held_parameters.is_empty());
        assert_eq!(sample.held_calls.len(), 1);
        assert!(sample.held_calls[0].atomic.is_some());
        assert_eq!(sample.held_calls[0].protected.len(), 1);
    });
}

#[test]
fn a_frozen_content_reference_is_outside_the_held_handle_region() {
    assert_rule_kind(b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn forward(value: &Frozen<u64>) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return observe(value: &value^.inner);\n}\n", SemanticRule::Hold1, |_| true);
}

#[test]
fn a_range_parameter_preserves_its_symbolic_held_cover() {
    assert_accepts(b"fn length(value: &[u64]) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^.len;\n}\n\nfn forward(value: &[u64]) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return length(value: value);\n}\n");
}

#[test]
fn a_protected_slot_admits_other_proved_disjoint_slot_writes() {
    assert_accepts(b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn sample(state: &Shared<Array<u64, 2>>) -> result: unit reads(state) waits {\n  atomic current = &state^ {\n    set current^[1_u64] = 3_u64;\n    let seen = observe(value: &current^[0_u64]);\n    set current^[1_u64] = seen;\n  }\n  return unit;\n}\n");
}

#[test]
fn a_protected_range_admits_a_write_at_its_excluded_end() {
    assert_accepts(b"fn length(value: &[u64]) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^.len;\n}\n\nfn sample(state: &Shared<Array<u64, 2>>) -> result: unit reads(state) waits {\n  atomic current = &state^ {\n    let count = length(value: &current^[0_u64..1_u64]);\n    set current^[1_u64] = count;\n  }\n  return unit;\n}\n");
}

#[test]
fn a_write_inside_the_protected_range_fails_at_the_observation_call() {
    super::assert_rule_at(b"fn length(value: &[u64]) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^.len;\n}\n\nfn sample(state: &Shared<Array<u64, 2>>) -> result: unit reads(state) waits {\n  atomic current = &state^ {\n    let count = length(value: &current^[0_u64..2_u64]);\n    set current^[1_u64] = count;\n  }\n  return unit;\n}\n", SemanticRule::Hold1, "length(value: &current^[0_u64..2_u64])");
}

#[test]
fn ordinary_index_disequality_facts_discharge_held_protection() {
    assert_accepts(b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn sample(state: &Shared<Array<u64, 2>>, first: u64, second: u64) -> result: unit reads(state) waits contract {\n  requires first < 2_u64;\n  requires second < 2_u64;\n  requires first != second;\n} {\n  atomic current = &state^ {\n    let seen = observe(value: &current^[first]);\n    set current^[second] = seen;\n  }\n  return unit;\n}\n");
}

#[test]
fn a_write_through_an_alias_to_the_protected_slot_is_rejected() {
    super::assert_rule_at(b"fn observe(value: &u64) -> result: u64 reads(value) contract {\n  requires held(value);\n} {\n  return value^;\n}\n\nfn sample(state: &Shared<Array<u64, 2>>) -> result: unit reads(state) waits {\n  atomic current = &state^ {\n    let selected = &current^[0_u64];\n    let seen = observe(value: selected);\n    set selected^ = seen;\n  }\n  return unit;\n}\n", SemanticRule::Hold1, "observe(value: selected)");
}

#[test]
fn a_slot_written_before_its_live_observation_is_not_protected() {
    super::assert_rule_at(
        include_bytes!("../../../../tests/conformance/cases/hold-neg-append-before-observation.wf"),
        SemanticRule::Hold1,
        "observe(value: &current^[0_u64])",
    );
}

#[test]
fn a_slot_written_in_an_earlier_iteration_is_not_protected() {
    super::assert_rule_at(
        include_bytes!("../../../../tests/conformance/cases/hold-neg-append-earlier-iteration.wf"),
        SemanticRule::Hold1,
        "observe(value: &current^[0_u64])",
    );
}

#[test]
fn replacing_a_slot_after_observation_is_still_a_held_write() {
    super::assert_rule_at(
        include_bytes!("../../../../tests/conformance/cases/hold-neg-replace-after-observation.wf"),
        SemanticRule::Hold1,
        "observe(value: &current^[0_u64])",
    );
}

#[test]
fn an_owned_descendant_written_in_an_earlier_iteration_is_not_protected() {
    super::assert_rule_at(
        include_bytes!("../../../../tests/conformance/cases/hold-neg-owned-descendant-earlier-iteration.wf"),
        SemanticRule::Hold1,
        "observe(value: &cursor^.value)",
    );
}

/// A held read of one entry in `sample`, whose atomic block is `body` and
/// reads the key sets `sets`; the statement's target is `target`.
fn held_entry(sets: &[&str], target: &str, body: &str) -> Vec<u8> {
    let parameters: String = sets.iter().map(|set| format!(", {set}: &KeySet")).collect();
    let reads: String = sets.iter().map(|set| format!(", reads({set})")).collect();
    format!(
        "fn observe(slot: &Option<u64>) -> result: u64 reads(slot) contract {{\n  requires held(slot);\n}} {{\n  match slot^ {{\n    Some(value: kept) => {{\n      return kept^;\n    }}\n    None() => {{\n      return 0_u64;\n    }}\n  }}\n}}\n\nfn sample(m: &Shared<ConcurrentHashMap<u64>>{parameters}) -> result: unit reads(m){reads} waits {{\n  atomic {target} {{\n{body}  }}\n  return unit;\n}}\n"
    )
    .into_bytes()
}

/// [HOLD-1, SHARE-2] the target's one selection keeps its positions apart
/// through the whole block.
#[test]
fn a_held_entry_is_apart_from_another_position_of_its_target() {
    assert_accepts(&held_entry(
        &["first"],
        "entries = &m^[first^]",
        "    if 1_u64 < entries^.len {\n      let seen = observe(slot: &entries^[0_u64]);\n      set entries^[1_u64] = Some<u64>(value: seen);\n    }\n",
    ));
}

/// [HOLD-1, SHARE-2] another key set may hold the held entry's key at another
/// position.
#[test]
fn a_held_entry_may_be_an_entry_of_another_key_set() {
    assert_rule_kind(
        &held_entry(
            &["first", "second"],
            "whole = &m^",
            "    let left = &whole^[first^];\n    let right = &whole^[second^];\n    if 0_u64 < left^.len {\n      if 1_u64 < right^.len {\n        let seen = observe(slot: &left^[0_u64]);\n        set right^[1_u64] = Some<u64>(value: seen);\n      }\n    }\n",
        ),
        SemanticRule::Hold1,
        |_| true,
    );
}

/// [HOLD-1, SHARE-2] a borrow in a loop of the block selects anew in each
/// iteration, so its positions separate no two iterations' entries.
#[test]
fn a_held_entry_may_be_an_entry_a_later_iteration_selects() {
    assert_rule_kind(
        &held_entry(
            &["first", "second"],
            "whole = &m^",
            "    let chosen = first;\n    for (i in 0_u64..2_u64) {\n      let entries = &whole^[chosen^];\n      if 1_u64 < entries^.len {\n        let seen = observe(slot: &entries^[0_u64]);\n        set entries^[1_u64] = Some<u64>(value: seen);\n      }\n      set chosen = second;\n    }\n",
        ),
        SemanticRule::Hold1,
        |_| true,
    );
}
