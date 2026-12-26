use crate::{
    RelationPlace, SemanticIssueKind, SemanticOutcome, SemanticRule,
};

use super::judged::{accepted_judgment, judgment};
use super::assert_accepts;
use super::{undischarged, with_semantics};

/// Asserts that the header relation `limit` is not derived at one of the
/// points that owe it, and that the rejection cites the whole invariant: it
/// neither stops inside the relation nor runs into the next header item.
fn assert_invariant_issue(source: &[u8]) {
    let found = undischarged(source);
    assert_eq!(found.place, RelationPlace::LoopHeaderInvariant);
    assert_eq!(found.site, found.clause);
    assert!(
        found.site.starts_with("invariant limit: ")
            && found.site.contains(" <= ")
            && !found.site.contains('\n')
            && !found.site.ends_with(','),
        "cited {:?} instead of the complete invariant",
        found.site
    );
}

fn assert_invariant_required_relation(source: &[u8], expected: &str) {
    let found = undischarged(source);
    assert_eq!(found.place, RelationPlace::LoopHeaderInvariant);
    assert_eq!(found.instance, expected);
}

#[test]
fn source_invariant_is_checked_at_base_and_arbitrary_backedge() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant limit: i <= 1_u64
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn a_body_local_invariant_is_not_a_counted_header_invariant() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (i in 0_u64..1_u64) {
    let value = i;
    invariant limit: i <= 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn ordered_invariant_roots_have_exact_integer_normalization() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant nonstrict_forward: i <= 1_u64,
    invariant nonstrict_reverse: 1_u64 >= i,
    invariant strict_forward: i < 2_u64,
    invariant strict_reverse: 2_u64 > i
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    for source in [
        br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant limit: i < 1_u64
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#
        .as_slice(),
        br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant limit: 1_u64 > i
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#
        .as_slice(),
    ] {
        let found = undischarged(source);
        assert!(found.clause.starts_with("invariant limit: "), "{found:?}");
    }
}

#[test]
fn equality_is_an_invariant_root() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant same: i == i
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "equality must normalize to one invariant bound pair: {outcome:?}"
        );
    });
}

#[test]
fn disequality_is_an_invariant_root() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant different: i != 2_u64
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "a disequality is an ordinary atom of a relation: {outcome:?}"
        );
    });
}

#[test]
fn ordinary_loop_invariant_is_inductive_at_an_arbitrary_header() {
    let source = br#"fn repeat(leave: Bool) -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    if leave {
      break;
    } else {
      set value = 0_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn ordinary_loop_without_a_break_rejects_its_dead_operation() {
    let source = br#"fn repeat_forever() -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    set value = 0_u64;
  }
  let impossible = 1_u64 / 0_u64;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    super::assert_rule(
        source,
        SemanticRule::Fn11,
        SemanticIssueKind::UnreachableStatement,
    );
}

#[test]
fn a_body_local_invariant_is_not_an_ordinary_loop_header_invariant() {
    let source = br#"fn misplaced() -> result: unit pure {
  loop {
    let value = 0_u64;
    invariant limit: value <= 0_u64;
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn ordinary_loop_write_must_preserve_the_next_header_invariant() {
    assert_invariant_issue(
        br#"fn repeat(leave: Bool) -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    if leave {
      break;
    } else {
      set value = 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn ordinary_backedge_diagnostic_prints_the_value_the_backedge_carries() {
    assert_invariant_required_relation(
        br#"fn repeat(leave: Bool) -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    if leave {
      break;
    } else {
      set value = 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        "1_u64 <= 0_u64",
    );
}

#[test]
fn counted_backedge_diagnostic_prints_the_hidden_next_binder() {
    assert_invariant_required_relation(
        br#"fn accumulate() -> result: unit pure {
  let sum = 0_u64;
  for (
    i in 0_u64..2_u64,
    invariant limit: sum <= 255_u64 * i
  ) {
    set sum = 256_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        "256_u64 <= 255_u64 * (i + 1_u64)",
    );
}

#[test]
fn loop_measure_formation_uses_the_exact_reference_proof_path() {
    for root in ["rows", "q"] {
        let source = format!(
            r#"fn probe(rows: &Slots<Slots<u8, 2>, 2>) -> result: unit pure contract {{
  requires 0_u64 < rows^.len;
}} {{
  let q = &rows^;
  loop (
    invariant row: {root}^[0_u64].len <= {root}^[0_u64].cap
  ) {{
    break;
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        assert_accepts(source.as_bytes());
    }
}

#[test]
fn measured_place_headers_retain_base_and_backedge_evidence() {
    for (source, expected_count) in [
        (
            include_bytes!(
                "../../../../tests/conformance/cases/inv1-pos-key-set-entry-length-call-one-object.wf"
            )
            .as_slice(),
            1,
        ),
        (
            include_bytes!("../../../../tests/conformance/cases/inv1-pos-measure-table-places.wf")
                .as_slice(),
            15,
        ),
    ] {
        assert_accepts(source);
    }
}

#[test]
fn key_set_writes_reject_the_stale_equality_at_the_backedge() {
    for source in [
        include_bytes!(
            "../../../../tests/conformance/cases/inv1-neg-key-set-insert-stale-length.wf"
        )
        .as_slice(),
        include_bytes!("../../../../tests/conformance/cases/inv1-neg-key-set-scan-stale-length-one-object.wf")
            .as_slice(),
    ] {
        assert_invariant_required_relation(source, "original == keys.len");
    }
}

// The field and counted binder share a spelling but have distinct identities.
fn counted_field_collision_source(upper: u64, relation: &str) -> String {
    format!(
        r#"struct Rows {{
  i: Slots<Slots<u8, 2>, 2>;
}}

fn probe(s: &Rows) -> result: unit reads(s) contract {{
  requires 2_u64 <= s^.i.len;
}} {{
  for (
    i in 0_u64..{upper}_u64,
    invariant row: {relation}
  ) {{
    if 1_u64 <= s^.i[i].len {{
    }} else {{
      return unit;
    }}
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

#[test]
fn counted_measure_diagnostic_preserves_a_field_named_like_the_binder() {
    let source = counted_field_collision_source(1, "i <= s^.i[i].len");
    assert_invariant_required_relation(source.as_bytes(), "i + 1_u64 <= s^.i[i + 1_u64].len");
}

#[test]
fn counted_formation_diagnostic_preserves_a_field_named_like_the_binder() {
    let source = counted_field_collision_source(2, "s^.i[i].len <= s^.i[i].cap");
    assert_eq!(undischarged(source.as_bytes()).instance, "i + 1_u64 < s^.i.len");
}

/// Since v0.79 a proved header conclusion leaves its loop on the `break`
/// edge [ENT-5]: it is a theorem over the image `value` had at the head of
/// the iteration that took the exit, and nothing between that head and the
/// `break` writes `value`, so `value <= 0` holds after the loop. Before v0.79
/// every edge leaving the loop removed it, and this test pinned that removal
/// as a rejection of the subtraction.
#[test]
fn ordinary_loop_break_exports_its_header_invariant() {
    let source = br#"fn leave_loop(leave: Bool) -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    if leave {
      break;
    } else {
      set value = 0_u64;
    }
  }
  let proved = 0_u64 - value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "a break must carry its iteration's header conclusion: {outcome:?}"
        );
    });
}

/// The retained header conclusion is about the head image, not the binding:
/// a write between the head and the `break` gives `value` a new image that
/// the theorem does not bound, so the subtraction stays unproved.
#[test]
fn a_write_before_break_leaves_the_header_invariant_about_the_old_image() {
    let source = br#"fn leave_loop(leave: Bool) -> result: unit pure {
  let value = 0_u64;
  loop (
    invariant limit: value <= 0_u64
  ) {
    if leave {
      set value = value + 1_u64;
      break;
    } else {
      set value = 0_u64;
    }
  }
  let not_proved = 0_u64 - value;
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("a written binding must not inherit the head theorem: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
    });
}

#[test]
fn ordinary_loop_batch_uses_all_invariants_for_each_backedge() {
    let source = br#"fn preserve_pair(a: u64, b: u64, c: u64, d: u64, leave: Bool) -> result: unit pure contract {
  requires a <= b;
  requires c <= d;
} {
  let first = a;
  let first_limit = b;
  let second = c;
  let second_limit = d;
  let combined_left = 0_u64;
  let combined_right = 0_u64;
  let combined_left_limit = 0_u64;
  let combined_right_limit = 0_u64;
  loop (
    invariant combined: combined_left + combined_right <= combined_left_limit + combined_right_limit,
    invariant first_order: first <= first_limit,
    invariant second_order: second <= second_limit
  ) {
    if leave {
      break;
    } else {
      set combined_left = first;
      set combined_right = second;
      set combined_left_limit = first_limit;
      set combined_right_limit = second_limit;
      set first = first;
      set first_limit = first_limit;
      set second = second;
      set second_limit = second_limit;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    let source = std::str::from_utf8(source).expect("the source fixture is UTF-8");
    let without_second = source.replacen(
        "    invariant first_order: first <= first_limit,\n    invariant second_order: second <= second_limit\n",
        "    invariant first_order: first <= first_limit\n",
        1,
    );
    let found = undischarged(without_second.as_bytes());
    assert!(found.clause.starts_with("invariant combined: "), "{found:?}");
}

#[test]
fn a_failed_base_batch_grants_no_ordinary_header_assumption() {
    let source = br#"fn unknown_order(left: u64, right: u64, leave: Bool) -> result: unit pure {
  loop (
    invariant first: left <= right,
    invariant second: left <= right
  ) {
    if leave {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let invariants = judgment(source, "unknown_order").invariants;
    assert_eq!(invariants.iter().map(|goal| goal.discharged).collect::<Vec<_>>(), [false, false]);
}

#[test]
fn zero_trip_range_still_requires_the_invariant_base_case() {
    assert_invariant_issue(
        br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..0_u64,
    invariant limit: 1_u64 <= i
  ) {
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn normal_body_fallthrough_must_preserve_the_invariant() {
    assert_invariant_issue(
        br#"fn main() -> status: std::process::ExitStatus pure {
  let sum = 0_u64;
  for (
    i in 0_u64..1_u64,
    invariant limit: sum <= i
  ) {
    set sum = 2_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn a_conditional_unit_step_preserves_the_invariant_through_an_affine_join() {
    let source = br#"fn advance(flag: Bool) -> result: unit pure {
  let completed = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant limit: completed <= i
  ) {
    if flag {
      set completed = completed + 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn an_affine_join_does_not_hide_a_branch_that_advances_too_far() {
    assert_invariant_issue(
        br#"fn advance(flag: Bool) -> result: unit pure {
  let completed = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant limit: completed <= i
  ) {
    if flag {
      set completed = completed + 2_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn an_affine_join_retains_a_negative_constant_delta() {
    let source = br#"fn select_nonpositive(flag: Bool) -> result: unit pure {
  let offset = 0_i32;
  for (
    i in 0_u64..2_u64,
    invariant limit: offset <= 0_i32
  ) {
    if flag {
      set offset = -1_i32;
    } else {
      set offset = 0_i32;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn separate_joined_bindings_do_not_share_one_delta_atom() {
    assert_invariant_issue(
        br#"fn select_pair(flag: Bool) -> result: unit pure {
  let left = 0_u64;
  let right = 0_u64;
  for (
    i in 0_u64..1_u64,
    invariant limit: left <= right
  ) {
    if flag {
      set left = 1_u64;
      set right = 0_u64;
    } else {
      set left = 0_u64;
      set right = 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn a_matching_break_is_not_a_backedge() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  for (
    i in 0_u64..1_u64,
    invariant limit: i <= 0_u64
  ) {
    break;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn requirement_facts_seed_the_originating_invariant_context() {
    let source = br#"fn bounded(start: u64) -> result: unit pure contract {
  requires start <= 0_u64;
} {
  for (
    i in start..start,
    invariant limit: i <= 0_u64
  ) {
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    assert_invariant_issue(
        br#"fn bounded(start: u64) -> result: unit pure {
  for (
    i in start..start,
    invariant limit: i <= 0_u64
  ) {
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn source_invariant_discharges_the_weigh_addition_domain() {
    let source = br#"fn weigh(weights: &[u8], count: u64) -> total: u32 reads(weights) contract {
  define capacity = weights^.len;
  requires count <= capacity;
  requires count <= 1000_u64;
  ensures total <= 255000_u32;
} {
  let sum = 0_u32;
  for (
    i in 0_u64..count,
    invariant per_byte: sum <= 255_u32 * i
  ) {
    let w = weights^[i];
    let wide = cvt::<u8, u32>(w);
    set sum = sum + wide;
  }
  return sum;
}

fn add_one(weights: &[u8], count: u64) -> result: u32 reads(weights) contract {
  define capacity = weights^.len;
  requires count <= capacity;
  requires count <= 1000_u64;
} {
  let total = weigh(weights: weights, count: count);
  let incremented = total + 1_u32;
  return incremented;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn later_invariant_backedge_can_use_an_earlier_invariant() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 0_u64;
  let y = 0_u64;
  for (
    i in 0_u64..10_u64,
    invariant x_tracks_i: x <= i,
    invariant limit: y <= i
  ) {
    set y = x;
    set x = i;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    assert_invariant_issue(
        br#"fn main() -> status: std::process::ExitStatus pure {
  let x = 0_u64;
  let y = 0_u64;
  for (
    i in 0_u64..10_u64,
    invariant limit: y <= i
  ) {
    set y = x;
    set x = i;
  }
  return std::process::exit_status(code: 0_u8);
}
"#,
    );
}

#[test]
fn descending_range_does_not_publish_a_false_exhaustion_substitution() {
    let source = br#"fn descending(value: u64) -> result: u64 pure contract {
  requires value <= 2_u64;
  ensures result <= 1_u64;
} {
  for (
    i in 2_u64..1_u64,
    invariant limit: value <= i
  ) {
  }
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = judgment(source, "descending");
    assert!(judged.invariants.iter().all(|goal| goal.discharged), "{judged:?}");
    assert!(judged.postconditions.iter().all(|goal| !goal.discharged), "{judged:?}");
    assert_eq!(judged.postconditions.len(), 1);
}

#[test]
fn matching_break_removes_false_header_exhaustion_facts_at_the_join() {
    let source = br#"fn may_stop(stop: Bool) -> result: u64 pure contract {
  ensures result <= 1_u64;
} {
  let value = 0_u64;
  for (
    i in 0_u64..1_u64,
    invariant limit: value <= i
  ) {
    if stop {
      set value = 2_u64;
      break;
    }
  }
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = judgment(source, "may_stop");
    assert!(judged.invariants.iter().all(|goal| goal.discharged), "{judged:?}");
    assert!(judged.postconditions.iter().all(|goal| !goal.discharged), "{judged:?}");
    assert_eq!(judged.postconditions.len(), 1);
}

#[test]
fn no_backedge_invariant_can_finish_with_a_safe_false_header_exit() {
    let source = br#"fn zero_trip(value: u64) -> result: u64 pure contract {
  requires value <= 0_u64;
  ensures result <= 0_u64;
} {
  for (
    i in 0_u64..0_u64,
    invariant limit: value <= i
  ) {
    return 0_u64;
  }
  set value = value;
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn failed_invariant_withholds_other_summaries_in_the_same_scc() {
    let source = br#"fn left(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  let ignored = right(value: value);
  return value;
}

fn right(value: i32) -> result: i32 pure {
  let ignored = left(value: value);
  for (
    i in 0_u64..1_u64,
    invariant limit: 1_u64 <= i
  ) {
    break;
  }
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_invariant_issue(source);
}

#[test]
fn active_invariant_proves_a_real_array_index_obligation() {
    let source = br#"const values: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn main() -> status: std::process::ExitStatus pure {
  let at = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant position: at <= i
  ) {
    let value = values[at];
    set at = at + 1_u64;
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn one_exhaustion_fact_proves_a_requirement_and_postcondition() {
    let source = br#"fn accept_total(value: u32) -> result: unit pure contract {
  requires value <= 255000_u32;
} {
  return unit;
}

fn finish(count: u64) -> result: u32 pure contract {
  requires count <= 1000_u64;
  ensures result <= 255000_u32;
} {
  let total = 0_u32;
  for (
    i in 0_u64..count,
    invariant per_item: total <= 255_u32 * i
  ) {
    set total = total + 255_u32;
  }
  let ignored = accept_total(value: total);
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn matching_break_does_not_publish_an_exhaustion_fact_to_a_later_call() {
    let source = br#"fn accept_small(value: u64) -> result: unit pure contract {
  requires value <= 1_u64;
} {
  return unit;
}

fn finish_or_stop(stop: Bool) -> result: unit pure {
  let value = 0_u64;
  for (
    i in 0_u64..1_u64,
    invariant position: value <= i
  ) {
    if stop {
      set value = 2_u64;
      break;
    }
  }
  let ignored = accept_small(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = judgment(source, "finish_or_stop");
    assert!(judged.invariants.iter().all(|goal| goal.discharged), "{judged:?}");
    assert!(judged.requirements.iter().all(|goal| !goal.discharged), "{judged:?}");
    assert_eq!(judged.requirements.len(), 1);
}

#[test]
fn active_invariant_proves_a_dynamic_range_reference_index_obligation() {
    let source =
        br#"fn read_prefix(values: &[u8], count: u64) -> result: unit reads(values) contract {
  define capacity = values^.len;
  requires count <= capacity;
} {
  let index = 0_u64;
  for (
    i in 0_u64..count,
    invariant position: index <= i
  ) {
    let value = values^[index];
    set index = index + 1_u64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

// Retired: exhaustion_fact_proves_filled_and_vacant_allocation_fit. Its
// subject, the AllocationFit occurrence each runtime-capacity construction
// carried and the proof routes that discharged it, retired with v0.87's
// [OP-9]: a count carries no static obligation, so no occurrence exists for
// an exhaustion fact to prove.

#[test]
fn exhaustion_facts_prove_both_ordinary_range_requirements() {
    let source = br#"fn publish_prefix(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8], limit: u64) -> result: unit reads(source), writes(factory), writes(output) waits contract {
  define capacity = source^.len;
  requires limit <= capacity;
} {
  let start = 0_u64;
  let end = 0_u64;
  for (
    i in 0_u64..limit,
    invariant ordered: start <= end,
    invariant within_prefix: end <= i
  ) {
    set start = end;
    set end = end + 1_u64;
  }
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_1 = std::time::cancel_never();
  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: start, end: end, deadline: no_deadline, cancel: &wait_cancel_1);
  std::time::close_cancel_watch(watch: move wait_cancel_1);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn independent_invariant_intervals_discharge_two_operand_exact_multiplication() {
    let source = br#"fn bounded_product(count: u64) -> result: u64 pure contract {
  requires count <= 1000_u64;
} {
  let left = 0_u64;
  let right = 0_u64;
  for (
    i in 0_u64..count,
    invariant left_at_head: left <= i,
    invariant right_at_head: right <= i
  ) {
    let product = left * right;
    set left = i;
    set right = i;
  }
  return left;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn admitted_product_publishes_its_interval_to_the_following_operation() {
    // [ENT-3.S7]'s `*` row. The multiplication is admitted by [ENT-6]'s
    // interval rule because both widened operands are u32-ranged, and the add
    // that follows is in range only because the product's own interval bounds
    // `base`. Without a product row the rule proved that interval and
    // discarded it, so the add had no premise and was refused [OP-2].
    let source = br#"fn flat(row: u32, width: u32, col: u32) -> at: u64 pure {
  let r = cvt::<u32, u64>(row);
  let w = cvt::<u32, u64>(width);
  let c = cvt::<u32, u64>(col);
  let base = r * w;
  let at = base + c;
  return at;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn interval_product_checks_the_two_cross_endpoint_pairs() {
    let source = br#"fn mixed(left: i8, right: i8) -> result: unit pure contract {
  requires left <= 1_i8;
  requires 0_i8 <= right;
  requires right <= 2_i8;
} {
  for (
    i in 0_u64..1_u64,
    invariant left_upper: left <= 1_i8,
    invariant right_lower: 0_i8 <= right,
    invariant right_upper: right <= 2_i8
  ) {
    let product = left * right;
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the -128 * 2 cross endpoint must keep the product unproved: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op17);
    });
}

/// The outer invariant proves the inner base, the inner exhaustion export
/// proves the outer step, and the outer exhaustion export proves the function
/// postcondition. The caller then uses that verified postcondition to satisfy
/// a different function's requirement.
/// The body-local invariant publishes the exact algebraic bridge from inner
/// exhaustion to the arbitrary outer backedge.
#[test]
fn nested_invariants_publish_a_postcondition_consumed_by_a_later_requirement() {
    let source = br#"fn accept_total(value: u64) -> result: unit pure contract {
  requires value <= 12_u64;
} {
  return unit;
}

fn count_cells(rows: u64) -> result: u64 pure contract {
  requires rows <= 3_u64;
  ensures result <= 12_u64;
} {
  let total = 0_u64;
  for (
    row in 0_u64..rows,
    invariant completed_rows: total <= 4_u64 * row
  ) {
    for (
      column in 0_u64..4_u64,
      invariant completed_cells: total <= 4_u64 * row + column
    ) {
      set total = total + 1_u64;
    }
    invariant completed_row: total <= 4_u64 *(row + 1_u64);
  }
  return total;
}

fn caller(rows: u64) -> result: unit pure contract {
  requires rows <= 3_u64;
} {
  let total = count_cells(rows: rows);
  let ignored = accept_total(value: total);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

#[test]
fn a_local_proof_fact_can_discharge_an_ordinary_loop_backedge() {
    let source = br#"fn preserve(n: u64, x: u64, y: u64, leave: Bool) -> result: unit pure contract {
  requires n <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
} {
  let low = 0_u64;
  let high = 0_u64;
  loop (
    invariant limit: low <= high
  ) {
    if leave {
      break;
    } else {
      set low = n * x;
      set high = n * y;
      invariant restored: low <= high {
        use n times (x <= y);
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "the local proof fact must establish the ordinary backedge: {outcome:?}"
        );
    });

    let source = std::str::from_utf8(source).expect("the source fixture is UTF-8");
    let without_proof = source.replacen(
        "      invariant restored: low <= high {\n        use n times (x <= y);\n      }\n",
        "",
        1,
    );
    assert_invariant_issue(
        without_proof.as_bytes(),
    );
}

/// The four assignments replace every value mentioned by the invariant. The
/// fixed residual rule composes the two still-live L0 requirements in
/// canonical term-pair order, without requiring a body-local invariant.
#[test]
fn automatic_residual_reduction_composes_two_live_l0_facts() {
    let source = br#"fn preserve_pair_bounds(first: u64, first_limit: u64, second: u64, second_limit: u64) -> result: unit pure contract {
  requires first <= first_limit;
  requires second <= second_limit;
} {
  let left = 0_u64;
  let left_limit = 0_u64;
  let right = 0_u64;
  let right_limit = 0_u64;
  for (
    i in 0_u64..2_u64,
    invariant combined: left + right <= left_limit + right_limit
  ) {
    set left = first;
    set left_limit = first_limit;
    set right = second;
    set right_limit = second_limit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);

    let source = std::str::from_utf8(source).expect("the source fixture is UTF-8");
    let missing_second = source.replacen("  requires second <= second_limit;\n", "", 1);
    let found = undischarged(missing_second.as_bytes());
    assert!(found.clause.starts_with("invariant combined: "), "{found:?}");
}

/// A break from the inner loop reaches the statement after that loop without
/// passing through its normal-exhaustion edge. The completed-prefix relation
/// therefore cannot satisfy the later requirement on every path.
#[test]
fn an_inner_break_does_not_export_its_exhaustion_fact_to_a_later_requirement() {
    let source = br#"fn accept_total(value: u64) -> result: unit pure contract {
  requires value <= 4_u64;
} {
  return unit;
}

fn count_or_stop(stop: Bool) -> result: unit pure {
  let total = 0_u64;
  for (
    row in 0_u64..1_u64,
    invariant outer_range: row <= 1_u64
  ) {
    for (
      column in 0_u64..4_u64,
      invariant completed: total <= column
    ) {
      if stop {
        set total = 5_u64;
        break;
      }
      set total = total + 1_u64;
    }
    let ignored = accept_total(value: total);
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let found = undischarged(source);
    assert_eq!(found.place, RelationPlace::Requirement);
    assert_eq!(found.site, "accept_total(value: total)");
}

/// The counted false-header edge and a matching break edge may establish the
/// same outer-value theorem through different source categories. The join is
/// over the canonical inequality, not over its diagnostic provenance.
#[test]
fn an_exhaustion_export_and_a_break_local_invariant_join_by_canonical_fact() {
    let source = br#"fn accept_total(value: u64) -> result: unit pure contract {
  requires value <= 4_u64;
} {
  return unit;
}

fn count_or_stop(stop: Bool) -> result: unit pure {
  let total = 0_u64;
  for (
    i in 0_u64..4_u64,
    invariant completed: total <= i
  ) {
    if stop {
      invariant break_total: total <= 4_u64;
      break;
    }
    set total = total + 1_u64;
  }
  accept_total(value: total);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [INV-1, ENT-5, ENT-6] An ordinary loop carries no compiler-owned guard, so
/// a body that increments a cursor under a source guard must publish that
/// guard where its premises are still live. The published conclusion is a
/// theorem over the pre-write value images and therefore survives the
/// increment's own SET-1 target kill to the backedge.
#[test]
fn a_published_guard_discharges_an_ordinary_loop_cursor_increment() {
    let source = br#"fn advance(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    let below = cursor < limit;
    if below {
      invariant guarded: cursor < limit;
      set cursor = cursor + 1_u64;
    } else {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [INV-1] The same increment without any guard on its reaching path leaves
/// the header relation unproved at the backedge. The diagnostic names the
/// written relation, not an internal value image.
///
/// This is also the control for DIAG-1's causal selection: the body holds no
/// other failing obligation, so the backedge is genuinely the first failure
/// and is the one reported. The written `requires` is what makes that true.
/// Without it `limit` is unbounded, `cursor + 1_u64` fails its own OP-2
/// obligation, and the value it commits is demoted to a fresh full-range
/// atom — which is what breaks this backedge. The test was originally written
/// against that program and passed only because the header failure was
/// reported ahead of the body failure that caused it; bounding `limit` keeps
/// the subject the backedge rather than the increment's domain.
#[test]
fn an_unguarded_cursor_increment_fails_the_ordinary_loop_backedge() {
    let source = br#"fn advance(limit: u64, leave: Bool) -> result: unit pure contract {
  requires limit < 1000_u64;
} {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    if leave {
      break;
    } else {
      set cursor = cursor + 1_u64;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let found = undischarged(source);
    assert_eq!(found.clause, "invariant bounded: cursor <= limit");
    assert_eq!(found.instance, "cursor <= limit");
}

/// [INV-1, ENT-3.S5, ENT-5] A source guard is an ordinary L0 relation over
/// the mutable cursor place, and the increment's own SET-1 target kill
/// removes it. The commit still reaches the backedge, because the right-hand
/// side is evaluated to this occurrence's commit value before that kill: the
/// pre-kill closure carries `cursor + 1 <= limit` onto that value, which
/// survives the write, and the post-write equality then names it.
///
/// This test was added asserting the opposite verdict, on the reading that
/// the rejection followed from the fixed AUTO family. It did not: the
/// two-statement spelling `let next = cursor + 1_u64; set cursor = next;` was
/// accepted for the same program, so the rejection was a source-shape
/// asymmetry in the commit's value image. The written invariant here needs no
/// republication of the guard.
#[test]
fn a_guarded_cursor_increment_reaches_the_ordinary_loop_backedge() {
    let source = br#"fn advance(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    let below = cursor < limit;
    if below {
      set cursor = cursor + 1_u64;
    } else {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [ENT-3.S5] The same increment written as its own value binding and as a
/// direct commit is one value in two spellings, so the two programs must have
/// one verdict. Implementing the commit image by the value's shape rather
/// than by the statement's shape is what makes that hold.
#[test]
fn a_direct_cursor_increment_and_its_let_spelling_agree() {
    let direct = br#"fn advance(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    let below = cursor < limit;
    if below {
      set cursor = cursor + 1_u64;
    } else {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let through_let = br#"fn advance(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    let below = cursor < limit;
    if below {
      let next = cursor + 1_u64;
      set cursor = next;
    } else {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let step = |source: &[u8]| {
        let mut proved = None;
        assert_accepts(source);
        proved.expect("the semantic outcome is observed")
    };
    assert_eq!(step(direct), (true, Some(true)));
    assert_eq!(step(through_let), step(direct));
}

/// [INV-1] A body invariant placed after the cursor write states the same
/// relation as the header at that program point. It is one ordinary
/// program-point obligation proved from the published guard, and it coexists
/// with the header's own base and backedge obligations.
#[test]
fn a_body_invariant_after_the_write_and_the_ordinary_header_are_both_proved() {
    let source = br#"fn advance(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    let below = cursor < limit;
    if below {
      invariant guarded: cursor < limit;
      set cursor = cursor + 1_u64;
      invariant advanced: cursor <= limit;
    } else {
      break;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [INV-1, ENT-5] A body whose only exit is a `break` reaches no backedge, so
/// the preservation batch is vacuous. The write on that break edge is not a
/// continuing kill and the base obligation is still checked.
#[test]
fn a_break_only_body_creates_no_ordinary_loop_backedge_obligation() {
    let source = br#"fn stop(limit: u64) -> result: unit pure {
  let cursor = 0_u64;
  loop (
    invariant bounded: cursor <= limit
  ) {
    set cursor = limit;
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_accepts(source);
}

/// [ENT-5, INV-1] A body-end local invariant reads the state the join hands
/// it. After a guarded replacement, both inputs of the join prove the header
/// relation `hi <= spare` over their own values, so the join carries it and
/// the probe holds; so does the backedge.
#[test]
fn a_body_probe_after_a_guarded_replacement_reads_the_transported_header_relation() {
    let source = br#"fn narrow(spare: u64, cand: u64, flag: Bool) -> out: u64 pure {
  let hi = spare;
  loop (
    invariant bounds: hi <= spare
  ) {
    if cand <= spare {
    } else {
      return 0_u64;
    }
    if flag {
      set hi = cand;
    }
    invariant reprove: hi <= spare;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let t = True();
  let v = narrow(spare: 8_u64, cand: 3_u64, flag: t);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "the transported header relation proves the probe: {outcome:?}"
        );
    });
}

/// [INV-1, DIAG-1] A body-end local invariant is a probe: it asks whether the
/// entering context at that join still proves the relation the header carries.
/// Here it does not, because the replacing input's value may exceed the
/// bound, and the header's own backedge fails for exactly the same reason.
/// DIAG-1 admits one rejection, and the probe is decided at the join while
/// the backedge is decided only after the whole body has been walked, so the
/// probe is the reported failure.
///
/// Reporting the header instead makes a failing probe look like a passing one,
/// which is how a writer concludes that the join does establish the relation.
#[test]
fn a_failing_body_probe_is_reported_before_the_header_backedge() {
    let source = br#"fn narrow(spare: u64, cand: u64, flag: Bool) -> out: u64 pure {
  let hi = spare;
  loop (
    invariant bounds: hi <= spare
  ) {
    if spare <= cand {
    } else {
      return 0_u64;
    }
    if flag {
      set hi = cand;
    }
    invariant reprove: hi <= spare;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  let t = True();
  let v = narrow(spare: 8_u64, cand: 9_u64, flag: t);
  return std::process::exit_status(code: 0_u8);
}
"#;
    let found = undischarged(source);
    assert_eq!(found.place, RelationPlace::LocalInvariant);
    assert_eq!(
        found.site, "invariant reprove: hi <= spare;",
        "the rejection lands on the body probe, not on the loop header",
    );
}

/// [INV-1, MSR-2] a write that kills a measure retargets its affine image.
///
/// The image a measure factor reads is the one this program point holds, and
/// the events that kill the [ENT-2] term retarget it, exactly as a write to a
/// local retargets that local's image. Without that, the header conclusion
/// would be a fact about a value the body replaced, and the subscript below
/// would discharge from a length the run no longer has.
#[test]
fn a_write_that_kills_a_measure_retargets_the_invariant_image() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  doc "The measure the header names is replaced inside the body.";
  let seed = array_filled::<u8, 4>(value: 0_u8);
  let data = slots_from_array::<u8, 4>(values: seed);
  for (
    i in 0_u64..1_u64,
    invariant wide: 4_u64 <= data.len
  ) {
    let fresh = slots_new::<u8, 4>();
    set data = move fresh;
    let byte = data[3_u64];
  }
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the overwritten window's subscript must be refused: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op4);
    });
}

#[test]
fn a_loop_no_iteration_continues_owes_its_invariant_only_at_entry() {
    let source = include_bytes!(
        "../../../../tests/conformance/cases/inv1-pos-ordinary-break-free-inner-return.wf"
    );
    let judged = accepted_judgment(source, "main");
    assert_eq!(judged.invariants.iter().map(|goal| goal.answers).collect::<Vec<_>>(), [1]);
}

#[test]
fn every_path_that_continues_owes_the_invariant() {
    for (header, after) in [
        ("loop (\n    invariant limit: x <= 1_u64\n  )", ""),
        (
            "for (\n    i in 0_u64..1_u64,\n    invariant limit: x <= 1_u64\n  )",
            "\n  return unit;",
        ),
    ] {
        for tail in ["", "\n    continue;"] {
            let source = format!(
                r#"fn probe(outer: Bool, inner: Bool) -> result: unit pure {{
  let x = 0_u64;
  {header} {{
    if outer {{
      let scratch = box_slots_new::<u8>(capacity: 1_u64);
      if inner {{
        set x = 0_u64;
      }} else {{
        set x = 1_u64;
      }}
    }} else {{
      set x = 0_u64;
    }}{tail}
  }}{after}
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
            );
            let judged = accepted_judgment(source.as_bytes(), "probe");
            assert_eq!(
                judged.invariants.iter().map(|goal| goal.answers).collect::<Vec<_>>(),
                [4],
                "one at entry and one for each path that continues: {header}, tail {tail:?}"
            );assert_accepts(source.as_bytes());
        }
    }
}

const PER_ROW_READ: &str = "    let t = table^[rows^[i].len];
    set sum = sum +sat t;";

const PER_ROW_CHECK: &str = "    let m = rows^[i].len;
    if m <= 4_u64 {
      let t = table^[m];
      set sum = sum +sat t;
    } else {
      return sum;
    }";

fn per_row_source(rows_type: &str, contract: &str, invariant: &str, body: &str) -> String {
    let header = if invariant.is_empty() {
        "for (i in 0_u64..n)".to_owned()
    } else {
        format!("for (\n    i in 0_u64..n,\n    {invariant}\n  )")
    };
    format!(
        r#"fn total(rows: {rows_type}, table: &Array<u64, 5>) -> result: u64 reads(rows), reads(table) {contract}{{
  let n = rows^.len;
  let sum = 0_u64;
  {header} {{
{body}
  }}
  return sum;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

/// The bound a header relation's subscript owes and does not have, and its
/// repair.
fn per_row_formation_failure(source: &str) -> (String, String) {
    let found = undischarged(source.as_bytes());
    assert_eq!(found.place, RelationPlace::LoopHeaderInvariant);
    (found.instance, found.mechanical_fix)
}

fn per_row_element_repair(relation: &str, prefix: &str, extent: &str) -> String {
    format!(
        "`fits` reads the element at `i`, which need not exist at every loop header: when the body establishes it for each element it processes, state it over the processed elements, `invariant forall fits(k in 0_u64..{prefix}): {relation}`; when the input guarantees it, require it of every element, `requires forall fits_all(k in 0_u64..{extent}): {relation};`"
    )
}

/// The two backquoted range forms a counted-element repair suggests.
fn per_row_suggested_forms(repair: &str) -> (String, String) {
    let quoted = repair.split('`').skip(1).step_by(2).collect::<Vec<_>>();
    let [_, _, invariant, requirement] = quoted.as_slice() else {
        panic!("the repair names the invariant, the binder and two forms: {repair}");
    };
    (invariant.to_string(), requirement.to_string())
}

#[test]
fn per_row_header_formation_reports_the_actual_preheader_failure() {
    for rows_type in ["&Slots<Slots<u8, 8>, 8>", "&[Slots<u8, 8>]"] {
        let source = per_row_source(
            rows_type,
            "",
            "invariant fits: rows^[i].len <= 4_u64",
            PER_ROW_READ,
        );
        let (residual, repair) = per_row_formation_failure(&source);
        assert_eq!(residual, "0_u64 < rows^.len");
        assert_eq!(
            repair,
            per_row_element_repair("rows^[k].len <= 4_u64", "i", "rows^.len"),
            "{rows_type}"
        );
    }
}

#[test]
fn per_row_nonempty_input_reports_the_element_repair_at_the_backedge() {
    for rows_type in ["&Slots<Slots<u8, 8>, 8>", "&[Slots<u8, 8>]"] {
        let source = per_row_source(
            rows_type,
            "contract {\n  requires 1_u64 <= rows^.len;\n} ",
            "invariant fits: rows^[i].len <= 8_u64",
            PER_ROW_CHECK,
        );
        let (residual, repair) = per_row_formation_failure(&source);
        assert_eq!(residual, "i + 1_u64 < rows^.len");
        assert_eq!(
            repair,
            per_row_element_repair("rows^[k].len <= 8_u64", "i", "rows^.len"),
            "{rows_type}"
        );
    }
}

#[test]
fn per_row_constant_subscript_keeps_its_formation_repair() {
    let source = per_row_source(
        "&Slots<Slots<u8, 8>, 8>",
        "",
        "invariant fits: rows^[0_u64].len <= 4_u64",
        PER_ROW_READ,
    );
    let (residual, repair) = per_row_formation_failure(&source);
    assert_eq!(residual, "0_u64 < rows^.len");
    assert_eq!(
        repair,
        "prove this subscript bound on every incoming instance of invariant `fits`; or add `requires 0_u64 < rows^.len;` to the function, so that each caller establishes it"
    );
}

#[test]
fn per_row_outer_binder_subscript_keeps_its_formation_repair() {
    let source = br#"fn probe(rows: &Slots<Slots<u8, 8>, 8>) -> result: unit pure {
  for (o in 0_u64..8_u64) {
    for (
      i in 0_u64..4_u64,
      invariant fits: rows^[o].len <= rows^[o].cap
    ) {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let source = std::str::from_utf8(source).expect("fixture is UTF-8");
    let (residual, repair) = per_row_formation_failure(source);
    assert_eq!(residual, "o < rows^.len");
    assert_eq!(
        repair,
        "prove this subscript bound on every incoming instance of invariant `fits`"
    );
}

#[test]
fn per_row_element_repair_takes_a_fresh_bound_variable_and_the_counted_start() {
    let source = br#"fn probe(rows: &Slots<Slots<u8, 8>, 8>, s: u64) -> result: unit reads(rows) {
  let n = rows^.len;
  let k = 0_u64;
  for (
    i in s..n,
    invariant fits: rows^[i].len <= rows^[i].cap + k
  ) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let source = std::str::from_utf8(source).expect("fixture is UTF-8");
    let (residual, repair) = per_row_formation_failure(source);
    assert_eq!(residual, "s < rows^.len");
    assert!(
        repair
            .contains("`invariant forall fits(k1 in s..i): rows^[k1].len <= rows^[k1].cap + k`")
            && !repair.contains("requires forall"),
        "{repair}"
    );
}

#[test]
fn per_row_suggested_range_forms_are_accepted() {
    for rows_type in ["&Slots<Slots<u8, 8>, 8>", "&[Slots<u8, 8>]"] {
        let refused = per_row_source(
            rows_type,
            "",
            "invariant fits: rows^[i].len <= 4_u64",
            PER_ROW_READ,
        );
        let (_, repair) = per_row_formation_failure(&refused);
        let (invariant, requirement) = per_row_suggested_forms(&repair);
        let contract = format!("contract {{\n  {requirement}\n}} ");
        for (contract, invariant, body) in [
            ("", invariant.as_str(), PER_ROW_CHECK),
            (contract.as_str(), "", PER_ROW_READ),
            (contract.as_str(), invariant.as_str(), PER_ROW_READ),
        ] {
            let source = per_row_source(rows_type, contract, invariant, body);
            with_semantics(source.as_bytes(), |outcome| {
                assert!(
                    matches!(outcome, SemanticOutcome::Complete(_)),
                    "the suggested form must be accepted for {rows_type}, {contract:?}, {invariant:?}: {outcome:?}"
                );
            });
        }
    }
}

#[test]
fn per_row_run_measure_forms_at_local_and_ordinary_headers_without_read_effects() {
    let source = br#"struct Row {
  bytes: Slots<u8, 8>;
}

fn probe(rows: &[Row]) -> result: unit pure contract {
  requires 1_u64 <= rows^.len;
} {
  invariant local: rows^[0_u64].bytes.len <= rows^[0_u64].bytes.cap;
  loop (
    invariant fits: rows^[0_u64].bytes.len <= rows^[0_u64].bytes.cap
  ) {
    break;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "an erased run-element measure needs no read effect: {outcome:?}"
        );
    });
}

#[test]
fn per_row_run_measure_checks_the_substituted_backedge_offset() {
    for rows_type in ["&Slots<Slots<u8, 8>, 8>", "&[Slots<u8, 8>]"] {
        let source = format!(
            r#"fn probe(rows: {rows_type}) -> result: unit reads(rows) contract {{
  requires 1_u64 <= rows^.len;
}} {{
  let n = rows^.len;
  for (
    i in 0_u64..n,
    invariant fits: rows^[i].len <= rows^[i].cap
  ) {{
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
        );
        let found = undischarged(source.as_bytes());
        assert_eq!(found.instance, "i + 1_u64 < rows^.len");
        assert_eq!(
            found.mechanical_fix,
            per_row_element_repair("rows^[k].len <= rows^[k].cap", "i", "rows^.len")
        );
    }
}

#[test]
fn a_local_run_has_no_out_of_scope_requirement_repair() {
    let source = per_row_source(
        "&Slots<Slots<u8, 8>, 8>",
        "",
        "invariant fits: rows^[i].len <= 4_u64",
        PER_ROW_READ,
    )
    .replace("total(rows:", "total(input:")
    .replace("reads(rows),", "reads(input),")
    .replace(
        "  let n = rows^.len;",
        "  let rows = &input^;\n  let n = rows^.len;",
    );
    let (_, repair) = per_row_formation_failure(&source);
    // The invariant is written inside the function, where rows is in scope.
    assert_eq!(
        repair,
        "`fits` reads the element at `i`, which need not exist at every loop header: when the body establishes it for each element it processes, state it over the processed elements, `invariant forall fits(k in 0_u64..i): rows^[k].len <= 4_u64`"
    );
}
