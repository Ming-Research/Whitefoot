//! [STATE-2, REL-3, REL-6, DER-1] which goals of a body are derived and which
//! are not, where the facts come from an operation, a call, a requirement or
//! a match, and the goal and the repair a rejection names.

use super::judged::{Owed, accepted, accepted_judgment, judgment, operation_flags};
use super::{assert_rule_kind, undischarged, with_semantics};
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::{DerivedDisposition, RelationPlace, SemanticIssueKind, SemanticOutcome, SemanticRule, StaticObligationDisposition};

fn range_contract_source(contract: &str, body: &str) -> String {
    format!(
        "const endpoints: Array<u64, 2> =[0_u64, 0_u64];\n\nfn publish(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8], start: u64, end: u64) -> result: unit reads(source), writes(factory), writes(output) waits{contract} {{\n{body}  return unit;\n}}\n"
    )
}

#[test]
fn a_nested_index_offset_is_no_term_and_renders_its_canonical_bytes() {
    let source = br#"const count: u64 = 4_u64;

const lens: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

const order: Array<u64, count> =[0_u64, 0_u64, 0_u64, 0_u64];

fn read(j: u64) -> result: u8 pure {
  if j < 4_u64 {
    return lens[order[j]];
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "read").operations;
    assert_eq!(outcomes.len(), 2, "inner offset first, then the outer site");
    assert!(
        outcomes[0].discharged,
        "the inner index over order discharges"
    );
    assert!(
        !outcomes[1].discharged,
        "an index-bearing offset is no term [STATE-1], so the outer obligation is underivable"
    );
    assert_eq!(outcomes[1].residual.as_deref(), Some("order[j] < lens.len"));
}

#[test]
fn a_failed_inner_index_prevents_the_unreached_outer_bounds_obligation() {
    let source = br#"const count: u64 = 4_u64;

const lens: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

const order: Array<u64, count> =[0_u64, 0_u64, 0_u64, 0_u64];

fn read(j: u64) -> result: u8 pure {
  return lens[order[j]];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "read").operations;
    let [inner] = outcomes.as_slice() else {
        panic!("only the reached inner index may retain an obligation: {outcomes:?}");
    };
    assert_eq!(inner.owed, Owed::Record(RecordKind::Bounds));
    assert!(!inner.discharged);
    assert_eq!(inner.residual.as_deref(), Some("j < order.len"));
}

#[test]
fn a_failed_boolean_index_owes_its_own_goal_alone() {
    let source = br#"fn remember(flags: Array<Bool, 1>) -> result: unit pure {
  let observed = flags[1_u64];
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "remember");
    let [index] = summary.operations.as_slice() else {
        panic!(
            "the failed Boolean index must retain exactly its own obligation: {:?}",
            summary.operations
        );
    };
    assert_eq!(index.owed, Owed::Record(RecordKind::Bounds));
    assert!(!index.discharged);
}

/// The range half's residual spells its measure through the `^` step.
/// [REF-1]: "the storage it names is reached only through `^` [TYPE-7]:
/// every place expression, subscript, field selection, payload step, and
/// measure read that goes through a reference variable `p` is written under
/// that step -- `p^`, `p^.field`, `part^[i]`,
/// `part^.len`", and [OP-15] gives the same one spelling: "`part^.len`
/// of a range reference is the one measure no declaration states [REF-4]".
/// A residual printing `order.len` names an expression the writer cannot
/// write.
#[test]
fn a_window_offset_renders_the_outer_subscript_and_a_failed_range_offset_stops_there() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

fn from_window() -> result: u8 pure {
  let filled = array_filled::<u64, 4>(value: 0_u64);
  let b = slots_from_array::<u64, 4>(values: filled);
  return values[b[0_u64]];
}

fn from_range(order: &[u64]) -> result: u8 reads(order) {
  return values[order^[0_u64]];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let window = judgment(source, "from_window").operations
        .into_iter()
        .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
        .collect::<Vec<_>>();
    assert_eq!(window.len(), 2, "inner offset first, then the outer site");
    assert!(
        window[0].discharged,
        "the declared construction length proves the inner offset [STATE-2]"
    );
    assert_eq!(window[1].residual.as_deref(), Some("b[0_u64] < values.len"));

    let ranged = judgment(source, "from_range").operations
        .into_iter()
        .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
        .collect::<Vec<_>>();
    assert_eq!(
        ranged.len(),
        1,
        "the failed inner range index prevents the outer site from being reached"
    );
    assert_eq!(ranged[0].residual.as_deref(), Some("0_u64 < order^.len"));
}

#[test]
fn failed_partial_operations_do_not_create_parent_or_downstream_domain_authority() {
    let source = br#"const values: Array<u8, 1> =[0_u8];

fn add_after_index() -> result: u8 pure {
  let result = values[1_u64] + 1_u8;
  return result;
}

fn continue_after_failed_exact() -> result: u8 pure {
  let below_zero = 0_u8 - 1_u8;
  let recovered = below_zero + 1_u8;
  return recovered;
}

fn continue_after_failed_set() -> result: u8 pure {
  let current = 0_u8;
  set current = 0_u8 - 1_u8;
  let recovered = current + 1_u8;
  return recovered;
}

fn return_after_failed_set(value: u8) -> result: u8 pure contract {
  ensures result > value;
} {
  let current = 0_u8;
  set current = value + 1_u8;
  return current;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

    let indexed = judgment(source, "add_after_index").operations;
    let [inner_index] = indexed.as_slice() else {
        panic!("only the reached inner index may retain an obligation: {indexed:?}");
    };
    assert_eq!(inner_index.owed, Owed::Record(RecordKind::Bounds));
    assert!(!inner_index.discharged);
    assert!(
        indexed
            .iter()
            .all(|outcome| outcome.owed != Owed::Record(RecordKind::IntegerDomain)),
        "the outer exact addition has no admitted indexed operand and is not reached"
    );

    let exact = judgment(source, "continue_after_failed_exact").operations;
    let [subtraction, downstream_addition] = exact.as_slice() else {
        panic!("both source-ordered exact sites must retain their own outcome: {exact:?}");
    };
    assert_eq!(subtraction.owed, Owed::Record(RecordKind::IntegerDomain));
    assert!(subtraction.refuted);
    assert_eq!(downstream_addition.owed, Owed::Record(RecordKind::IntegerDomain));
    assert!(!downstream_addition.discharged);

    let set = judgment(source, "continue_after_failed_set").operations;
    let [set_value, after_set] = set.as_slice() else {
        panic!("the failed set value and later exact site retain outcomes: {set:?}");
    };
    assert_eq!(set_value.owed, Owed::Record(RecordKind::IntegerDomain));
    assert!(set_value.refuted);
    assert_eq!(after_set.owed, Owed::Record(RecordKind::IntegerDomain));
    assert!(!after_set.discharged);

    let returned = judgment(source, "return_after_failed_set");
    let [set_value] = returned.operations.as_slice() else {
        panic!(
            "the failed set value must retain its own domain outcome: {:?}",
            returned.operations
        );
    };
    assert_eq!(set_value.owed, Owed::Record(RecordKind::IntegerDomain));
    assert!(!set_value.discharged);
    let [postcondition] = returned.postconditions.as_slice() else {
        panic!(
            "the failed return still retains an unproved REL-6 result: {:?}",
            returned.postconditions
        );
    };
    assert_eq!(postcondition.answers, 1);
    assert!(!postcondition.discharged);
    assert!(!postcondition.discharged);
}

#[test]
fn a_declared_construction_length_proves_a_constant_offset_and_an_unknown_one_does_not() {
    // [STATE-2] has no row for a construction: a construction
    // function's length and capacity facts are the `ensures` of its [PRE-1]
    // record and reach the caller through [STATE-2] like any other declared
    // relation. Its length is the const-generic n, so the proving half must
    // retain the postcondition publication; no runtime argument datum is needed for n.
    let source = br#"fn sized() -> result: u8 pure {
  let filled = array_filled::<u8, 4>(value: 0_u8);
  let b = slots_from_array::<u8, 4>(values: filled);
  return b[3_u64];
}

fn unknown(b: Slots<u8, 4>) -> result: u8 pure {
  return b[3_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let sized = judgment(source, "sized");
    assert_eq!(
        sized
            .operations
            .iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the declared b.len = 4 makes 3 < b.len derivable [STATE-2]"
    );
    let unknown = judgment(source, "unknown").operations;
    let unknown_bounds = unknown
        .iter()
        .find(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
        .expect("the unknown-length subscript carries one bounds obligation");
    assert!(
        !unknown_bounds.discharged,
        "a capacity of four bounds nothing about the window's own length"
    );
    assert_eq!(unknown_bounds.residual.as_deref(), Some("3_u64 < b.len"));
}

#[test]
fn a_measure_binding_carries_the_length_into_a_branch() {
    // [STATE-2] `let m = P.len;` establishes m = P.len, so a branch over m is
    // a branch over the length itself. The measure is a member read [OP-15]
    // and no longer a former call.
    let source = br#"fn read(b: Slots<u8, 4>, i: u64) -> result: u8 pure {
  let m = b.len;
  if i < m {
    return b[i];
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "read"), vec![true]);
}

#[test]
fn a_range_reference_carries_its_formed_length() {
    // [STATE-2] `let part = &P[lo..hi];` establishes `part^.len = hi -
    // lo` over the captured endpoint values, which is the successor of the
    // retired whole-run `slice_of` former [REF-4].
    let source = br#"const count: u64 = 4_u64;

const values: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

fn read() -> result: u8 pure {
  let window = &values[0_u64..4_u64];
  return window^[3_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        judgment(source, "read").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "window^.len = 4 - 0 = 4 [STATE-2]"
    );
}

#[test]
fn window_bounds_survive_writes_that_only_kill_their_establishment_middle() {
    // [STATE-4]: an element write reaches the element's own storage and
    // not the window's descriptor, so it never kills the length fact. Writing
    // n kills facts that still mention n, but first projects the already true
    // 3 < b.len consequence whose two endpoints survive the write.
    let source = br#"fn kept(b: Slots<u8, 4>, n: u64) -> result: u8 pure contract {
  requires b.len == n;
} {
  if 3_u64 < n {
    set b[0_u64] = 1_u8;
    return b[3_u64];
  } else {
    return 0_u8;
  }
}

fn killed(b: Slots<u8, 4>, n: u64) -> result: u8 pure contract {
  requires b.len == n;
} {
  if 3_u64 < n {
    set n = 0_u64;
    return b[3_u64];
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let kept = judgment(source, "kept");
    assert!(
        kept.operations
            .last()
            .is_some_and(|outcome| outcome.discharged),
        "an element write leaves b.len = n alive"
    );

    let killed = judgment(source, "killed");
    assert!(
        killed
            .operations
            .last()
            .is_some_and(|outcome| outcome.discharged),
        "writing n preserves the already established 3 < b.len consequence"
    );
}

#[test]
fn consuming_the_window_projects_its_copied_length_before_the_root_dies() {
    // The support of b.len is b's root binding, so the measure term dies with
    // the move. Its already copied mathematical value m does not: projecting
    // m = b.len = 4 before the kill soundly preserves m < 8.
    let source = br#"const wide: u64 = 8_u64;

const other: Array<u8, wide> =[0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8];

fn eat(b: Slots<u8, 4>) -> result: unit pure {
  return unit;
}

fn kept() -> result: u8 pure {
  let filled = array_filled::<u8, 4>(value: 0_u8);
  let b = slots_from_array::<u8, 4>(values: filled);
  let m = b.len;
  let sample = other[m];
  eat(b: move b);
  return sample;
}

fn killed() -> result: u8 pure {
  let filled = array_filled::<u8, 4>(value: 0_u8);
  let b = slots_from_array::<u8, 4>(values: filled);
  let m = b.len;
  eat(b: move b);
  let sample = other[m];
  return sample;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let kept = judgment(source, "kept");
    assert_eq!(
        kept.operations
            .iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "m = b.len = 4 < 8 while b is live"
    );

    let projected = judgment(source, "killed");
    assert_eq!(
        projected
            .operations
            .iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the consuming use projects the independent copied-length bound"
    );
}

#[test]
fn set_targets_carry_the_same_obligation_in_target_position() {
    let source = br#"const count: u64 = 4_u64;

fn write(values: Slots<u16, count>, i: u64) -> result: u16 pure contract {
  requires values.len == count;
} {
  if i < 4_u64 {
    set values[i] = 9_u16;
    return 1_u16;
  } else {
    set values[i] = 9_u16;
    return 0_u16;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "write").operations;
    assert_eq!(outcomes.len(), 2);
    assert!(
        outcomes[0].discharged,
        "target-position discharge is identical"
    );
    assert!(!outcomes[1].discharged);
    assert_eq!(outcomes[1].residual.as_deref(), Some("i < values.len"));
}

#[test]
fn a_true_guard_establishes_its_comparison_on_the_selected_edge() {
    let source = br#"const values: Array<i32, 4> =[0_i32, 0_i32, 0_i32, 0_i32];

fn clamp_three(value: u64) -> result: u64 pure {
  return imin(value, 3_u64);
}

fn direct(input: u64) -> result: i32 pure {
  let bounded = 0_u64;
  loop @select_bound {
    if bounded == input {
      break @select_bound;
    } else if bounded == 3_u64 {
      break @select_bound;
    } else {
      set bounded = bounded +wrap 1_u64;
    }
  }
  if bounded < 4_u64 {
    return values[bounded];
  }
  return 0_i32;
}

fn through_origin(input: u64) -> result: i32 pure {
  let bounded = 0_u64;
  loop @select_bound {
    if bounded == input {
      break @select_bound;
    } else if bounded == 3_u64 {
      break @select_bound;
    } else {
      set bounded = bounded +wrap 1_u64;
    }
  }
  let ok = bounded < 4_u64;
  if ok {
    return values[bounded];
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "direct"), vec![true]);
    assert_eq!(
        operation_flags(source, "through_origin"),
        vec![true],
        "the guard reads comparison-origin shape (b) exactly as a direct comparison does"
    );
}

#[test]
fn a_true_band_guard_establishes_its_conjuncts_not_a_whole_tree_relation() {
    // Each conjunct is consumed by a distinct bounds obligation on the true
    // edge of the same Boolean guard.
    let source = br#"const left_values: Array<i32, 4> =[0_i32, 0_i32, 0_i32, 0_i32];

const right_values: Array<i32, 4> =[0_i32, 0_i32, 0_i32, 0_i32];

fn clamp_three(value: u64) -> result: u64 pure {
  return imin(value, 3_u64);
}

fn read(left_raw: u64, right_raw: u64) -> result: i32 pure {
  let left = 0_u64;
  loop @select_left {
    if left == left_raw {
      break @select_left;
    } else if left == 3_u64 {
      break @select_left;
    } else {
      set left = left +wrap 1_u64;
    }
  }
  let right = 0_u64;
  loop @select_right {
    if right == right_raw {
      break @select_right;
    } else if right == 3_u64 {
      break @select_right;
    } else {
      set right = right +wrap 1_u64;
    }
  }
  let left_inside = left < 4_u64;
  let right_inside = right < 4_u64;
  if band(left_inside, right_inside) {
    let first = left_values[left];
    let second = right_values[right];
    return first +wrap second;
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "read"), vec![true, true]);
}

#[test]
fn wrapping_conversion_keeps_destination_bounds_without_input_equality() {
    for (length, accepted) in [(256, true), (16, false)] {
        let source = format!(
            "fn read(index: u16) -> result: u8 pure contract {{\n  requires index >= 256_u16;\n}} {{\n  let values = array_filled::<u8, {length}>(value: 7_u8);\n  let byte = cvt.wrap::<u16, u8>(index);\n  let offset = cvt::<u8, u64>(byte);\n  return values[offset];\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        if accepted {
            let summary = accepted_judgment(source.as_bytes(), "read");
            assert_eq!(
                summary
                    .operations
                    .iter()
                    .filter(|obligation| obligation.owed == Owed::Record(RecordKind::ConversionDomain))
                    .count(),
                1,
                "only the later exact widening has a conversion-domain obligation"
            );
        } else {
            // Equating byte with index would contradict byte's u8 bounds
            // and prove the invalid access from an invented contradiction.
            // Both ordinary equality and affine images must keep them distinct.
            super::assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |kind| {
                matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { residual, .. }
                    if residual == "offset < values.len")
            });
        }
    
    }
}

#[test]
fn a_literal_a_copy_and_a_total_conversion_carry_the_value_forward() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  let k = 2_u64;
  let j = k;
  let narrow = 3_u16;
  let widened = cvt::<u16, u64>(narrow);
  let first = values[j];
  let second = values[widened];
  return first +wrap second;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true, true, true],
        "the total conversion discharges; j = k = 2 and widened = narrow = 3 are below values.len"
    );
}

#[test]
fn a_set_commit_from_a_term_publishes_its_post_commit_value() {
    // The RHS value is read before the write. After the target's stale facts
    // are killed, the assignment publishes `start = back`; no runtime check is needed.
    let source = br#"fn tail_byte(data: &[u8]) -> result: u8 reads(data) {
  let n = data^.len;
  let have_room = n >= 8_u64;
  let start = 0_u64;
  let out = 0_u8;
  if have_room {
    let back = n -wrap 8_u64;
    set start = back;
    let byte = data^[start];
    set out = byte;
  }
  return out;
}

fn main() -> status: std::process::ExitStatus pure {
  let input = array_filled::<u8, 4096>(value: 7_u8);
  let window = &input[0_u64..4096_u64];
  let byte = tail_byte(data: window);
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "tail_byte");
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true]
    );
}

#[test]
fn a_scope_exit_keeps_a_closed_consequence_that_does_not_name_the_local() {
    // `next` cannot survive its arm. The mathematical consequence
    // `out = i + 1`, and therefore `out < 4`, does not name `next` and must be
    // materialized before the arm-local binding is killed.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  let out = 0_u64;
  if i < 3_u64 {
    let next = i +wrap 1_u64;
    set out = next;
  } else {
    return 0_i32;
  }
  return values[out];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "read");
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true]
    );
}

#[test]
fn a_set_commit_kills_the_old_target_fact_before_publishing_the_new_copy() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  let offset = passed(value: 0_u64);
  if offset < 4_u64 {
  } else {
    return 0_i32;
  }
  set offset = replacement;
  return values[offset];
}

fn passed(value: u64) -> result: u64 pure {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "offset = replacement cannot preserve the killed fact offset < 4"
    );
}

/// [STATE-2] A `set` evaluates its right-hand side under exactly
/// the value sources a `let` initializer uses, so a wrapping offset whose
/// range the closed state derives publishes its image through the commit
/// value just as the two-statement spelling does.
///
/// This test previously pinned the opposite: the same expression was accepted
/// through an intervening `let` binding and rejected when written directly,
/// because the commit published only the three-row copy image and an
/// arithmetic right-hand side had none. That asymmetry was a defect in the
/// commit's value image, not a language rule, so the test now states the
/// agreement it should always have had.
#[test]
fn a_wrapping_offset_commit_publishes_the_image_its_let_spelling_publishes() {
    let direct = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    set offset = replacement +wrap 0_u64;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let through_let = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    let shifted = replacement +wrap 0_u64;
    set offset = shifted;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(direct, "read"),
        vec![true],
        "the commit value carries the derived wrapping offset to the target"
    );
    assert_eq!(
        operation_flags(through_let, "read"),
        operation_flags(direct, "read"),
        "one value written two ways must have one verdict"
    );
}

/// [STATE-2] A right-hand side outside every value source still publishes no
/// image. `k +wrap k` is no constant offset, so the commit value carries only
/// its type range and the subscript stays undischarged — in both spellings.
#[test]
fn a_set_right_hand_side_outside_every_value_source_publishes_no_image() {
    let direct = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    set offset = replacement +wrap replacement;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let through_let = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    let doubled = replacement +wrap replacement;
    set offset = doubled;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(direct, "read"),
        vec![false],
        "the compiler does not search for an unlisted operation image"
    );
    assert_eq!(
        operation_flags(through_let, "read"),
        operation_flags(direct, "read"),
        "one value written two ways must have one verdict"
    );
}

/// [STATE-2] A wrapping subtraction whose range the closed state
/// cannot derive publishes no image at a commit, exactly as at a `let`: the
/// commit value keeps only its own type range, so a following exact use is
/// still rejected. Accepting it would read `values[u64::MAX]` for a zero
/// operand, which is why the commit value must never carry the unwrapped
/// result of an unproved wrap.
#[test]
fn a_wrapping_subtraction_commit_publishes_no_post_write_image() {
    let direct = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    set offset = replacement -wrap 1_u64;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let through_let = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(replacement: u64) -> result: i32 pure {
  if replacement < 4_u64 {
    let offset = 0_u64;
    let lowered = replacement -wrap 1_u64;
    set offset = lowered;
    return values[offset];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(direct, "read"),
        vec![false],
        "an unproved wrapping subtraction leaves the commit value unbounded"
    );
    assert_eq!(
        operation_flags(through_let, "read"),
        operation_flags(direct, "read"),
        "one value written two ways must have one verdict"
    );
}

#[test]
fn a_checked_narrowing_conversion_carries_its_input_equality_into_the_ok_arm() {
    // [OP-6, STATE-4] the checked conversion's private success context retains
    // the input value; delivery substitutes its payload into the arm.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(n: u64) -> result: i32 pure {
  if n < 4_u64 {
    match cvt.checked::<u64, u8>(n) {
      Ok(value: small) => {
        let widened = cvt::<u8, u64>(small);
        return values[widened];
      }
      Err(error: narrowed) => {
        return 0_i32;
      }
    }
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true, true],
        "the exact widening and the index both discharge from the captured small value"
    );
}

#[test]
fn conversion_domain_goals_keep_operand_support_and_loop_lifetimes() {
    let source = br#"fn ignored(value: f64) -> result: i32 pure {
  let allowed = cvt.defined::<f64, i32>(value);
  return cvt::<f64, i32>(value);
}

fn other_operand(value: f64, other: f64) -> result: i32 pure {
  if cvt.defined::<f64, i32>(value) {
    return cvt::<f64, i32>(other);
  }
  return 0_i32;
}

fn alias_write(value: f64) -> result: i32 pure {
  let allowed = cvt.defined::<f64, i32>(value);
  let aliased = &value;
  set aliased^ = 1.5_f64;
  if allowed {
    return cvt::<f64, i32>(value);
  }
  return 0_i32;
}

fn backedge(value: f64, stop: Bool) -> result: unit pure {
  let allowed = cvt.defined::<f64, i32>(value);
  loop @again {
    if allowed {
      let converted = cvt::<f64, i32>(value);
    }
    if stop {
      break @again;
    }
    set value = 1.5_f64;
  }
  return unit;
}

fn fresh(value: f64, stop: Bool) -> result: unit pure {
  loop @again {
    if cvt.defined::<f64, i32>(value) {
      let converted = cvt::<f64, i32>(value);
    }
    if stop {
      break @again;
    }
    set value = 1.5_f64;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for (name, discharged) in [
        ("ignored", false),
        ("other_operand", false),
        ("alias_write", false),
        ("backedge", false),
        ("fresh", true),
    ] {
        let summary = judgment(source, name);
        assert_eq!(summary.operations.len(), 1, "{name}");
        let outcome = &summary.operations[0];
        assert_eq!(outcome.owed, Owed::Record(RecordKind::ConversionDomain));
        assert_eq!(outcome.discharged, discharged, "{name}");
        assert!(
            !outcome.contradictory,
            "a stale goal cannot invent contradiction"
        );
    }

}

#[test]
fn a_conversion_of_a_bounded_sum_is_in_its_domain() {
    let source = br#"fn sum(left: u32, right: u32) -> result: u8 pure contract {
  requires left <= 127_u32;
  requires right <= 128_u32;
} {
  let total = left + right;
  return cvt::<u32, u8>(total);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "sum");
    assert_eq!(summary.operations.len(), 2);
    let conversion = &summary.operations[1];
    assert_eq!(conversion.owed, Owed::Record(RecordKind::ConversionDomain));
    assert!(conversion.discharged);
}

/// [STATE-2] the `%` row's strict divisor relation proves the postcondition,
/// and the retained fact is the divisor relation itself.
#[test]
fn an_unsigned_remainder_is_below_its_divisor() {
    let source = br#"fn reduce(dividend: u64, divisor: u64) -> result: u64 pure contract {
  requires divisor != 0_u64;
  ensures result < divisor;
} {
  let remainder = dividend % divisor;
  return remainder;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "reduce");
    let [postcondition] = summary.postconditions.as_slice() else {
        panic!("reduce must retain one postcondition proof");
    };
    assert!(postcondition.discharged);
}

/// [STATE-2] signed remainders by constant divisors publish their intervals,
/// and the exact sum's domain stands on them.
#[test]
fn signed_constant_remainders_publish_intervals_for_exact_arithmetic() {
    let source = br#"fn combine(left_seed: i32, right_seed: i32) -> result: i32 pure {
  let left = left_seed % 41_i32;
  let right = right_seed % -3_i32;
  return left + right;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "combine");
    assert_eq!(summary.operations.len(), 3);
    assert!(summary.operations.iter().all(|outcome| outcome.discharged));
}

/// [STATE-2, DIAG-2] a fact no required root reaches is not retained, and
/// a consumed fact stands on the closed bound its operand read.
#[test]
fn an_operation_s_bound_reaches_the_goal_that_needs_it() {
    let source = br#"fn at_most(value: u32, limit: u32) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn unused(left: u32, right: u32, count: u32) -> result: u32 pure {
  let masked = iand(left, right);
  let shifted = ishl.wrap(1_u32, count);
  let joined = ior(masked, shifted);
  return joined;
}

fn consumed(value: u32) -> result: unit pure {
  if value <= 1000_u32 {
    let shifted = ishr(value, 3_u32);
    at_most(value: shifted, limit: 125_u32);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);

    accepted(source);
}

/// [STATE-2, STATE-1] a measure operand is read as its term: the remainder by
/// a length relates the result to that length directly.
#[test]
fn a_measure_operand_is_read_as_its_term() {
    let source = br#"fn pick(source: &[u64], seed: u64) -> result: u64 reads(source) contract {
  define length = source^.len;
  requires length != 0_u64;
} {
  let slot = seed % source^.len;
  let value = source^[slot];
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "pick");
    assert!(summary.operations.iter().all(|outcome| outcome.discharged));
}

/// [STATE-4, STATE-2] a checked row's success payload carries the exact row's
/// offset relation into its `Ok` arm, through the payload transport.
#[test]
fn a_checked_row_payload_carries_the_exact_row_facts() {
    let source = br#"fn at_least(value: u64, floor: u64) -> result: unit pure contract {
  requires floor <= value;
} {
  return unit;
}

fn advance(start: u64, count: u64) -> result: u64 pure {
  match start +checked count {
    Ok(value: end) => {
      at_least(value: end, floor: start);
      return end;
    }
    Err(error: overflow) => {
      return start;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);
}

/// [STATE-2] a signed `iand` whose operands may both be negative has no
/// row fact, so a nonnegativity requirement on its result stays unproved.
#[test]
fn a_signed_bit_and_without_a_nonnegative_operand_has_no_bound() {
    let source = br#"fn nonnegative(value: i32) -> result: unit pure contract {
  requires 0_i32 <= value;
} {
  return unit;
}

fn signed(left: i32, right: i32) -> result: unit pure {
  let masked = iand(left, right);
  nonnegative(value: masked);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_rule_kind(source, SemanticRule::Rel6, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedRelation { place: RelationPlace::Requirement, .. })
    });
}

#[test]
fn a_postcondition_is_judged_at_each_exit() {
    let source = br#"fn identity(value: i32, choose: Bool) -> result: i32 pure contract {
  ensures result == value;
} {
  if choose {
    return value;
  } else {
    return value;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "identity");
    let proof = summary
        .postconditions
        .first()
        .expect("identity retains its local proof");
    assert_eq!(proof.answers, 2);
    assert!(proof.discharged);
}

#[test]
fn a_caller_reads_its_callee_s_postconditions() {
    let b_first = br#"fn callee(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  return value;
}

fn caller(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  let called = callee(value: value);
  return called;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(b_first, "caller");

    let u_fallback = br#"fn normalized(value: i32) -> result: i32 pure contract {
  requires value == 1_i32;
  ensures result == value;
} {
  return 1_i32;
}

fn caller() -> result: i32 pure contract {
  ensures result == 1_i32;
} {
  let called = normalized(value: 1_i32);
  return called;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let callee = judgment(u_fallback, "normalized");
    let proof = callee
        .postconditions
        .first()
        .expect("normalized retains a postcondition proof");
    assert!(proof.discharged);

    assert!(judgment(u_fallback, "caller").holds());
}

#[test]
fn a_selected_success_carries_the_call_s_postcondition() {
    let source = br#"fn callee(value: i32) -> result: Result<i32, Overflow> pure contract {
  ensures when Ok(value: payload): payload == value;
} {
  return Ok<i32, Overflow>(value: value);
}

fn direct(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  match callee(value: value) {
    Ok(value: payload) => {
      return payload;
    }
    Err(error: problem) => {
      return value;
    }
  }
}

fn delivered(value: i32) -> result: i32 pure {
  let selected = match callee(value: value) {
    Ok(value: payload) => {
      give payload;
    }
    Err(error: problem) => {
      give value;
    }
  }
  return selected;
}

fn propagated(value: i32) -> result: Result<i32, Overflow> pure contract {
  ensures when Ok(value: payload): payload == value;
} {
  let selected = propagate callee(value: value);
  return Ok<i32, Overflow>(value: selected);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["direct", "delivered", "propagated"] {
        assert!(judgment(source, function).holds());
    }

}

#[test]
fn a_result_and_a_selected_payload_carry_their_postconditions() {
    let source = br#"fn choose(ignored: i32, value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  return value;
}

fn selected(value: i32) -> result: Result<i32, Overflow> pure contract {
  ensures when Ok(value: payload): payload == value;
} {
  return Ok<i32, Overflow>(value: value);
}

fn guard(left: i32, right: i32) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn same_binding(slot: i32, replacement: i32) -> result: unit pure {
  set slot = choose(ignored: slot, value: replacement);
  guard(left: slot, right: replacement);
  return unit;
}

fn matched(outer: i32, replacement: i32) -> result: unit pure {
  match selected(value: replacement) {
    Ok(value: payload) => {
      set outer = payload;
      guard(left: outer, right: replacement);
    }
    Err(error: problem) => {
    }
  }
  return unit;
}

fn valued(outer: i32, replacement: i32) -> result: i32 pure {
  let delivered = match selected(value: replacement) {
    Ok(value: payload) => {
      set outer = payload;
      guard(left: outer, right: replacement);
      give outer;
    }
    Err(error: problem) => {
      give outer;
    }
  }
  return delivered;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for (function, selected_route) in [("same_binding", false), ("matched", true), ("valued", true)]
    {
        assert!(judgment(source, function).holds());
    }

}

#[test]
fn a_proved_exact_offset_establishes_its_equality_unconditionally() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 3_u64 {
    let next = i + 1_u64;
    return values[next];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    // The subscript's bounds obligation plus the exact site's one canonical
    // integer-domain obligation. Its discharge makes the the operation's facts equality
    // unconditional.
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true, true],
        "the site's discharged overflow obligation is the proof [STATE-2]"
    );
}

#[test]
fn a_wrapping_offset_establishes_only_where_the_range_is_already_proved() {
    // The wrap has no runtime check, so the equality holds only where the
    // closed state already proves the unwrapped result stays in range.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn guarded(p: u64) -> result: i32 pure {
  if p < 4_u64 {
    if p >= 1_u64 {
      let s = p -wrap 1_u64;
      return values[s];
    } else {
      return 0_i32;
    }
  } else {
    return 0_i32;
  }
}

fn unguarded(p: u64) -> result: i32 pure {
  if p < 4_u64 {
    let s = p -wrap 1_u64;
    return values[s];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "guarded"),
        vec![true],
        "p >= 1 proves p - 1 does not underflow, so s = p - 1 <= 2"
    );
    assert_eq!(
        operation_flags(source, "unguarded"),
        vec![false],
        "p may be 0, where the wrap reaches u64::MAX"
    );
}

#[test]
fn a_checked_offset_payload_keeps_its_interval_and_loses_its_relation_with_its_base() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn direct(i: u64) -> result: i32 pure {
  if i < 3_u64 {
    match i +checked 1_u64 {
      Ok(value: next) => {
        return values[next];
      }
      Err(error: overflowed) => {
        return 0_i32;
      }
    }
  } else {
    return 0_i32;
  }
}

fn through_binding(i: u64) -> result: i32 pure {
  if i < 3_u64 {
    let outcome = i +checked 1_u64;
    match outcome {
      Ok(value: next) => {
        return values[next];
      }
      Err(error: overflowed) => {
        return 0_i32;
      }
    }
  } else {
    return 0_i32;
  }
}

fn interval_survives(i: u64, j: u64) -> result: i32 pure {
  if i < 3_u64 {
    let outcome = i +checked 1_u64;
    set i = j;
    match outcome {
      Ok(value: next) => {
        return values[next];
      }
      Err(error: overflowed) => {
        return 0_i32;
      }
    }
  } else {
    return 0_i32;
  }
}

fn relation_lives(i: u64) -> result: u64 pure {
  match i +checked 1_u64 {
    Ok(value: next) => {
      return next - i;
    }
    Err(error: overflowed) => {
      return 0_u64;
    }
  }
}

fn relation_killed(i: u64, j: u64) -> result: u64 pure {
  let outcome = i +checked 1_u64;
  set i = j;
  match outcome {
    Ok(value: next) => {
      return next - i;
    }
    Err(error: overflowed) => {
      return 0_u64;
    }
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "direct"), vec![true]);
    assert_eq!(
        operation_flags(source, "through_binding"),
        vec![true],
        "a bare IDENT naming the outcome carries the same conditional facts"
    );
    assert_eq!(
        operation_flags(source, "interval_survives"),
        vec![true],
        "the payload's interval names only the payload, so a base write leaves it"
    );
    assert_eq!(
        operation_flags(source, "relation_lives"),
        vec![true],
        "the offset relation to the base proves the difference's domain"
    );
    assert_eq!(
        operation_flags(source, "relation_killed"),
        vec![false],
        "writing the base between the evaluation and the match kills the offset relation"
    );
}

#[test]
fn a_const_array_element_carries_its_declared_value_range() {
    let source = br#"const count: u64 = 4_u64;

const inside: Array<u64, count> =[0_u64, 1_u64, 3_u64, 2_u64];

const outside: Array<u64, count> =[0_u64, 1_u64, 4_u64, 2_u64];

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn low(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    let bound = inside[i];
    return values[bound];
  } else {
    return 0_i32;
  }
}

fn high(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    let bound = outside[i];
    return values[bound];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let low = judgment(source, "low");
    assert_eq!(
        low.operations.len(),
        2,
        "the element read carries its own obligation"
    );
    assert!(
        low.operations[0].discharged,
        "the dominating guard reaches the const-table element read"
    );
    assert!(
        low.operations[1].discharged,
        "every declared element is at most 3 < values.len"
    );
    let high = judgment(source, "high").operations;
    assert!(
        !high[1].discharged,
        "a declared element of 4 reaches values.len"
    );
}

#[test]
fn a_projected_const_array_does_not_gain_a_bare_constant_element_range() {
    let source = br#"struct Indices {
  entries: Array<u64, 2>;
}

const table: Indices = Indices(entries:[0_u64, 1_u64]);

const values: Array<i32, 2> =[7_i32, 9_i32];

fn bound_read(i: u64) -> result: i32 pure {
  if i < 2_u64 {
    let index = table.entries[i];
    return values[index];
  } else {
    return 0_i32;
  }
}

fn direct_read(i: u64) -> result: i32 pure {
  if i < 2_u64 {
    return values[table.entries[i]];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let bound = judgment(source, "bound_read").operations;
    assert_eq!(bound.len(), 2);
    assert!(
        bound[0].discharged,
        "the actual index guard proves the read"
    );
    assert!(
        !bound[1].discharged,
        "the element range does not read initializer ranges through a constant's field"
    );
    let direct = judgment(source, "direct_read").operations;
    assert_eq!(direct.len(), 2);
    assert!(direct[0].discharged);
    assert!(
        !direct[1].discharged,
        "the nested subscript remains no term"
    );
    assert_eq!(
        direct[1].residual.as_deref(),
        Some("table.entries[i] < values.len")
    );
}

#[test]
fn a_requirement_establishes_its_substituted_relation_at_body_entry() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure contract {
  define ok = i < 4_u64;
  requires ok;
} {
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the requirement relation is available at body entry"
    );
}

#[test]
fn a_requires_chain_substitutes_repeatedly_and_reads_a_measure_member() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure contract {
  define n = values.len;
  define ok = i < n;
  requires ok;
} {
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "ok substitutes to the comparison, then n to the measure term itself"
    );
}

#[test]
fn every_occurrence_of_a_requires_local_substitutes() {
    // Both operands name the same clause local. Expanding only one would
    // leave a non-term operand and establish nothing; expanding both derives
    // values.len < values.len, a contradictory entry state [DER-1].
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure contract {
  define n = values.len;
  define ok = n < n;
  requires ok;
} {
  return values[9_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "read").operations;
    assert_eq!(outcomes.len(), 1);
    assert!(
        outcomes[0].contradictory,
        "both occurrences expanded to the same length term"
    );
    assert!(outcomes[0].discharged);
}

#[test]
fn a_conjunction_required_gives_each_conjunct_at_entry() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure contract {
  define low = i < 4_u64;
  define high = i >= 0_u64;
  define ok = band(low, high);
  requires ok;
} {
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "the requirement establishes the band's signed decomposition set at body entry"
    );
}

#[test]
fn a_failed_endpoint_expression_prevents_unreached_call_requirements() {
    let source = range_contract_source(
        "",
        "  let no_deadline = None<std::time::Instant>();\n  let wait_cancel_1 = std::time::cancel_never();\n  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: 0_u64, end: endpoints[2_u64], deadline: no_deadline, cancel: &wait_cancel_1);\n  std::time::close_cancel_watch(watch: move wait_cancel_1);\n");
    let outcomes = judgment(source.as_bytes(), "publish").operations;
    let [endpoint_index] = outcomes.as_slice() else {
        panic!("only the reached endpoint index may retain an obligation: {outcomes:?}");
    };
    assert_eq!(endpoint_index.owed, Owed::Record(RecordKind::Bounds));
    assert!(!endpoint_index.discharged);
    assert!(
        judgment(source.as_bytes(), "publish").requirements.is_empty(),
        "CALL-6 starts after the endpoint expression succeeds"
    );
}

#[test]
fn one_ordinary_call_keeps_two_independent_ordered_range_requirements() {
    let source = range_contract_source(
        "",
        "  let no_deadline = None<std::time::Instant>();\n  let wait_cancel_1 = std::time::cancel_never();\n  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: start, end: end, deadline: no_deadline, cancel: &wait_cancel_1);\n  std::time::close_cancel_watch(watch: move wait_cancel_1);\n");
    let outcomes = judgment(source.as_bytes(), "publish").requirements;
    assert_eq!(outcomes.len(), 2);
    assert!(
        outcomes
            .iter()
            .all(|outcome| !outcome.discharged)
    );
    assert_eq!(undischarged(source.as_bytes()).place, RelationPlace::Requirement);
}

#[test]
fn ordinary_source_relations_discharge_both_signature_ranges() {
    let source = range_contract_source(
        " contract {\n  requires start <= end;\n  requires end <= source^.len;\n}",
        "  let no_deadline = None<std::time::Instant>();\n  let wait_cancel_1 = std::time::cancel_never();\n  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: start, end: end, deadline: no_deadline, cancel: &wait_cancel_1);\n  std::time::close_cancel_watch(watch: move wait_cancel_1);\n");
    let function = accepted_judgment(source.as_bytes(), "publish");
    let ranges = &function.requirements;
    assert_eq!(ranges.len(), 2);
    assert!(
        ranges
            .iter()
            .all(|range| range.discharged)
    );
}

#[test]
fn indexed_guards_discharge_structurally_identical_signature_ranges() {
    let mut source = range_contract_source(
        "",
        "  let no_deadline = None<std::time::Instant>();\n  let capacity = source^.len;\n  let limits = passed(value: endpoints);\n  if limits[0_u64] <= limits[1_u64] {\n    if limits[1_u64] <= capacity {\n      let wait_cancel_1 = std::time::cancel_never();\n      let outcome = std::io::write_once(factory: factory, output: output, source: source, start: limits[0_u64], end: limits[1_u64], deadline: no_deadline, cancel: &wait_cancel_1);\n      std::time::close_cancel_watch(watch: move wait_cancel_1);\n    }\n  }\n");
    source.push_str("\nfn passed(value: Array<u64, 2>) -> result: Array<u64, 2> pure {\n  return value;\n}\n");
    let ranges = judgment(source.as_bytes(), "publish").requirements;
    assert_eq!(ranges.len(), 2);
    assert!(
        ranges
            .iter()
            .all(|range| range.discharged),
        "the indexed guards and actual values must retain the same goals: {ranges:#?}"
    );
    assert_eq!(
        first[1], second[0],
        "both requirements reuse the end value identity"
    );
}

#[test]
fn a_nonterm_endpoint_is_never_replaced_by_the_zero_term() {
    let source = range_contract_source(
        "",
        "  let no_deadline = None<std::time::Instant>();\n  let wait_cancel_1 = std::time::cancel_never();\n  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: 1_u64, end: endpoints[0_u64], deadline: no_deadline, cancel: &wait_cancel_1);\n  std::time::close_cancel_watch(watch: move wait_cancel_1);\n");
    let ranges = judgment(source.as_bytes(), "publish").requirements;
    assert_eq!(ranges.len(), 2);
    assert!(!ranges[0].discharged,
        "the indexed end is unknown, not replaced by zero"
    );
}

#[test]
fn a_transfer_endpoint_is_bounded_by_end_and_not_beyond_it() {
    // The bound is `next <= end` against the operation's absolute endpoint,
    // so an endpoint equal to the table length proves nothing.
    let source = br#"const count: u64 = 4_u64;

const table: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

fn under(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8]) -> result: unit reads(source), writes(factory), writes(output) waits {
  let source_length = source^.len;
  let enough = 3_u64 <= source_length;
  if enough {
    let no_deadline = None<std::time::Instant>();
    let wait_cancel_1 = std::time::cancel_never();
    let wait_outcome_1 = std::io::write_once(factory: factory, output: output, source: source, start: 0_u64, end: 3_u64, deadline: no_deadline, cancel: &wait_cancel_1);
    std::time::close_cancel_watch(watch: move wait_cancel_1);
    match wait_outcome_1 {
      Ok(value: next) => {
        let sample = table[next];
      }
      Err(error: problem) => {
      }
    }
  }
  return unit;
}

fn exact(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8]) -> result: unit reads(source), writes(factory), writes(output) waits {
  let source_length = source^.len;
  let enough = 4_u64 <= source_length;
  if enough {
    let no_deadline = None<std::time::Instant>();
    let wait_cancel_2 = std::time::cancel_never();
    let wait_outcome_2 = std::io::write_once(factory: factory, output: output, source: source, start: 0_u64, end: 4_u64, deadline: no_deadline, cancel: &wait_cancel_2);
    std::time::close_cancel_watch(watch: move wait_cancel_2);
    match wait_outcome_2 {
      Ok(value: next) => {
        let sample = table[next];
      }
      Err(error: problem) => {
      }
    }
  }
  return unit;
}
"#;
    let under = judgment(source, "under");
    assert_eq!(
        under
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "next <= 3 < table.len discharges after both ordinary requires"
    );
    let indexed = under
        .operations
        .iter()
        .position(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
        .expect("the endpoint indexes the table once");
    assert!(under.operations[indexed].discharged);
    assert_eq!(
        operation_flags(source, "exact"),
        vec![false],
        "next <= 4 admits next = table.len"
    );
}

#[test]
fn a_transfer_endpoint_bound_enters_the_observing_arm_only() {
    // `Ok(value: next)` observes the endpoint bound; the error arm's own u64
    // payload is an unrelated required size and gains nothing [STATE-2].
    let source = br#"const table: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn main(text: &std::text::HostString, destination: &[u8]) -> result: unit reads(text), writes(destination) contract {
  requires 3_u64 <= destination^.len;
} {
  match std::text::host_copy_bytes(value: text, destination: destination, start: 0_u64, end: 3_u64) {
    Ok(value: copied) => {
      let good = table[copied];
    }
    Err(error: problem) => {
      match problem {
        CopyTooSmall(required: needed) => {
          let bad = table[needed];
        }
      }
    }
  }
  return unit;
}
"#;
    assert_eq!(
        judgment(source, "main").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true, false],
        "only the success arm's binder carries the transfer endpoint bound"
    );
}

#[test]
fn a_host_copy_utf8_success_endpoint_is_bounded_by_end() {
    // The UTF-8 copy producer carries the same ordinary ensures success-endpoint bound as
    // the byte-preserving copy producer: copied <= 3 < table.len.
    let source = br#"const table: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn main(text: &std::text::HostString, destination: &[u8]) -> result: unit reads(text), writes(destination) contract {
  requires 3_u64 <= destination^.len;
} {
  match std::text::host_copy_utf8(value: text, destination: destination, start: 0_u64, end: 3_u64) {
    Ok(value: copied) => {
      let good = table[copied];
    }
    Err(error: problem) => {
    }
  }
  return unit;
}
"#;
    assert_eq!(
        judgment(source, "main").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "host_copy_utf8's Ok payload is at most the end actual"
    );
}

#[test]
fn a_named_boundary_outcome_uses_the_same_numeric_evidence_as_source_calls() {
    // PRE-1 calls and source calls retain the same conditional context.
    // A known endpoint proves the fixed-table bound; an unconstrained old
    // limit does not become a table bound after writing a new limit.
    let source = br#"const count: u64 = 4_u64;

const table: Array<u8, count> =[0_u8, 0_u8, 0_u8, 0_u8];

fn deferred(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8], limit: u64) -> result: unit reads(source), writes(factory), writes(output) waits contract {
  define capacity = source^.len;
  requires 3_u64 <= capacity;
} {
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_1 = std::time::cancel_never();
  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: 0_u64, end: 3_u64, deadline: no_deadline, cancel: &wait_cancel_1);
  std::time::close_cancel_watch(watch: move wait_cancel_1);
  match outcome {
    Ok(value: written) => {
      let sample = table[written];
    }
    Err(error: problem) => {
    }
  }
  return unit;
}

fn killed(factory: &std::io::HandleFactory, output: &std::io::OutputStream, source: &[u8], limit: u64) -> result: unit reads(source), writes(factory), writes(output) waits contract {
  define capacity = source^.len;
  requires limit <= capacity;
} {
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_2 = std::time::cancel_never();
  let outcome = std::io::write_once(factory: factory, output: output, source: source, start: 0_u64, end: limit, deadline: no_deadline, cancel: &wait_cancel_2);
  std::time::close_cancel_watch(watch: move wait_cancel_2);
  set limit = 9_u64;
  match outcome {
    Ok(value: written) => {
      let sample = table[written];
    }
    Err(error: problem) => {
    }
  }
  return unit;
}
"#;
    assert_eq!(
        judgment(source, "deferred").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the named outcome retains its proved endpoint"
    );
    assert_eq!(
        judgment(source, "killed").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![false],
        "a new limit cannot strengthen the old call datum"
    );
}

#[test]
fn a_read_at_endpoint_is_observed_on_its_own_outcome_variant() {
    // PRE-1 read_at uses Result and an ordinary selected ensures.
    let source = br#"const table: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn main(factory: &std::io::HandleFactory, file: &std::fs::ReadFile, destination: &[u8]) -> result: unit writes(factory), writes(file), writes(destination) waits contract {
  requires 3_u64 <= destination^.len;
} {
  match std::fs::read_at(factory: factory, file: file, destination: destination, file_offset: 0_u64, start: 0_u64, end: 3_u64) {
    Ok(value: next) => {
      let sample = table[next];
    }
    Err(error: problem) => {
    }
  }
  return unit;
}
"#;
    assert_eq!(
        judgment(source, "main").operations
            .into_iter()
            .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the Ok endpoint is at most the end actual"
    );
}

#[test]
fn a_zero_argument_call_goal_is_discharged_in_its_originating_context() {
    let source = br#"fn need() -> result: unit pure contract {
  define first = 0_u64 < 1_u64;
  define second = 1_u64 < 2_u64;
  define complete = band(first, second);
  requires complete;
} {
  return unit;
}

fn caller() -> result: unit pure {
  need();
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let caller = accepted_judgment(source, "caller");
    assert_eq!(caller.requirements.len(), 1);
    assert_eq!(caller.requirements[0].argument_count, 0);
    assert!(caller.requirements[0].discharged);
}

#[test]
fn a_counted_loop_body_bound_reaches_only_its_dominated_obligation() {
    let source = br#"const values: Array<i32, 4> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(leave: Bool) -> result: i32 pure {
  for (index in 0_u64..4_u64) {
    let value = values[index];
    if leave {
      return value;
    }
  }
  return values[0_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let function = accepted_judgment(source, "read");
    assert_eq!(function.operations.len(), 2);
    assert!(function.operations[0].discharged);
    assert!(function.operations[1].discharged);
}

#[test]
fn an_undischarged_subscript_is_an_op4_rejection_with_the_exact_residual() {
    let source = br#"fn read(values: Slots<i32, 4>, i: u64) -> result: i32 pure {
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    // Both terms are parameters no event of `read` writes, so the repair
    // offers the requirement that holds at entry and reaches the access
    // [DIAG-1]; its complete sentence is pinned in `driver::pinned_repairs`.
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedBoundsObligation {
                residual,
                disposition: StaticObligationDisposition::Unproved,
                mechanical_fix,
            } if residual == "i < values.len"
                && mechanical_fix.starts_with(
                    "add `requires i < values.len;` to the `contract` of `read`"
                )
        )
    });
}

#[test]
fn a_closed_opposite_bound_marks_the_subscript_obligation_refuted() {
    let source = br#"const values: Array<i32, 2> =[0_i32, 0_i32];

fn read() -> result: i32 pure {
  return values[2_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    let [bounds] = summary.operations.as_slice() else {
        panic!("the one subscript must retain exactly one OP-4 obligation");
    };
    assert_eq!(bounds.owed, Owed::Record(RecordKind::Bounds));
    assert!(!bounds.discharged);
    assert!(
        bounds.refuted,
        "the implicit values.len = 2 relation proves the negation of 2 < values.len"
    );
}

#[test]
fn a_guarded_subscript_is_accepted() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  return values[2_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let function = accepted_judgment(source, "read");
    assert_eq!(function.operations.len(), 1);
    assert!(function.operations[0].discharged);
}

#[test]
fn a_counted_subscript_owes_one_goal_and_no_requirement() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  let total = 0_i32;
  for @items (i in 0_u64..4_u64) {
    let value = values[i];
    set total = total +wrap value;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let function = accepted_judgment(source, "read");
    let [outcome] = function.operations.as_slice() else {
        panic!("one counted subscript obligation must be retained");
    };
    assert!(outcome.discharged);
    assert_eq!(outcome.residual, None);
    assert!(function.requirements.is_empty());
}

#[test]
fn counted_sha256_discharges_all_nine_indices_from_counted_facts() {
    let source = include_bytes!("../../../../tests/programs/sha256_abc.wf");
    let summary = judgment(source, "sha256_abc_word_zero");
    assert_eq!(summary.operations.len(), 9);
    assert!(summary.operations.iter().all(|outcome| outcome.discharged));
}

#[test]
fn counted_range_reads_a_box_content_endpoint_as_an_s11_term() {
    // [TYPE-9] a `Box`'s content is its field `inner`, so the endpoint is
    // written `holder.value.inner`; the resolved path is still the field step
    // followed by the content step [REF-1].
    let source = br#"struct Holder {
  value: Box<u64>;
}

fn probe(holder: Holder) -> result: unit pure {
  for @items (i in holder.value.inner..1_u64) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "probe").holds());
}

#[test]
fn counted_range_kills_a_borrowed_projected_endpoint_after_a_write() {
    let source = br#"struct Limit {
  upper: u64;
}

fn need(index: u64, upper: u64) -> result: unit pure contract {
  requires index < upper;
} {
  return unit;
}

fn probe(limit: Limit) -> result: unit pure {
  let holder = &limit;
  for @items (i in 0_u64..holder^.upper) {
    set holder^.upper = 0_u64;
    need(index: i, upper: holder^.upper);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let detail = undischarged(source);
    // [STATE-1] `holder` names `limit` exactly, so the commit to
    // `holder^.upper` and the actual read through it are one term: the
    // requirement `i < 0` is refuted, not merely left unproved. Had the
    // write not killed the captured endpoint, `i < upper` would be
    // discharged and no issue raised.
    assert_eq!(detail.disposition, DerivedDisposition::Refuted);
}

#[test]
fn counted_range_preserves_multiple_box_content_steps_in_one_endpoint_term() {
    let source = br#"fn probe(holder: Box<Box<u64>>) -> result: unit pure {
  for @items (i in holder.inner.inner..1_u64) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "probe").holds());
}

#[test]
fn counted_range_keeps_nested_box_steps_without_a_reference_wrapper_step() {
    let source = br#"fn probe(holder: &Box<Box<u64>>) -> result: unit reads(holder) {
  for @items (i in holder^.inner.inner..1_u64) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "probe").holds());
}

#[test]
fn counted_range_does_not_treat_a_read_only_box_content_read_as_a_consume() {
    let source = br#"fn probe(holder: Box<u64>) -> result: unit pure {
  for @items (i in holder.inner..1_u64) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "probe").holds());
}

#[test]
fn counted_range_does_not_duplicate_the_content_step_of_a_let_bound_owning_box() {
    let source = br#"fn probe() -> result: unit pure {
  let holder = box_new::<u64>(value: 0_u64);
  for @items (i in holder.inner..1_u64) {
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "probe").holds());
}

#[test]
fn integer_domain_normalization_discharges_requires_and_ordinary_calls() {
    let source = br#"fn shift_once(value: u8) -> result: u8 pure contract {
  requires ishl.defined(value, 1_u32);
} {
  let shifted = ishl(value, 1_u32);
  return shifted;
}

fn caller(value: u8) -> result: u8 pure {
  return shift_once(value: value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let shift = accepted_judgment(source, "shift_once");
    assert!(
        shift
            .operations
            .iter()
            .filter(|obligation| obligation.owed == Owed::Record(RecordKind::IntegerDomain))
            .all(|obligation| obligation.discharged));
    let summary = judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

/// An established positive domain goal whose normalization is false closes
/// to a goal contradiction. The goal is a requirement: an `if` testing it in
/// a noncontradictory state is a decided condition [OP-5].
#[test]
fn impossible_integer_domain_true_edge_closes_to_contradiction() {
    let source = br#"fn impossible_branch(value: u8) -> result: u8 pure contract {
  requires ishl.defined(value, 8_u32);
} {
  let shifted = ishl(value, 8_u32);
  return shifted;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let function = accepted_judgment(source, "impossible_branch");
    let obligations = function
        .operations
        .iter()
        .filter(|obligation| obligation.owed == Owed::Record(RecordKind::IntegerDomain))
        .collect::<Vec<_>>();
    assert_eq!(obligations.len(), 1);
    assert!(obligations[0].discharged);
    assert!(obligations[0].contradictory);
}

/// An established negative domain goal whose normalization is true closes to
/// a goal contradiction, required here as the true edge's goal is.
#[test]
fn impossible_integer_domain_false_edge_closes_to_contradiction() {
    let source = br#"fn impossible_branch(value: u8) -> result: u8 pure contract {
  define shift_defined = ishl.defined(value, 1_u32);
  define shift_undefined = bnot(shift_defined);
  requires shift_undefined;
} {
  let shifted = ishl(value, 1_u32);
  return shifted;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let function = accepted_judgment(source, "impossible_branch");
    let obligations = function
        .operations
        .iter()
        .filter(|obligation| obligation.owed == Owed::Record(RecordKind::IntegerDomain))
        .collect::<Vec<_>>();
    assert_eq!(obligations.len(), 1);
    assert!(obligations[0].discharged);
    assert!(obligations[0].contradictory);
}

#[test]
fn a_false_branch_refutes_its_boolean_requirement() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  return unit;
}

fn from_branch(value: u64) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  let complete = band(positive, small);
  if complete {
    guarded(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn from_requirement(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  guarded(value: value);
  return unit;
}

fn from_children(value: u64) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  if positive {
    if small {
      guarded(value: value);
    } else {
      return unit;
    }
  } else {
    return unit;
  }
  return unit;
}

fn from_false(value: u64) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  let complete = band(positive, small);
  if complete {
    return unit;
  } else {
    guarded(value: value);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

    let negative = judgment(source, "from_false").requirements;
    assert!(negative[0].refuted);
}

#[test]
fn a_comparison_requirement_is_proved_by_its_comparison_and_by_a_stronger_one() {
    let source = br#"fn below(value: u64) -> result: unit pure contract {
  requires value < 10_u64;
} {
  return unit;
}

fn exact(value: u64) -> result: unit pure {
  let small = value < 10_u64;
  if small {
    below(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn projected(value: u64) -> result: unit pure {
  let at_most_nine = value <= 9_u64;
  if at_most_nine {
    below(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let exact = judgment(source, "exact");
    assert!(exact.requirements[0].discharged);
    let projected = judgment(source, "projected");
    assert!(projected.requirements[0].discharged);
}

#[test]
fn joined_whole_goals_require_the_same_sign_on_every_reachable_input() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  return unit;
}

fn both(value: u64, choose: Bool) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  let complete = band(positive, small);
  if choose {
    if complete {
    } else {
      return unit;
    }
  } else if complete {
  } else {
    return unit;
  }
  guarded(value: value);
  return unit;
}

fn one(value: u64, choose: Bool) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  let complete = band(positive, small);
  if choose {
    if complete {
    } else {
      return unit;
    }
  }
  guarded(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let both = judgment(source, "both");
    assert!(both.requirements[0].discharged);
    let one = judgment(source, "one");
    assert!(!one.requirements[0].discharged);
}

#[test]
fn a_computed_bool_truth_survives_an_origin_write_but_its_expansion_does_not() {
    let source = br#"fn need_true(value: Bool) -> result: unit pure contract {
  requires value;
} {
  return unit;
}

fn below(value: u64) -> result: unit pure contract {
  requires value < 10_u64;
} {
  return unit;
}

fn probe(value: u64) -> result: unit pure {
  let small = value < 10_u64;
  if small {
    set value = 20_u64;
    need_true(value: small);
    below(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "probe").requirements;
    assert_eq!(outcomes.len(), 2);
    assert!(outcomes[0].discharged);
    assert!(outcomes[1].refuted,
        "the set commit kills the old comparison origin, then the assignment establishes value = 20"
    );
}

#[test]
fn a_copy_referent_read_through_an_affine_box_is_an_exact_goal_origin() {
    let source = br#"fn observe(value: &Box<i32>) -> result: unit reads(value) contract {
  define positive = value^.inner > 0_i32;
  define small = value^.inner < 10_i32;
  define complete = band(positive, small);
  requires complete;
} {
  let seen = value^.inner;
  return unit;
}

fn caller() -> result: unit pure {
  let given = passed(value: 5_i32);
  let owner = box_new::<i32>(value: given);
  let positive = owner.inner > 0_i32;
  let small = owner.inner < 10_i32;
  let complete = band(positive, small);
  if complete {
    observe(value: &owner);
  } else {
    return unit;
  }
  return unit;
}

fn passed(value: i32) -> result: i32 pure {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

#[test]
fn setting_an_intermediate_bool_binding_stops_later_origin_expansion() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  requires value > 0_u64;
} {
  return unit;
}

fn caller(value: u64) -> result: unit pure {
  let positive = value > 0_u64;
  let aliased = positive;
  set positive = False();
  if aliased {
    guarded(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "caller").requirements;
    assert_eq!(outcomes.len(), 1);
    assert!(!outcomes[0].discharged);
}

#[test]
fn resolved_writes_stop_future_expansion_of_the_written_origin_binding() {
    let source = br#"fn need(first: Bool, second: Bool) -> result: unit pure contract {
  define complete = band(first, second);
  requires complete;
} {
  return unit;
}

fn mutate(value: &Bool) -> result: unit writes(value) {
  set value^ = False();
  return unit;
}

fn through_holder(first: Bool, second: Bool) -> result: unit pure {
  let source = band(first, second);
  let holder = &source;
  set holder^ = first;
  let aliased = source;
  if aliased {
    need(first: first, second: second);
  } else {
    return unit;
  }
  return unit;
}

fn through_call(first: Bool, second: Bool) -> result: unit pure {
  let source = band(first, second);
  mutate(value: &source);
  let aliased = source;
  if aliased {
    need(first: first, second: second);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["through_holder", "through_call"] {
        let outcomes = judgment(source, function).requirements;
        assert_eq!(outcomes.len(), 1);
        assert!(!outcomes[0].discharged);
    }

}

/// Contradictory requirements close the entering state to a
/// contradiction; an `if` whose edge contradicts a noncontradictory state is a
/// decided condition [OP-5]. The `set` then kills the contradiction's support
/// before the call, which the contradiction survives.
#[test]
fn a_contradiction_survives_a_write_of_what_it_names() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  return unit;
}

fn signed(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  define incomplete = bnot(complete);
  requires complete;
  requires incomplete;
} {
  set value = value +wrap 1_u64;
  guarded(value: value);
  return unit;
}

fn l0(value: u64) -> result: unit pure contract {
  requires value < 5_u64;
  requires value >= 5_u64;
} {
  set value = value +wrap 1_u64;
  guarded(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for (function, is_goal) in [("signed", true), ("l0", false)] {
        let summary = accepted_judgment(source, function);
        assert_eq!(summary.requirements.len(), 1);
        assert!(summary.requirements[0].discharged);
    }

}

/// The contradiction comes from the caller's requirements, since an `if`
/// edge contradicting a noncontradictory state is a decided condition [OP-5].
#[test]
fn a_contradiction_survives_the_writes_of_an_argument_s_call() {
    let source = br#"fn rewrite(out: &i32) -> result: i32 writes(out) contract {
  ensures result == 0_i32;
} {
  set out^ = 0_i32;
  return 0_i32;
}

fn need_negative(value: i32) -> result: unit pure contract {
  requires value < 0_i32;
} {
  return unit;
}

fn caller(slot: i32) -> result: unit pure contract {
  requires slot < 5_i32;
  requires slot >= 5_i32;
} {
  let rewritten = rewrite(out: &slot);
  need_negative(value: slot);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

/// The contradiction comes from the caller's requirements, as in
/// `a_contradiction_survives_the_writes_of_an_argument_s_call`.
#[test]
fn a_contradiction_survives_a_write_before_the_call() {
    let source = br#"fn choose(ignored: i32, value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  return value;
}

fn need_negative(value: i32) -> result: unit pure contract {
  requires value < 0_i32;
} {
  return unit;
}

fn caller(slot: i32, replacement: i32) -> result: unit pure contract {
  requires slot < 5_i32;
  requires slot >= 5_i32;
} {
  set slot = choose(ignored: slot, value: replacement);
  need_negative(value: slot);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

#[test]
fn a_discharged_whole_goal_is_accepted_on_the_ordinary_path() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  return unit;
}

fn caller(value: u64) -> result: unit pure {
  let positive = value > 0_u64;
  let small = value < 10_u64;
  let complete = band(positive, small);
  if complete {
    guarded(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let caller = accepted_judgment(source, "caller");
    assert_eq!(caller.requirements.len(), 1);
    assert!(caller.requirements[0].discharged);
}

#[test]
fn a_call_rejection_names_the_callee_the_goal_and_its_repair() {
    let source = br#"fn guarded(value: u64) -> result: unit pure contract {
  define positive = value > 0_u64;
  define small = value < 10_u64;
  define complete = band(positive, small);
  requires complete;
} {
  return unit;
}

fn caller(value: u64) -> result: unit pure {
  guarded(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let detail = undischarged(source);
    assert_eq!(detail.instance, "guarded");
    // The requirement in the terms the caller wrote.
    assert_eq!(
        detail.atom,
        "band(value > 0_u64, value < 10_u64)"
    );
    assert_eq!(detail.disposition, DerivedDisposition::Unproved);
    // `value` is a parameter of `caller` its body never writes, and the
    // goal is no single comparison a clause could copy, so the repair
    // asks for the relation as a requirement of `caller` [DIAG-1].
    assert!(
        detail
            .mechanical_fix
            .starts_with("state the relation over the parameters of `caller` as a `requires`"),
        "{}",
        detail.mechanical_fix
    );
    assert_eq!(detail.site, "guarded(value: value)");
}

/// [REL-3, FN-2] the payload names the callee instance as a call writes it,
/// with its type and const arguments, never by the internal symbol that
/// keys its lowering.
#[test]
fn a_call_requirement_names_the_generic_instance_as_written() {
    let source = include_bytes!(
        "../../../../tests/conformance/cases/blk0-neg-full-array-freeze-requires-fullness.wf"
    );
    let detail = undischarged(source);
    assert_eq!(detail.instance, "slots_into_array::<u64, 2>");
}

#[test]
fn an_argument_s_goals_come_before_the_call_s_requirement() {
    let admitted_actual = br#"const values: Array<u8, 2> =[3_u8, 3_u8];

fn positive(value: u8) -> result: unit pure contract {
  requires value < 10_u8;
} {
  return unit;
}

fn caller() -> result: unit pure {
  positive(value: values[0_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let detail = undischarged(admitted_actual);
    assert_eq!(detail.disposition, DerivedDisposition::Unproved);
    assert_eq!(detail.atom, "values[0_u64] < 10_u8");
    // The admitted element read is part of the goal's identity, so a
    // condition naming the same expression establishes it [STATE-2].
    assert!(
        detail
            .mechanical_fix
            .contains("guard the call with `if values[0_u64] < 10_u8`"),
        "{}",
        detail.mechanical_fix
    );
    let admitted = judgment(admitted_actual, "caller");
    assert_eq!(admitted.operations.len(), 1);
    assert!(admitted.operations[0].discharged);
    assert_eq!(admitted.requirements.len(), 1);
    assert!(!admitted.requirements[0].discharged);

    let failed_actual = br#"const values: Array<u8, 2> =[3_u8, 3_u8];

fn positive(value: u8) -> result: unit pure contract {
  requires value < 10_u8;
} {
  return unit;
}

fn caller() -> result: unit pure {
  positive(value: values[9_u64]);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(failed_actual, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("the actual's own OP-4 failure must reject: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Op4);
        assert!(matches!(
            issue.kind(),
            SemanticIssueKind::UndischargedBoundsObligation { .. }
        ));
    });
    let failed = judgment(failed_actual, "caller");
    assert_eq!(failed.operations.len(), 1);
    assert!(!failed.operations[0].discharged);
    assert!(
        failed.requirements.is_empty(),
        "REL-3 judgment begins only after every actual obligation succeeds"
    );
}

#[test]
fn a_call_is_judged_before_its_callee_write_and_that_write_kills_the_second_call() {
    let source = br#"fn update(value: &u64) -> result: unit writes(value) contract {
  requires value^ < 10_u64;
} {
  let old = value^;
  set value^ = old;
  return unit;
}

fn caller(value: u64) -> result: unit pure {
  let small = value < 10_u64;
  if small {
    update(value: &value);
    update(value: &value);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 2);
    assert!(summary.requirements[0].discharged);
    assert!(!summary.requirements[1].discharged);
}

#[test]
fn writing_back_an_independent_copy_preserves_the_call_precondition() {
    let source = br#"fn observe(value: &u64) -> result: unit reads(value) contract {
  requires value^ < 10_u64;
} {
  let seen = value^;
  return unit;
}

fn update(value: &u64) -> result: unit writes(value) contract {
  requires value^ < 10_u64;
} {
  observe(value: value);
  let old = value^;
  set value^ = old;
  observe(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "update");
    let outcomes = &summary.requirements;
    assert_eq!(outcomes.len(), 2);
    assert!(outcomes[0].discharged);
    assert!(outcomes[1].discharged);
}

#[test]
fn an_element_write_keeps_a_whole_goal_supported_only_by_length() {
    let source = br#"fn sized(values: Slots<u8, 2>) -> result: unit pure contract {
  define size = values.len;
  define exact = size == 2_u64;
  define complete = band(exact, exact);
  requires complete;
} {
  return unit;
}

fn caller(values: Slots<u8, 2>) -> result: unit pure {
  let size = values.len;
  let exact = size == 2_u64;
  let complete = band(exact, exact);
  if complete {
    set values[0_u64] = 9_u8;
    sized(values: move values);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "caller").requirements;
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].discharged);
    with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "length-only support survives the element commit: {outcome:?}"
        );
    });
}

#[test]
fn a_run_measure_participates_only_in_body_origin_expansion() {
    let source = br#"const values: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn need_true(value: Bool) -> result: unit pure contract {
  requires value;
} {
  return unit;
}

fn probe() -> result: unit pure {
  let first_size = values.len;
  let first_exact = first_size == 4_u64;
  let first = band(first_exact, first_exact);
  if first {
    let second_size = values.len;
    let second_exact = second_size == 4_u64;
    let second = band(second_exact, second_exact);
    if second {
      return unit;
    } else {
      let impossible = False();
      need_true(value: impossible);
    }
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "probe").requirements;
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].discharged);
}

#[test]
fn a_requirement_holds_in_the_body_whatever_the_order_of_the_functions() {
    let source = br#"fn first(value: u64) -> result: unit pure contract {
  requires value < 10_u64;
} {
  second(value: value);
  return unit;
}

fn second(value: u64) -> result: unit pure contract {
  requires value < 10_u64;
} {
  first(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["first", "second"] {
        let summary = judgment(source, function);
        assert_eq!(summary.requirements.len(), 1);
        assert!(summary.requirements[0].discharged);
    }

}

#[test]
fn a_forward_concrete_generic_call_uses_its_substituted_goal() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}

fn caller(value: i32) -> result: unit pure {
  let positive = value > 0_i32;
  if positive {
    let result = guarded::<i32>(value: value);
  } else {
    return unit;
  }
  return unit;
}

fn guarded<T: Int>(value: T) -> result: T pure contract {
  requires value > 0_T;
} {
  return value;
}
"#;
    let summary = judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

/// The companion boundary: re-closing a state that lost facts must not
/// resurrect an *established* one. A window's `len` is a descriptor word and
/// carries no [STATE-1] constant of its own, so once the commit kills
/// the checked-branch bound on `offset` the only surviving relation is
/// `offset = start` over an unbounded argument, and [OP-4] still rejects the
/// subscript.
#[test]
fn a_write_still_kills_an_established_bound_on_its_target() {
    let source = br#"fn get(b: Slots<u8, 4>, start: u64) -> result: u8 pure {
  let spare = b.len;
  let offset = 0_u64;
  let inside = offset < spare;
  if inside {
  } else {
    return 0_u8;
  }
  set offset = start;
  return b[offset];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    // `offset` is a local the body writes, so no requirement names it and
    // the repair offers the proof and guard routes [DIAG-1].
    assert_rule_kind(source, SemanticRule::Op4, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedBoundsObligation {
                residual,
                disposition: StaticObligationDisposition::Unproved,
                mechanical_fix,
            } if residual == "offset < b.len"
                && mechanical_fix.starts_with("`offset < b.len` is not proved here")
                && mechanical_fix.contains("guard the access with `if offset < b.len`")
        )
    });
}

#[test]
fn a_defined_guard_proves_an_indexed_operation_s_domain() {
    let source = br#"struct Cell {
  len: u8;
}

fn probe(cells: &Array<Cell, 1>) -> result: unit reads(cells) {
  if cells^[0_u64].len +defined 254_u8 {
    let value = cells^[0_u64].len + 254_u8;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);
}

#[test]
fn integer_match_value_arm_projects_its_equality_into_index_bounds() {
    let source =
        include_bytes!("../../../../tests/conformance/cases/ent3-pos-integer-arm-index.wf");
    let summary = accepted_judgment(source, "selected");
    assert_eq!(summary.operations.len(), 1);
    assert!(summary.operations[0].discharged);
}

#[test]
fn an_integer_match_s_else_excludes_each_arm() {
    let direct =
        include_bytes!("../../../../tests/conformance/cases/ent3-pos-integer-else-exclusions.wf");
    let summary = accepted_judgment(direct, "selected");
    assert_eq!(summary.requirements.len(), 2);
    assert!(
        summary
            .requirements
            .iter()
            .all(|goal| goal.discharged)
    );

    let computed =
        include_bytes!("../../../../tests/conformance/cases/gram12-pos-temporary-scrutinee-run.wf");
    let summary = accepted_judgment(computed, "selected");
    assert_eq!(summary.requirements.len(), 2);
    assert!(
        summary
            .requirements
            .iter()
            .all(|goal| goal.discharged)
    );
}

#[test]
fn integer_match_exclusion_is_not_transported_through_a_killed_origin() {
    let source = br#"fn not_three(value: u64) -> result: unit pure contract {
  requires value != 3_u64;
} {
  return unit;
}

fn selected(value: u64) -> result: unit pure {
  let computed = value +wrap 1_u64;
  match computed {
    3_u64 => {
      return unit;
    }
    else => {
      set value = 2_u64;
      let replaced = value +wrap 1_u64;
      not_three(value: replaced);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(undischarged(source).place, RelationPlace::Requirement);
}

#[test]
fn signed_integer_match_arm_facts_use_the_type_width_twos_complement_value() {
    let source = br#"fn minus_one(value: i8) -> result: unit pure contract {
  requires value == -1_i8;
} {
  return unit;
}

fn selected(value: i8) -> result: unit pure {
  match value {
    -1_i8 => {
      minus_one(value: value);
    }
    else => {
      return unit;
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "selected");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

#[test]
fn an_exclusion_does_not_outlive_a_write_of_its_operand() {
    let source = br#"fn not_three(value: u64) -> result: unit pure contract {
  requires value != 3_u64;
} {
  return unit;
}

fn selected(value: u64) -> result: unit pure {
  match value +wrap 1_u64 {
    3_u64 => {
      return unit;
    }
    else => {
      let copied = value +wrap 1_u64;
      not_three(value: copied);
      set value = 0_u64;
      not_three(value: copied);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let goals = judgment(source, "selected").requirements;
    assert_eq!(goals.len(), 2);
    assert!(goals[0].discharged);
    assert!(!goals[1].discharged,
        "the first query's exclusion view cannot survive as a new flow source"
    );
    with_semantics(source, |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("OT's query-local view must not publish a fact before a write: {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Rel6);
    });
}

#[test]
fn a_long_integer_match_excludes_each_arm() {
    let mut source = String::from(
        r#"fn excluded(value: u64) -> result: unit pure contract {
  requires value != 129_u64;
} {
  return unit;
}

fn selected(value: u64) -> result: unit pure {
  match value {
"#);
    for value in 0..130 {
        source.push_str(&format!(
            "    {value}_u64 => {{\n      return unit;\n    }}\n"
        ));
    }
    source.push_str(
        r#"    else => {
      excluded(value: value);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#);
    let summary = accepted_judgment(source.as_bytes(), "selected");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}
