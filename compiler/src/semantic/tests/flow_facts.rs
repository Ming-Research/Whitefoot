//! [STATE-2, STATE-3, STATE-4, STATE-5, DER-1] which goals of a body are
//! derived and which are not: what a branch, a write, a join and a loop
//! leave of the facts a later operation or call needs.

use super::judged::{Owed, accepted, accepted_judgment, judgment, operation_flags};
use super::{assert_rule_kind, undischarged, with_semantics};
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::{RelationPlace, SemanticIssueKind, SemanticOutcome, SemanticRule};

fn computed_grid_delivery(expression: &str) -> String {
    format!(
        "fn pick_line(lines: &Box<Slots<u64, 8>>, flag: Bool) -> result: u64 reads(lines) {{
  let count = lines^.inner.len;
  if count == 0_u64 {{
    return 0_u64;
  }}
  let line_at = if flag {{
    give {expression};
  }} else {{
    give 0_u64;
  }}
  let line = lines^.inner[line_at];
  return line;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    )
}

/// A delivery image stores only the disequalities among its active terms; a
/// disequality the receiver's Z bound implies through another term's range is
/// evaluated at the join from each image's Z bound. The receiver `x` of
/// `pick` is given one edge per entry of `edges`, each a literal or one of the
/// `i32` parameters `d` (required below zero), `e` (required above 255) and
/// `w` (unbounded), and is then required unequal to the `u8` parameter
/// `small`, on which the edges' states hold no fact.
fn opposite_sides_program(edges: &[&str]) -> String {
    let variants = (0..edges.len())
        .map(|index| format!("  P{index}();\n"))
        .collect::<String>();
    let arms = edges
        .iter()
        .enumerate()
        .map(|(index, edge)| format!("    P{index}() => {{\n      give {edge};\n    }}\n"))
        .collect::<String>();
    format!(
        r#"enum Pick {{
{variants}}}

fn touch(v: u8) -> result: unit pure contract {{
  requires v <= 255_u8;
}} {{
  return unit;
}}

fn unequal(value: i32, other: u8) -> result: unit pure contract {{
  requires value != cvt::<u8, i32>(other);
}} {{
  return unit;
}}

fn pick(choice: Pick, small: u8, d: i32, e: i32, w: i32) -> result: unit pure contract {{
  requires d < 0_i32;
  requires e > 255_i32;
}} {{
  touch(v: small);
  let x = match choice {{
{arms}  }}
  unequal(value: x, other: small);
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"#
    )
}

/// `pick` with `edges` is refused at REL-3: the call's requirement
/// `x != small` stays unproved.
fn assert_opposite_sides_refused(edges: &[&str]) {
    let program = opposite_sides_program(edges);
    assert_eq!(undischarged(program.as_bytes()).place, RelationPlace::Requirement);
}

/// `pick` with `edges` is accepted: every edge holds `x != small`, so the
/// call's requirement is derived after the join.
fn assert_opposite_sides_delivered(edges: &[&str]) {
    accepted(opposite_sides_program(edges).as_bytes());
}

#[test]
fn a_middle_term_carries_a_bound_to_an_index_and_a_call() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

struct Pair {
  count: u64;
}

fn below(value: u64) -> result: unit pure contract {
  requires value < 4_u64;
} {
  return unit;
}

fn read(p: Pair, i: u64) -> result: i32 pure {
  if i <= p.count {
    if p.count < 4_u64 {
      let item = values[i];
      below(value: i);
      return item;
    } else {
      return 0_i32;
    }
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    assert_eq!(summary.operations.len(), 1);
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.operations[0].discharged);
    assert!(summary.requirements[0].discharged);
}

#[test]
fn a_dominating_branch_discharges_the_guarded_index_and_not_the_other_arm() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    return values[i];
  } else {
    return values[i];
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    let outcomes = &summary.operations;
    assert_eq!(outcomes.len(), 2);
    assert!(outcomes[0].discharged, "True arm carries i < 4 = len");
    assert!(!outcomes[1].discharged, "False arm carries only i >= 4");
    assert_eq!(outcomes[1].residual.as_deref(), Some("i < values.len"));
}

#[test]
fn a_branch_on_a_projected_bool_proves_a_requirement_of_it() {
    let source = br#"struct Flags {
  ready: Bool;
}

fn need_ready(value: Bool) -> result: unit pure contract {
  requires value;
} {
  return unit;
}

fn caller(flags: Flags) -> result: unit pure {
  if flags.ready {
    need_ready(value: flags.ready);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let caller = judgment(source, "caller");
    let call = &caller.requirements[0];
    assert!(call.discharged);
}

#[test]
fn each_edge_of_a_branch_proves_its_comparison() {
    let source = br#"fn need_below(value: u64) -> result: unit pure contract {
  requires value < 4_u64;
} {
  return unit;
}

fn need_at_least(value: u64) -> result: unit pure contract {
  requires value >= 4_u64;
} {
  return unit;
}

fn caller(value: u64) -> result: unit pure {
  if value < 4_u64 {
    need_below(value: value);
  } else {
    need_at_least(value: value);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    assert_eq!(summary.requirements.len(), 2);
}

#[test]
fn a_constant_offset_discharges_against_a_const_run_and_a_too_large_one_reports() {
    let source = br#"const count: u64 = 4_u64;

const table: Array<u8, count> =[10_u8, 20_u8, 30_u8, 40_u8];

fn read() -> result: u8 pure {
  let inside = table[2_u64];
  let outside = table[9_u64];
  return inside;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    let outcomes = &summary.operations;
    assert_eq!(outcomes.len(), 2);
    assert!(
        outcomes[0].discharged,
        "2 < 4 by the implicit length equality"
    );
    assert!(!outcomes[1].discharged, "9 < 4 is not derivable");
    assert_eq!(outcomes[1].residual.as_deref(), Some("9_u64 < table.len"));
}

#[test]
fn origin_transport_projects_only_the_entering_source() {
    let source = br#"fn need(value: u64) -> r: unit pure contract {
  requires value < 5_u64;
} {
  return unit;
}

fn witness(x: u64) -> r: unit pure contract {
  define masked = iand(x, 7_u64);
  requires masked < 4_u64;
} {
  let masked = iand(x, 7_u64);
  need(value: masked);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);
}

#[test]
fn origin_transport_does_not_cross_a_killed_or_joined_definition() {
    for source in [
        include_bytes!("../../../../tests/conformance/cases/ent4-neg-origin-write.wf").as_slice(),
        include_bytes!("../../../../tests/conformance/cases/ent4-neg-origin-join.wf").as_slice(),
        include_bytes!(
            "../../../../tests/conformance/cases/ent4-neg-origin-write-through-reference.wf"
        )
        .as_slice(),
        include_bytes!("../../../../tests/conformance/cases/ent4-neg-origin-write-through-call.wf")
            .as_slice(),
    ] {
        let summary = judgment(source, "witness");
        assert!(!summary.requirements.last().unwrap().discharged);
    }

}

#[test]
fn origin_transport_preserves_negative_signs_and_refutation() {
    let source = include_str!("../../../../tests/conformance/cases/ent4-neg-origin-refuted.wf");
    let refuted = judgment(source.as_bytes(), "witness");
    let call = refuted.requirements.last().unwrap();
    assert!(call.refuted);

    let negated = source.replace("requires value;", "requires bnot(value);");
    accepted(negated.as_bytes());
}

#[test]
fn origin_transport_keeps_affine_negative_proofs_inside_introduction() {
    let source =
        include_str!("../../../../tests/conformance/cases/ent4-pos-origin-affine-child.wf");
    accepted(source.as_bytes());

    // [GRAM-5, GRAM-9] call actuals are atoms. Contract definitions expand
    // the comparison directly under bnot without a saved Boolean actual.
    let expanded = source
        .replace(
            "fn need(value: Bool) -> r: unit pure contract {\n  requires bnot(value);",
            "fn need(x: u64, y: u64) -> r: unit pure contract {\n  define sum = x + y;\n  define test = sum < 9_u64;\n  requires bnot(test);",
        )
        .replace("need(value: test);", "need(x: x, y: y);");
    accepted(expanded.as_bytes());

    let standalone = source.replace("requires bnot(value);", "requires value;");
    let unproved = judgment(standalone.as_bytes(), "witness");
    assert!(!unproved.requirements.last().unwrap().discharged,
        "a negative affine child is not an independent negative root route"
    );
}

#[test]
fn a_bool_binding_carries_its_comparison_to_the_match_when_no_kill_intervenes() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  if flag {
    return values[i];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(operation_flags(source, "read"), vec![true]);
}

#[test]
fn a_set_between_initializer_and_use_invalidates_the_comparison_origin() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  set i = i +wrap 1_u64;
  if flag {
    return values[i];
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
        vec![false],
        "the origin's operand fact was killed by the assignment"
    );
}

/// Every write event that reaches the binding's own storage ends origin (b):
/// a direct `set`, a `set` through a reference whose resolved place is the
/// binding, a callee's projected `writes` on such a reference, and the same
/// write inside a loop body. A write that reaches only another Bool keeps it.
#[test]
fn a_write_reaching_the_bool_binding_ends_its_comparison_origin() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn truth(target: &Bool) -> result: unit writes(target) {
  set target^ = True();
  return unit;
}

fn direct(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  let yes = True();
  let given = passed(value: yes);
  set flag = given;
  if flag {
    return values[i];
  }
  return 0_i32;
}

fn through_holder(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  let holder = &flag;
  let yes = True();
  let given = passed(value: yes);
  set holder^ = given;
  if flag {
    return values[i];
  }
  return 0_i32;
}

fn through_call(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  truth(target: &flag);
  if flag {
    return values[i];
  }
  return 0_i32;
}

fn through_loop(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  let holder = &flag;
  loop {
    if flag {
      return values[i];
    }
    let yes = True();
    let given = passed(value: yes);
    set holder^ = given;
  }
}

fn other_holder(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  let other = False();
  let holder = &other;
  let yes = True();
  let given = passed(value: yes);
  set holder^ = given;
  if flag {
    return values[i];
  }
  return 0_i32;
}

fn other_call(i: u64) -> result: i32 pure {
  let flag = i < 4_u64;
  let other = False();
  truth(target: &other);
  if flag {
    return values[i];
  }
  return 0_i32;
}

fn passed(value: Bool) -> result: Bool pure {
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["direct", "through_holder", "through_call", "through_loop"] {
        assert_eq!(
            operation_flags(source, function),
            vec![false],
            "{function}: the write to the binding ends its comparison origin"
        );
    }
    for function in ["other_holder", "other_call"] {
        assert_eq!(
            operation_flags(source, function),
            vec![true],
            "{function}: a write to another Bool keeps the comparison origin"
        );
    }

}

#[test]
fn transitivity_composes_branch_facts_through_a_middle_term() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

struct Pair {
  count: u64;
  other: u64;
}

fn read(p: Pair, i: u64) -> result: i32 pure {
  if i <= p.count {
    if p.count < 4_u64 {
      return values[i];
    } else {
      return 0_i32;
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
        vec![true],
        "i <= p.count and p.count < 4 compose to i < values.len"
    );
}

#[test]
fn disequality_strengthens_a_weak_bound_to_a_strict_one() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i <= 4_u64 {
    if i == 4_u64 {
      return 0_i32;
    } else {
      return values[i];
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
        vec![true],
        "i <= 4 with i != 4 strengthens to i <= 3 < values.len"
    );
}

#[test]
fn an_equality_is_proved_by_both_directions_and_by_reflexivity() {
    let source = br#"fn need_equal(left: u64, right: u64) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn directed(left: u64, right: u64) -> result: unit pure {
  if left <= right {
    if right <= left {
      need_equal(left: left, right: right);
    } else {
      return unit;
    }
  } else {
    return unit;
  }
  return unit;
}

fn reflexive(value: u64) -> result: unit pure {
  need_equal(left: value, right: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);

    accepted(source);
}

#[test]
fn an_equality_over_offset_range_lengths_discharges_as_its_bound_pair() {
    // [DER-1, REF-4] Two ranges over boxes of different element types share
    // one non-zero, non-constant start and end, so REF-4 gives each length
    // as high - low over the same captured endpoints. Neither length is a
    // fact of the other, so the equality's only route is DER-1's own
    // bound pair a-b<=0 and b-a<=0, each proved by the ordinary affine route
    // a separately written <= or >= requirement over the same two lengths
    // already uses.
    let source =
        br#"fn need_equal_length(first: &[u32], second: &[u64]) -> result: unit pure contract {
  requires first^.len == second^.len;
} {
  return unit;
}

fn probe(low: u64, high: u64) -> result: unit pure {
  let a = box_array_filled::<u32>(count: 16_u64, value: 0_u32);
  let b = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
  if low <= high {
    if high <= 16_u64 {
      let first = &a.inner[low..high];
      let second = &b.inner[low..high];
      need_equal_length(first: first, second: second);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "probe");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged,
        "the two offset ranges' lengths are equal, proved as their own two directions"
    );
}

#[test]
fn a_contradictory_state_discharges_every_obligation() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn below_minimum(i: u64) -> result: i32 pure {
  if i < 0_u64 {
    return values[9_u64];
  } else {
    return 0_i32;
  }
}

fn above_maximum(i: u64) -> result: i32 pure {
  if i > 18446744073709551615_u64 {
    return values[9_u64];
  } else {
    return 0_i32;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["below_minimum", "above_maximum"] {
        let summary = judgment(source, function);
        assert_eq!(summary.operations.len(), 1, "{function}");
        assert!(summary.operations[0].contradictory, "{function}");
    }
}

#[test]
fn consuming_a_middle_vertex_preserves_its_survivor_consequence() {
    // The move kills p.count, but it cannot retroactively change the already
    // proved independent integer fact i < 4. Killed-vertex projection fixes
    // that one survivor relation before the middle term disappears; this is a
    // deliberate capability increase over query-only closure.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

nocopy struct Pair {
  count: u64;
  other: u64;
}

fn eat(p: Pair) -> result: unit pure {
  return unit;
}

fn read(p: Pair, i: u64) -> result: i32 pure {
  if i <= p.count {
    if p.count < 4_u64 {
      eat(p: move p);
      return values[i];
    } else {
      return 0_i32;
    }
  } else {
    return 0_i32;
  }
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
        "consuming the middle projects the still-true i <= 3 conclusion"
    );
}

#[test]
fn assigning_a_middle_vertex_projects_a_bound_needed_after_the_write() {
    let source = br#"fn increment(x: u8, middle: u8, replacement: u8) -> result: u8 pure contract {
  requires x <= middle;
  requires middle <= 254_u8;
} {
  set middle = replacement;
  let result = x + 1_u8;
  return result;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "increment");
    assert_eq!(
        summary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "x <= middle <= 254 must project x <= 254 before middle is assigned"
    );
}

#[test]
fn projection_does_not_preserve_a_bound_when_the_final_endpoint_is_written() {
    let source = br#"fn increment(x: u8, middle: u8, replacement: u8) -> result: u8 pure contract {
  requires x <= middle;
  requires middle <= 254_u8;
} {
  set middle = replacement;
  set x = 255_u8;
  let result = x + 1_u8;
  return result;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "increment"),
        vec![false],
        "the later endpoint write kills the projected x <= 254 fact"
    );
}

#[test]
fn projection_does_not_preserve_a_bound_through_an_aliasing_write_to_its_endpoint() {
    // [REF-1] the alias is a local name for the path `x`, and [EFF-5]
    // substitutes the callee row's `writes(value)` onto that path, so the
    // call kills every fact supported by x itself.
    let source = br#"fn overwrite(value: &u8) -> result: unit writes(value) {
  set value^ = 255_u8;
  return unit;
}

fn increment(x: u8, middle: u8) -> result: u8 pure contract {
  requires x <= middle;
  requires middle <= 254_u8;
} {
  let holder = &x;
  overwrite(value: holder);
  let result = x + 1_u8;
  return result;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "increment"),
        vec![false],
        "the aliasing reference resolves to and kills x itself, so no survivor endpoint exists"
    );
}

#[test]
fn an_assignment_to_a_sibling_field_keeps_facts_and_to_the_fact_field_kills_them() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

struct Pair {
  count: u64;
  other: u64;
}

fn read(p: Pair) -> result: i32 pure {
  if p.count < 4_u64 {
    set p.other = 9_u64;
    let kept = values[p.count];
    set p.count = 9_u64;
    let lost = values[p.count];
    return kept;
  } else {
    return 0_i32;
  }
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
        vec![true, false],
        "OWN-7 overlap: p.other is disjoint from p.count; p.count is not"
    );
}

#[test]
fn a_callee_writing_through_a_reference_kills_facts_on_that_place() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn bump(p: &u64) -> result: unit writes(p) {
  set p^ = 9_u64;
  return unit;
}

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    bump(p: &i);
    return values[i];
  } else {
    return 0_i32;
  }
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
        vec![false],
        "the callee's writes row projects onto the reference actual's path"
    );
}

#[test]
fn a_callee_with_no_writes_row_kills_nothing() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn peek(p: &u64) -> result: u64 reads(p) {
  return p^;
}

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    let seen = peek(p: &i);
    return values[i];
  } else {
    return 0_i32;
  }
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
        "a call whose row carries no writes kills nothing"
    );
}

#[test]
fn a_join_keeps_the_weakest_bound_held_on_every_continuing_arm() {
    let source = br#"const two: u64 = 2_u64;

const count: u64 = 4_u64;

const wide: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

const narrow: Array<i32, two> =[0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 2_u64 {
  } else if i < 4_u64 {
  } else {
    return 0_i32;
  }
  let in_wide = wide[i];
  let in_narrow = narrow[i];
  return in_wide;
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
        vec![true, false],
        "the join keeps i <= 3 (weakest across arms), not the True arm's i <= 1"
    );
}

#[test]
fn a_join_keeps_a_disequality_derived_in_opposite_strict_orientations() {
    let source = br#"fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn need_left_below_right(left: u64, right: u64) -> result: unit pure contract {
  requires left < right;
} {
  return unit;
}

fn need_right_below_left(left: u64, right: u64) -> result: unit pure contract {
  requires right < left;
} {
  return unit;
}

fn caller(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if right < left {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  need_left_below_right(left: left, right: right);
  need_right_below_left(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    let outcomes = &summary.requirements;
    assert_eq!(outcomes.len(), 3);
    assert!(outcomes[0].discharged,
        "each strict orientation derives the same disequality, so STATE-4 keeps it"
    );
    assert!(!outcomes[1].discharged);
    assert!(!outcomes[2].discharged);
}

#[test]
fn a_joined_derived_disequality_strengthens_a_later_weak_bound() {
    let source =
        br#"fn need_left_below_right(left: u64, right: u64) -> result: unit pure contract {
  requires left < right;
} {
  return unit;
}

fn caller(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if right < left {
  } else {
    return unit;
  }
  if left <= right {
  } else {
    return unit;
  }
  need_left_below_right(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    let outcomes = &summary.requirements;
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].discharged);
}

#[test]
fn a_write_kills_a_disequality_materialized_by_a_join() {
    let source = br#"fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn kept(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if right < left {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn killed(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if right < left {
  } else {
    return unit;
  }
  set left = left +wrap 1_u64;
  need_distinct(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let kept_summary = judgment(source, "kept");
    let kept = &kept_summary.requirements;
    assert_eq!(kept.len(), 1);
    assert!(kept[0].discharged);

    let killed_summary = judgment(source, "killed");
    let killed = &killed_summary.requirements;
    assert_eq!(killed.len(), 1);
    assert!(!killed[0].discharged);
}

#[test]
fn joins_keep_disequality_across_same_strict_explicit_and_mixed_grounds() {
    let source = br#"fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn same_strict(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if left < right {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn both_explicit(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left != right {
    } else {
      return unit;
    }
  } else if right != left {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn mixed(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left != right {
    } else {
      return unit;
    }
  } else if right < left {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["same_strict", "both_explicit", "mixed"] {
        let summary = judgment(source, function);
        let outcomes = &summary.requirements;
        assert_eq!(outcomes.len(), 1, "{function}");
        assert!(outcomes[0].discharged,
            "{function} establishes the same normalized disequality on every input"
        );
    }
}

#[test]
fn a_many_way_join_keeps_mixed_disequality_and_ignores_a_contradictory_input() {
    let source = br#"fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn caller(left: u64, right: u64, first: Bool, second: Bool, third: Bool) -> result: unit pure {
  if first {
    if left < right {
    } else {
      return unit;
    }
  } else if second {
    if left != right {
    } else {
      return unit;
    }
  } else if third {
    if right < left {
    } else {
      return unit;
    }
  } else if 0_u64 < 0_u64 {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "caller");
    let outcomes = &summary.requirements;
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].discharged);
}

#[test]
fn equality_missing_relation_and_a_kill_each_prevent_disequality_survival() {
    let source = br#"fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn equality_input(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  } else if left == right {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn missing_input(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn killed_input(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < right {
    } else {
      return unit;
    }
    set left = left +wrap 1_u64;
  } else if right < left {
  } else {
    return unit;
  }
  need_distinct(left: left, right: right);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in ["equality_input", "missing_input", "killed_input"] {
        let summary = judgment(source, function);
        let outcomes = &summary.requirements;
        assert_eq!(outcomes.len(), 1, "{function}");
        assert!(!outcomes[0].discharged,
            "{function} has at least one reaching input without the same live disequality"
        );
    }

}

#[test]
fn derived_disequality_closure_preserves_contradiction_and_no_loop_induction() {
    let source = br#"fn impossible() -> result: unit pure contract {
  requires 1_u64 < 0_u64;
} {
  return unit;
}

fn reverse_weak_transitivity_control(left: u64, right: u64) -> result: unit pure {
  if left <= right {
  } else {
    return unit;
  }
  if right < left {
  } else {
    return unit;
  }
  impossible();
  return unit;
}

fn both_strict(left: u64, right: u64) -> result: unit pure {
  if left < right {
  } else {
    return unit;
  }
  if right < left {
  } else {
    return unit;
  }
  impossible();
  return unit;
}

fn all_contradictory(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < left {
    } else {
      return unit;
    }
  } else if right < right {
  } else {
    return unit;
  }
  impossible();
  return unit;
}

fn no_induction(left: u64, right: u64, leave: Bool) -> result: unit pure {
  loop @again {
    need_distinct(left: left, right: right);
    if left < right {
    } else {
      return unit;
    }
    if leave {
      break @again;
    }
  }
  return unit;
}

fn need_distinct(left: u64, right: u64) -> result: unit pure contract {
  requires left != right;
} {
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for function in [
        "reverse_weak_transitivity_control",
        "both_strict",
        "all_contradictory",
    ] {
        let summary = judgment(source, function);
        let outcomes = &summary.requirements;
        assert_eq!(outcomes.len(), 1, "{function}");
        assert!(outcomes[0].discharged,
            "{function} reaches an all-derivable state; the reverse-weak case is a transitivity contradiction control"
        );
    }
}

#[test]
fn an_arm_that_leaves_by_return_contributes_nothing_to_the_join() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "only the True arm reaches the continuation, so its fact survives"
    );
}

#[test]
fn a_fresh_binding_reusing_an_expired_spelling_inherits_no_stale_fact() {
    // The stale-fact/fresh-binding edge case: each arm declares its own
    // `j`; the second is a distinct declaration event [STATE-1] and no fact
    // established for the first may attach to it.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(pick: Bool) -> result: i32 pure {
  if pick {
    let j = 0_u64;
    return values[j];
  } else {
    let j = 9_u64;
    return values[j];
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "read");
    assert_eq!(summary.operations.len(), 2);
    assert!(
        summary.operations[0].discharged,
        "the first j is bounded by its own value"
    );
    assert!(
        !summary.operations[1].discharged,
        "the second j is a fresh declaration event with no facts"
    );
}

#[test]
fn a_fact_about_an_outer_binding_survives_an_inner_block_exit() {
    // The inner block's own binding ends at the edge; the outer binding's
    // branch fact survives it.
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
    let scoped = i;
  } else {
    return 0_i32;
  }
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
        "scope-exit kills reach only bindings whose scope ends at the edge"
    );
}

#[test]
fn a_break_edge_carries_surviving_facts_to_the_loop_continuation() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  loop @l {
    if i < 4_u64 {
      break @l;
    } else {
      return 0_i32;
    }
  }
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "the break edge exits only loop-local scopes; the fact on i survives"
    );
}

#[test]
fn a_kill_before_the_break_edge_leaves_the_continuation_unproved() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  loop @l {
    if i < 4_u64 {
      set i = i +wrap 1_u64;
      break @l;
    } else {
      return 0_i32;
    }
  }
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the assignment killed the branch fact before the break edge"
    );
}

#[test]
fn give_edges_join_at_the_value_match_continuation_with_arm_facts_dead() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  let picked = if i < 4_u64 {
    give values[i];
  } else {
    give 0_i32;
  }
  let after = values[i];
  return picked;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "read").operations;
    assert_eq!(outcomes.len(), 2);
    assert!(
        outcomes[0].discharged,
        "inside the True arm the branch fact discharges the given index"
    );
    assert!(
        !outcomes[1].discharged,
        "after the give join neither arm's exclusive fact survives"
    );
}

#[test]
fn a_value_if_keeps_the_weaker_of_two_bounds() {
    let source = br#"fn guard(value: i32) -> result: unit pure contract {
  requires value < 128_i32;
} {
  return unit;
}

fn choose(value: i32, narrow: Bool) -> result: unit pure {
  let picked = if narrow {
    if value < 8_i32 {
      give value;
    } else {
      return unit;
    }
  } else if value < 128_i32 {
    give value;
  } else {
    return unit;
  }
  guard(value: picked);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "choose");
    assert_eq!(summary.requirements.len(), 1);
    assert!(summary.requirements[0].discharged);
}

#[test]
fn a_value_if_keeps_a_bound_a_call_gave_one_edge() {
    // Acceptance alone does not observe the fallback. Inspect both retained
    // derivations: a later candidate kill must be able to expose the ordinary
    // bound even when the selected full bound came from an the postcondition call.
    let source = br#"fn limit(value: i32) -> result: i32 pure contract {
  requires value < 8_i32;
  ensures result < 8_i32;
} {
  return value;
}

fn guard(value: i32) -> result: unit pure contract {
  requires value < 32_i32;
} {
  return unit;
}

fn choose(value: i32, narrow: Bool, cap: i32) -> result: unit pure contract {
  requires value < 8_i32;
  requires cap <= 16_i32;
} {
  let picked = if narrow {
    let bounded = limit(value: value);
    if bounded < cap {
      give bounded;
    } else {
      return unit;
    }
  } else {
    give value;
  }
  guard(value: picked);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    accepted(source);
}

/// Two edges bounding the receiver strictly above a `u8` term's range and
/// strictly below it both hold `x != small`, and the joined bounds do not, so
/// the join delivers it, in either edge order and with a third edge; an edge
/// whose constant lies inside that range holds no such disequality and the
/// call's requirement stays unproved.
#[test]
fn value_match_delivers_a_disequality_held_through_zero_on_opposite_sides() {
    assert_opposite_sides_delivered(&["300_i32", "-5_i32"]);
    assert_opposite_sides_delivered(&["-5_i32", "300_i32"]);
    assert_opposite_sides_delivered(&["300_i32", "-5_i32", "e"]);
    assert_opposite_sides_refused(&["200_i32", "-5_i32"]);
}

/// An image bounding the receiver on one side only is a valid above or below
/// image: an edge giving a parameter required above 255 holds a lower bound
/// alone, one giving a parameter required below zero an upper bound alone,
/// and the join delivers `x != small` from them in either order.
#[test]
fn value_match_delivers_a_disequality_from_one_sided_edges() {
    assert_opposite_sides_delivered(&["e", "d"]);
    assert_opposite_sides_delivered(&["d", "e"]);
    assert_opposite_sides_delivered(&["e", "-5_i32"]);
}

/// An edge without a Z bound on the receiver holds no disequality with
/// `small`, so no join delivers one whatever the other edges hold.
#[test]
fn value_match_delivers_no_disequality_past_an_unbounded_edge() {
    assert_opposite_sides_refused(&["300_i32", "-5_i32", "w"]);
    assert_opposite_sides_refused(&["w", "e", "d"]);
    assert_opposite_sides_refused(&["e", "w"]);
}

/// Edges bounding the receiver on the same side of the `u8` range hold
/// `x != small` as a consequence of the joined Z bound, which the
/// continuation's closure derives, so the join delivers no disequality and
/// the program is accepted.
#[test]
fn value_match_leaves_a_same_side_disequality_to_the_joined_bound() {
    for edges in [["300_i32", "400_i32"], ["e", "300_i32"], ["d", "-5_i32"]] {
        let program = opposite_sides_program(&edges);
        accepted(program.as_bytes());
    }

}

#[test]
fn value_match_delivers_common_bounds_while_a_missing_branch_does_not() {
    let source = br#"enum Choice {
  Narrow();
  Wide();
}

fn missing(value: i32, narrow: Bool) -> result: i32 pure {
  let picked = if narrow {
    if value < 8_i32 {
      give value;
    } else {
      return value;
    }
  } else {
    give value;
  }
  return picked;
}

fn matched(value: i32, choice: Choice) -> result: i32 pure {
  let picked = match choice {
    Narrow() => {
      if value < 8_i32 {
        give value;
      } else {
        return value;
      }
    }
    Wide() => {
      if value < 128_i32 {
        give value;
      } else {
        return value;
      }
    }
  }
  return picked;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    {
        // Both edges give their equality
        // `picked = value` [STATE-4], so the join retains it; the `value < 8`
        // bound held by only one edge does not reach the join.
        assert!(judgment(source, "missing").holds());
    }
    assert!(judgment(source, "matched").holds());
}

/// A length reaches its upper bound only through its capacity: the implicit
/// component joins the length to the closed capacity 255. Equal explicit
/// witnesses before give must not create a redundant delivery root, and the
/// receiving invariant still sees the closed fact through that component.
#[test]
fn a_value_if_keeps_the_capacity_bound_of_a_length() {
    let source = br#"fn probe(values: &Slots<u8, 255>, x: u64, a: Bool, b: Bool) -> result: u64 reads(values.len) {
  let picked = if a {
    let length = values^.len;
    let d = x;
    if b {
      invariant one: values^.len <= d + 255_u64;
    } else {
      invariant two: values^.len <= d + 255_u64;
    }
    give d;
  } else {
    return x;
  }
  invariant received: values^.len <= picked + 255_u64;
  return picked;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "probe");
    let received = summary
        .source_proofs
        .iter()
        .find(|proof| proof.name == "received")
        .expect("the receiver has its own invariant judgment");
    assert!(
        received.check.discharged(),
        "implicit omission preserves the receiving judgment: {received:?}"
    );
}

/// the invariant directly establishes the carrier's exact type upper bound. Its source
/// proof wins the implicit witness before give, without an intervening join.
#[test]
fn a_value_if_keeps_the_type_bound_an_invariant_states() {
    let source = br#"fn probe(x: u8, side: Bool) -> result: u8 pure {
  let picked = if side {
    let d = x;
    invariant upper: d <= 255_u8;
    give d;
  } else {
    return x;
  }
  invariant received: picked <= 255_u8;
  return picked;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "probe");
    for name in ["upper", "received"] {
        let proof = summary
            .source_proofs
            .iter()
            .find(|proof| proof.name == name)
            .expect("each written invariant has its own judgment");
        assert!(proof.check.discharged(), "{name}: {proof:?}");
    }
}

/// The nonzero edge tightens the unsigned count to at least one. The operation's
/// subtraction offset reaches the new receiver before the two gives join.
#[test]
fn computed_give_delivers_the_grid_index_bound() {
    let source = computed_grid_delivery("count - 1_u64");
    accepted(source.as_bytes());
}

/// the operation's facts need not establish an operation image in a contradictory state. Its
/// give edge must nevertheless stay neutral when the delivery images join,
/// exactly as spelling the computation with an ordinary let does. The give
/// sits in a zero-trip counted loop, whose body entry is contradictory, beside
/// two live gives: a branch whose condition contradicts its entering state is
/// a decided condition [OP-5].
#[test]
fn a_computed_give_on_a_contradictory_edge_is_neutral_at_the_join() {
    for delivery in [
        "      give value + 0_i32;",
        "      let copied = value + 0_i32;\n      give copied;",
    ] {
        let source = format!(
            "fn pick(value: i32, early: Bool) -> result: i32 pure contract {{
  requires value < 8_i32;
  ensures result < 8_i32;
}} {{
  let picked = if early {{
    for (unreached in 0_u64..0_u64) {{
{delivery}
    }}
    give value;
  }} else {{
    give value;
  }}
  return picked;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        accepted(source.as_bytes());
    }

}

#[test]
fn a_give_at_the_length_does_not_deliver_a_strict_index_bound() {
    let source = computed_grid_delivery("count");
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |kind| {
        matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { residual, .. }
            if residual == "line_at < lines^.inner.len")
    });
}

/// Each expression uses the same value as an ordinary let. The wrap
/// spelling here is exact over the guarded interval, so the operation's facts relates it too.
#[test]
fn computed_give_reuses_let_sources_before_leaving_its_operand_scope() {
    for expression in [
        "local + 1_u64",
        "local - 1_u64",
        "local * 2_u64",
        "cvt::<u32, u64>(narrow_value)",
        "local +wrap 0_u64",
    ] {
        let source = format!(
            "fn pick(value: u64, flag: Bool) -> result: u64 pure contract {{
  requires value >= 1_u64;
  requires value <= 3_u64;
  ensures result < 7_u64;
}} {{
  let picked = if flag {{
    let local = value;
    let narrow_value = cvt::<u64, u32>(local);
    give {expression};
  }} else {{
    give 0_u64;
  }}
  return picked;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        accepted(source.as_bytes());
    }

}

/// Only the relation to the live count can bound an index into the range
/// formed afterwards. Writing that operand must kill the relation; the
/// receiver still denotes its old computed value.
#[test]
fn writing_a_computed_carriers_operand_kills_its_index_relation() {
    for write in ["", "  set count = 0_u64;\n"] {
        let source = format!(
            "fn pick_line(lines: &[u64], count: u64, flag: Bool) -> result: u64 reads(lines) contract {{
  requires count <= lines^.len;
}} {{
  if count == 0_u64 {{
    return 0_u64;
  }}
  let line_at = if flag {{
    give count - 1_u64;
  }} else {{
    give 0_u64;
  }}
{write}  let prefix = &lines^[0_u64..count];
  let line = prefix^[line_at];
  return line;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        if write.is_empty() {
            accepted(source.as_bytes());
        } else {
            assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |kind| {
                matches!(kind, SemanticIssueKind::UndischargedBoundsObligation { residual, .. }
                    if residual == "line_at < prefix^.len")
            });
        }
    }

}

#[test]
fn a_contradictory_first_delivery_edge_cannot_launder_the_fresh_receiver() {
    let source = br#"fn choose(value: i32, impossible: Bool) -> result: i32 pure {
  let picked = if impossible {
    if value < value {
      give value;
    } else {
      return value;
    }
  } else if value < 128_i32 {
    give value;
  } else {
    return value;
  }
  return picked;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "choose").holds());
}

#[test]
fn a_nested_value_if_keeps_each_edges_bound() {
    let source = br#"fn guard(value: i32) -> result: unit pure contract {
  requires value < 128_i32;
} {
  return unit;
}

fn choose(value: i32, side: Bool) -> result: unit pure {
  if value < 128_i32 {
    let picked = if side {
      give value;
    } else {
      give value;
    }
    guard(value: picked);
  } else {
    return unit;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "choose").holds());
}

#[test]
fn aggregate_give_preserves_a_family_when_length_or_only_capacity_was_read() {
    // The capacity variant names only cap in the source; ordinary measure
    // reading can also register its standing family. It protects transport
    // after that read, rather than a capacity-only interned vocabulary.
    for capacity_only in [false, true] {
        let (result, before, after) = if capacity_only {
            (
                "unit",
                "  let limit = bundle.tracked.inner.cap;\n  if limit < 4_u64 {\n  } else {\n    return unit;\n  }\n",
                "  need_small(limit: chosen.tracked.inner.cap);\n  return unit;\n",
            )
        } else {
            (
                "u8",
                "  let length = bundle.tracked.inner.len;\n  if length == 0_u64 {\n    return 0_u8;\n  }\n",
                "  let value = chosen.tracked.inner[0_u64];\n  return value;\n",
            )
        };
        let source = format!(
            "struct Bundle {{
  tracked: Box<Slots<u8>>;
  untouched: Box<Slots<u8>>;
}}

fn need_small(limit: u64) -> result: unit pure contract {{
  requires limit < 4_u64;
}} {{
  return unit;
}}

fn probe(bundle: Bundle, flag: Bool) -> result: {result} pure {{
{before}  let chosen = if flag {{
    give move bundle;
  }} else {{
    give move bundle;
  }}
{after}}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        let summary = accepted_judgment(source.as_bytes(), "probe");
        if capacity_only {
            assert_eq!(summary.requirements.len(), 1);
            assert!(summary.requirements[0].discharged,
                "a capacity-only source read must carry its bound across give"
            );
        } else {
            let bounds = summary
                .operations
                .iter()
                .filter(|outcome| outcome.owed == Owed::Record(RecordKind::Bounds))
                .collect::<Vec<_>>();
            assert_eq!(bounds.len(), 1);
            assert!(
                bounds[0].discharged,
                "the source's nonempty bound survives give"
            );
        }
    }

}

#[test]
fn a_copied_generic_array_give_preserves_a_later_length_equality() {
    // No source measure is read before give. The array is copied, so its
    // source remains available and a later read must still relate it to the
    // receiver. The symbolic length expression prevents a concrete type
    // constant from proving the equality without that transport.
    let source = br#"fn need_equal(left: u64, right: u64) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn probe<const n: u64>(original: Array<u8, n + 1>, flag: Bool) -> result: unit pure {
  let chosen = if flag {
    give original;
  } else {
    give original;
  }
  need_equal(left: original.len, right: chosen.len);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "probe");
    let [goal] = summary.requirements.as_slice() else {
        panic!("the copied array has exactly one later length-equality requirement");
    };
    assert!(goal.discharged,
        "a later length read of the copied source must equal the give receiver's length"
    );
}

#[test]
fn a_local_invariant_does_not_discard_an_unrelated_no_ensures_value_if_delivery() {
    let source = br#"const values: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn choose(value: i32, side: Bool) -> result: i32 pure {
  if value < 128_i32 {
    let picked = if side {
      give value;
    } else {
      give value;
    }
    return picked;
  } else {
    return value;
  }
}

fn read(position: u64) -> result: u8 pure contract {
  requires position <= 3_u64;
} {
  invariant bounded: position <= 3_u64;
  return values[position];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(_) = outcome else {
            panic!("local invariant checking must preserve the unrelated delivery: {outcome:?}");
        };
    });
    with_semantics_dark(source, |outcome| {
        let SemanticOutcome::Complete(_) = outcome else {
            panic!("dark checking must preserve the unrelated delivery: {outcome:?}");
        };
    });
}

#[test]
fn a_propagate_continuation_keeps_prior_facts_when_the_call_writes_nothing() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

enum Fail {
  Bad();
}

fn source(flag: Bool) -> result: Result<u64, Fail> pure {
  if flag {
    return Ok<u64, Fail>(value: 1_u64);
  } else {
    let bad = Fail::Bad();
    return Err<u64, Fail>(error: bad);
  }
}

fn read(i: u64, flag: Bool) -> result: Result<i32, Fail> pure {
  if i < 4_u64 {
    let v = propagate source(flag: flag);
    let a = values[i];
    return Ok<i32, Fail>(value: a);
  } else {
    return Ok<i32, Fail>(value: 0_i32);
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "the Err edge leaves the function; the normal continuation keeps i < 4"
    );
}

#[test]
fn a_loop_body_kill_removes_the_fact_from_every_iteration_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  let before = values[i];
  loop @l {
    let inside = values[i];
    set i = i +wrap 1_u64;
    if i < 4_u64 {
    } else {
      break @l;
    }
  }
  return before;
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
        vec![true, false],
        "the head state subtracts every fact the body's assignment may kill"
    );
}

#[test]
fn a_kill_free_loop_body_keeps_the_entry_fact_at_the_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    let inside = values[i];
    break @l;
  }
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true, true],
        "no kill event in the body touches i, so the fact holds at the front"
    );
}

#[test]
fn d1h_and_d1i_distinguish_a_return_inside_the_loop_from_one_after_it() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn return_inside(i: u64, stop: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    let at_head = values[i];
    if stop {
      return at_head;
    }
    break @l;
  }
  return 0_i32;
}

fn return_after(i: u64, stop: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    let at_head = values[i];
    break @l;
  }
  if stop {
    return 1_i32;
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "return_inside"),
        vec![true],
        "D1h: a return edge reaches no later front, so it cannot erase the entry fact"
    );
    assert_eq!(
        operation_flags(source, "return_after"),
        vec![true],
        "D1i control: moving the same return after the loop stays discharged"
    );
}

#[test]
fn a_kill_followed_only_by_the_current_loop_break_does_not_poison_the_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    let at_head = values[i];
    set i = i +wrap 1_u64;
    break @l;
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "the set's only successor leaves this loop, so no later front observes it"
    );
}

#[test]
fn a_kill_followed_only_by_an_enclosing_break_does_not_poison_the_inner_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, leave_outer: Bool, leave_inner: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @outer {
    loop @inner {
      let at_head = values[i];
      if leave_outer {
        set i = i +wrap 1_u64;
        break @outer;
      }
      if leave_inner {
        break @inner;
      }
    }
    break @outer;
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "the assignment reaches only the enclosing loop's continuation, not the inner front"
    );
}

#[test]
fn a_propagate_error_edge_does_not_poison_the_loop_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

enum Fail {
  Bad();
}

fn source(fail: Bool) -> result: Result<u64, Fail> pure {
  if fail {
    let bad = Fail::Bad();
    return Err<u64, Fail>(error: bad);
  }
  return Ok<u64, Fail>(value: 1_u64);
}

fn read(i: u64, fail: Bool, leave: Bool) -> result: Result<i32, Fail> pure {
  if i < 4_u64 {
  } else {
    return Ok<i32, Fail>(value: 0_i32);
  }
  loop @l {
    let value = propagate source(fail: fail);
    let at_head = values[i];
    if leave {
      break @l;
    }
  }
  return Ok<i32, Fail>(value: 0_i32);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true],
        "only propagate's Ok edge can return to the front; its Err edge leaves the function"
    );
}

#[test]
fn an_else_free_continuing_kill_still_poisons_the_loop_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, mutate: Bool, leave: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    if mutate {
      set i = i +wrap 1_u64;
    }
    let at_head = values[i];
    if leave {
      break @l;
    }
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the mutating arm and the else-free false edge both remain inside the body"
    );
}

#[test]
fn a_give_to_an_initializer_inside_the_loop_carries_its_kill_to_the_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, mutate: Bool, leave: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    let picked = if mutate {
      set i = i +wrap 1_u64;
      give 1_i32;
    } else {
      give 0_i32;
    }
    let at_head = values[i];
    if leave {
      break @l;
    }
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the give reaches an initializer continuation inside the body and then the backedge"
    );
}

#[test]
fn a_mixed_branch_ignores_the_return_only_kill_but_keeps_the_continuing_one() {
    let source = br#"const count: u64 = 4_u64;

const left: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

const right: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, j: u64, stop: Bool, leave: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  if j < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @l {
    if stop {
      set i = i +wrap 1_u64;
      return 0_i32;
    } else {
      set j = j +wrap 1_u64;
    }
    let left_value = left[i];
    let right_value = right[j];
    if leave {
      break @l;
    }
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true, false],
        "the returning arm's i kill is non-continuing, while the other arm's j kill reaches the backedge"
    );
}

#[test]
fn a_nested_loop_own_break_carries_kills_to_the_outer_loop_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, leave_outer: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @outer {
    let at_head = values[i];
    loop @inner {
      set i = i +wrap 1_u64;
      break @inner;
    }
    if leave_outer {
      break @outer;
    }
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the inner break reaches a continuation inside the outer body and then its backedge"
    );
}

#[test]
fn a_counted_range_discharges_its_binder_and_safe_predecessor_indices() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  let total = 0_i32;
  for @items (i in 1_u64..4_u64) {
    let previous = i -wrap 1_u64;
    let current_value = values[i];
    let previous_value = values[previous];
    set total = total +wrap current_value;
    set total = total +wrap previous_value;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true, true],
        "the loop's range proves i < upper and lower <= i; the operation's facts derives the safe predecessor"
    );
}

#[test]
fn a_counted_range_does_not_prove_the_next_index_or_an_unrelated_carried_index() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(j: u64) -> result: i32 pure {
  let total = 0_i32;
  for @items (i in 0_u64..4_u64) {
    let next = i +wrap 1_u64;
    let current_value = values[i];
    let next_value = values[next];
    let unrelated = values[j];
    set total = total +wrap current_value;
    set total = total +wrap next_value;
    set total = total +wrap unrelated;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![true, false, false],
        "the loop's range is not general induction: next may equal upper and j is unrelated"
    );
}

#[test]
fn a_counted_upper_needs_an_independent_relation_to_the_storage_length() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(upper: u64) -> result: i32 pure {
  let total = 0_i32;
  for @items (i in 0_u64..upper) {
    let value = values[i];
    set total = total +wrap value;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "i < captured upper does not imply upper <= values.len"
    );
}

#[test]
fn killed_middles_preserve_survivor_consequences_in_counted_and_ordinary_flow() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  let upper = 4_u64;
  let total = 0_i32;
  for @items (i in 0_u64..upper) {
    set upper = 0_u64;
    let value = values[i];
    set total = total +wrap value;
  }
  return total;
}

fn ordinary(i: u64) -> result: i32 pure {
  let upper = 4_u64;
  if i < upper {
    set upper = 0_u64;
    return values[i];
  } else {
    return 0_i32;
  }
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
        "the capture equals four before the mutable source changes; that closed snapshot consequence remains true"
    );
    let ordinary = judgment(source, "ordinary");
    assert_eq!(
        ordinary
            .operations
            .iter()
            .map(|outcome| outcome.discharged)
            .collect::<Vec<_>>(),
        vec![true],
        "the ordinary write projects i < 4 before killing the mutable middle upper"
    );
}

#[test]
fn a_write_preserves_a_survivor_bound_derived_through_disequality_strengthening() {
    let source = br#"const count: u64 = 3_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32];

fn read(index: u64, middle: u64) -> result: i32 pure contract {
  requires index <= middle;
  requires index != middle;
  requires middle <= 3_u64;
} {
  set middle = 0_u64;
  return values[index];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "read");
    let [obligation] = summary.operations.as_slice() else {
        panic!("the one subscript must retain exactly one bounds obligation");
    };
    assert!(obligation.discharged);
}

#[test]
fn a_write_preserves_a_survivor_bound_derived_through_an_implicit_type_edge() {
    let source = br#"fn increment(value: u8, byte_limit: u8) -> result: u8 pure contract {
  requires value < byte_limit;
} {
  set byte_limit = 0_u8;
  return value + 1_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = accepted_judgment(source, "increment");
    let [obligation] = summary.operations.as_slice() else {
        panic!("the one exact addition must retain exactly one domain obligation");
    };
    assert!(obligation.discharged);
}

#[test]
fn a_counted_loop_with_mixed_exits_is_accepted() {
    let source = br#"enum Stop {
  Failed();
}

fn maybe(fail: Bool) -> result: Result<unit, Stop> pure {
  if fail {
    let stopped = Stop::Failed();
    return Err<unit, Stop>(error: stopped);
  }
  return Ok<unit, Stop>(value: unit);
}

fn mixed_edges(lower: u64, upper: u64, leave: Bool, fail: Bool) -> result: Result<unit, Stop> pure {
  for @zero (zero in 0_u64..0_u64) {
  }
  for @reversed (reversed in 2_u64..1_u64) {
  }
  for @singleton (singleton in 0_u64..1_u64) {
  }
  for @maximum (maximum in 18446744073709551614_u64..18446744073709551615_u64) {
  }
  let mutable_lower = lower;
  let mutable_upper = upper;
  for @mutated (at in mutable_lower..mutable_upper) {
    set mutable_lower = 0_u64;
    set mutable_upper = 0_u64;
    if leave {
      break @mutated;
    }
  }
  for @returning (at in 0_u64..1_u64) {
    if leave {
      return Ok<unit, Stop>(value: unit);
    }
  }
  for @propagating (at in 0_u64..1_u64) {
    let ignored = propagate maybe(fail: fail);
  }
  for @outer_counted (outer in 0_u64..1_u64) {
    for @inner_counted (inner in 0_u64..1_u64) {
      if leave {
        break @inner_counted;
      }
    }
  }
  loop @ordinary {
    for @breaking (at in 0_u64..1_u64) {
      if leave {
        break @ordinary;
      } else {
        break @breaking;
      }
    }
    break @ordinary;
  }
  return Ok<unit, Stop>(value: unit);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "mixed_edges").holds());
}

#[test]
fn a_contradictory_preheader_is_neutral_at_the_join() {
    let source = br#"const count: u64 = 1_u64;

const values: Array<i32, count> =[0_i32];

fn contradictory(left: u64, right: u64, choose: Bool) -> result: unit pure {
  if choose {
    if left < left {
    } else {
      return unit;
    }
  } else if right < right {
  } else {
    return unit;
  }
  for @impossible (i in 0_u64..1_u64) {
  }
  return unit;
}

fn joined(x: u64) -> result: i32 pure {
  let upper = 1_u64;
  if x < 0_u64 {
    let impossible = x;
  }
  let total = 0_i32;
  for @items (i in 0_u64..upper) {
    let item = values[i];
    set total = total +wrap item;
  }
  return total;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert!(judgment(source, "contradictory").holds());

    let joined = judgment(source, "joined");
    assert_eq!(joined.operations.len(), 1);
    assert!(joined.operations[0].discharged);
}

#[test]
fn a_break_free_zero_trip_counted_continuation_is_reachable_not_contradictory() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read() -> result: i32 pure {
  for @empty (i in 4_u64..4_u64) {
    let ignored = i;
  }
  return values[9_u64];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the real false-header edge prevents the ordinary break-free-loop contradictory join"
    );
}

#[test]
fn a_counted_body_fact_does_not_escape_through_the_zero_trip_edge() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64) -> result: i32 pure {
  for @maybe (n in 0_u64..1_u64) {
    if i < 4_u64 {
      let ignored = n;
    } else {
      return 0_i32;
    }
  }
  return values[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "the structural false edge contributes the pre-body state to the continuation join"
    );
}

#[test]
fn a_nested_counted_loop_kill_can_reach_an_outer_ordinary_loop_head() {
    let source = br#"const count: u64 = 4_u64;

const values: Array<i32, count> =[0_i32, 0_i32, 0_i32, 0_i32];

fn read(i: u64, leave: Bool) -> result: i32 pure {
  if i < 4_u64 {
  } else {
    return 0_i32;
  }
  loop @outer {
    for @inner (n in 0_u64..1_u64) {
      set i = i +wrap 1_u64;
      let ignored = n;
    }
    let at_head = values[i];
    if leave {
      break @outer;
    }
  }
  return 0_i32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(
        operation_flags(source, "read"),
        vec![false],
        "nested counted exhaustion reaches the outer continuation and then its backedge"
    );
}

#[test]
fn a_struct_field_base_renders_its_canonical_place_in_the_residual() {
    let source = br#"const count: u64 = 4_u64;

struct Holder {
  data: Array<u8, count>;
}

fn read(h: Holder, i: u64) -> result: u8 pure {
  return h.data[i];
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let outcomes = judgment(source, "read").operations;
    assert_eq!(outcomes.len(), 1);
    assert!(!outcomes[0].discharged);
    assert_eq!(outcomes[0].residual.as_deref(), Some("i < h.data.len"));
}
