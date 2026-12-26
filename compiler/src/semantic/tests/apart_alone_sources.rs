//! Further sources of a fact one iteration does not have [RANGE-5, PAR-2],
//! beside those `apart_alone` covers, and further loops that keep theirs.

use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

use super::super::loop_permission::{LoopDenial, LoopVerdict};
use super::super::permission::{Denial, FunctionPermissions, PermissionVerdict};
use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The permissions of `name` in the accepted program `source`.
fn permissions(source: &str, name: &str) -> FunctionPermissions {
    let source = format!("{source}{MAIN}");
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(program) => program
            .data
            .permission
            .named(name)
            .expect("a checked function has permissions")
            .clone(),
        other => panic!("expected acceptance, got {other:?}\n{source}"),
    })
}

/// The certificate of `source` is rejected for two accesses left overlapping;
/// answers with what the rejection says it did not separate.
fn not_apart(source: &str) -> String {
    let source = format!("{source}{MAIN}");
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!(
                "expected a RANGE-5 rejection, accepted: {}\n{source}",
                matches!(outcome, SemanticOutcome::Complete(_))
            );
        };
        assert_eq!(issue.rule(), SemanticRule::Range5, "{issue:?}\n{source}");
        let SemanticIssueKind::UndischargedApart { pair, .. } = issue.kind() else {
            panic!("expected an unproved certificate, got {issue:?}");
        };
        pair.clone()
    })
}

fn permitted(permissions: &FunctionPermissions, position: usize) {
    let judged = &permissions.loops[position];
    assert_eq!(judged.verdict, LoopVerdict::PermittedEligible, "{judged:?}");
}

fn rests_on_another(permissions: &FunctionPermissions, position: usize) {
    let judged = &permissions.loops[position];
    assert!(
        matches!(
            judged.verdict,
            LoopVerdict::Denied(LoopDenial::RestsOnAnotherIteration { .. })
        ),
        "{judged:?}"
    );
}

/// A certified loop whose body runs `before` and then writes the element
/// `order^[k]` names, which nothing keeps apart from another iteration's.
fn scattered(before: &str, write: &str) -> String {
    format!(
        "fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {{
  requires count <= order^.len;
}} {{
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {{
    }}
  ) {{
{before}    let at = order^[k];
    if at < out^.len {{
{write}    }}
    set done = done +wrap 1_u64;
  }}
  return done;
}}
"
    )
}

const WRITE: &str = "      set out^[at] = k;\n";

/// `done - k` has a value only where `counted` holds. In an execution that
/// starts with `done` at zero it would be `0 - k`, and the range of its type
/// then says `k` is zero in both executions.
///
/// Reference: RANGE-5's definition of what a certificate shows. With `order`
/// holding one slot twice, two iterations write one element of `out`, so the
/// certificate is false.
#[test]
fn a_result_defined_only_through_earlier_iterations_separates_nothing() {
    not_apart(&scattered("", WRITE));
    not_apart(&scattered(
        "    let spare = done - k;\n    let low = imin(spare, 5_u64);\n",
        WRITE,
    ));
}

/// The same difference, stored and read back.
#[test]
fn a_stored_result_defined_only_through_earlier_iterations_separates_nothing() {
    let guarded = "      let probe = opaque_u64(value: stored);\n      if probe <= 5_u64 {\n        set out^[at] = k;\n      }\n";
    let stored = |value: &str| {
        format!(
            "    let cells = array_filled::<u64, 1>(value: 0_u64);\n    set cells[0_u64] = {value};\n    let stored = cells[0_u64];\n"
        )
    };
    let opaque = "\nfn opaque_u64(value: u64) -> result: u64 pure {\n  return value;\n}\n";
    not_apart(&(scattered(&stored("k"), guarded) + opaque));
    not_apart(&(scattered(&stored("done - k"), guarded) + opaque));
}

/// A window that `done` calls filled: as many elements as `counted` says the
/// iterations before this one counted, and none where `done` starts at zero.
const FILLED: &str = "    let own = slots_new::<u64, 4>();
    for (
      r in 0_u64..BOUND,
      invariant grown: own.len == r
    ) {
      place_back(window: &own, value: r);
    }
";

/// `scattered` with few iterations, so that every form below is defined in
/// order.
fn few(before: &str, write: &str) -> String {
    let source = scattered(before, write);
    let bounded = source.replace(
        "  requires count <= order^.len;\n",
        "  requires count <= order^.len;\n  requires count <= 4_u64;\n",
    );
    assert_ne!(bounded, source);
    bounded
}

/// Each further form that yields a value or a length only where its own
/// requirement holds, which here only `counted` proves. Taken as the form
/// gives it in an execution that starts with `done` at zero, each would
/// contradict its type and separate the writes.
#[test]
fn no_partial_form_defined_only_through_earlier_iterations_separates() {
    let taken = FILLED.replace("BOUND", "done")
        + "    if 0_u64 < k {\n      let popped = take_back(window: &own);\n    }\n";
    let forms = [
        (
            "    if 0_u64 < k {\n      let rest = 5_u64 % done;\n    }\n",
            "`5_u64 % done`",
        ),
        (
            "    if 0_u64 < k {\n      let wide = 256_u64 - done;\n      let narrow = cvt::<u64, u8>(wide);\n      let high = imax(narrow, 5_u8);\n    }\n",
            "`cvt::<u64, u8>(wide)`",
        ),
        (
            "    let part = &order^[k..done];\n    let n = part^.len;\n    let low = imin(n, 5_u64);\n",
            "`&order^[k..done]`",
        ),
        (taken.as_str(), "`take_back(window: &own)`"),
    ];
    let mut wrong = Vec::new();
    for (before, step) in forms {
        let source = format!("{}{MAIN}", few(before, WRITE));
        with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::SourceIssue { issue, .. }
                if matches!(issue.kind(), SemanticIssueKind::UndischargedApart { pair, .. }
                    if pair.contains(&format!("what {step}"))) => {}
            SemanticOutcome::Complete(_) => wrong.push(format!("{step} is accepted")),
            other => wrong.push(format!("{step}: {other:?}")),
        });
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The same forms where one iteration proves what they require: what they
/// yield is the element each iteration writes, and it separates the writes.
#[test]
fn each_partial_form_one_iteration_defines_separates() {
    let taken = FILLED.replace("BOUND", "k")
        + "    place_back(window: &own, value: k);\n    let slot = take_back(window: &own);\n";
    for before in [
        "    let slot = k + 1_u64;\n",
        "    let narrow = cvt::<u64, u8>(k);\n    let slot = cvt::<u8, u64>(narrow);\n",
        "    let part = &order^[0_u64..k];\n    let slot = part^.len;\n",
        taken.as_str(),
    ] {
        let source =
            few(before, "      set out^[slot] = k;\n").replace("if at < out^", "if slot < out^");
        permissions(&source, "trail");
    }
}

/// A difference one iteration defines by itself leaves writes at the binder
/// apart.
#[test]
fn a_result_one_iteration_defines_keeps_its_certificate() {
    let source = scattered(
        "    let spare = count - k;\n    let low = imin(spare, 5_u64);\n",
        "      set out^[k] = low;\n",
    )
    .replace("if at < out^.len", "if k < out^.len");
    // The permission is another matter: the ordinary proof of `count - k` may
    // use `counted`.
    permissions(&source, "trail");
}

/// Every requirement of a call counts, not only the first.
#[test]
fn one_unproved_requirement_beside_a_proved_one_keeps_what_a_call_ensures_out() {
    let source = |second: &str| {
        let scattered = scattered(
            &format!(
                "    let slot = pick(k: k, most: count, done: {second});\n    invariant here: slot == k;\n"
            ),
            "      set out^[slot] = k;\n",
        )
        .replace("if at < out^.len", "if slot < out^.len");
        format!(
            "fn pick(k: u64, most: u64, done: u64) -> result: u64 pure contract {{
  requires k <= most;
  requires k <= done;
  ensures result == k;
}} {{
  return k;
}}

{scattered}"
        )
    };
    not_apart(&source("done"));
    permitted(&permissions(&source("count"), "trail"), 0);
}

/// A call owes the type invariant of a struct it is handed [TYPE-11, FN-8],
/// and one execution of the body builds a struct that breaks it: `ordered`
/// holds of `Span(low: k, high: done)` only through `counted`. The written
/// requirements hold in every execution. What the call ensures names integer
/// parameters, since a field outside an element is no range term [RANGE-1].
#[test]
fn a_type_invariant_only_earlier_iterations_give_keeps_what_a_call_ensures_out() {
    let source = |high: &str, stated: &str, write: &str| {
        let before = format!(
            "    let span = Span(low: k, high: {high});\n    let low = base(span: &span, k: k, most: {high});\n    invariant {stated};\n"
        );
        format!(
            "struct Span {{
  low: u64;
  high: u64;
  invariant ordered(span): span.low <= span.high;
}}

fn base(span: &Span, k: u64, most: u64) -> result: u64 reads(span.low) contract {{
  requires k == span^.low;
  requires most == span^.high;
  ensures result == k;
  ensures result <= most;
}} {{
  return span^.low;
}}

{}",
            scattered(&before, write)
        )
    };
    not_apart(&source("done", "near: k <= done", WRITE));
    // One iteration proves the same invariant of `Span(low: k, high: count)`.
    let kept = source("count", "here: low == k", "      set out^[low] = k;\n")
        .replace("if at < out^.len", "if low < out^.len");
    permitted(&permissions(&kept, "trail"), 0);
}

/// The inner loop drops `behind`, keeps `small`, leaves by a `break` and
/// repeats by a `continue`: what the dropped round recorded must not remain,
/// and `small` still separates the write after the loop.
#[test]
fn an_invariant_kept_beside_a_dropped_one_separates_after_a_break() {
    let source = "fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    let z = 0_u64;
    loop @walk (
      invariant behind: z <= done,
      invariant small: y <= 3_u64
    ) {
      if 3_u64 <= y {
        break;
      }
      set y = y +wrap 1_u64;
      set z = k;
      continue @walk;
    }
    let at = base +wrap y;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
";
    permissions(source, "trail");
    // Without `small` nothing bounds `y`, so nothing separates the writes.
    not_apart(&source.replace(
        "      invariant behind: z <= done,\n      invariant small: y <= 3_u64\n",
        "      invariant behind: z <= done\n",
    ));
}

/// The body's obligation, in each form [RANGE-2] leaves to the range
/// judgment, that only the loop's own range header invariant proves.
#[test]
fn every_obligation_left_to_the_range_judgment_rests_on_a_range_invariant() {
    let source = |goal: &str| {
        format!(
            "fn need(at: u64, most: u64) -> result: u64 pure contract {{
  requires at < most;
}} {{
  return at;
}}

fn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {{
  requires count <= seen^.len;
  requires count <= out^.len;
}} {{
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < data^.len
  ) {{
    if 0_u64 < k {{
      let before = k - 1_u64;
      let at = seen^[before];
{goal}      set out^[k] = v;
    }}
    let here = seen^[k];
    if here >= data^.len {{
      loop @spin {{
        let idle = 0_u64;
      }}
    }}
  }}
  return 0_u64;
}}
"
        )
    };
    for goal in [
        "      let v = data^[at];\n",
        "      let v = at + 1_u64;\n",
        "      let v = need(at: at, most: data^.len);\n",
        "      invariant mid: at < data^.len;\n      let v = data^[at];\n",
    ] {
        rests_on_another(&permissions(&source(goal), "looked"), 0);
    }
    // No proof of this body uses the invariant.
    permitted(&permissions(&source("      let v = at;\n"), "looked"), 0);
}

/// `near` alone keeps the two ranges of `own` apart, once `p` is at least 1.
const STAMPS: &str = "fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
  let n = part^.len;
  for (i in 0_u64..n) {
    set part^[i] = value;
  }
  return unit;
}

fn nested(count: u64, a: u64, b: u64) -> result: u64 pure contract {
  requires a <= 16_u64;
  requires b <= 15_u64;
  requires count <= 1000_u64;
  requires a <= b + 1_u64;
} {
  for (
    p in 0_u64..count,
    invariant near: p + a <= b + 1_u64
  ) {
    if p >= 1_u64 {
BODY    }
    let reached = p + a;
    if reached > b {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
";

/// The runs of `permissions` that hold two calls of `stamp` or more, by how
/// many each holds.
fn stamped_together(permissions: &FunctionPermissions) -> Vec<usize> {
    permissions
        .runs
        .iter()
        .map(|run| {
            run.sites
                .iter()
                .filter(|site| site.callee_name == "stamp")
                .count()
        })
        .filter(|stamps| *stamps >= 2)
        .collect()
}

/// [PAR-1] a run overlaps every two of its members, so the separation of the
/// first and the third counts although they are not adjacent. The invariant of
/// the permitted loop proves it, so the third joins no run with the first.
#[test]
fn two_members_that_are_not_adjacent_do_not_overlap_by_the_loops_invariant() {
    let source = STAMPS.replace(
        "BODY",
        "      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      let other = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      stamp(part: &own.inner[0_u64..a], value: 1_u64);
      stamp(part: &other.inner[0_u64..16_u64], value: 2_u64);
      stamp(part: &own.inner[b..16_u64], value: 3_u64);
",
    );
    let judged = permissions(&source, "nested");
    permitted(&judged, 0);
    assert_eq!(stamped_together(&judged), [2], "{judged:?}");
    let same = permissions(
        &STAMPS.replace(
            "BODY",
            "      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      let other = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      stamp(part: &own.inner[0_u64..4_u64], value: 1_u64);
      stamp(part: &other.inner[0_u64..16_u64], value: 2_u64);
      stamp(part: &own.inner[4_u64..16_u64], value: 3_u64);
",
        ),
        "nested",
    );
    assert_eq!(stamped_together(&same), [3], "{same:?}");
}

/// The pair stands in a loop inside, which has no invariant of its own. Both
/// loops are permitted, and the outer one's invariant separates the pair, so
/// the pair does not overlap.
#[test]
fn a_pair_in_a_loop_inside_does_not_overlap_by_the_outer_loops_invariant() {
    let source = STAMPS.replace(
        "BODY",
        "      for (q in 0_u64..2_u64) {
        let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
        stamp(part: &own.inner[0_u64..a], value: 1_u64);
        stamp(part: &own.inner[b..16_u64], value: 2_u64);
      }
",
    );
    let judged = permissions(&source, "nested");
    permitted(&judged, 0);
    permitted(&judged, 1);
    let pair = judged
        .pairs
        .iter()
        .find(|pair| pair.first.callee_name == "stamp" && pair.second.callee_name == "stamp")
        .expect("the two calls are a pair");
    assert!(
        matches!(
            pair.verdict,
            PermissionVerdict::Denied(Denial::SeparationRestsOnIteration { .. })
        ),
        "{judged:?}"
    );
    assert_eq!(stamped_together(&judged), [0; 0], "{judged:?}");
}
