//! What a certificate and a counted permission take as a fact of one
//! iteration [RANGE-5, PAR-2]: nothing that holds only because the iterations
//! before it completed.

use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule, UnsupportedSemanticFeature};

use super::super::loop_permission::{IterationProof, LoopDenial, LoopVerdict};
use super::super::permission::{Denial, FunctionPermissions, PermissionVerdict};
use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// The certificate every program here writes: no `use` step.
const APART: &str = ",\n    apart(i, j) {\n    }\n";

/// The permissions of `name` in the accepted program `source`.
pub(super) fn permissions(source: &str, name: &str) -> FunctionPermissions {
    accepted(source, |data| {
        data.permission
            .named(name)
            .expect("a checked function has permissions")
            .clone()
    })
}

/// What `read` reads of the accepted program `source`.
pub(super) fn accepted<T>(
    source: &str,
    read: impl FnOnce(&super::super::model::CheckedProgramData) -> T,
) -> T {
    let source = format!("{source}{MAIN}");
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(program) => read(&program.data),
        other => panic!("expected acceptance, got {other:?}"),
    })
}

/// What the RANGE-5 rejection of `source` says it did not separate.
fn not_apart(source: &str) -> String {
    let source = format!("{source}{MAIN}");
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("expected a RANGE-5 rejection, got {outcome:?}");
        };
        assert_eq!(issue.rule(), SemanticRule::Range5, "{issue:?}");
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

fn refused(permissions: &FunctionPermissions, position: usize) -> &LoopDenial {
    match &permissions.loops[position].verdict {
        LoopVerdict::Denied(denial) => denial,
        LoopVerdict::PermittedEligible => panic!("the loop is permitted: {permissions:?}"),
    }
}

/// Loop `position` is refused because `proof` rests on another iteration.
fn rests_on_another(permissions: &FunctionPermissions, position: usize, proof: IterationProof) {
    let denial = refused(permissions, position);
    assert!(
        matches!(denial, LoopDenial::RestsOnAnotherIteration { proof: found, .. } if *found == proof),
        "{denial:?}"
    );
}

const INNER_AFFINE: &str = r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let y = 0_u64;
    for (
      r in 0_u64..2_u64,
      invariant behind: y <= done
    ) {
      if 0_u64 < y {
        let at = order^[k];
        if at < out^.len {
          set out^[at] = k;
        }
      }
      set y = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

const OPERATION_INTERVAL: &str = r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  for (
    k in 0_u64..count,
    invariant small: k <= 1_u64,
    apart(i, j) {
    }
  ) {
    let scaled = k * 4_u64;
    let base = scaled + 4_u64;
    let square = k *wrap k;
    let r = base -wrap square;
    if r < out^.len {
      set out^[r] = k;
    }
    if k >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const LOCAL: &str = r#"fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    invariant near: k <= done;
    let at = order^[k];
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// `small` holds from one iteration alone, and it separates the writes.
const KEPT_INNER: &str = r#"fn trail(count: u64, limit: u64, out: &[u64]) -> result: unit writes(out) contract {
  requires count <= 1000_u64;
  requires limit <= 9_u64;
} {
  for (
    k in 0_u64..count,
    invariant bounded: limit <= 9_u64,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y <= r
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = y +wrap 1_u64;
    }
  }
  return unit;
}
"#;

const RANGE_OBLIGATION: &str = r#"fn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < data^.len
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      let v = data^[at];
      set out^[k] = v;
    }
    let here = seen^[k];
    if here >= data^.len {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const RANGE_KEPT: &str = r#"fn kept(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 9_u64
  ) {
    let here = seen^[k];
    if here >= 9_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
    set out^[k] = here;
  }
  return 0_u64;
}
"#;

const NESTED_CERTIFICATE: &str = r#"fn nested(count: u64, order: &[u64]) -> result: u64 reads(order) contract {
  requires count <= order^.len;
} {
  for (
    p in 0_u64..count,
    invariant forall distinct(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]
  ) {
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    for (
      k in 0_u64..p,
      apart(i, j) {
        use distinct(i, j);
        use distinct(j, i);
      }
    ) {
      let at = order^[k];
      if at < 16_u64 {
        set own.inner[at] = k;
      }
    }
    let here = order^[p];
    for (
      q in 0_u64..p,
      invariant forall fresh(y in 0_u64..q): here != order^[y]
    ) {
      let other = order^[q];
      if here == other {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#;

pub(super) const NESTED_PAIR: &str = r#"fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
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
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    if p >= 1_u64 {
      stamp(part: &own.inner[0_u64..a], value: 1_u64);
      stamp(part: &own.inner[b..16_u64], value: 2_u64);
    }
    let reached = p + a;
    if reached > b {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const CONSTRUCTED: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] == 0_u64
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let v = seen^[before];
      let cells = array_filled::<u64, 1>(value: v);
      let zeroes = Zeroes(cells: cells);
      set out^[k] = zeroes.cells[0_u64];
    }
    let here = seen^[k];
    if here != 0_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

const CONSTRUCTED_ALONE: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= out^.len;
} {
  for (k in 0_u64..count) {
    let cells = array_filled::<u64, 1>(value: 0_u64);
    let zeroes = Zeroes(cells: cells);
    set out^[k] = zeroes.cells[0_u64];
  }
  return 0_u64;
}
"#;

/// `zeroes` is well formed because `settled` returned, and the first two
/// statements of the body share no storage.
pub(super) const CONSTRUCTED_AFTER: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result == 0_u64;
} {
  loop @spin {
    if value == 0_u64 {
      return value;
    }
  }
}

fn built(value: u64) -> result: u64 pure {
  let cells = array_filled::<u64, 1>(value: value);
  let one = settled(value: value);
  let zeroes = Zeroes(cells: cells);
  let first = zeroes.cells[0_u64];
  let sum = first +wrap one;
  return sum;
}
"#;

/// `same` requires `k <= done`, which only `counted` gives, and ensures it.
const CALLED: &str = r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
  ensures result <= done;
} {
  return k;
}

fn trail(count: u64, order: &[u64], out: &[u64]) -> result: u64 reads(order), writes(out) contract {
  requires count <= order^.len;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let low = same(k: k, done: done);
    invariant near: k <= done;
    let at = order^[k];
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// The same function called where the binder's range gives its requirement.
const CALLED_ALONE: &str = r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
  ensures result <= done;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let at = same(k: k, done: count);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// `pick` requires `low` of the payload while `choice` holds `Held`.
const CALLED_ROUTED: &str = r#"struct Small {
  amount: u64;
  invariant low(small): small.amount <= 9_u64;
}

enum Choice {
  Held(small: Small);
}

fn pick(k: u64, choice: Choice) -> result: u64 pure contract {
  ensures result == k;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let small = Small(amount: 0_u64);
    let choice = Choice::Held(small: small);
    let at = pick(k: k, choice: choice);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// `pick` requires a Boolean value, which is no comparison.
const CALLED_BOOLEAN: &str = r#"fn pick(k: u64, open: Bool) -> result: u64 pure contract {
  requires open;
  ensures result == k;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let open = k < count;
    let at = pick(k: k, open: open);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// `settled` requires a range fact that only the header's `low` gives.
const CALLED_RANGE: &str = r#"fn settled(n: u64, seen: &[u64]) -> result: u64 pure contract {
  requires n <= seen^.len;
  requires forall zero(x in 0_u64..n): seen^[x] == 0_u64;
  ensures result == n;
} {
  return n;
}

fn trail(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] == 0_u64,
    apart(i, j) {
    }
  ) {
    let at = settled(n: k, seen: seen);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    let here = seen^[k];
    if here != 0_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

#[test]
fn an_inner_loops_invariant_proved_from_earlier_iterations_separates_nothing() {
    let range = INNER_AFFINE.replace(
        "invariant behind: y <= done",
        "invariant forall behind(x in 0_u64..order^.len) when order^[x] <= order^[x]: y <= done",
    );
    assert_ne!(range, INNER_AFFINE);
    for source in [INNER_AFFINE, range.as_str()] {
        let pair = not_apart(source);
        assert!(
            pair.contains("one iteration by itself does not prove"),
            "{pair}"
        );
        assert!(pair.contains("y <= done"), "{pair}");
    }
}

#[test]
fn a_local_invariant_proved_from_earlier_iterations_separates_nothing() {
    let pair = not_apart(LOCAL);
    assert!(
        pair.contains("one iteration by itself does not prove"),
        "{pair}"
    );
    assert!(pair.contains("k <= done"), "{pair}");
}

#[test]
fn an_operand_interval_known_from_earlier_iterations_separates_nothing() {
    not_apart(OPERATION_INTERVAL);
}

#[test]
fn a_loop_whose_writes_only_a_refused_certificate_would_separate_stays_sequential() {
    for source in [INNER_AFFINE, LOCAL] {
        let sequential = source.replace(APART, "\n");
        assert_ne!(sequential, source);
        let judged = permissions(&sequential, "trail");
        let denial = refused(&judged, 0);
        assert!(
            matches!(denial, LoopDenial::SharedWrite { .. }),
            "{denial:?}"
        );
    }
}

#[test]
fn an_inner_loops_invariant_one_iteration_proves_separates_its_writes() {
    permitted(&permissions(KEPT_INNER, "trail"), 0);
}

#[test]
fn a_loop_whose_range_invariant_proves_a_body_obligation_is_refused() {
    rests_on_another(
        &permissions(RANGE_OBLIGATION, "looked"),
        0,
        IterationProof::Obligation,
    );
    // The invariant alone costs nothing: no obligation of this body uses it.
    permitted(&permissions(RANGE_KEPT, "kept"), 0);
}

#[test]
fn a_loop_whose_range_invariant_proves_a_constructions_invariant_is_refused() {
    rests_on_another(
        &permissions(CONSTRUCTED, "built"),
        0,
        IterationProof::Obligation,
    );
    permitted(&permissions(CONSTRUCTED_ALONE, "built"), 0);
}

#[test]
fn a_construction_never_overlaps_the_call_whose_return_proves_its_invariant() {
    let judged = permissions(CONSTRUCTED_AFTER, "built");
    let after = judged
        .pairs
        .iter()
        .find(|pair| pair.first.callee_name == "settled")
        .expect("the ledger reports the call and the construction");
    assert!(
        matches!(
            after.verdict,
            PermissionVerdict::Denied(Denial::RestsOnFirst { .. })
        ),
        "{after:?}"
    );
}

#[test]
fn a_loop_whose_invariant_a_certificate_inside_uses_is_refused_alone() {
    let judged = permissions(NESTED_CERTIFICATE, "nested");
    rests_on_another(&judged, 0, IterationProof::Certificate);
    permitted(&judged, 1);
    // The same certificate from a requirement holds in every iteration.
    let required = NESTED_CERTIFICATE
        .replace(
            "  requires count <= order^.len;\n",
            "  requires count <= order^.len;\n  requires forall distinct(x in 0_u64..count, y in 0_u64..x): order^[x] != order^[y];\n",
        )
        .replace(
            "for (\n    p in 0_u64..count,\n    invariant forall distinct(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]\n  ) {",
            "for (p in 0_u64..count) {",
        );
    assert!(!required.contains("invariant forall distinct"));
    let judged = permissions(&required, "nested");
    permitted(&judged, 0);
    permitted(&judged, 1);
}

/// Both cannot overlap: a later iteration may run the pair before the
/// iterations that establish what separates it. The loop does.
#[test]
fn two_statements_a_permitted_loops_invariant_separates_do_not_overlap() {
    let judged = permissions(NESTED_PAIR, "nested");
    let pair = judged
        .pairs
        .iter()
        .find(|pair| pair.first.callee_name == "stamp" && pair.second.callee_name == "stamp")
        .expect("the two calls are adjacent");
    assert!(
        matches!(
            pair.verdict,
            PermissionVerdict::Denied(Denial::SeparationRestsOnIteration { .. })
        ),
        "{judged:?}"
    );
    assert!(judged.runs.is_empty(), "{judged:?}");
    permitted(&judged, 0);
    // A loop another rule refuses is sequential, so the pair keeps what its
    // invariant says.
    let sequential = NESTED_PAIR.replace(
        "    let reached = p + a;\n",
        "    let p_probe = opaque_u64(value: p);\n    if p_probe == 900_u64 {\n      return 1_u64;\n    }\n    let reached = p + a;\n",
    ) + "\nfn opaque_u64(value: u64) -> result: u64 pure {\n  return value;\n}\n";
    let judged = permissions(&sequential, "nested");
    assert!(
        matches!(refused(&judged, 0), LoopDenial::Exit { .. }),
        "{judged:?}"
    );
    assert!(
        judged
            .pairs
            .iter()
            .any(|pair| pair.first.callee_name == "stamp"
                && pair.second.callee_name == "stamp"
                && pair.verdict.is_eligible()),
        "{judged:?}"
    );
    // Nor does the loop's permission depend on whether the two may overlap.
    let ordered = NESTED_PAIR
        .replace(
            "fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {",
            "fn stamp(part: &[u64], value: u64) -> result: u64 writes(part) {",
        )
        .replace("  return unit;\n}\n\nfn nested", "  return value;\n}\n\nfn nested")
        .replace(
            "      stamp(part: &own.inner[0_u64..a], value: 1_u64);\n      stamp(part: &own.inner[b..16_u64], value: 2_u64);\n",
            "      let one = stamp(part: &own.inner[0_u64..a], value: 1_u64);\n      let two = stamp(part: &own.inner[b..16_u64], value: one);\n",
        );
    assert!(ordered.contains("value: one"));
    let judged = permissions(&ordered, "nested");
    assert!(
        judged
            .pairs
            .iter()
            .all(|pair| pair.first.callee_name != "stamp"
                || pair.second.callee_name != "stamp"
                || !pair.verdict.is_eligible()),
        "{judged:?}"
    );
    permitted(&judged, 0);
}

/// `follows` rests on `counted`, and so many reads stand before it that its
/// proof in one execution reaches a ceiling [RANGE-3]: seventeen select 289
/// instances of `level`. The one write is separated without it.
fn crowded(reads: usize) -> String {
    let guards = (0..reads)
        .map(|cell| format!("    if cells^[{cell}_u64] > 5_u64 {{\n      return done;\n    }}\n"))
        .collect::<String>();
    format!(
        "fn trail(count: u64, cells: &[u64], out: &[u64]) -> result: u64 reads(cells), writes(out) contract {{
  requires cells^.len == 40_u64;
  requires count <= out^.len;
  requires forall level(x in 0_u64..cells^.len, y in 0_u64..cells^.len): cells^[x] == cells^[y];
}} {{
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {{
    }}
  ) {{
    set out^[k] = 1_u64;
{guards}    invariant follows: done <= k;
    set done = done +wrap 1_u64;
  }}
  return done;
}}
"
    )
}

#[test]
fn a_ceiling_met_proving_a_body_fact_again_is_a_rejection_that_names_it() {
    permissions(&crowded(12), "trail");
    let pair = not_apart(&crowded(17));
    assert!(pair.contains("256 instances"), "{pair}");
    assert!(pair.contains("done <= k"), "{pair}");
    // What an operation requires is proved again at the same cost, and moving
    // every operation ahead of the reads admits the loop, as the repair says.
    let follows = "    invariant follows: done <= k;\n";
    let next = "    let next = k + 1_u64;\n";
    let pair = not_apart(&crowded(17).replace(follows, next));
    assert!(pair.contains("256 instances"), "{pair}");
    assert!(pair.contains("k + 1_u64"), "{pair}");
    let write = "    set out^[k] = 1_u64;\n";
    let ahead = crowded(17)
        .replace(follows, "")
        .replace("set done = done +wrap 1_u64;", "set done = next;")
        .replace(write, &format!("{next}{write}"));
    assert!(ahead.contains(next) && ahead.contains("set done = next;"));
    permissions(&ahead, "trail");
}

/// `wide` holds because `done` is not negative, and forming its sums exceeds
/// this checker's arithmetic. `place` is the element each iteration writes.
fn wide(place: &str) -> String {
    format!(
        "fn trail(count: u64, xs: &[i64], out: &[u64]) -> result: unit reads(xs), writes(out) contract {{
  requires 0_u64 < xs^.len;
  requires 0_u64 < out^.len;
  requires count <= out^.len;
  requires forall zero(x in 0_u64..xs^.len): xs^[x] == 0_i64;
}} {{
  let x = xs^[0_u64];
  let first = x * 9223372036854775807_i64;
  let second = first * 9223372036854775807_i64;
  let large = second + second;
  let done = 0_i64;
  for (
    k in 0_u64..count,
    invariant counted: 0_i64 <= done,
    apart(i, j) {{
    }}
  ) {{
    invariant wide: large + large <= large + large + done;
    set out^[{place}] = 1_u64;
    set done = 1_i64;
  }}
  return unit;
}}
"
    )
}

#[test]
fn arithmetic_this_checker_lacks_matters_only_where_the_certificate_fails() {
    permissions(&wide("k"), "trail");
    let source = format!("{}{MAIN}", wide("0_u64"));
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::Unsupported { unsupported, .. } = outcome else {
            panic!("expected an unsupported capability, got {outcome:?}");
        };
        assert_eq!(
            unsupported.feature(),
            UnsupportedSemanticFeature::RangeArithmetic
        );
    });
}

#[test]
fn what_a_call_ensures_is_a_fact_only_where_one_iteration_proves_its_requirements() {
    let pair = not_apart(CALLED);
    assert!(pair.contains("k <= done"), "{pair}");
    assert!(pair.contains("what `same(k: k, done: done)`"), "{pair}");
    // The same call ahead of a loop inside, whose invariant would then hold
    // on its backedge.
    let (same, _) = CALLED.split_once("fn trail").expect("the callee is first");
    let inner = format!("{same}{INNER_AFFINE}").replace(
        "    let y = 0_u64;\n",
        "    let low = same(k: k, done: done);\n    let y = 0_u64;\n",
    );
    assert!(inner.contains("let low"));
    let pair = not_apart(&inner);
    assert!(pair.contains("y <= done"), "{pair}");
    let pair = not_apart(CALLED_RANGE);
    assert!(pair.contains("what `settled(n: k, seen: seen)`"), "{pair}");
    permitted(&permissions(CALLED_ALONE, "trail"), 0);
    // One iteration has the range fact where the function requires it.
    let required = CALLED_RANGE.replace(
        "  requires count <= seen^.len;\n",
        "  requires count <= seen^.len;\n  requires forall known(x in 0_u64..seen^.len): seen^[x] == 0_u64;\n",
    );
    assert_ne!(required, CALLED_RANGE);
    permissions(&required, "trail");
}

#[test]
fn what_a_call_ensures_is_no_fact_where_a_requirement_is_routed_or_no_comparison() {
    for (source, requirement, call) in [
        (
            CALLED_ROUTED,
            "  invariant low(small): small.amount <= 9_u64;\n",
            "what `pick(k: k, choice: choice)`",
        ),
        (
            CALLED_BOOLEAN,
            "  requires open;\n",
            "what `pick(k: k, open: open)`",
        ),
    ] {
        let pair = not_apart(source);
        assert!(pair.contains(call), "{pair}");
        // Nothing else keeps the two writes from being apart.
        let without = source.replace(requirement, "");
        assert_ne!(without, source);
        permitted(&permissions(&without, "trail"), 0);
    }
}
