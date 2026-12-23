//! [PAR-1] layers taken together, where the fact an outer layer rests on comes
//! by a route `apart_together` does not take: a range clause a call ensures, a
//! fact two layers each give, a loop that yields and is certified itself, and
//! a pair two arms deep.
//!
//! The reference is the rule's own sentence: each certificate and each path
//! disjointness is derived with no fact established by a statement or
//! iteration before any of the overlapped ones the access lies in. No program
//! here runs.

use super::super::loop_permission::LoopVerdict;
use super::super::permission::FunctionPermissions;
use super::with_semantics;
use crate::SemanticOutcome;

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
        other => panic!("expected acceptance, got {other:?}"),
    })
}

/// Whether each counted loop is permitted, in source order.
fn loops(permissions: &FunctionPermissions) -> Vec<bool> {
    permissions
        .loops
        .iter()
        .map(|judged| judged.verdict == LoopVerdict::PermittedEligible)
        .collect()
}

/// Whether the two calls may overlap: in one run, or as a pair.
fn overlap(permissions: &FunctionPermissions, names: [&str; 2]) -> bool {
    permissions.runs.iter().any(|run| {
        names
            .iter()
            .all(|name| run.sites.iter().any(|site| site.callee_name == *name))
    }) || eligible(permissions, names)
}

fn eligible(permissions: &FunctionPermissions, [first, second]: [&str; 2]) -> bool {
    permissions.pairs.iter().any(|pair| {
        pair.first.callee_name == first
            && pair.second.callee_name == second
            && pair.verdict.is_eligible()
    })
}

const CALLEES: &str = "fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  if value < 4_u64 {
    return value;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn vouched(seen: &[u64]) -> result: u64 reads(seen) contract {
  requires 1_u64 <= seen^.len;
  ensures forall small(x in 0_u64..1_u64): seen^[x] < 4_u64;
} {
  let near = seen^[0_u64];
  if near < 4_u64 {
    return near;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn sort_n(n: u64) -> result: Result<u64, u64> pure {
  return Ok<u64, u64>(value: n);
}

fn peek(cell: &u64) -> result: u64 reads(cell) {
  return cell^;
}

fn other(value: u64) -> result: u64 pure {
  return value;
}

";

/// A certified loop whose iteration `k` writes `out^[4 * k]` and then runs
/// `inner`.
fn spread(inner: &str) -> String {
    format!(
        "{CALLEES}fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {{
  requires count <= 1000_u64;
  requires steps <= seen^.len;
  requires 1_u64 <= seen^.len;
}} {{
  for (
    k in 0_u64..count,
    apart(a, b) {{
    }}
  ) {{
    let base = k * 4_u64;
    if base < out^.len {{
      set out^[base] = k;
    }}
{inner}  }}
  let last = seen^[0_u64];
  return last;
}}
"
    )
}

/// `statements` run where `p` is `base + seen^[0]`, inside `out`.
fn at_first(statements: &str) -> String {
    format!(
        "    let at = seen^[0_u64];
    if at < 4000_u64 {{
      let p = base + at;
      if p < out^.len {{
{statements}      }}
    }}
"
    )
}

/// The access, which `at < 4` keeps in the outer iteration's four elements.
const ACCESS: &str = "        invariant small: at < 4_u64;
        let two = peek(cell: &out^[p]);
";

/// [`ACCESS`] in two more blocks.
const DEEPER: &str = "            invariant small: at < 4_u64;
            let two = peek(cell: &out^[p]);
";

/// What `vouched` ensures is a range clause over storage both it and the
/// access only read.
#[test]
fn a_range_clause_an_earlier_call_ensures_is_withheld() {
    let source = spread(&at_first(&format!(
        "        let one = vouched(seen: seen);\n{ACCESS}"
    )));
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!overlap(&judged, ["vouched", "peek"]), "{judged:?}");
    // Without a use of the clause nothing is withdrawn.
    let guarded = source
        .replace("if at < 4000_u64", "if at < 4_u64")
        .replace("        invariant small: at < 4_u64;\n", "");
    let judged = permissions(&guarded, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(overlap(&judged, ["vouched", "peek"]), "{judged:?}");
}

/// Either the inner loop's invariant or the call's `ensures` bounds `at`. The
/// certificate holds beside the loop and beside the run, not beside both: the
/// loop, which is the outer of the two, keeps its permission.
#[test]
fn a_loop_and_a_run_that_each_give_the_fact_do_not_both_overlap() {
    let judged = permissions(
        &spread(&format!(
            "    for (
      j in 0_u64..steps,
      invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
    ) {{
      if 0_u64 < j {{
        let at = seen^[0_u64];
        if at < 4000_u64 {{
          let p = base + at;
          if p < out^.len {{
            let one = settled(value: at);
{DEEPER}          }}
        }}
      }}
      let near = seen^[j];
      if near >= 4_u64 {{
        loop @spin {{
          let idle = 0_u64;
        }}
      }}
    }}
"
        )),
        "spread",
    );
    assert_eq!(loops(&judged), [true, true], "{judged:?}");
    assert!(!overlap(&judged, ["settled", "peek"]), "{judged:?}");
}

/// The same for two runs, one in an arm of the other's last member.
#[test]
fn a_run_and_one_in_its_arm_that_each_give_the_fact_do_not_both_overlap() {
    let judged = permissions(
        &spread(&at_first(&format!(
            "        let one = settled(value: at);
        match sort_n(n: at) {{
          Ok(value: good) => {{
            let left = settled(value: at);
{DEEPER}          }}
          Err(error: bad) => {{
            let three = other(value: bad);
          }}
        }}
"
        ))),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(overlap(&judged, ["settled", "sort_n"]), "{judged:?}");
    assert!(!overlap(&judged, ["settled", "peek"]), "{judged:?}");
}

/// `mid` reads `near`, so it may overlap the call before it only as a pair,
/// and `peek`, in the next run, starts once that call has completed.
#[test]
fn an_access_past_the_pair_keeps_what_the_pairs_first_call_ensures() {
    let judged = permissions(
        &spread(&at_first(&format!(
            "        let near = base;
        let one = settled(value: at);
        let mid = other(value: near);
{ACCESS}"
        ))),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(eligible(&judged, ["settled", "other"]), "{judged:?}");
    assert!(overlap(&judged, ["other", "peek"]), "{judged:?}");
    assert!(!overlap(&judged, ["settled", "peek"]), "{judged:?}");
}

/// Three loops: the middle one is certified, and its certificate needs the
/// innermost one's invariant. Where the outer certificate needs the middle
/// one's invariant, the middle loop is sequential, so its certificate is the
/// ground of nothing and the innermost loop keeps its permission.
#[test]
fn a_certified_loop_that_yields_takes_nothing_from_the_loop_inside_it() {
    let source = |condition: &str| {
        spread(&format!(
            "    let own = box_array_filled::<u64>(count: steps, value: 0_u64);
    for (
      w in 0_u64..steps,
      invariant few: w <= 3_u64,
      apart(c, d) {{
      }}
    ) {{
      if {condition} {{
        let p = base +wrap w;
        if p < out^.len {{
          let v = out^[p];
        }}
      }}
      if w <= 2_u64 {{
        let slot = w * 4_u64;
        if slot < own.inner.len {{
          set own.inner[slot] = w;
        }}
        for (
          m in 0_u64..steps,
          invariant tight: m <= 3_u64
        ) {{
          let q = slot +wrap m;
          if q < own.inner.len {{
            let u = own.inner[q];
          }}
          if 3_u64 <= m {{
            loop @halt {{
              let idle = 0_u64;
            }}
          }}
        }}
      }}
      if 3_u64 <= w {{
        loop @spin {{
          let idle = 0_u64;
        }}
      }}
    }}
"
        ))
    };
    let judged = permissions(&source("k < 900_u64"), "spread");
    assert_eq!(loops(&judged), [true, false, true], "{judged:?}");
    // The condition separates the outer iterations, so the middle loop keeps
    // its permission and takes the innermost one's.
    let judged = permissions(&source("w <= 2_u64"), "spread");
    assert_eq!(loops(&judged), [true, true, false], "{judged:?}");
}

const STAMP: &str = "fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
  let n = part^.len;
  for (i in 0_u64..n) {
    set part^[i] = value;
  }
  return unit;
}

";

const SPLIT: &str = "fn ordered(low: u64, high: u64) -> result: u64 pure contract {
  ensures result == low;
  ensures result <= high;
} {
  if low <= high {
    return low;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn split(a: u64, b: u64, end: u64, part: &[u64]) -> result: u64 writes(part) contract {
  requires end <= part^.len;
  requires a <= end;
  requires b <= end;
";

/// Two calls two arms deep, separated by what the call before the outer match
/// ensures.
#[test]
fn a_pair_two_arms_deep_yields_to_the_run_around_both() {
    let source = |required: &str, before: &str| {
        format!(
            "{CALLEES}{STAMP}{SPLIT}{required}}} {{
  let first = {before};
  match sort_n(n: a) {{
    Ok(value: good) => {{
      match sort_n(n: b) {{
        Ok(value: fine) => {{
          stamp(part: &part^[0_u64..a], value: 1_u64);
          stamp(part: &part^[b..end], value: 2_u64);
        }}
        Err(error: worse) => {{
          let none = worse;
        }}
      }}
    }}
    Err(error: bad) => {{
      let none = bad;
    }}
  }}
  return first;
}}
"
        )
    };
    let judged = permissions(&source("", "ordered(low: a, high: b)"), "split");
    assert!(overlap(&judged, ["ordered", "sort_n"]), "{judged:?}");
    assert!(!overlap(&judged, ["stamp", "stamp"]), "{judged:?}");
    // The caller's requirement separates them, and the call says nothing of
    // either endpoint.
    let judged = permissions(
        &source("  requires a <= b;\n", "settled(value: 1_u64)"),
        "split",
    );
    assert!(overlap(&judged, ["settled", "sort_n"]), "{judged:?}");
    assert!(eligible(&judged, ["stamp", "stamp"]), "{judged:?}");
}

/// The two calls of `stamp` in an arm of a match after `before`, in a
/// function that also requires `required`, or inside `condition`.
fn stamped_in_an_arm(required: &str, condition: Option<&str>, before: &str) -> FunctionPermissions {
    let mut body = format!(
        "  let first = {before};
  match sort_n(n: a) {{
    Ok(value: good) => {{
      stamp(part: &part^[0_u64..a], value: 1_u64);
      stamp(part: &part^[b..end], value: 2_u64);
    }}
    Err(error: bad) => {{
      let none = bad;
    }}
  }}
"
    );
    if let Some(condition) = condition {
        let inside = body
            .lines()
            .map(|line| format!("  {line}\n"))
            .collect::<String>();
        body = format!("  if {condition} {{\n{inside}  }}\n");
    }
    permissions(
        &format!("{CALLEES}{STAMP}{SPLIT}{required}}} {{\n{body}  return a;\n}}\n"),
        "split",
    )
}

/// `a <= b` is what the function requires, so the two ranges are apart with no
/// fact of the call before the match: of `settled`, which only says that its
/// result is `a` and below 4, or of `ordered`, which says the same again.
#[test]
fn a_pair_in_an_arm_a_requirement_separates_keeps_its_overlap() {
    for (before, callee) in [
        ("settled(value: a)", "settled"),
        ("ordered(low: a, high: b)", "ordered"),
    ] {
        let judged = stamped_in_an_arm("  requires a <= b;\n", None, before);
        assert!(overlap(&judged, [callee, "sort_n"]), "{judged:?}");
        assert!(eligible(&judged, ["stamp", "stamp"]), "{judged:?}");
    }
}

/// The same where a condition around the call and the match says it.
#[test]
fn a_pair_in_an_arm_a_condition_around_it_separates_keeps_its_overlap() {
    let judged = stamped_in_an_arm("", Some("a <= b"), "settled(value: a)");
    assert!(overlap(&judged, ["settled", "sort_n"]), "{judged:?}");
    assert!(eligible(&judged, ["stamp", "stamp"]), "{judged:?}");
}

/// The call before the match is needed here, together with a requirement that
/// does not separate the pair alone, or through an invariant that restates
/// what it ensures. A proof without it does not exist, and the pair yields.
#[test]
fn a_pair_in_an_arm_that_needs_the_call_beside_another_fact_yields() {
    for (required, before, callee) in [
        ("  requires 4_u64 <= b;\n", "settled(value: a)", "settled"),
        (
            "",
            "ordered(low: a, high: b);\n  invariant restated: a <= b",
            "ordered",
        ),
    ] {
        let judged = stamped_in_an_arm(required, None, before);
        assert!(overlap(&judged, [callee, "sort_n"]), "{judged:?}");
        assert!(!overlap(&judged, ["stamp", "stamp"]), "{judged:?}");
    }
}

/// The invariant says that `low` is `a`, so a proof of `a <= b` may pass
/// through it, although the function requires `a <= b`.
#[test]
fn a_pair_a_requirement_separates_keeps_its_overlap_in_a_loop_with_an_invariant() {
    let judged = permissions(
        &format!(
            "{CALLEES}{STAMP}fn nested(a: u64, b: u64) -> result: u64 pure contract {{
  requires a <= b;
  requires b <= 16_u64;
}} {{
  let low = settled(value: a);
  for (
    p in 0_u64..8_u64,
    invariant same: low == a
  ) {{
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    stamp(part: &own.inner[0_u64..a], value: 1_u64);
    stamp(part: &own.inner[b..16_u64], value: 2_u64);
  }}
  return low;
}}
"
        ),
        "nested",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(eligible(&judged, ["stamp", "stamp"]), "{judged:?}");
}
