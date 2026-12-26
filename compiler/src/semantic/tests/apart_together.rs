//! [PAR-1, PAR-2] which layers of one certified loop overlap together: no
//! layer's grounds use what an earlier member of any of them establishes, and
//! where two layers cannot both overlap the outer one keeps its permission.
//!
//! Where an invariant separates two iterations below, its loop does not end
//! when the invariant fails: `seen^[j] >= 4` spins. No program here runs.

use std::cell::RefCell;
use std::collections::BTreeMap;

use super::super::active_rules::ActiveRules;
use super::super::loop_permission::{LoopDenial, LoopVerdict};
use super::super::model::CheckedFunction;
use super::super::permission::{
    AskCertificates, Denial, FunctionPermissions, JUDGMENTS, NoHandles, PermissionVerdict,
    analyze_permission,
};
use super::super::range_judgment::{Answer, Question};
use super::apart_alone::{accepted, permissions};
use super::permission::signatures_of;

/// One line per loop of `name`, in source order.
fn loops(permissions: &FunctionPermissions) -> Vec<bool> {
    permissions
        .loops
        .iter()
        .map(|judged| judged.verdict == LoopVerdict::PermittedEligible)
        .collect()
}

/// Whether loop `position` is refused for the certificate around it.
fn yields(permissions: &FunctionPermissions, position: usize) -> bool {
    matches!(
        &permissions.loops[position].verdict,
        LoopVerdict::Denied(LoopDenial::SeparatesOuterIterations { .. })
    )
}

fn together(permissions: &FunctionPermissions, names: [&str; 2]) -> bool {
    permissions.runs.iter().any(|run| {
        names
            .iter()
            .all(|name| run.sites.iter().any(|site| site.callee_name == *name))
    })
}

fn verdict<'p>(
    permissions: &'p FunctionPermissions,
    first: &str,
    second: &str,
) -> &'p PermissionVerdict {
    &permissions
        .pairs
        .iter()
        .find(|pair| pair.first.callee_name == first && pair.second.callee_name == second)
        .unwrap_or_else(|| panic!("no pair ({first}, {second}): {permissions:?}"))
        .verdict
}

/// A certified loop whose iteration `k` writes `out^[4 * k]` and then runs
/// `inner`, which reads `out^[base +wrap at]`.
fn spread(requires: &str, inner: &str) -> String {
    format!(
        "fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {{
  requires count <= 1000_u64;
  requires steps <= seen^.len;
  requires 1_u64 <= seen^.len;
{requires}}} {{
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
  let first = seen^[0_u64];
  return first;
}}
"
    )
}

const LOW: &str = "invariant forall low(x in 0_u64..j): seen^[x] < 4_u64";

/// The read an inner fact keeps in this iteration's four elements.
const READ_BEFORE: &str = "      if 0_u64 < j {
        let before = j - 1_u64;
        let at = seen^[before];
        invariant small: at < 4_u64;
        let p = base +wrap at;
        if p < out^.len {
          let v = out^[p];
        }
      }
";

const SPIN: &str = "      let near = seen^[j];
      if near >= 4_u64 {
        loop @spin {
          let idle = 0_u64;
        }
      }
";

/// The certificate rests on the inner loop's range invariant through a local
/// one.
fn local_invariant() -> String {
    spread(
        "",
        &format!(
            "    for (\n      j in 0_u64..steps,\n      {LOW}\n    ) {{\n{READ_BEFORE}{SPIN}    }}\n"
        ),
    )
}

/// The certificate rests on the inner loop's affine invariant.
fn affine_invariant() -> String {
    spread(
        "",
        "    for (
      j in 0_u64..steps,
      invariant few: j <= 3_u64
    ) {
      let p = base +wrap j;
      if p < out^.len {
        let v = out^[p];
      }
      if 3_u64 <= j {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
",
    )
}

#[test]
fn an_inner_loop_whose_invariant_separates_the_outer_iterations_is_sequential() {
    for source in [local_invariant(), affine_invariant()] {
        let judged = permissions(&source, "spread");
        assert_eq!(loops(&judged), [true, false], "{source}\n{judged:?}");
        assert!(yields(&judged, 1), "{judged:?}");
    }
}

/// Three nested loops; `middle` and `innermost` are the header invariants.
fn three(middle: bool, innermost: bool) -> String {
    let mid = if middle {
        "for (
      i in 0_u64..steps,
      invariant forall mid(x in 0_u64..i): seen^[x] < 4_u64
    ) {"
    } else {
        "for (i in 0_u64..steps) {"
    };
    let low = if innermost {
        "for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {"
    } else {
        "for (j in 0_u64..steps) {"
    };
    spread(
        "",
        &format!(
            "    {mid}
      {low}
        if 0_u64 < i {{
          if 0_u64 < j {{
            let at = seen^[0_u64];
            invariant small: at < 4_u64;
            let p = base +wrap at;
            if p < out^.len {{
              let v = out^[p];
            }}
          }}
        }}
        let near = seen^[j];
        if near >= 4_u64 {{
          loop @spin {{
            let idle = 0_u64;
          }}
        }}
      }}
      let here = seen^[i];
      if here >= 4_u64 {{
        loop @halt {{
          let idle = 0_u64;
        }}
      }}
    }}
"
        ),
    )
}

/// Only the loops the certificate needs yield. Where either invariant is
/// enough, the outer of the two keeps its permission.
#[test]
fn three_nested_loops_keep_every_layer_the_certificate_does_not_need() {
    for (middle, innermost, expected, yielding) in [
        (true, false, [true, false, true], 1),
        (false, true, [true, true, false], 2),
        (true, true, [true, true, false], 2),
    ] {
        let judged = permissions(&three(middle, innermost), "spread");
        assert_eq!(
            loops(&judged),
            expected,
            "middle {middle}, innermost {innermost}\n{judged:?}"
        );
        assert!(yields(&judged, yielding), "{judged:?}");
    }
}

#[test]
fn an_inner_loop_the_certificate_does_not_need_keeps_its_permission() {
    // The inner condition alone separates.
    let guarded = spread(
        "",
        &format!(
            "    for (\n      j in 0_u64..steps,\n      {LOW}\n    ) {{\n      let at = seen^[j];\n      if at < 4_u64 {{\n        let p = base +wrap at;\n        if p < out^.len {{\n          let v = out^[p];\n        }}\n      }}\n{SPIN}    }}\n"
        ),
    );
    assert_eq!(loops(&permissions(&guarded, "spread")), [true, true]);
    // What the invariant says is used once the whole loop has ended.
    let after = spread(
        "  requires 1_u64 <= steps;\n",
        &format!(
            "    for (\n      j in 0_u64..steps,\n      {LOW}\n    ) {{\n{SPIN}    }}\n    let at = seen^[0_u64];\n    invariant small: at < 4_u64;\n    let p = base +wrap at;\n    if p < out^.len {{\n      let v = out^[p];\n    }}\n"
        ),
    );
    assert_eq!(loops(&permissions(&after, "spread")), [true, true]);
}

/// The outer loop returns from its body, so it never overlaps and its
/// certificate asks nothing of the loop inside.
#[test]
fn a_certified_loop_another_rule_refuses_leaves_the_loop_inside_permitted() {
    let source = local_invariant().replace(
        "    let base = k * 4_u64;\n",
        "    if k == 900_u64 {\n      return 1_u64;\n    }\n    let base = k * 4_u64;\n",
    );
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [false, true], "{judged:?}");
}

/// The middle loop has a `break`, so only the innermost could overlap with the
/// outer one, and the middle's invariant is still enough: nothing yields.
#[test]
fn a_loop_another_rule_refuses_costs_the_loops_beside_it_nothing() {
    let source = three(true, true)
        .replace("    for (\n      i in", "    for @mid (\n      i in")
        .replace(
            "      let here = seen^[i];\n",
            "      if i == 900_u64 {\n        break @mid;\n      }\n      let here = seen^[i];\n",
        );
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true, false, true], "{judged:?}");
    assert!(
        matches!(
            &judged.loops[1].verdict,
            LoopVerdict::Denied(LoopDenial::Exit { .. })
        ),
        "{judged:?}"
    );
}

const SETTLED: &str = "fn settled(value: u64) -> result: u64 pure contract {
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

fn peek(cell: &u64) -> result: u64 reads(cell) {
  return cell^;
}

fn other(value: u64) -> result: u64 pure {
  return value;
}

";

/// The certificate rests on what `settled` ensures, in the statements
/// `after` the call.
fn called(after: &str) -> String {
    format!(
        "{SETTLED}{}",
        spread(
            "",
            &format!(
                "    let at = seen^[0_u64];
    if at < 4000_u64 {{
      let p = base + at;
      if p < out^.len {{
        let one = settled(value: at);
{after}      }}
    }}
"
            )
        )
    )
}

#[test]
fn a_call_whose_ensures_separates_the_outer_iterations_does_not_overlap_the_access() {
    let judged = permissions(
        &called("        invariant small: at < 4_u64;\n        let two = peek(cell: &out^[p]);\n"),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["settled", "peek"]), "{judged:?}");
    let denied = verdict(&judged, "a proof statement", "peek");
    assert!(
        matches!(
            denied,
            PermissionVerdict::Denied(Denial::SeparatesOuterIterations { .. })
        ),
        "{denied:?}"
    );
}

/// `other` accesses nothing the certificate compares, so it still overlaps
/// `settled`; only `peek` begins a new run.
#[test]
fn a_statement_the_certificate_does_not_compare_keeps_its_run() {
    let judged = permissions(
        &called(
            "        let mid = other(value: at);\n        invariant small: at < 4_u64;\n        let two = peek(cell: &out^[p]);\n",
        ),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(together(&judged, ["settled", "other"]), "{judged:?}");
    assert!(!together(&judged, ["settled", "peek"]), "{judged:?}");
}

/// The access reads `settled`'s result, so no run ever held both, and the
/// run of `settled` and `other` is untouched.
#[test]
fn ensures_used_only_outside_the_run_costs_nothing() {
    let program = called(
        "        let mid = other(value: at);\n        invariant small: one < 4_u64;\n        let q = base + one;\n        let probe = opaque_u64(value: q);\n        if probe < out^.len {\n          let two = peek(cell: &out^[q]);\n        }\n",
    ) + "\nfn opaque_u64(value: u64) -> result: u64 pure {\n  return value;\n}\n";
    let judged = permissions(&program, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(together(&judged, ["settled", "other"]), "{judged:?}");
}

const WATCHED: &str = "fn watched(cell: &u64, value: u64) -> result: u64 reads(cell) contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  let read = cell^;
  if value < 4_u64 {
    return value;
  }
  loop @spin {
    let idle = read;
  }
}

";

/// `mid` reads `one`, so the run of the first `settled` ends before it. Once
/// `watched` begins a run of its own, that run takes in `mid` and the last
/// `peek`, which what `watched` ensures separates: a second question.
#[test]
fn a_run_begun_at_a_split_is_asked_about_again() {
    let source = format!(
        "{SETTLED}{WATCHED}{}",
        spread(
            "",
            "    let at = seen^[0_u64];
    if at < 4000_u64 {
      let far = at + 1_u64;
      let p = base + at;
      let q = base + far;
      if p < out^.len {
        if q < out^.len {
          let one = settled(value: at);
          invariant small: at < 4_u64;
          let two = watched(cell: &out^[p], value: far);
          let mid = other(value: one);
          invariant close: far < 4_u64;
          let last = peek(cell: &out^[q]);
        }
      }
    }
"
        )
    );
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["settled", "watched"]), "{judged:?}");
    assert!(together(&judged, ["watched", "other"]), "{judged:?}");
    assert!(!together(&judged, ["watched", "peek"]), "{judged:?}");
}

const SORT: &str = "fn sort_n(n: u64) -> result: Result<u64, u64> pure {
  return Ok<u64, u64>(value: n);
}

";

/// A call-rooted match is a member whose accesses are those of its arms.
#[test]
fn a_match_whose_arm_the_earlier_calls_ensures_separates_begins_a_run() {
    let source = format!(
        "{SORT}{}",
        called(
            "        match sort_n(n: at) {
          Ok(value: good) => {
            invariant small: at < 4_u64;
            let two = peek(cell: &out^[p]);
          }
          Err(error: bad) => {
            let three = other(value: bad);
          }
        }
"
        )
    );
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["settled", "sort_n"]), "{judged:?}");
    let denied = verdict(&judged, "settled", "sort_n");
    assert!(
        matches!(
            denied,
            PermissionVerdict::Denied(Denial::SeparatesOuterIterations { .. })
        ),
        "{denied:?}"
    );
}

/// `check` reads what `near` defines, so no run holds it and the call before
/// it: they may overlap only as a pair, which is a layer as a run is.
#[test]
fn a_pair_no_run_holds_yields_to_the_certificate_that_needs_its_call() {
    let source = called(
        "        if check(value: near) {
          invariant small: at < 4_u64;
          let v = out^[p];
        }
",
    )
    .replace(
        "        let one = settled",
        "        let near = base;\n        let one = settled",
    );
    assert!(source.contains("let near"), "{source}");
    let judged = permissions(
        &format!(
            "fn check(value: u64) -> result: Bool pure {{
  let small = value < 10_u64;
  return small;
}}

{source}"
        ),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["settled", "check"]), "{judged:?}");
    let denied = verdict(&judged, "settled", "check");
    assert!(
        matches!(
            denied,
            PermissionVerdict::Denied(Denial::SeparatesOuterIterations { .. })
        ),
        "{denied:?}"
    );
}

/// What a call in an arm of an earlier member ensures is withheld as well.
#[test]
fn ensures_from_an_arm_of_an_earlier_member_is_withheld() {
    let arms = "        match sort_n(n: at) {
          Ok(value: good) => {
            let left = settled(value: at);
          }
          Err(error: bad) => {
            let right = settled(value: at);
          }
        }
        invariant small: at < 4_u64;
        let two = peek(cell: &out^[p]);
";
    let source = format!(
        "{SORT}{}",
        called(arms).replace("        let one = settled(value: at);\n", "")
    );
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["sort_n", "peek"]), "{judged:?}");
}

const STAMP: &str = "fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
  let n = part^.len;
  for (i in 0_u64..n) {
    set part^[i] = value;
  }
  return unit;
}

";

/// Two calls in an arm, separated by what the call before the match ensures.
/// The outer pair overlaps, so the inner one does not.
#[test]
fn a_pair_in_an_arm_separated_by_the_call_before_the_match_yields_to_it() {
    let source = |before: &str| {
        format!(
            "{SORT}{STAMP}fn ordered(low: u64, high: u64) -> result: u64 pure contract {{
  ensures result == low;
  ensures result <= high;
}} {{
  if low <= high {{
    return low;
  }}
  loop @spin {{
    let idle = 0_u64;
  }}
}}

fn split(a: u64, b: u64, end: u64, part: &[u64]) -> result: u64 writes(part) contract {{
  requires end <= part^.len;
  requires a <= end;
  requires b <= end;
}} {{
  let first = ordered(low: a, high: b);
{before}  match sort_n(n: a) {{
    Ok(value: good) => {{
      stamp(part: &part^[0_u64..a], value: 1_u64);
      stamp(part: &part^[b..end], value: 2_u64);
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
    let judged = permissions(&source(""), "split");
    assert!(together(&judged, ["ordered", "sort_n"]), "{judged:?}");
    let denied = verdict(&judged, "stamp", "stamp");
    assert!(
        matches!(
            denied,
            PermissionVerdict::Denied(Denial::SeparationRestsOnMember { .. })
        ),
        "{denied:?}"
    );
    // Where the match reads `near`, it overlaps the call only as a pair.
    let paired = permissions(
        &source("")
            .replace(
                "  let first = ordered",
                "  let near = a;\n  let first = ordered",
            )
            .replace("match sort_n(n: a)", "match sort_n(n: near)"),
        "split",
    );
    assert!(!together(&paired, ["ordered", "sort_n"]), "{paired:?}");
    assert!(
        verdict(&paired, "ordered", "sort_n").is_eligible(),
        "{paired:?}"
    );
    let denied = verdict(&paired, "stamp", "stamp");
    assert!(
        matches!(
            denied,
            PermissionVerdict::Denied(Denial::SeparationRestsOnMember { .. })
        ),
        "{denied:?}"
    );
    // A loop between the two ends the outer run, and the pair may overlap.
    let apart = permissions(
        &source("  for (i in 0_u64..3_u64) {\n    let idle = i;\n  }\n"),
        "split",
    );
    assert!(!together(&apart, ["ordered", "sort_n"]), "{apart:?}");
    assert!(verdict(&apart, "stamp", "stamp").is_eligible(), "{apart:?}");
}

/// The inner invariant separates both the outer iterations and two calls of
/// the inner body. The certificate makes the inner loop sequential, so the
/// two calls keep their overlap.
#[test]
fn a_pair_a_sequential_loops_invariant_separates_keeps_its_overlap() {
    // Iteration `k` keeps to elements `4 * k + 1` to `4 * k + 4`: the read's
    // upper bound is tested, and its lower one is the inner loop's invariant.
    let source = format!(
        "{STAMP}{}",
        spread(
            "",
            "    for (
      j in 0_u64..steps,
      invariant forall low(x in 0_u64..j): 1_u64 <= seen^[x]
    ) {
      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      if 0_u64 < j {
        let before = j - 1_u64;
        let at = seen^[before];
        invariant small: 1_u64 <= at;
        if at <= 4_u64 {
          let p = base +wrap at;
          if p < out^.len {
            let v = out^[p];
          }
          stamp(part: &own.inner[0_u64..1_u64], value: 1_u64);
          stamp(part: &own.inner[at..16_u64], value: 2_u64);
        }
      }
      let near = seen^[j];
      if near < 1_u64 {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
"
        )
        .replace(
            "    if base < out^.len {
      set out^[base] = k;
",
            "    let top = base + 4_u64;
    if top < out^.len {
      set out^[top] = k;
"
        )
    );
    assert!(source.contains("set out^[top]"), "{source}");
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true, false], "{judged:?}");
    assert!(yields(&judged, 1), "{judged:?}");
    assert!(
        verdict(&judged, "stamp", "stamp").is_eligible(),
        "{judged:?}"
    );
}

/// The certificate uses what `pick` ensures, whose routed requirement no
/// execution proves again [RANGE-5], beside a loop it has nothing to do with.
#[test]
fn an_unrelated_inner_loop_keeps_its_permission_beside_a_routed_requirement() {
    let source = "struct Small {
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

fn trail(count: u64, steps: u64, out: &[u64]) -> result: u64 writes(out) {
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let small = Small(amount: 3_u64);
    let choice = Choice::Held(small: small);
    let at = pick(k: k, choice: choice);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    let total = 0_u64;
    for (
      r in 0_u64..steps,
      invariant grown: r <= steps
    ) {
      set total = total +wrap r;
    }
  }
  return 0_u64;
}
";
    let judged = permissions(source, "trail");
    assert_eq!(loops(&judged), [true, true], "{judged:?}");
}

/// Two loops inside, and the certificate needs only the second's invariant.
/// The pair it leaves open lies in both, and the first keeps its permission.
#[test]
fn of_two_loops_beside_each_other_only_the_one_the_certificate_needs_yields() {
    let judged = permissions(
        &spread(
            "",
            &format!(
                "    for (
      w in 0_u64..4_u64,
      invariant bounded: w <= steps + 4_u64,
      apart(c, d) {{
      }}
    ) {{
      let t = base + w;
      if t < out^.len {{
        set out^[t] = k;
      }}
    }}
    for (
      j in 0_u64..steps,
      {LOW}
    ) {{
{READ_BEFORE}{SPIN}    }}
"
            ),
        ),
        "spread",
    );
    assert_eq!(loops(&judged), [true, true, false], "{judged:?}");
    assert!(yields(&judged, 2), "{judged:?}");
}

/// `count` loops beside each other, and `rest` after them. Each reads an
/// element that only its own invariant keeps in the outer iteration's four,
/// and runs as often as an element of its own says, so that no loop's end
/// bounds another.
fn needed_loops(count: usize, rest: &str) -> String {
    let loops = (1..=count)
        .map(|index| {
            format!(
                "    let top{index} = seen^[{index}_u64];
    for (
      j{index} in 0_u64..top{index},
      invariant few{index}: j{index} <= 3_u64
    ) {{
      let p{index} = base +wrap j{index};
      if p{index} < out^.len {{
        let v{index} = out^[p{index}];
      }}
      if 3_u64 <= j{index} {{
        loop @spin{index} {{
          let idle{index} = 0_u64;
        }}
      }}
    }}
"
            )
        })
        .collect::<String>();
    spread(
        "  requires 8_u64 <= seen^.len;\n",
        &format!("{loops}{rest}"),
    )
}

const CALM: &str = "    for (
      m in 0_u64..steps,
      invariant calm: m <= steps
    ) {
      for (
        n in 0_u64..steps,
        invariant still: n <= steps
      ) {
        let idle = n;
      }
    }
";

/// The certificate needs all the loops but the last two, which hold no access
/// it compares. One judgment tells that, however many the others take.
#[test]
fn loops_without_an_access_keep_their_permission_when_the_judgments_are_used_up() {
    let judged = permissions(&needed_loops(4, CALM), "spread");
    assert_eq!(
        loops(&judged),
        [true, false, false, false, false, true, true],
        "{judged:?}"
    );
}

/// A call that tells what it ensures and one that does not, neither of which
/// accesses anything.
fn beside(vouches: &str, plain: &str) -> String {
    format!(
        "fn {vouches}(value: u64) -> result: u64 pure contract {{
  ensures result == value;
}} {{
  return value;
}}

fn {plain}(value: u64) -> result: u64 pure {{
  return value;
}}

"
    )
}

/// How many members the run that holds the call of `name` has.
fn members_beside(permissions: &FunctionPermissions, name: &str) -> usize {
    permissions
        .runs
        .iter()
        .find(|run| run.sites.iter().any(|site| site.callee_name == name))
        .map_or(1, |run| run.sites.len())
}

const POKE: &str = "fn poke(cell: &u64, value: u64) -> result: unit writes(cell) {
  set cell^ = value;
  return unit;
}

";

/// The read of one iteration and the write of another that the certificate
/// leaves open lie in both runs, and it is enough that the first yields:
/// `named` ensures nothing the certificate needs.
#[test]
fn of_two_runs_beside_each_other_only_the_one_the_certificate_needs_yields() {
    // Each iteration reads an element of its own, so what `settled` tells the
    // one that writes says nothing of the one that reads.
    let source = format!(
        "{POKE}{}{}",
        beside("named", "plain"),
        called(
            "        invariant small: at < 4_u64;
        let two = peek(cell: &out^[p]);
        let next = named(value: one);
        poke(cell: &out^[base], value: k);
",
        )
        .replace("let at = seen^[0_u64];", "let at = seen^[k];")
        .replace(
            "  requires steps <= seen^.len;\n",
            "  requires steps <= seen^.len;\n  requires count <= seen^.len;\n",
        )
    );
    assert!(source.contains("seen^[k]") && source.contains("requires count <= seen"));
    let judged = permissions(&source, "spread");
    assert_eq!(loops(&judged), [true], "{judged:?}");
    let kept = verdict(&judged, "named", "poke");
    assert!(kept.is_eligible(), "{kept:?}");
    // The read begins a run: `settled` keeps only the proof statement.
    let split = verdict(&judged, "a proof statement", "peek");
    assert!(
        matches!(
            split,
            PermissionVerdict::Denied(Denial::SeparatesOuterIterations { judged: true, .. })
        ),
        "{split:?}"
    );
}

/// Both reads need what `settled` ensures. Once the first begins a run, the
/// second may stay in it.
#[test]
fn of_two_members_of_one_run_only_the_first_that_needs_the_call_yields() {
    let judged = permissions(
        &called(
            "        invariant small: at < 4_u64;
        let two = peek(cell: &out^[p]);
        let three = peek(cell: &out^[p]);
",
        ),
        "spread",
    );
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert_eq!(members_beside(&judged, "settled"), 2, "{judged:?}");
    let kept = verdict(&judged, "peek", "peek");
    assert!(kept.is_eligible(), "{kept:?}");
    assert_eq!(members_beside(&judged, "peek"), 2, "{judged:?}");
}

fn indented(lines: &str) -> String {
    lines.lines().map(|line| format!("  {line}\n")).collect()
}

/// Four loops and three links of a chain take every judgment. Each link's
/// access needs what the call before it ensures, and once it begins a run,
/// that run takes in the next link, so the last link is not answered for. The
/// runs before and after the chain were, and keep their overlap.
#[test]
fn runs_already_answered_for_keep_their_overlap_when_the_judgments_are_used_up() {
    let tested = |test: &dyn Fn(usize) -> String, inner: String| {
        (0..4).rev().fold(inner, |inner, link| {
            format!("if {} {{\n{}}}\n", test(link), indented(&inner))
        })
    };
    let links = "let one = settled(value: at0);
invariant small0: at0 < 4_u64;
let two = watched(cell: &out^[p0], value: at1);
let mid1 = other(value: one);
invariant small1: at1 < 4_u64;
let three = watched(cell: &out^[p1], value: at2);
let mid2 = other(value: mid1);
invariant small2: at2 < 4_u64;
let four = watched(cell: &out^[p2], value: at3);
let mid3 = other(value: mid2);
invariant small3: at3 < 4_u64;
let last = peek(cell: &out^[p3]);
let late = vouch_late(value: mid3);
let still = plain_late(value: k);
";
    let inside = tested(&|link| format!("p{link} < out^.len"), links.to_owned());
    let places = (0..4)
        .map(|link| format!("let p{link} = base + at{link};\n"))
        .collect::<String>();
    let small = tested(
        &|link| format!("at{link} < 4000_u64"),
        format!("{places}{inside}"),
    );
    let chain = format!(
        "let early = vouch_early(value: k);
let calm = plain_early(value: k);
for (i in 0_u64..3_u64) {{
  let idle = i;
}}
let at0 = seen^[0_u64];
let at1 = seen^[5_u64];
let at2 = seen^[6_u64];
let at3 = seen^[7_u64];
{small}"
    );
    let source = format!(
        "{SETTLED}{WATCHED}{}{}{}",
        beside("vouch_early", "plain_early"),
        beside("vouch_late", "plain_late"),
        needed_loops(4, &indented(&indented(&chain)))
    );
    let judged = permissions(&source, "spread");
    assert_eq!(
        loops(&judged),
        [true, false, false, false, false, true],
        "{judged:?}"
    );
    // The judgments did run out on the chain: only for want of one does the
    // proof statement before `peek` begin a run, which then holds both.
    assert_eq!(members_beside(&judged, "peek"), 2, "{judged:?}");
    assert!(!together(&judged, ["watched", "peek"]), "{judged:?}");
    assert!(
        together(&judged, ["vouch_early", "plain_early"]),
        "{judged:?}"
    );
    assert!(
        together(&judged, ["vouch_late", "plain_late"]),
        "{judged:?}"
    );
}

/// The ledger names no single invariant as the cause, since all of a loop's
/// are withheld at once, and says where a loop yields without a judgment.
#[test]
fn the_ledger_tells_what_a_certificate_was_judged_without() {
    let source = format!(
        "{}
fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
",
        needed_loops(6, "")
    );
    let (_, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("test.wf", source.as_bytes())],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::On,
    )
    .expect("the program compiles");
    let told = |reason: &str| {
        ledger
            .iter()
            .filter(|line| line.starts_with("PAR loop") && line.contains(reason))
            .count()
    };
    assert_eq!(
        told(
            "condition 6: apart(a, b) of a permitted loop around it is not proved without what this loop's header invariants say"
        ),
        4,
        "{ledger:#?}"
    );
    assert_eq!(
        told(
            "condition 6: it is not known whether apart(a, b) of a permitted loop around it is proved without what this loop's header invariants say"
        ),
        2,
        "{ledger:#?}"
    );
}

/// The permissions of `spread` in the accepted program `source`, where `ask`
/// answers for the certificates.
fn asked(source: &str, ask: AskCertificates<'_>) -> FunctionPermissions {
    accepted(source, |data| {
        let functions = &data.functions;
        let (table, _) = analyze_permission(
            ActiveRules::of(crate::RuleSet::Active).expect("the active rules"),
            functions,
            &signatures_of(functions),
            &NoHandles,
            &vec![true; functions.len()],
            ask,
        );
        table
            .named("spread")
            .expect("the function is judged")
            .clone()
    })
}

/// A certificate without an answer, or with no judgment left to give one,
/// holds beside nothing it would be asked about.
#[test]
fn a_certificate_without_an_answer_keeps_every_layer_in_source_order() {
    let runs = called("        let mid = other(value: at);\n");
    let silent = |_: &CheckedFunction, _: Vec<Question>| BTreeMap::new();
    let judged = asked(&affine_invariant(), &silent);
    assert_eq!(loops(&judged), [true, false], "{judged:?}");
    assert!(
        matches!(
            judged.loops[1].verdict,
            LoopVerdict::Denied(LoopDenial::SeparatesOuterIterations { judged: false, .. })
        ),
        "{judged:?}"
    );
    let judged = asked(&runs, &silent);
    assert_eq!(loops(&judged), [true], "{judged:?}");
    assert!(!together(&judged, ["settled", "other"]), "{judged:?}");
    let free = |_: &CheckedFunction, questions: Vec<Question>| {
        questions
            .into_iter()
            .map(|question| (question.certified, Answer::default()))
            .collect()
    };
    let judged = asked(&runs, &free);
    assert!(together(&judged, ["settled", "other"]), "{judged:?}");
}

/// Each certificate is asked while judgments are left to it, and only then:
/// an answer that takes all of them is the last.
#[test]
fn a_certificate_answers_within_a_fixed_number_of_judgments() {
    let inner = affine_invariant();
    let source = format!(
        "{SETTLED}{}",
        inner.replace(
            "    for (\n      j in",
            "    let at = seen^[0_u64];\n    let one = settled(value: at);\n    let two = other(value: at);\n    for (\n      j in",
        )
    );
    assert!(source.contains("let two"));
    let most = RefCell::new(Vec::new());
    let judged = asked(&source, &|_, questions| {
        questions
            .into_iter()
            .map(|question| {
                most.borrow_mut().push(question.most);
                let answer = Answer {
                    judged: question.most,
                    ..Answer::default()
                };
                (question.certified, answer)
            })
            .collect()
    });
    let most = most.into_inner();
    assert_eq!(most.len(), 2, "one question of the loop, one of the run");
    assert_eq!(most.iter().sum::<usize>(), JUDGMENTS);
    assert!(together(&judged, ["settled", "other"]), "{judged:?}");
}
