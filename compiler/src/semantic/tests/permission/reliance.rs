//! Overlap permission whose member's obligations rest on an earlier member's
//! return, or on another iteration's [PAR-1, PAR-2, HOST-1] (#839).
//!
//! A member's domains and call requirements are derived in the state before
//! the run's first member, from no fact an earlier member establishes; each
//! fixture here holds a member whose proof rests, or does not rest, on such a
//! fact, and the refused ones name the fact the ledger reports.

use super::super::super::permission::{Denial, PermissionMetadata, PermissionVerdict};
use super::{function_table, pair_of, permission_of, run_of};

/// The adjacencies of `functions` in `source` whose second member is not
/// a return and whose first is not `read_at`, that the table permits.
fn permitted_after_return(source: &[u8], functions: &[&str]) -> Vec<String> {
    let table = permission_of(source);
    let mut eligible = Vec::new();
    for function in functions {
        for pair in function_table(&table, function).pairs.iter() {
            if pair.first.callee_name != "read_at" && pair.verdict.is_eligible() {
                eligible.push(format!(
                    "{function}: ({}, {}) of {:?}",
                    pair.first.callee_name,
                    pair.second.callee_name,
                    function_table(&table, function).pairs
                ));
            }
        }
    }
    eligible
}

const READ_AT: &str = r#"fn read_at(v: &[u64], n: u64) -> result: u64 reads(v) contract {
  requires n < v^.len;
} {
  return v^[n];
}
"#;

/// [PAR-1, HOST-1] a later member's obligations rest on a fact that holds
/// only because the earlier member returned: `check` returns only when
/// `n < 10` and spins forever otherwise, and after its return `n < v^.len`
/// holds in the state the next statement is checked in. Overlapped, the next
/// statement may run while `check` never completes, with `n` out of bounds,
/// so the adjacency is not permitted (#839).
#[test]
fn a_member_whose_obligations_rest_on_an_earlier_calls_return_is_not_permitted() {
    let source = format!(
        "{READ_AT}
fn check(n: u64) -> result: u64 pure contract {{
  ensures result == n;
  ensures result < 10_u64;
}} {{
  loop @spin {{
    if n < 10_u64 {{
      return n;
    }}
  }}
}}

fn after_return(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  let x = read_at(v: v, n: n);
  return x;
}}

fn after_return_subscript(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  let y = v^[n];
  return y;
}}
"
    );
    let eligible = permitted_after_return(
        source.as_bytes(),
        &["after_return", "after_return_subscript"],
    );
    assert!(eligible.is_empty(), "{eligible:#?}");
}

/// [PAR-1, HOST-1] as above, with the fact a path condition after a branch
/// that never falls through (#839).
#[test]
fn a_member_whose_obligations_rest_on_an_earlier_branchs_exit_is_not_permitted() {
    let source = format!(
        "{READ_AT}
fn after_branch(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  if n >= 10_u64 {{
    loop @spin {{
      let idle = 0_u64;
    }}
  }}
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let eligible = permitted_after_return(source.as_bytes(), &["after_branch"]);
    assert!(eligible.is_empty(), "{eligible:#?}");
}

/// [PAR-1, RANGE-3] a call's range requirement, which the range judgment
/// proves after the flow walk, rests on an earlier call's return:
/// `zero_only` returns only when `n == 0` and spins otherwise, and only then
/// does `first`'s requirement hold, over no element. The walk cannot
/// attribute the range judgment's proof, so it takes it to rest on the state
/// after the earlier member and refuses the pair; a call to a callee whose
/// only range clause is a postcondition owes no range fact at the call and
/// keeps its pair
/// (`driver::tests::the_permission_ledger_reports_eligible_pairs_and_their_chains`).
#[test]
fn a_member_whose_range_requirement_rests_on_an_earlier_calls_return_is_not_permitted() {
    let source = br#"fn first(cells: &[u64], n: u64) -> result: u64 reads(cells) contract {
  requires forall zero(k in 0_u64..n) when k < cells^.len: cells^[k] == 0_u64;
} {
  if 0_u64 < cells^.len {
    let got = cells^[0_u64];
    return got;
  }
  return n;
}

fn zero_only(n: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures result == 0_u64;
} {
  loop @spin {
    if n == 0_u64 {
      return n;
    }
  }
}

fn after_zero(cells: &[u64], n: u64) -> result: u64 reads(cells) {
  let m = zero_only(n: n);
  let got = first(cells: cells, n: n);
  return got;
}
"#;
    let table = permission_of(source);
    let pair = pair_of(&table, "after_zero", "zero_only", "first");
    assert!(
        matches!(
            &pair.verdict,
            PermissionVerdict::Denied(Denial::RestsOnFirst { fact: None, .. })
        ),
        "{pair:?}"
    );
}

/// [PAR-2, HOST-1] an iteration's obligation rests on a header invariant
/// that holds only because the iteration before it returned: `guard_at`
/// returns only when `i <= n` and spins otherwise, so the invariant
/// `i <= n + 1` at the header of iteration j holds because iteration j - 1
/// returned. Overlapped, iteration j subtracts while iteration j - 1 spins
/// (#839).
#[test]
fn an_iteration_whose_obligations_rest_on_an_earlier_iterations_return_is_not_permitted() {
    let source = br#"fn guard_at(n: u64, i: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures i <= result;
} {
  loop @spin {
    if i <= n {
      return n;
    }
  }
}

fn spans(n: u64, k: u64) -> result: u64 pure contract {
  requires n < 1000_u64;
} {
  for (
    i in 0_u64..k,
    invariant up: i <= n + 1_u64
  ) {
    let base = n + 1_u64;
    let left = base - i;
    let g = guard_at(n: n, i: i);
  }
  return 0_u64;
}
"#;
    let table = permission_of(source);
    let permissions = function_table(&table, "spans");
    assert!(
        permissions
            .loops
            .iter()
            .all(|permitted| !permitted.verdict.is_permitted()),
        "{:?}",
        permissions.loops
    );
}

/// The runs of `function` that hold a member named by each of `names`.
fn runs_holding(table: &PermissionMetadata, function: &str, names: &[&str]) -> Vec<String> {
    function_table(table, function)
        .runs
        .iter()
        .filter(|run| {
            names
                .iter()
                .all(|name| run.sites.iter().any(|site| site.callee_name == *name))
        })
        .map(|run| {
            format!(
                "{:?}",
                run.sites
                    .iter()
                    .map(|site| &site.callee_name)
                    .collect::<Vec<_>>()
            )
        })
        .collect()
}

const STUCK_UNLESS_BELOW_TEN: &str = r#"fn check(n: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures result < 10_u64;
} {
  loop @spin {
    if n < 10_u64 {
      return n;
    }
  }
}
"#;

/// [PAR-1] the run lowering reads, not only the adjacent pair: `read_at`'s
/// requirement rests on `check`'s postcondition, and an independent call
/// between them makes the two members non-adjacent (#839).
#[test]
fn no_run_holds_a_member_and_the_earlier_member_its_obligations_rest_on() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn pass_on(w: u64) -> result: u64 pure {{
  return w;
}}

fn adjacent(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  let x = read_at(v: v, n: n);
  return x;
}}

fn in_between(v: &[u64], n: u64, w: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  let z = pass_on(w: w);
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let mut held = Vec::new();
    for function in ["adjacent", "in_between"] {
        for run in runs_holding(&table, function, &["check", "read_at"]) {
            held.push(format!("{function}: {run}"));
        }
    }
    assert!(held.is_empty(), "{held:?}");
}

/// [PAR-1] a pair's separation in a run, proved in the state after an
/// earlier member of the run: `[n..n+1)` and `[10..11)` are apart only
/// because `check` returned with `n < 10`. Overlapped with `check` spinning
/// at `n == 10`, both calls write `v^[10]` (#839).
#[test]
fn no_run_holds_a_pair_separated_only_by_an_earlier_members_return() {
    let source = format!(
        "{STUCK_UNLESS_BELOW_TEN}
fn stamp(part: &[u64]) -> result: unit writes(part) {{
  let count = part^.len;
  for (k in 0_u64..count) {{
    set part^[k] = 1_u64;
  }}
  return unit;
}}

fn two_stamps(v: &[u64], n: u64, after: u64) -> result: unit writes(v) contract {{
  requires v^.len == 11_u64;
  requires n <= 10_u64;
  requires after == n + 1_u64;
}} {{
  let m = check(n: n);
  stamp(part: &v^[n..after]);
  stamp(part: &v^[10_u64..11_u64]);
  return unit;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let held = runs_holding(&table, "two_stamps", &["check", "stamp"]);
    assert!(
        held.iter().all(|run| run.matches("stamp").count() < 2),
        "{held:?}\n{:?}",
        function_table(&table, "two_stamps").runs
    );
}

/// [PAR-1] a guarded call whose arm never falls through: after the `if`,
/// `n < 10` holds only because the arm's call never returns, and the next
/// member's requirement rests on it (#839).
#[test]
fn no_run_holds_a_member_resting_on_a_guarded_members_join() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn after_guard(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  if n >= 10_u64 {{
    let z = check(n: n);
  }}
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let held = runs_holding(&table, "after_guard", &["read_at"]);
    assert!(
        held.is_empty(),
        "{held:?}\n{:?}",
        function_table(&table, "after_guard").pairs
    );
}

/// [PAR-1] a call-rooted match whose two arms each return from `check`:
/// after the match `n < 10` holds only through the join of the two arms'
/// facts, both inside the earlier member, and the next member's requirement
/// rests on it (#839).
#[test]
fn no_run_holds_a_member_resting_on_an_earlier_members_join() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn sort_n(n: u64) -> result: Result<u64, u64> pure {{
  return Ok<u64, u64>(value: n);
}}

fn after_join(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  match sort_n(n: n) {{
    Ok(value: k) => {{
      let a = check(n: n);
    }}
    Err(error: e) => {{
      let b = check(n: n);
    }}
  }}
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let held = runs_holding(&table, "after_join", &["read_at"]);
    assert!(
        held.is_empty(),
        "{held:?}\n{:?}",
        function_table(&table, "after_join").pairs
    );
}

const PASS_ON: &str = r#"fn pass_on(w: u64) -> result: u64 pure {
  return w;
}
"#;

/// [PAR-1] members whose obligations rest on no earlier member keep their
/// runs: a guarded call whose requirement rests on its own condition, a call
/// whose requirement rests on the function's `requires`, and a call after a
/// local invariant proved from the entry facts. Each follows an independent
/// call the attribution must not name (#839).
#[test]
fn members_resting_on_their_own_condition_the_requires_or_an_entry_invariant_keep_their_runs() {
    let source = format!(
        "{READ_AT}
{PASS_ON}
fn probe(v: &[u64], n: u64) -> result: unit reads(v) contract {{
  requires n < v^.len;
}} {{
  let seen = v^[n];
  return unit;
}}

fn own_condition(v: &[u64], n: u64, w: u64) -> result: u64 reads(v) {{
  let z = pass_on(w: w);
  if n < v^.len {{
    probe(v: v, n: n);
  }}
  return z;
}}

fn from_requires(v: &[u64], n: u64, w: u64) -> result: u64 reads(v) contract {{
  requires n < v^.len;
}} {{
  let z = pass_on(w: w);
  let x = read_at(v: v, n: n);
  return x;
}}

fn after_invariant(v: &[u64], n: u64, w: u64) -> result: u64 reads(v) contract {{
  requires n < v^.len;
}} {{
  let z = pass_on(w: w);
  invariant inside: n < v^.len;
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    for (function, members) in [
        ("own_condition", &["pass_on", "a conditional call"][..]),
        ("from_requires", &["pass_on", "read_at"][..]),
        (
            "after_invariant",
            &["pass_on", "a proof statement", "read_at"][..],
        ),
    ] {
        run_of(&table, function, members);
    }
}

/// [PAR-2] a counted loop whose body obligations rest only on the binder's
/// range and the function's `requires` keeps its permission (#839).
#[test]
fn an_iteration_resting_on_its_binder_and_the_entry_facts_is_permitted() {
    let source = br#"fn fill_prefix(v: &[u64], k: u64) -> result: unit writes(v) contract {
  requires k <= v^.len;
} {
  for (i in 0_u64..k) {
    set v^[i] = 7_u64;
  }
  return unit;
}
"#;
    let table = permission_of(source);
    let loops = &function_table(&table, "fill_prefix").loops;
    let [judged] = loops.as_slice() else {
        panic!("one counted loop: {loops:?}");
    };
    assert!(judged.verdict.is_permitted(), "{judged:?}");
}

/// [PAR-1, PAR-2] the permission ledger names, for a pair and a loop refused
/// because a proof rests on another member or iteration, the obligation and
/// the fact it rests on (#839).
#[test]
fn the_ledger_names_the_obligation_and_the_fact_a_refused_permission_rests_on() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn after_return(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  let x = read_at(v: v, n: n);
  return x;
}}

fn guard_at(n: u64, i: u64) -> result: u64 pure contract {{
  ensures result == n;
  ensures i <= result;
}} {{
  loop @spin {{
    if i <= n {{
      return n;
    }}
  }}
}}

fn spans(n: u64, k: u64) -> result: u64 pure contract {{
  requires n < 1000_u64;
}} {{
  for (
    i in 0_u64..k,
    invariant up: i <= n + 1_u64
  ) {{
    let base = n + 1_u64;
    let left = base - i;
    let g = guard_at(n: n, i: i);
  }}
  return 0_u64;
}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    let (_, ledger) = crate::compile_with_permission_ledger(
        &[crate::SourceInput::new("test.wf", source.as_bytes())],
        crate::CompilerLimits::default(),
        crate::OverlapLowering::On,
    )
    .expect("the witnesses compile");
    let pair = ledger
        .iter()
        .find(|line| line.starts_with("PAR denied") && line.contains("pair(check, read_at)"))
        .unwrap_or_else(|| panic!("the pair is refused: {ledger:#?}"));
    assert!(
        pair.contains("condition 4: the proof of ")
            && pair.contains(" in s2 rests on the fact ")
            && pair.contains("check(n: n)")
            && pair.ends_with(" of s1 establishes, which holds only once s1 completes"),
        "{pair}"
    );
    let judged = ledger
        .iter()
        .find(|line| line.starts_with("PAR loop") && line.contains("denied"))
        .unwrap_or_else(|| panic!("the loop is refused: {ledger:#?}"));
    assert!(
        judged.contains("condition 6: the proof of base - i rests on the fact ")
            && judged.contains("i <= n + 1_u64")
            && judged.ends_with(
                ", which holds at an iteration only once the iterations before it complete"
            ),
        "{judged}"
    );
}

// The tests below probe corners of the reliance walk (#839). Each verdict
// rests on the active specification's [PAR-1] sentence "Each partial
// operation and call requirement of the second statement is discharged by
// its owning static Goal with no fact the first statement establishes", its
// run sentence "each statement's Goals discharged, in the state before the
// run's first statement", or [PAR-2]'s "Every Goal of B is discharged ...
// with no fact another iteration establishes; L's affine
// `header_invariant`s ... discharge none of them".

/// [PAR-1] a guarded call that is a member in its own right (one call, a
/// call-free condition, total-read arguments) and never returns when its
/// condition holds: `settle` publishes `out^ == n` and `out^ < 10`, which
/// contradict the arm's `n >= 10`, so after the `if` `n < 10` holds only
/// through the join of that contradiction and the fall-through's condition,
/// both facts the `if` establishes. `read_at`'s requirement rests on that
/// join, so no run holds the guarded call and `read_at`, and the adjacency
/// is refused.
#[test]
fn a_member_resting_on_a_guarded_calls_join_is_not_permitted() {
    let source = format!(
        "{READ_AT}
fn settle(n: u64, out: &u64) -> result: unit writes(out) contract {{
  ensures out^ == n;
  ensures out^ < 10_u64;
}} {{
  loop @spin {{
    if n < 10_u64 {{
      set out^ = n;
      return unit;
    }}
  }}
}}

fn after_guarded_settle(v: &[u64], n: u64, out: &u64) -> result: u64 reads(v), writes(out) contract {{
  requires v^.len == 10_u64;
}} {{
  if n >= 10_u64 {{
    settle(n: n, out: out);
  }}
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let pair = pair_of(
        &table,
        "after_guarded_settle",
        "a conditional call",
        "read_at",
    );
    assert!(!pair.verdict.is_eligible(), "{pair:?}");
    let held = runs_holding(
        &table,
        "after_guarded_settle",
        &["a conditional call", "read_at"],
    );
    assert!(held.is_empty(), "{held:?}");
}

/// [PAR-1] a local invariant between two members, proved only from the
/// first member's `ensures`, carries that fact to the third: `read_at`'s
/// requirement rests on `check`'s return through the invariant, so no run
/// holds `check` and `read_at` [INV-1 erases the invariant, not the fact it
/// was proved from].
#[test]
fn no_run_holds_a_member_resting_on_an_earlier_member_through_a_local_invariant() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn through_invariant(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  invariant below: n < v^.len;
  let x = read_at(v: v, n: n);
  return x;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let held = runs_holding(&table, "through_invariant", &["check", "read_at"]);
    assert!(
        held.is_empty(),
        "{held:?}\n{:?}",
        function_table(&table, "through_invariant").pairs
    );
}

/// [PAR-1] a call-rooted `match` is one member whose footprint and
/// obligations are those of its arms too: each arm's `probe` requirement
/// rests on `check`'s return, so the adjacency `(check, sort_n)` is refused
/// and no run holds both.
#[test]
fn a_match_whose_arm_rests_on_an_earlier_calls_return_is_not_permitted() {
    let source = format!(
        "{STUCK_UNLESS_BELOW_TEN}
fn sort_n(n: u64) -> result: Result<u64, u64> pure {{
  return Ok<u64, u64>(value: n);
}}

fn probe(v: &[u64], n: u64) -> result: unit reads(v) contract {{
  requires n < v^.len;
}} {{
  let seen = v^[n];
  return unit;
}}

fn arm_after_return(v: &[u64], n: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  let m = check(n: n);
  match sort_n(n: n) {{
    Ok(value: k) => {{
      probe(v: v, n: n);
    }}
    Err(error: e) => {{
      probe(v: v, n: n);
    }}
  }}
  return m;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let pair = pair_of(&table, "arm_after_return", "check", "sort_n");
    assert!(!pair.verdict.is_eligible(), "{pair:?}");
    let held = runs_holding(&table, "arm_after_return", &["check", "sort_n"]);
    assert!(held.is_empty(), "{held:?}");
}

/// [PAR-1, HOST-1] a call whose `ensures` contradict the caller's
/// `requires` never returns there, so the state after it is unreachable and
/// the next statement's subscript bound is discharged only by that
/// contradiction. Overlapped, `v^[n]` runs while `above` spins, with
/// nothing bounding `n` by `v^.len`.
#[test]
fn a_member_discharged_only_by_an_earlier_calls_contradiction_is_not_permitted() {
    let source = br#"fn above(n: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures 10_u64 < result;
} {
  loop @spin {
    if 10_u64 < n {
      return n;
    }
  }
}

fn after_above(v: &[u64], n: u64) -> result: u64 reads(v) contract {
  requires n < 5_u64;
} {
  let m = above(n: n);
  let y = v^[n];
  return y;
}
"#;
    let table = permission_of(source);
    let pair = pair_of(&table, "after_above", "above", "a let statement");
    assert!(!pair.verdict.is_eligible(), "{pair:?}");
    let held = runs_holding(&table, "after_above", &["above", "a let statement"]);
    assert!(held.is_empty(), "{held:?}");
}

/// [PAR-1] the rule judges adjacent statements of any block, not only the
/// body's outermost one: the same pair inside a counted loop's body and
/// inside an `if` arm is refused.
#[test]
fn a_member_resting_on_an_earlier_calls_return_in_a_nested_block_is_not_permitted() {
    let source = format!(
        "{READ_AT}
{STUCK_UNLESS_BELOW_TEN}
fn in_loop_body(v: &[u64], n: u64, k: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  for (i in 0_u64..k) {{
    let m = check(n: n);
    let x = read_at(v: v, n: n);
  }}
  return 0_u64;
}}

fn in_arm(v: &[u64], n: u64, w: u64) -> result: u64 reads(v) contract {{
  requires v^.len == 10_u64;
}} {{
  if w > 0_u64 {{
    let m = check(n: n);
    let x = read_at(v: v, n: n);
  }}
  return 0_u64;
}}
"
    );
    let table = permission_of(source.as_bytes());
    let mut granted = Vec::new();
    for function in ["in_loop_body", "in_arm"] {
        let pair = pair_of(&table, function, "check", "read_at");
        if pair.verdict.is_eligible() {
            granted.push(format!("{function}: {pair:?}"));
        }
        for run in runs_holding(&table, function, &["check", "read_at"]) {
            granted.push(format!("{function}: {run}"));
        }
    }
    assert!(granted.is_empty(), "{granted:#?}");
}

/// [PAR-2] a body obligation proved from a local invariant that is itself
/// proved from the loop's written invariant rests on another iteration as
/// much as one proved from the loop invariant directly.
#[test]
fn an_iteration_resting_on_its_loop_invariant_through_a_local_invariant_is_not_permitted() {
    let source = br#"fn guard_at(n: u64, i: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures i <= result;
} {
  loop @spin {
    if i <= n {
      return n;
    }
  }
}

fn spans_through(n: u64, k: u64) -> result: u64 pure contract {
  requires n < 1000_u64;
} {
  for (
    i in 0_u64..k,
    invariant up: i <= n + 1_u64
  ) {
    let base = n + 1_u64;
    invariant inside: i <= base;
    let left = base - i;
    let g = guard_at(n: n, i: i);
  }
  return 0_u64;
}
"#;
    let table = permission_of(source);
    let loops = &function_table(&table, "spans_through").loops;
    let [judged] = loops.as_slice() else {
        panic!("one counted loop: {loops:?}");
    };
    assert!(!judged.verdict.is_permitted(), "{judged:?}");
}

/// The counted loops of `function`, outermost first.
fn loops_outermost_first<'table>(
    table: &'table PermissionMetadata,
    function: &str,
) -> Vec<&'table super::super::super::loop_permission::LoopPermission> {
    let mut loops = function_table(table, function)
        .loops
        .iter()
        .collect::<Vec<_>>();
    loops.sort_by_key(|judged| judged.statement.components().len());
    loops
}

/// [PAR-2] an inner counted loop whose body rests on the outer loop's
/// written invariant: the outer loop's iterations rest on one another and
/// are refused, while the inner loop, "judged by this rule on its own"
/// [PAR-2], rests only on what holds before it in the outer iteration and
/// keeps its permission.
#[test]
fn an_outer_loops_invariant_refuses_the_outer_loop_and_not_the_inner_one() {
    let source = br#"fn guard_at(n: u64, i: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures i <= result;
} {
  loop @spin {
    if i <= n {
      return n;
    }
  }
}

fn nested_spans(n: u64, k: u64, h: u64) -> result: u64 pure contract {
  requires n < 1000_u64;
} {
  for (
    i in 0_u64..k,
    invariant up: i <= n + 1_u64
  ) {
    for (j in 0_u64..h) {
      let base = n + 1_u64;
      let left = base - i;
    }
    let g = guard_at(n: n, i: i);
  }
  return 0_u64;
}
"#;
    let table = permission_of(source);
    let loops = loops_outermost_first(&table, "nested_spans");
    let [outer, inner] = loops.as_slice() else {
        panic!("two counted loops: {loops:?}");
    };
    assert!(!outer.verdict.is_permitted(), "outer: {outer:?}");
    assert!(inner.verdict.is_permitted(), "inner: {inner:?}");
}

/// [PAR-2] a fact an earlier statement of the same iteration establishes is
/// the iteration's own: `base - i` rests on `guard_at`'s return in the same
/// iteration, which the overlapped iteration still runs first, so the loop
/// keeps its permission.
#[test]
fn an_iteration_resting_on_its_own_earlier_call_is_permitted() {
    let source = br#"fn guard_at(n: u64, i: u64) -> result: u64 pure contract {
  ensures result == n;
  ensures i <= result;
} {
  loop @spin {
    if i <= n {
      return n;
    }
  }
}

fn own_iteration(n: u64, k: u64) -> result: u64 pure contract {
  requires n < 1000_u64;
} {
  for (i in 0_u64..k) {
    let g = guard_at(n: n, i: i);
    let base = n + 1_u64;
    let left = base - i;
  }
  return 0_u64;
}
"#;
    let table = permission_of(source);
    let loops = &function_table(&table, "own_iteration").loops;
    let [judged] = loops.as_slice() else {
        panic!("one counted loop: {loops:?}");
    };
    assert!(judged.verdict.is_permitted(), "{judged:?}");
}

/// [PAR-2] a written invariant the body's obligations do not need does not
/// refuse the loop: `i < v^.len` follows from the binder's range and the
/// `requires`, with no fact another iteration establishes.
#[test]
fn an_iteration_whose_obligations_need_no_written_invariant_is_permitted() {
    let source = br#"fn fill_prefix_kept(v: &[u64], k: u64) -> result: unit writes(v) contract {
  requires k <= v^.len;
} {
  for (
    i in 0_u64..k,
    invariant up: i <= k
  ) {
    set v^[i] = 7_u64;
  }
  return unit;
}
"#;
    let table = permission_of(source);
    let loops = &function_table(&table, "fill_prefix_kept").loops;
    let [judged] = loops.as_slice() else {
        panic!("one counted loop: {loops:?}");
    };
    assert!(judged.verdict.is_permitted(), "{judged:?}");
}

/// [PAR-1] a pair separation proved from the function's `requires`, which
/// holds before the run's first member, still separates the pair inside a
/// run that begins with an independent call.
#[test]
fn a_separation_resting_on_the_requires_keeps_its_run() {
    let source = format!(
        "{PASS_ON}
fn stamp(part: &[u64]) -> result: unit writes(part) {{
  let count = part^.len;
  for (k in 0_u64..count) {{
    set part^[k] = 1_u64;
  }}
  return unit;
}}

fn split_stamps(v: &[u64], n: u64, w: u64) -> result: u64 writes(v) contract {{
  requires v^.len == 11_u64;
  requires n <= 10_u64;
}} {{
  let z = pass_on(w: w);
  stamp(part: &v^[0_u64..n]);
  stamp(part: &v^[n..11_u64]);
  return z;
}}
"
    );
    let table = permission_of(source.as_bytes());
    run_of(&table, "split_stamps", &["pass_on", "stamp", "stamp"]);
}
