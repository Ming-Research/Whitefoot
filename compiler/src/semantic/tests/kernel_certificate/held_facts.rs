//! [PRF-1, PRF-2] adversarial tests of a named step whose fact the state
//! holds, which no derivation stands behind any more, and of what an atomic
//! statement's block knows of the state it holds [SHARE-2, STATE-2]. Each
//! refused claim is false of an execution its test names.

use super::{Fixture, Outcome, fixture, verdict};
use crate::semantic::kernel::certificate::rejection::Condition;
use crate::semantic::kernel::derive::Outcome as Derived;

/// The certificate of the only invariant of `items` holds.
fn assert_holds(items: &str) {
    assert_eq!(verdict(items), Outcome::Holds, "{items}");
}

/// Its steps hold and do not give its target.
fn assert_target_open(items: &str) {
    let outcome = verdict(items);
    assert!(matches!(outcome, Outcome::TargetNotDerived(_)), "{outcome:?}\n{items}");
}

/// [PRF-2] a loop writes the content the requirement bounds: the instance
/// still speaks of the content at the entry. The loop leaves 11 in each
/// element.
#[test]
fn a_held_requirement_says_nothing_of_what_a_loop_wrote() {
    let items = |bounded: &str| {
        format!(
            "fn inner(c: &Array<u64, 8>) -> r: u64 writes(c) contract {{
  requires forall cap(k in 0_u64..8_u64): c^[k] <= 10_u64;
}} {{
  let x = c^[0_u64];
  for (i in 0_u64..8_u64) {{
    set c^[i] = 11_u64;
  }}
  let y = c^[0_u64];
  invariant small: {bounded} <= 10_u64 {{
    use cap(0_u64);
  }}
  return y;
}}
"
        )
    };
    assert_holds(&items("x"));
    assert_target_open(&items("y"));
}

/// [PRF-2] the same of a call that writes the content: `raise` may leave any
/// value.
#[test]
fn a_held_requirement_says_nothing_of_what_a_call_wrote() {
    let items = |bounded: &str| {
        format!(
            "fn raise(c: &Array<u64, 8>) -> r: unit writes(c) {{
  set c^[0_u64] = 11_u64;
  return unit;
}}

fn inner(c: &Array<u64, 8>) -> r: u64 writes(c) contract {{
  requires forall cap(k in 0_u64..8_u64): c^[k] <= 10_u64;
}} {{
  let x = c^[0_u64];
  raise(c: c);
  let y = c^[0_u64];
  invariant small: {bounded} <= 10_u64 {{
    use cap(0_u64);
  }}
  return y;
}}
"
        )
    };
    assert_holds(&items("x"));
    assert_target_open(&items("y"));
}

/// [PRF-2, STATE-5] an enclosing loop's invariant is held of the content at
/// the loop's header, so a step after a write in the body says nothing of
/// what the write left, 11, which the body then takes back.
#[test]
fn a_held_header_invariant_speaks_of_the_header() {
    let items = |bounded: &str| {
        format!(
            "fn inner(c: &Array<u64, 8>) -> r: u64 writes(c) contract {{
  requires forall cap(k in 0_u64..8_u64): c^[k] <= 10_u64;
}} {{
  for (
    i in 0_u64..8_u64,
    invariant forall low(k in 0_u64..8_u64): c^[k] <= 10_u64
  ) {{
    let x = c^[i];
    set c^[i] = 11_u64;
    let y = c^[i];
    invariant small: {bounded} <= 10_u64 {{
      use low(i);
    }}
    set c^[i] = x;
  }}
  return 0_u64;
}}
"
        )
    };
    assert_holds(&items("x"));
    assert_target_open(&items("y"));
}

/// [PRF-2] the range's end and the conclusion's bound are read where the
/// state holds the fact as well, not at the step: with `n` 1, `m` 0 and `v`
/// 5 the requirement holds, and after the writes `v` is below `n` and not at
/// or below `m`.
#[test]
fn a_held_facts_range_and_bound_keep_their_first_content() {
    let items = |before: &str, after: &str| {
        format!(
            "fn inner(n: &u64, m: &u64, v: u64) -> r: u64 writes(n), writes(m) contract {{
  requires v < 50_u64;
  requires forall f(q in 0_u64..n^): q <= m^;
}} {{
  let end = n^;
  let bound = m^;
{before}  set n^ = 50_u64;
{after}  invariant small: v <= bound {{
    use f(v);
  }}
  return end;
}}
"
        )
    };
    // `v` is below the new end alone.
    assert_target_open(&items("", ""));
    // `v` is below the first end, and `bound` was read before the write.
    let within = items("", "  set m^ = 0_u64;\n").replace("requires v < 50_u64;", "requires v < n^;");
    assert_holds(&within);
    // The new content of `m` is 0, of which the fact says nothing.
    let stale = within.replace("  invariant small:", "  let last = m^;\n  invariant small:").replace("v <= bound", "v <= last");
    assert_target_open(&stale);
}

/// [REL-4, PRF-2] a range fact says something of an element only where the
/// element is there. Both requirements hold of an empty window, so their
/// instances at 0 are no contradiction, and `v` may be 100. With one element
/// in the window the two do contradict each other.
#[test]
fn held_facts_of_an_absent_element_prove_nothing() {
    let items = |more: &str| {
        format!(
            "fn inner(w: &Slots<u64, 8>, v: u64) -> r: u64 reads(w.len) contract {{
{more}  requires forall low(k in 0_u64..w^.len): w^[k] <= 10_u64;
  requires forall high(k in 0_u64..w^.len): w^[k] >= 20_u64;
}} {{
  let n = w^.len;
  invariant bad: v <= 5_u64 {{
    use low(0_u64);
    use high(0_u64);
  }}
  return n;
}}
"
        )
    };
    assert_target_open(&items(""));
    assert_holds(&items("  requires 1_u64 <= w^.len;\n"));
}

/// [PRF-1, REL-4] a held fact spares its instance the derivation and not the
/// reads of the written values: `a^[i]` with `i` unbounded is no value.
#[test]
fn a_held_facts_written_value_is_still_proved_defined() {
    let items = |bound: &str| {
        format!(
            "fn inner(a: &Array<u64, 4>, i: u64, n: u64, m: u64) -> r: u64 reads(a) contract {{
  requires i < {bound};
  requires forall f(q in 0_u64..n): q <= m;
}} {{
  if i < 4_u64 {{
    let x = a^[i];
    if x < n {{
      return x;
    }}
  }}
  invariant small: m >= 0_u64 {{
    use f(a^[i]);
  }}
  return n;
}}
"
        )
    };
    let outcome = verdict(&items("5_u64"));
    assert_eq!(super::prf1(&outcome).condition, Condition::Derivation, "{outcome:?}");
}

/// A shared span whose invariant every statement finds and leaves true.
const SPAN: &str = "struct Span {
  low: u64;
  high: u64;
  invariant ordered(s): s.low <= s.high;
}

";

fn proved(test: &Fixture, name: &str) -> bool {
    test.invariant_outcome(name) == Derived::Proved
}

/// [STATE-2, SHARE-2, INV-2] a block starts with the invariant of the state
/// it holds, and a write to the state takes from it what it said of the
/// field: `x` may exceed `high`.
#[test]
fn a_held_states_invariant_ends_at_a_write_of_the_state() {
    let test = fixture(
        &format!(
            "{SPAN}fn probe(cell: Shared<Span>, x: u64) -> r: u64 pure waits {{
  let seen = 0_u64;
  atomic t = &cell {{
    let a = t^.low;
    let b = t^.high;
    invariant before: a <= b;
    set t^.low = x;
    let c = t^.low;
    invariant written: c == x;
    invariant after: c <= b;
    set t^.low = a;
    set seen = a;
  }}
  return seen;
}}
"
        ),
        "probe",
    );
    assert!(proved(&test, "before"));
    assert!(proved(&test, "written"));
    assert!(!proved(&test, "after"));
}

/// [SHARE-3, STATE-1] another context may change the object between two
/// statements, and between two rounds of one statement in a loop.
#[test]
fn two_statements_on_one_handle_hold_two_states() {
    let test = fixture(
        &format!(
            "{SPAN}fn probe(cell: Shared<Span>) -> r: u64 pure waits {{
  let a = 0_u64;
  let b = 0_u64;
  atomic t = &cell {{
    set a = t^.high;
  }}
  atomic u = &cell {{
    set b = u^.high;
  }}
  invariant same: a == b;
  let last = b;
  for (i in 0_u64..2_u64) {{
    let now = 0_u64;
    atomic w = &cell {{
      set now = w^.high;
    }}
    if i == 1_u64 {{
      invariant again: now == last;
    }}
    set last = now;
  }}
  return last;
}}
"
        ),
        "probe",
    );
    assert!(!proved(&test, "same"));
    assert!(!proved(&test, "again"));
}

/// [STATE-2, SHARE-2] the block starts with what its guard states, of the
/// state as the guard read it: after a write the guard says nothing of the
/// field.
#[test]
fn a_guards_fact_ends_at_a_write_of_the_state() {
    let test = fixture(
        &format!(
            "{SPAN}fn probe(cell: Shared<Span>, x: u64) -> r: u64 pure waits {{
  let seen = 0_u64;
  atomic t = &cell when t^.low == 3_u64 {{
    let a = t^.low;
    invariant guarded: a == 3_u64;
    set t^.low = x;
    let b = t^.low;
    invariant stale: b == 3_u64;
    set t^.low = a;
    set seen = a;
  }}
  return seen;
}}
"
        ),
        "probe",
    );
    assert!(proved(&test, "guarded"));
    assert!(!proved(&test, "stale"));
}

/// [EFF-5, STATE-1] a call that writes the held state through the target's
/// reference leaves a new content, which carries the type's invariant again.
#[test]
fn a_call_that_writes_the_held_state_renews_it() {
    let test = fixture(
        &format!(
            "{SPAN}fn stir(s: &Span) -> r: unit writes(s) {{
  set s^ = Span(low: 0_u64, high: 0_u64);
  return unit;
}}

fn probe(cell: Shared<Span>) -> r: u64 pure waits {{
  let seen = 0_u64;
  atomic t = &cell {{
    let a = t^.high;
    stir(s: t);
    let c = t^.low;
    let d = t^.high;
    invariant stale: a == d;
    invariant still: c <= d;
    set seen = d;
  }}
  return seen;
}}
"
        ),
        "probe",
    );
    assert!(!proved(&test, "stale"));
    assert!(proved(&test, "still"));
}
