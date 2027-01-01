//! Adversarial programs of a join that leaves an input out [STATE-4, DER-3], of a checked row's
//! facts after a join [OP-17] and of the state an atomic statement holds [STATE-3, SHARE-2]. Each
//! expected answer is read from the specification's rules and from an execution the program does,
//! or cannot, have: a goal some execution falsifies is never proved.

use std::fmt::Write as _;

use super::checked;
use super::invariants::walk;
use super::stopped_joins::{Taking, chain};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::state::Trial;

/// `stop` never returns where `x` is at least 7, since its two
/// postconditions contradict that; `may` states no upper bound and returns.
const CALLEES: &str = "fn stop(x: u64) -> r: u64 pure contract {\n  ensures r > x;\n  ensures r <= 7_u64;\n} {\n  if x < 7_u64 {\n    return 7_u64;\n  }\n  loop {\n    continue;\n  }\n}\n\nfn may(x: u64) -> r: u64 pure {\n  return 9_u64;\n}\n\n";

/// Asserts of each local invariant of `probe` whether it is proved, that the
/// state is valid and that every input left out was found before a value
/// after its join was formed.
fn answers(items: &str, expected: &[(&str, bool)]) {
    let source = format!("{CALLEES}{items}");
    let (kept, _) = checked(&source, "probe");
    let mut state = kept.state().expect("the state forms");
    let walked = walk(&kept, &mut state, Shortcuts::On);
    let found = walked
        .invariants
        .iter()
        .map(|(name, outcome)| (name.as_str(), *outcome == Outcome::Proved))
        .collect::<Vec<_>>();
    assert_eq!(found, expected, "{:?}\n{items}", walked.invariants);
    assert_eq!(state.validate(), Ok(()), "{items}");
    assert_eq!(state.left_out_late, 0, "{items}");
}

/// `items` proves its goals, and with `stop` replaced by a function that may
/// return it proves none.
fn only_where_it_stops(items: &str, goals: &[&str]) {
    answers(
        items,
        &goals.iter().map(|goal| (*goal, true)).collect::<Vec<_>>(),
    );
    let returning = items.replace("stop(", "may(");
    assert_ne!(returning, items);
    answers(
        &returning,
        &goals.iter().map(|goal| (*goal, false)).collect::<Vec<_>>(),
    );
}

/// [STATE-4, STATE-5] the exits of a loop join as any join does: the `break`
/// after the call that does not return is left out, so `y` keeps `x`'s value.
#[test]
fn a_loop_s_exits_leave_out_a_contradictory_break() {
    only_where_it_stops(
        "fn probe(x: u64, w: u64, c: Bool) -> result: unit pure {\n  let before = x *wrap w;\n  let y = x;\n  loop @again {\n    if c {\n      continue @again;\n    }\n    if x >= 7_u64 {\n      set y = stop(x: x);\n      break @again;\n    }\n    break @again;\n  }\n  let after = y *wrap w;\n  invariant same: before == after;\n  return unit;\n}\n",
        &["same"],
    );
}

/// [STATE-4, STATE-5] a join in a loop's body leaves its input out over the
/// iteration's own values.
#[test]
fn a_join_in_a_loop_leaves_out_its_input_at_each_iteration() {
    only_where_it_stops(
        "fn probe(n: u64, w: u64) -> result: unit pure {\n  for (k in 0_u64..n) {\n    let before = k *wrap w;\n    let y = k;\n    if k >= 7_u64 {\n      set y = stop(x: k);\n    }\n    let after = y *wrap w;\n    invariant same: before == after;\n  }\n  return unit;\n}\n",
        &["same"],
    );
}

/// [STATE-5] an arm that only the first iteration contradicts is taken in the
/// second, where `t` is 0 and then `k`: at `k` 2 it is 1.
#[test]
fn an_arm_only_the_first_iteration_contradicts_is_kept() {
    answers(
        "fn probe(n: u64) -> result: unit pure {\n  let t = 0_u64;\n  for (k in 0_u64..n) {\n    let y = 0_u64;\n    if t > 0_u64 {\n      set y = 5_u64;\n    }\n    invariant none: y == 0_u64;\n    set t = k;\n  }\n  return unit;\n}\n",
        &[("none", false)],
    );
}

/// [STATE-4, REF-1] a reference rebound in the input left out names after the
/// join the one place it named before, so a write through it writes `a` and
/// keeps `b`.
#[test]
fn a_reference_rebound_in_the_input_left_out_keeps_its_place() {
    only_where_it_stops(
        "fn probe(q: u64) -> result: unit pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let r = &a;\n  if q >= 7_u64 {\n    let never = stop(x: q);\n    set r = &b;\n  }\n  set r^ = 3_u64;\n  invariant written: a == 3_u64;\n  invariant kept: b == 2_u64;\n  return unit;\n}\n",
        &["written", "kept"],
    );
}

/// [STATE-4, REF-1, EFF-5] the same of a call that writes through the
/// reference: it renews `a` alone.
#[test]
fn a_call_through_a_reference_rebound_in_the_input_left_out_keeps_the_other_place() {
    let items = "fn renew(p: &u64, v: u64) -> result: unit writes(p) {\n  set p^ = v;\n  return unit;\n}\n\nfn probe(q: u64, v: u64) -> result: unit pure {\n  let a = 1_u64;\n  let b = 2_u64;\n  let r = &a;\n  if q >= 7_u64 {\n    let never = stop(x: q);\n    set r = &b;\n  }\n  renew(p: r, v: v);\n  invariant kept: b == 2_u64;\n  return unit;\n}\n";
    only_where_it_stops(items, &["kept"]);
}

/// [STATE-4] where two inputs of three remain, the joined value is one of
/// theirs: at most 2, and neither 1 nor 2 alone.
#[test]
fn two_inputs_that_remain_bound_a_joined_value_by_themselves() {
    answers(
        "fn probe(k: u64, q: u64) -> result: unit pure {\n  let y = 0_u64;\n  match k {\n    0_u64 => {\n      set y = 1_u64;\n    }\n    1_u64 => {\n      set y = 2_u64;\n    }\n    else => {\n      if q < 7_u64 {\n        return unit;\n      }\n      set y = stop(x: q);\n      set y = 100_u64;\n    }\n  }\n  invariant most: y <= 2_u64;\n  invariant least: y >= 1_u64;\n  invariant one: y <= 1_u64;\n  invariant two: y >= 2_u64;\n  return unit;\n}\n",
        &[
            ("most", true),
            ("least", true),
            ("one", false),
            ("two", false),
        ],
    );
}

/// [STATE-2, DER-3] the variant an earlier match excluded contradicts the arm
/// that selects it again: variant atoms are comparisons of one tag.
#[test]
fn an_arm_of_an_excluded_variant_is_left_out() {
    let source = |first: &str| {
        format!(
            "fn probe(o: Option<u64>, x: u64, w: u64) -> result: unit pure {{\n  match &o {{\n    Some(value: v) => {{\n      {first}\n    }}\n    None() => {{\n    }}\n  }}\n  let before = x *wrap w;\n  let y = x;\n  match &o {{\n    Some(value: v) => {{\n      set y = v^;\n    }}\n    None() => {{\n    }}\n  }}\n  let after = y *wrap w;\n  invariant same: before == after;\n  return unit;\n}}\n"
        )
    };
    answers(&source("return unit;"), &[("same", true)]);
    answers(&source("let seen = v^;"), &[("same", false)]);
}

/// [STATE-4] a contradiction that holds before a nested join holds in each of
/// its inputs, so after it as well, and the outer join leaves the arm out.
#[test]
fn a_contradiction_passes_a_nested_join() {
    only_where_it_stops(
        "fn probe(x: u64, w: u64, c: Bool) -> result: unit pure {\n  let before = x *wrap w;\n  let y = x;\n  if x >= 7_u64 {\n    let never = stop(x: x);\n    if c {\n      set y = 1_u64;\n    } else {\n      set y = 2_u64;\n    }\n  }\n  let after = y *wrap w;\n  invariant same: before == after;\n  return unit;\n}\n",
        &["same"],
    );
}

/// [STATE-2] no arrival reaches a join whose every input is contradictory, so
/// every goal about its joined value is derived there.
#[test]
fn a_join_no_input_reaches_proves_what_its_inputs_prove() {
    only_where_it_stops(
        "fn probe(x: u64, c: Bool) -> result: unit pure {\n  if x >= 7_u64 {\n    let y = 0_u64;\n    if c {\n      set y = stop(x: x);\n    } else {\n      set y = stop(x: x);\n    }\n    invariant any: y <= 3_u64;\n  }\n  return unit;\n}\n",
        &["any"],
    );
}

/// [OP-17, STATE-4] what a checked row gives where it is computed holds of its
/// result after a join of arms that leave the result alone; and one product
/// computed in both arms, under different bounds of its operands, is bounded
/// by neither arm's own bound alone: with `c` false it may be 30.
#[test]
fn a_checked_row_s_facts_pass_a_join_and_one_arm_s_do_not() {
    answers(
        "fn probe(a: u64, b: u64, c: Bool) -> result: unit pure {\n  if a > 4_u64 {\n    return unit;\n  }\n  if b > 5_u64 {\n    return unit;\n  }\n  let p = a *checked b;\n  let z = 0_u64;\n  if c {\n    set z = 1_u64;\n  }\n  match p {\n    Ok(value: v) => {\n      invariant most: v <= 20_u64;\n      invariant less: v <= 19_u64;\n    }\n    Err(error: e) => {\n    }\n  }\n  return unit;\n}\n",
        &[("most", true), ("less", false)],
    );
    answers(
        "fn probe(a: u64, b: u64, c: Bool) -> result: unit pure {\n  let p = 0_u64 *checked 0_u64;\n  if c {\n    if a > 4_u64 {\n      return unit;\n    }\n    if b > 5_u64 {\n      return unit;\n    }\n    set p = a *checked b;\n  } else {\n    if a > 2_u64 {\n      return unit;\n    }\n    if b > 15_u64 {\n      return unit;\n    }\n    set p = a *checked b;\n  }\n  match p {\n    Ok(value: v) => {\n      invariant stronger: v <= 20_u64;\n    }\n    Err(error: e) => {\n    }\n  }\n  return unit;\n}\n",
        &[("stronger", false)],
    );
}

/// [STATE-5, OP-17] what a checked row gave in one iteration bounds no result
/// of another: at the header `p` is any iteration's.
#[test]
fn a_checked_row_s_facts_stay_in_their_iteration() {
    answers(
        "fn probe(n: u64) -> result: unit pure {\n  let p = 1_u64 *checked 1_u64;\n  for (k in 0_u64..n) {\n    match p {\n      Ok(value: v) => {\n        invariant first: v <= 1_u64;\n      }\n      Err(error: e) => {\n      }\n    }\n    set p = k *checked 3_u64;\n  }\n  return unit;\n}\n",
        &[("first", false)],
    );
}

const TALLY: &str = "struct Tally {\n  n: u64;\n  invariant few(tally): tally.n <= 9_u64;\n}\n\nstruct Pair {\n  left: Tally;\n  free: u64;\n}\n\n";

/// [STATE-3, SHARE-2] each arrival at an atomic statement gives the state a
/// version of its own: what one round of a loop saw of the object bounds
/// nothing in the next, where another strand may have written it.
#[test]
fn a_length_seen_in_one_round_is_not_the_next_round_s() {
    answers(
        &format!(
            "{TALLY}fn probe(pair: Shared<Pair>, n: u64) -> result: unit pure waits {{\n  let seen = 0_u64;\n  for (k in 0_u64..n) {{\n    atomic s = &pair {{\n      invariant again: s^.free == seen;\n      set seen = s^.free;\n      invariant now: s^.free == seen;\n    }}\n  }}\n  return unit;\n}}\n"
        ),
        &[("again", false), ("now", true)],
    );
}

/// [STATE-2, INV-2] the invariant of a part of the held state is a fact at
/// entry, over that part alone, and a join in the block keeps it where the
/// other field alone is written.
#[test]
fn the_invariant_of_a_held_part_passes_a_join_in_the_block() {
    answers(
        &format!(
            "{TALLY}fn probe(pair: Shared<Pair>, c: Bool) -> result: unit pure waits {{\n  atomic s = &pair {{\n    if c {{\n      set s^.free = 100_u64;\n    }}\n    invariant part: s^.left.n <= 9_u64;\n    invariant other: s^.free <= 9_u64;\n  }}\n  return unit;\n}}\n"
        ),
        &[("part", true), ("other", false)],
    );
}

/// [STATE-3, SHARE-2] a write in an arm the held state's own invariant
/// contradicts is left out, and so the state keeps its entry version; the
/// same arm on a field no invariant bounds is taken.
#[test]
fn an_arm_the_held_state_s_invariant_contradicts_is_left_out() {
    for (field, proved) in [("left.n", true), ("free", false)] {
        answers(
            &format!(
                "{TALLY}fn probe(pair: Shared<Pair>, w: u64) -> result: unit pure waits {{\n  atomic s = &pair {{\n    let before = s^.free *wrap w;\n    if s^.{field} > 9_u64 {{\n      set s^.free = 1_u64;\n    }}\n    let after = s^.free *wrap w;\n    invariant same: before == after;\n  }}\n  return unit;\n}}\n"
            ),
            &[("same", proved)],
        );
    }
}

/// The start of a body in which `r` names `a`, and `b` only where the input
/// left out is taken.
const REBOUND: &str =
    "  let r = &a;\n  if q >= 7_u64 {\n    let never = stop(x: q);\n    set r = &b;\n  }\n";

/// [STATE-4, REF-1, OP-17] a window operation through such a reference
/// changes the length of the one window it names.
#[test]
fn a_window_operation_through_a_reference_rebound_in_the_input_left_out_keeps_the_other_window() {
    only_where_it_stops(
        &format!(
            "fn probe(q: u64) -> result: unit pure {{\n  let a = slots_new::<u64, 4>();\n  let b = slots_new::<u64, 4>();\n{REBOUND}  place_back(window: r, value: 1_u64);\n  invariant grown: a.len == 1_u64;\n  invariant kept: b.len == 0_u64;\n  return unit;\n}}\n"
        ),
        &["grown", "kept"],
    );
}

/// [STATE-4, REF-1, OP-17] an exchange through such a reference exchanges the
/// place it names with the other operand's.
#[test]
fn an_exchange_through_a_reference_rebound_in_the_input_left_out_keeps_the_other_place() {
    only_where_it_stops(
        &format!(
            "fn probe(q: u64) -> result: unit pure {{\n  let a = slots_new::<u64, 4>();\n  let b = slots_new::<u64, 4>();\n  let c = slots_new::<u64, 4>();\n  place_back(window: &a, value: 1_u64);\n  place_back(window: &c, value: 1_u64);\n  place_back(window: &c, value: 1_u64);\n{REBOUND}  swap(first: r, second: &c);\n  invariant given: a.len == 2_u64;\n  invariant taken: c.len == 1_u64;\n  invariant kept: b.len == 0_u64;\n  return unit;\n}}\n"
        ),
        &["given", "taken", "kept"],
    );
}

/// [STATE-3, EFF-5] a call that writes through two references renews what
/// each names: the place such a reference no longer names is kept, and
/// neither of the two written ones is.
#[test]
fn a_call_through_two_references_renews_both_places_it_names() {
    answers(
        &format!(
            "fn renew(p: &u64, o: &u64, v: u64) -> result: unit writes(p), writes(o) {{\n  set p^ = v;\n  set o^ = v;\n  return unit;\n}}\n\nfn probe(q: u64, v: u64) -> result: unit pure {{\n  let a = 1_u64;\n  let b = 2_u64;\n  let c = 3_u64;\n{REBOUND}  renew(p: r, o: &c, v: v);\n  invariant kept: b == 2_u64;\n  invariant first: a == 1_u64;\n  invariant second: c == 3_u64;\n  return unit;\n}}\n"
        ),
        &[("kept", true), ("first", false), ("second", false)],
    );
}

/// [STATE-4, REF-1] the two places may be elements of one array: the write
/// reaches the one element the reference names.
#[test]
fn a_write_through_a_reference_rebound_in_the_input_left_out_keeps_the_other_element() {
    only_where_it_stops(
        "fn probe(q: u64) -> result: unit pure {\n  let xs = array_filled::<u64, 2>(value: 2_u64);\n  let r = &xs[0_u64];\n  if q >= 7_u64 {\n    let never = stop(x: q);\n    set r = &xs[1_u64];\n  }\n  set r^ = 3_u64;\n  let first = xs[0_u64];\n  let second = xs[1_u64];\n  invariant written: first == 3_u64;\n  invariant kept: second == 2_u64;\n  return unit;\n}\n",
        &["written", "kept"],
    );
}

/// [STATE-4, DER-2] an input left out names nothing the joined value counts
/// against the atoms' ceiling, and decides neither which value is joined nor
/// its name past the ceiling. `v0` is one of 32 parts of `s`, more than the
/// ceiling holds: where the input that gives it is left out the value is the
/// other one's, and where it is one that remains the value is `v0`.
#[test]
fn an_input_left_out_counts_nothing_against_the_ceiling() {
    let stopping = "    let never = stop(x: k);\n";
    for (what, rest) in [
        (
            "the input left out is over the ceiling",
            format!(
                "  let y = k;\n  if k >= 7_u64 {{\n{stopping}    set y = v0;\n  }}\n  invariant same: y == k;\n"
            ),
        ),
        (
            "the input that remains is over the ceiling",
            format!(
                "  let y = v0;\n  if k >= 7_u64 {{\n{stopping}    set y = k;\n  }}\n  invariant same: y == v0;\n"
            ),
        ),
        (
            "two inputs over the ceiling remain",
            format!(
                "  let y = v0;\n  let z = v0;\n  if n == 9_u64 {{\n    set y = v1.b;\n    set z = v1.b;\n  }} else if k >= 7_u64 {{\n{stopping}    set y = k;\n    set z = n;\n  }}\n  invariant same: y == z;\n"
            ),
        ),
    ] {
        for (called, proved) in [("stop(", true), ("may(", false)] {
            let source = format!("{CALLEES}{}", chain(5, Taking::Branch, &rest))
                .replace("= stop(", &format!("= {called}"));
            let (kept, _) = checked(&source, "probe");
            let mut state = kept
                .state()
                .expect("the state forms")
                .tried(16, Trial::default());
            let walked = walk(&kept, &mut state, Shortcuts::On);
            let [(_, outcome)] = walked.invariants.as_slice() else {
                panic!("{what}: {:?}", walked.invariants);
            };
            assert_eq!(
                *outcome == Outcome::Proved,
                proved,
                "{what}, {called}: {outcome:?}"
            );
            assert_eq!(state.validate(), Ok(()), "{what}, {called}");
            assert_eq!(state.left_out_late, 0, "{what}, {called}");
        }
    }
}

/// [STATE-3, STATE-4] an input left out decides nothing of a read through a
/// reference that may name more places than the ceiling: neither that no
/// write is read back, nor how many writes are. `q0` and `w` may each name
/// any of the 32 parts of `root`, so `x` is proved at most 2 only where the
/// two remaining inputs' writes are read back.
#[test]
fn an_input_left_out_decides_nothing_of_a_read_through_a_reference() {
    let mut types = String::new();
    let mut descent = "  let q5 = root;\n".to_owned();
    for level in 1..=5 {
        let below = if level == 1 {
            "u64".to_owned()
        } else {
            format!("T{}", level - 1)
        };
        let _ = write!(
            types,
            "struct T{level} {{\n  a: {below};\n  b: {below};\n}}\n\n"
        );
    }
    for to in (0..5).rev() {
        let from = to + 1;
        let _ = write!(
            descent,
            "  let q{to} = &q{from}^.a;\n  if n > {to}_u64 {{\n    set q{to} = &q{from}^.b;\n  }}\n"
        );
    }
    descent.push_str("  let w = &q1^.b;\n  if n > 20_u64 {\n    set w = &q1^.a;\n  }\n");
    let many = (0..20)
        .map(|write| {
            format!(
                "      if m > {write}_u64 {{\n        set r^ = {}_u64;\n      }}\n",
                write + 5
            )
        })
        .collect::<String>();
    let many = format!("      set r^ = 4_u64;\n{many}");
    let mut wrong = Vec::new();
    for (what, second, never) in [
        ("the input left out writes nothing", "", ""),
        (
            "the input left out writes more values than the ceiling",
            "",
            many.as_str(),
        ),
        ("the join selects the reference", "      set r = w;\n", ""),
        (
            "the join selects the reference, with many writes left out",
            "      set r = w;\n",
            many.as_str(),
        ),
    ] {
        for (called, proved) in [("stop", true), ("may", false)] {
            let source = format!(
                "{CALLEES}{types}fn probe(root: &T5, n: u64, m: u64, k: u64, p: u64) -> result: unit writes(root) {{\n{descent}  let r = q0;\n  match k {{\n    0_u64 => {{\n      set r^ = 1_u64;\n    }}\n    1_u64 => {{\n{second}      set r^ = 2_u64;\n    }}\n    else => {{\n      if p < 7_u64 {{\n        return unit;\n      }}\n      let never = {called}(x: p);\n{never}    }}\n  }}\n  let x = r^;\n  invariant most: x <= 2_u64;\n  return unit;\n}}\n"
            );
            let (kept, _) = checked(&source, "probe");
            let mut state = kept
                .state()
                .expect("the state forms")
                .tried(16, Trial::default());
            let walked = walk(&kept, &mut state, Shortcuts::On);
            let [(_, outcome)] = walked.invariants.as_slice() else {
                panic!("{what}: {:?}", walked.invariants);
            };
            if (*outcome == Outcome::Proved) != proved {
                wrong.push(format!("{what}, {called}: {outcome:?}"));
            }
            assert_eq!(state.validate(), Ok(()), "{what}, {called}");
            assert_eq!(state.left_out_late, 0, "{what}, {called}");
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
