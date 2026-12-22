//! [STATE-1, STATE-4, DER-1] what the bounds a join records, the forms it
//! carries and the derivation's outcomes must be at every arrival: a bound
//! recorded with no condition, and a form carried to later joins, holds
//! under every valuation of each input's facts, the input's value in place
//! of the joined one; and an invariant that a path of the program makes
//! false is never proved, nor refuted where another path makes it true.

use std::collections::BTreeMap;

use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::derive::join::bounds;
use crate::semantic::kernel::derive::number::Num;
use crate::semantic::kernel::relation::{Atom, CompareOp, Exact, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::{Carried, Fact, Selected};
use crate::semantic::kernel::state::values::{Node, ValueId};

use super::invariants::walk;
use super::{SPREAD, checked, each_invariant, formed, invariant_point, over_values, the_join, values_of};
use crate::semantic::kernel::relation::recording::Site;

/// One deterministic stream of small numbers.
struct Stream(u64);

impl Stream {
    fn next(&mut self, below: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % below
    }

    fn small(&mut self, span: i128) -> i128 {
        i128::from(self.next(u64::try_from(2 * span + 1).unwrap_or(1))) - span
    }
}

/// Whether `relation` holds where each value has the integer `value` gives
/// it; `None` where it names a value `value` does not give, or a domain atom.
fn holds(relation: &Relation<ValueId>, value: &impl Fn(ValueId) -> Option<i128>) -> Option<bool> {
    Some(match relation {
        Relation::True => true,
        Relation::False => false,
        Relation::Not(inner) => !holds(inner, value)?,
        Relation::And(parts) => {
            let mut all = true;
            for part in parts {
                all &= holds(part, value)?;
            }
            all
        }
        Relation::Or(parts) => {
            let mut any = false;
            for part in parts {
                any |= holds(part, value)?;
            }
            any
        }
        Relation::Atom(Atom::Compare(atom)) => {
            let mut sum = atom.constant();
            for (key, coefficient) in atom.terms() {
                sum += coefficient * value(*key)?;
            }
            match atom.op() {
                CompareOp::Le => sum <= 0,
                CompareOp::Eq => sum == 0,
                CompareOp::Ne => sum != 0,
            }
        }
        Relation::Atom(Atom::Domain(_)) => return None,
    })
}

/// Whether a fact holds under the valuation; `None` as for [`holds`].
fn fact_holds(fact: &Fact, value: &impl Fn(ValueId) -> Option<i128>) -> Option<bool> {
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation, .. } => holds(relation, value),
        Fact::Selection {
            value: of,
            selected: Selected::Integer(integer),
        } => Some(value(*of)? == *integer),
        Fact::Selection {
            value: of,
            selected: Selected::Other(set),
        } => Some(!set.contains(&value(*of)?)),
        _ => None,
    }
}

/// Whether a carried form holds under the valuation; `None` where it names
/// a value the valuation does not give.
fn carried_holds(carried: &Carried, value: &impl Fn(ValueId) -> Option<i128>) -> Option<bool> {
    let small = |number: &Num| match number {
        Num::Small(number) => Some(*number),
        Num::Big(_) => None,
    };
    let mut sum = 0_i128;
    for (key, coefficient) in &carried.form {
        sum += small(coefficient)? * value(*key)?;
    }
    Some(sum <= small(&carried.bound)?)
}

/// A fact over `n` and `m`: a comparison of `a n + b m + k` with zero, or an
/// integer selection of one of them.
fn generated(stream: &mut Stream, n: ValueId, m: ValueId) -> Fact {
    if stream.next(5) == 0 {
        return Fact::Selection {
            value: if stream.next(2) == 0 { n } else { m },
            selected: Selected::Integer(stream.small(3) + 3),
        };
    }
    let mut left = Sum::constant(Exact::from(stream.small(6)));
    left.add_term(n, &Exact::from(stream.small(2)));
    left.add_term(m, &Exact::from(stream.small(2)));
    let written = [
        Written::LessEqual,
        Written::Less,
        Written::GreaterEqual,
        Written::Greater,
        Written::Equal,
        Written::NotEqual,
    ][stream.next(6) as usize];
    Fact::Relation(compare(&left, written, &Sum::constant(Exact::default())).expect("within i128"))
}

/// [STATE-1, STATE-4] a join records `F <= c` with no condition only where
/// c is the greatest of the remaining inputs' suprema, each the least c for
/// which the theory step finds `F >= c + 1` contradictory with that input's
/// facts; a contradiction by the theory step leaves no valuation, so the
/// bound holds wherever an input's facts hold, the value it passes in place
/// of the joined one. At `spread`'s join, whose inputs pass `n` and `2_u64`
/// as `x`, generated facts over `n` and `m`, some held by both inputs, are
/// given to the inputs; every recorded bound holds at each valuation of `n`
/// and `m` in 0..=10 under which an input's facts hold.
#[test]
fn a_join_s_bounds_hold_wherever_an_input_s_facts_hold() {
    let mut stream = Stream(0x0470_0b0d);
    let mut first = Vec::new();
    let (mut checked_bounds, mut trials) = (0, 0);
    each_invariant(SPREAD, "spread", |form, state, _, invariant, goal| {
        if invariant == "first" {
            first = values_of(goal);
            return;
        }
        let second = values_of(goal);
        let n = *first.iter().find(|value| second.contains(value)).expect("n in both");
        let x = *first.iter().find(|value| **value != n).expect("x");
        let m = *second.iter().find(|value| **value != n).expect("m");
        let join = the_join(form, state);
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let then = arms.iter().position(|arm| *arm == n).expect("one input passes n");
        let two = arms[1 - then];
        for _ in 0..400 {
            trials += 1;
            let mut inputs = vec![Vec::new(), Vec::new()];
            for _ in 0..1 + stream.next(4) {
                let fact = generated(&mut stream, n, m);
                match stream.next(3) {
                    0 => inputs[0].push(fact),
                    1 => inputs[1].push(fact),
                    _ => {
                        inputs[0].push(fact.clone());
                        inputs[1].push(fact);
                    }
                }
            }
            let joined = bounds(state, join, &inputs).expect("bounds");
            let recorded = joined.facts;
            for (arm, facts) in inputs.iter().enumerate() {
                for at_n in 0..=10 {
                    for at_m in 0..=10 {
                        let value = |of: ValueId| {
                            if of == n {
                                Some(at_n)
                            } else if of == m {
                                Some(at_m)
                            } else if of == two {
                                Some(2)
                            } else if of == x {
                                Some(if arm == then { at_n } else { 2 })
                            } else {
                                None
                            }
                        };
                        if !facts.iter().all(|fact| fact_holds(fact, &value) == Some(true)) {
                            continue;
                        }
                        for bound in &recorded {
                            if let Some(holds) = fact_holds(bound, &value) {
                                checked_bounds += 1;
                                assert!(
                                    holds,
                                    "{bound:?} fails at n = {at_n}, m = {at_m} on input {arm} (n is {n:?}, m {m:?}, x {x:?}); inputs {inputs:?}, recorded {recorded:?}"
                                );
                            }
                        }
                    }
                }
            }
        }
    });
    assert!(trials == 400 && checked_bounds > 5_000, "{trials} trials, {checked_bounds} bounds checked");
}

/// The program of the moved-place test: `x` holds `a` where the inputs
/// fork, and one input passes `b`.
const MOVED: &str = "fn moved(a: u64, b: u64, s: u64) -> r: u64 pure {\n  let x = a;\n  if s < 10_u64 {\n    set x = b;\n  }\n  invariant first: x <= a;\n  invariant second: b <= a;\n  return x;\n}\n";

/// A comparison of `ka a + kb b + k` with zero, `ka` being 1 or -1.
fn over_a_and_b(stream: &mut Stream, a: ValueId, b: ValueId) -> Fact {
    let mut left = Sum::constant(Exact::from(stream.small(6)));
    left.add_term(a, &Exact::from(if stream.next(2) == 0 { 1 } else { -1 }));
    left.add_term(b, &Exact::from(stream.small(1)));
    let written = [Written::LessEqual, Written::Less, Written::Equal][stream.next(3) as usize];
    Fact::Relation(compare(&left, written, &Sum::constant(Exact::default())).expect("within i128"))
}

/// [STATE-1, STATE-4] where a bounded place has a value where the inputs
/// fork, every bound the join records and every form it carries, a state
/// form kept by its margin among them, holds wherever an input's facts hold,
/// the input's value in place of the joined one. At `moved`'s join `x` is
/// `a` at the fork and one input passes `b`; generated facts at the fork
/// name `a` with the coefficient 1 or -1, `b` too in some, so they give
/// state forms over one or two places, and generated facts of the inputs
/// make `x` move up, down or not at all in the input passing `b`. Each
/// recorded bound and carried form is checked at each valuation of `a` and
/// `b` in 0..=10 under which an input's facts naming `a`, `b` or `x` hold.
/// The input's other facts are its guard's, over `s` alone, which its own
/// arm leaves satisfiable at every such valuation.
#[test]
fn a_join_s_bounds_and_carried_forms_hold_where_its_place_moves() {
    let (kept, records) = checked(MOVED, "moved");
    let mut stream = Stream(0x0787_0b0d);
    let (mut checked_forms, mut carried_seen) = (0, 0);
    for _ in 0..300 {
        let mut state = kept.state().expect("the state forms");
        let (point, node) = invariant_point(&kept, "first");
        let goal = over_values(&mut state, point, formed(&records, Site::LocalInvariant, &node));
        let first = values_of(&goal);
        let join = the_join(&kept.form, &state);
        let x = *first
            .iter()
            .find(|value| matches!(state.node(**value), Node::Select { .. }))
            .expect("x is joined");
        let a = *first.iter().find(|value| **value != x).expect("a");
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let moving = arms.iter().position(|arm| *arm != a).expect("one input passes b");
        let b = arms[moving];
        let fork = state.fork(join).expect("a fork");
        let fork_end = state.end(fork);
        for _ in 0..1 + stream.next(2) {
            let fact = over_a_and_b(&mut stream, a, b);
            state.add(fork_end, fact);
        }
        let sources = state.arm_sources(join);
        let mut inputs = Vec::new();
        for (arm, source) in sources.iter().enumerate() {
            let end = state.end(*source);
            let mut facts = state.facts(end).expect("facts");
            if arm == moving {
                for _ in 0..stream.next(3) {
                    facts.push(over_a_and_b(&mut stream, a, b));
                }
            }
            inputs.push(facts);
        }
        let joined = bounds(&mut state, join, &inputs).expect("bounds");
        carried_seen += joined.carried.len();
        for (arm, facts) in inputs.iter().enumerate() {
            for at_a in 0..=10 {
                for at_b in 0..=10 {
                    let value = |of: ValueId| {
                        if of == a {
                            Some(at_a)
                        } else if of == b {
                            Some(at_b)
                        } else if of == x {
                            Some(if arm == moving { at_b } else { at_a })
                        } else {
                            None
                        }
                    };
                    if !facts
                        .iter()
                        .filter(|fact| fact.values().iter().any(|named| [a, b, x].contains(named)))
                        .all(|fact| fact_holds(fact, &value) == Some(true))
                    {
                        continue;
                    }
                    for bound in &joined.facts {
                        if let Some(holds) = fact_holds(bound, &value) {
                            checked_forms += 1;
                            assert!(holds, "{bound:?} fails at a = {at_a}, b = {at_b} on input {arm}; inputs {inputs:?}, recorded {:?}", joined.facts);
                        }
                    }
                    for carried in &joined.carried {
                        if let Some(holds) = carried_holds(carried, &value) {
                            checked_forms += 1;
                            assert!(holds, "carried {carried:?} fails at a = {at_a}, b = {at_b} on input {arm}; inputs {inputs:?}, carried {:?}", joined.carried);
                        }
                    }
                }
            }
        }
    }
    assert!(checked_forms > 5_000 && carried_seen > 50, "{checked_forms} checked, {carried_seen} carried");
}

/// Each local invariant's outcome in `probe`, the fact sources' facts given.
fn outcomes(items: &str) -> BTreeMap<String, Outcome> {
    let (kept, _) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::On)
        .invariants
        .into_iter()
        .collect()
}

/// Asserts that each named invariant is open: a path makes it false, so it
/// is not proved, and another makes it true, so it is not refuted [DER-1].
fn open(items: &str, names: &[&str]) {
    let outcomes = outcomes(items);
    for name in names {
        assert!(
            matches!(outcomes.get(*name), Some(Outcome::Open { .. })),
            "{name}: {outcomes:?}\n{items}"
        );
    }
}

/// [STATE-1, STATE-4, DER-1] a chain of three joins whose first carries
/// `lo <= hi0`, its margin 0, the second reading it while `hi` moves down:
/// `lo <= hi` is false where `lo0 == hi0` and only `b` holds, and true where
/// `a` holds and `b` does not, so it is open; `lo <= hi + 1` holds on every
/// path, and the joins' recorded bounds with the facts at the fork prove it.
#[test]
fn a_form_carried_through_a_join_that_moves_its_bound_proves_only_what_every_path_holds() {
    let outcomes = outcomes(
        "fn probe(lo0: u64, hi0: u64, a: Bool, b: Bool, c: Bool) -> result: unit pure contract {\n  requires 2_u64 <= lo0;\n  requires lo0 <= hi0;\n  requires hi0 <= 1000_u64;\n} {\n  let lo = lo0;\n  let hi = hi0;\n  if a {\n    set lo = lo - 1_u64;\n  }\n  if b {\n    set hi = hi - 1_u64;\n  }\n  if c {\n    set lo = lo - 1_u64;\n  }\n  invariant order: lo <= hi;\n  invariant near: lo <= hi + 1_u64;\n  return unit;\n}\n",
    );
    assert!(matches!(outcomes.get("order"), Some(Outcome::Open { .. })), "{outcomes:?}");
    assert_eq!(outcomes.get("near"), Some(&Outcome::Proved), "{outcomes:?}");
}

/// [STATE-4, DER-1] a join some of whose inputs bypassed an earlier join:
/// with `a` and not `b`, `x` is 2; with `a` false it is 0.
#[test]
fn a_value_a_bypassed_join_selects_on_one_path_is_not_proved() {
    open(
        "fn probe(a: Bool, b: Bool) -> result: unit pure {\n  let x = 0_u64;\n  if a {\n    if b {\n      set x = 1_u64;\n    } else {\n      set x = 2_u64;\n    }\n  }\n  invariant small: x <= 1_u64;\n  return unit;\n}\n",
        &["small"],
    );
}

/// [STATE-4, DER-1] a join whose taken input passed an earlier join: `x` is
/// then what one of that join's inputs passed, and with all three nonzero it
/// is nonzero. With `z` for one of them it may be 0.
#[test]
fn a_value_of_nested_joins_is_what_one_of_their_inputs_passed() {
    let nested = |inner: &str| {
        format!("fn probe(a: Bool, b: Bool, u: u64, v: u64, w: u64, z: u64) -> result: unit pure contract {{\n  requires u != 0_u64;\n  requires v != 0_u64;\n  requires w != 0_u64;\n}} {{\n  let x = u;\n  if a {{\n    if b {{\n      set x = {inner};\n    }}\n  }} else {{\n    set x = w;\n  }}\n  invariant nonzero: x != 0_u64;\n  return unit;\n}}\n")
    };
    let outcomes = outcomes(&nested("v"));
    assert_eq!(outcomes.get("nonzero"), Some(&Outcome::Proved), "{outcomes:?}");
    open(&nested("z"), &["nonzero"]);
}

/// [STATE-4, DER-1] two joins on one condition: where `n >= 50`, `x` is 5
/// and `y` is 1; where `n < 50`, `x + y` is 1.
#[test]
fn values_two_joins_select_on_one_path_are_not_proved() {
    open(
        "fn probe(n: u64) -> result: unit pure contract {\n  requires n <= 100_u64;\n} {\n  let x = 0_u64;\n  let y = 0_u64;\n  if n < 50_u64 {\n    set x = 1_u64;\n  } else {\n    set y = 1_u64;\n  }\n  if n < 50_u64 {\n  } else {\n    set x = 5_u64;\n  }\n  invariant sum: x + y <= 1_u64;\n  return unit;\n}\n",
        &["sum"],
    );
}

/// [STATE-2, STATE-4, DER-1] an integer selection's remaining arm states
/// only that the scrutinee is no earlier arm's literal: `t` may be 4 there.
#[test]
fn an_integer_selection_s_remaining_arm_bounds_nothing() {
    open(
        "fn probe(t: u64) -> result: unit pure {\n  let x = 0_u64;\n  match t {\n    3_u64 => {\n      set x = 1_u64;\n    }\n    else => {\n      set x = 2_u64;\n    }\n  }\n  invariant top: t <= 3_u64;\n  invariant one: x == 1_u64;\n  return unit;\n}\n",
        &["top", "one"],
    );
}

/// [STATE-5, DER-1] a loop's header holds no fact of a next-header input:
/// `x` is 7 from the second iteration on and after a loop that ran.
#[test]
fn a_value_a_loop_writes_keeps_no_fact_of_its_entry() {
    open(
        "fn probe(n: u64) -> result: unit pure contract {\n  requires n <= 10_u64;\n} {\n  let x = 0_u64;\n  for (k in 0_u64..n) {\n    invariant inside: x == 0_u64;\n    set x = 7_u64;\n  }\n  invariant after: x == 0_u64;\n  return unit;\n}\n",
        &["inside", "after"],
    );
}

/// [STATE-4, DER-1] a fact one input of a join holds is guarded by it: on
/// the path where `a` is false, `n` is any `u64`.
#[test]
fn a_fact_one_input_holds_is_not_proved_after_the_join() {
    open(
        "fn probe(a: Bool, n: u64) -> result: unit pure {\n  let x = 0_u64;\n  if a {\n    if n <= 5_u64 {\n      set x = 1_u64;\n    } else {\n      return unit;\n    }\n  }\n  invariant small: n <= 5_u64;\n  return unit;\n}\n",
        &["small"],
    );
}
