//! [STATE-1, STATE-4, DER-1] what the bounds a join records and the
//! derivation's outcomes must be at every arrival: a bound recorded with no
//! condition holds under every valuation of each input's facts, the input's
//! value in place of the joined one; a remaining input with no supremum
//! leaves a form unbounded; and an invariant that a path of the program
//! makes false is never proved, nor refuted where another path makes it
//! true.

use std::collections::BTreeMap;

use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::derive::join::bounds;
use crate::semantic::kernel::relation::{Atom, CompareOp, Exact, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::{Fact, Selected};
use crate::semantic::kernel::state::State;
use crate::semantic::kernel::state::values::{Node, ValueId};

use crate::semantic::kernel::stand_in::walk;
use super::{SPREAD, at_most, checked, constant, each_invariant, the_join, values_of};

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
            let (recorded, _) = bounds(state, join, &inputs).expect("bounds");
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

/// [STATE-4, DER-2] an input whose problem is over the atoms' ceiling is
/// not contradictory to the derivation and remains; where its facts
/// connected to a form are contradictory by the theory step, `F >= c + 1` is
/// contradictory for every c, so no c is the least, the input has no
/// supremum, and the join records no bound of that form ("where every
/// remaining input has a supremum"). At `spread`'s join the input passing `n`
/// states `n <= 3` and `n >= 5` beside an exclusion of 4097 members, and the
/// other `n <= 4`: every form, `n`, `-n`, `x` and `-x`, is connected to that
/// contradiction in the first input, so nothing is recorded. With no
/// exclusion the first input is left out and `n <= 4` is recorded.
#[test]
fn a_remaining_input_with_no_supremum_leaves_its_forms_unbounded() {
    let mut first = Vec::new();
    let mut checked_join = false;
    each_invariant(SPREAD, "spread", |form, state, _, invariant, goal| {
        if invariant == "first" {
            first = values_of(goal);
            return;
        }
        let second = values_of(goal);
        let n = *first.iter().find(|value| second.contains(value)).expect("n in both");
        let x = *first.iter().find(|value| **value != n).expect("x");
        let join = the_join(form, state);
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let then = arms.iter().position(|arm| *arm == n).expect("one input passes n");
        let contradiction = vec![
            Fact::Relation(at_most(&Sum::term(n), &constant(3))),
            Fact::Relation(at_most(&constant(5), &Sum::term(n))),
        ];
        let mut over = contradiction.clone();
        over.push(Fact::Selection {
            value: n,
            selected: Selected::Other((100..100 + 4097).collect()),
        });
        let four = at_most(&Sum::term(n), &constant(4));
        let recorded = |state: &mut State<'_>, left: Vec<Fact>| {
            let mut inputs = vec![vec![Fact::Relation(four.clone())]; 2];
            inputs[then] = left;
            bounds(state, join, &inputs).expect("bounds").0
        };
        let left_out = recorded(state, contradiction);
        assert!(
            left_out
                .iter()
                .any(|fact| matches!(fact, Fact::Bound { relation, .. } if *relation == four)),
            "the contradictory input is left out: {left_out:?}"
        );
        let remaining = recorded(state, over);
        assert_eq!(remaining, Vec::new(), "the input over the ceiling remains with no supremum");
        checked_join = true;
    });
    assert!(checked_join);
}

/// Each local invariant's outcome in `probe`, the stand-in's facts given.
fn outcomes(items: &str) -> BTreeMap<String, Outcome> {
    let (kept, records) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept.form, &kept.function, &records, &mut state, Shortcuts::On)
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

/// [STATE-4, DER-1] a join some of whose inputs bypassed an earlier join:
/// with `a` and not `b`, `x` is 2; with `a` false it is 0.
#[test]
fn a_value_a_bypassed_join_selects_on_one_path_is_not_proved() {
    open(
        "fn probe(a: Bool, b: Bool) -> result: unit pure {\n  let x = 0_u64;\n  if a {\n    if b {\n      set x = 1_u64;\n    } else {\n      set x = 2_u64;\n    }\n  }\n  invariant small: x <= 1_u64;\n  return unit;\n}\n",
        &["small"],
    );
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
