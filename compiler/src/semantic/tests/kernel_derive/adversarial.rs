//! [STATE-1, STATE-4, DER-1] what the bounds a join records, the forms it
//! carries and the derivation's outcomes must be at every arrival: a bound
//! recorded with no condition, and a form carried to later joins, holds
//! under every valuation of each input's facts, the input's value in place
//! of the joined one; and an invariant that a path of the program makes
//! false is never proved, nor refuted where another path makes it true. A
//! combination of comparisons gives the join the forms of the comparisons
//! STATE-4 says it states, and of no other.

use std::collections::BTreeMap;

use crate::semantic::kernel::derive::join::Joined;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Atom, CompareOp, Relation, Sum, Written, compare};
use crate::semantic::kernel::state::facts::{Carried, Fact, Selected};
use crate::semantic::kernel::state::values::{Node, ValueId};

use super::invariants::walk;
use super::{
    SPREAD, checked, each_invariant, formed, invariant_point, joined, over_values, the_join,
    values_of,
};
use crate::semantic::kernel::relation::Site;
use crate::semantic::kernel::relation::recording::FormationRecord;
use crate::semantic::kernel::state::recording::KeptForm;

/// One deterministic stream of small numbers.
struct Stream(u64);

impl Stream {
    fn next(&mut self, below: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % below
    }

    fn small(&mut self, span: i128) -> i128 {
        i128::from(self.next(u64::try_from(2 * span + 1).unwrap_or(1))) - span
    }
}

/// Whether `relation` holds where each value has the integer `value` gives
/// it; `None` where it names a value `value` does not give, or a domain atom.
pub(super) fn holds(
    relation: &Relation<ValueId>,
    value: &impl Fn(ValueId) -> Option<i128>,
) -> Option<bool> {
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
        Relation::Xor(sides) => holds(&sides[0], value)? != holds(&sides[1], value)?,
        Relation::Atom(Atom::Compare(atom)) => {
            let mut sum = atom.constant().small()?;
            for (key, coefficient) in atom.terms() {
                sum += coefficient.small()? * value(*key)?;
            }
            match atom.op() {
                CompareOp::Le => sum <= 0,
                CompareOp::Eq => sum == 0,
                CompareOp::Ne => sum != 0,
            }
        }
        Relation::Atom(Atom::Domain(_) | Atom::Whole(_)) => return None,
    })
}

/// Whether a fact holds under the valuation; `None` as for [`holds`].
pub(super) fn fact_holds(fact: &Fact, value: &impl Fn(ValueId) -> Option<i128>) -> Option<bool> {
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation } | Fact::Measured { relation } => {
            holds(relation, value)
        }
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
pub(super) fn carried_holds(
    carried: &Carried,
    value: &impl Fn(ValueId) -> Option<i128>,
) -> Option<bool> {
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
    let mut left = Sum::constant(Num::from(stream.small(6)));
    left.add_term(n, &Num::from(stream.small(2)));
    left.add_term(m, &Num::from(stream.small(2)));
    let written = [
        Written::LessEqual,
        Written::Less,
        Written::GreaterEqual,
        Written::Greater,
        Written::Equal,
        Written::NotEqual,
    ][stream.next(6) as usize];
    Fact::Relation(compare(&left, written, &Sum::constant(Num::ZERO)))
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
        let n = *first
            .iter()
            .find(|value| second.contains(value))
            .expect("n in both");
        let x = *first.iter().find(|value| **value != n).expect("x");
        let m = *second.iter().find(|value| **value != n).expect("m");
        let join = the_join(form, state);
        let Node::Select { arms, .. } = state.node(x).clone() else {
            panic!("x is joined: {:?}", state.node(x));
        };
        let then = arms
            .iter()
            .position(|arm| *arm == n)
            .expect("one input passes n");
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
            let joined = joined(state, join, &inputs);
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
                        if !facts
                            .iter()
                            .all(|fact| fact_holds(fact, &value) == Some(true))
                        {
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
    assert!(
        trials == 400 && checked_bounds > 5_000,
        "{trials} trials, {checked_bounds} bounds checked"
    );
}

/// The program of the moved-place test: `x` holds `a` where the inputs
/// fork, and one input passes `b`.
const MOVED: &str = "fn moved(a: u64, b: u64, s: u64) -> r: u64 pure {\n  let x = a;\n  if s < 10_u64 {\n    set x = b;\n  }\n  invariant first: x <= a;\n  invariant second: b <= a;\n  return x;\n}\n";

/// A comparison of `ka a + kb b + k` with zero, `ka` being 1 or -1.
fn over_a_and_b(stream: &mut Stream, a: ValueId, b: ValueId) -> Fact {
    let mut left = Sum::constant(Num::from(stream.small(6)));
    left.add_term(a, &Num::from(if stream.next(2) == 0 { 1 } else { -1 }));
    left.add_term(b, &Num::from(stream.small(1)));
    let written = [Written::LessEqual, Written::Less, Written::Equal][stream.next(3) as usize];
    Fact::Relation(compare(&left, written, &Sum::constant(Num::ZERO)))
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
        let goal = over_values(
            &mut state,
            point,
            formed(&records, Site::LocalInvariant, &node),
        );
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
        let moving = arms
            .iter()
            .position(|arm| *arm != a)
            .expect("one input passes b");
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
        let joined = joined(&mut state, join, &inputs);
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
                            assert!(
                                holds,
                                "{bound:?} fails at a = {at_a}, b = {at_b} on input {arm}; inputs {inputs:?}, recorded {:?}",
                                joined.facts
                            );
                        }
                    }
                    for carried in &joined.carried {
                        if let Some(holds) = carried_holds(carried, &value) {
                            checked_forms += 1;
                            assert!(
                                holds,
                                "carried {carried:?} fails at a = {at_a}, b = {at_b} on input {arm}; inputs {inputs:?}, carried {:?}",
                                joined.carried
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(
        checked_forms > 5_000 && carried_seen > 50,
        "{checked_forms} checked, {carried_seen} carried"
    );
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
    assert!(
        matches!(outcomes.get("order"), Some(Outcome::Open { .. })),
        "{outcomes:?}"
    );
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

/// A Boolean combination of comparisons of `ka a + kb b + k` with zero, as
/// [REL-1] writes one.
#[derive(Clone, Debug)]
enum Combination {
    Compare(i128, i128, i128, Written),
    Band(Box<Combination>, Box<Combination>),
    Bor(Box<Combination>, Box<Combination>),
    Bxor(Box<Combination>, Box<Combination>),
    Bnot(Box<Combination>),
}

impl Combination {
    fn generated(stream: &mut Stream, depth: usize) -> Self {
        let kind = if depth == 0 { 0 } else { stream.next(8) };
        let mut below = || Box::new(Self::generated(stream, depth - 1));
        match kind {
            2 | 3 => Self::Band(below(), below()),
            4 => Self::Bor(below(), below()),
            5 => Self::Bxor(below(), below()),
            6 | 7 => Self::Bnot(below()),
            _ => {
                let scale = 1 + i128::from(stream.next(4) == 0);
                let sign = if stream.next(2) == 0 { 1 } else { -1 };
                let written = [
                    Written::LessEqual,
                    Written::Less,
                    Written::GreaterEqual,
                    Written::Greater,
                    Written::Equal,
                    Written::NotEqual,
                ][stream.next(6) as usize];
                Self::Compare(
                    scale * sign,
                    scale * stream.small(1),
                    stream.small(6),
                    written,
                )
            }
        }
    }

    /// The relation the formation gives it.
    fn relation(&self, a: ValueId, b: ValueId) -> Relation<ValueId> {
        let not = |inner| Relation::Not(Box::new(inner));
        match self {
            Self::Compare(ka, kb, k, written) => comparison(*ka, *kb, *k, *written, a, b),
            Self::Band(left, right) => {
                Relation::And(vec![left.relation(a, b), right.relation(a, b)])
            }
            Self::Bor(left, right) => Relation::Or(vec![left.relation(a, b), right.relation(a, b)]),
            Self::Bxor(left, right) => {
                let (left, right) = (left.relation(a, b), right.relation(a, b));
                Relation::xor(left, right)
            }
            Self::Bnot(inner) => not(inner.relation(a, b)),
        }
    }

    /// The comparisons it states, or denies where `stated` is false, read
    /// from STATE-4's sentences: each written out by itself, a denied one as
    /// its written opposite, an equality as its two orders, and none for a
    /// disequality.
    fn comparisons(&self, stated: bool, a: ValueId, b: ValueId, out: &mut Vec<Relation<ValueId>>) {
        match (self, stated) {
            (Self::Compare(ka, kb, k, written), _) => {
                let written = match (written, stated) {
                    (written, true) => *written,
                    (Written::Less, false) => Written::GreaterEqual,
                    (Written::GreaterEqual, false) => Written::Less,
                    (Written::Greater, false) => Written::LessEqual,
                    (Written::LessEqual, false) => Written::Greater,
                    (Written::Equal, false) => Written::NotEqual,
                    (Written::NotEqual, false) => Written::Equal,
                };
                // An equality or disequality no integers meet or all do is
                // no comparison of values.
                if !matches!(comparison(*ka, *kb, *k, written, a, b), Relation::Atom(_)) {
                    return;
                }
                let orders = match written {
                    Written::NotEqual => Vec::new(),
                    Written::Equal => vec![Written::LessEqual, Written::GreaterEqual],
                    order => vec![order],
                };
                out.extend(
                    orders
                        .into_iter()
                        .map(|order| comparison(*ka, *kb, *k, order, a, b)),
                );
            }
            (Self::Bnot(inner), _) => inner.comparisons(!stated, a, b, out),
            (Self::Band(left, right), true) | (Self::Bor(left, right), false) => {
                left.comparisons(stated, a, b, out);
                right.comparisons(stated, a, b, out);
            }
            _ => {}
        }
    }
}

fn comparison(
    ka: i128,
    kb: i128,
    k: i128,
    written: Written,
    a: ValueId,
    b: ValueId,
) -> Relation<ValueId> {
    let mut left = Sum::constant(Num::from(k));
    left.add_term(a, &Num::from(ka));
    left.add_term(b, &Num::from(kb));
    compare(&left, written, &Sum::constant(Num::ZERO))
}

/// `moved`'s join with the facts `at_fork` added where its inputs fork and
/// the inputs `inputs` gives, the input passing `b` first and the other
/// second, each beside the program's own facts: what the join records and
/// carries, with the values `x`, `a` and `b`.
fn joined_at_moved(
    kept: &KeptForm,
    records: &[FormationRecord],
    at_fork: impl Fn(ValueId, ValueId) -> Vec<Fact>,
    inputs: impl Fn(ValueId, ValueId) -> [Vec<Fact>; 2],
) -> (Joined, [ValueId; 3]) {
    let mut state = kept.state().expect("the state forms");
    let (point, node) = invariant_point(kept, "first");
    let goal = over_values(
        &mut state,
        point,
        formed(records, Site::LocalInvariant, &node),
    );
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
    let moving = arms
        .iter()
        .position(|arm| *arm != a)
        .expect("one input passes b");
    let b = arms[moving];
    let [to_moving, to_other] = inputs(a, b);
    let mut ends = Vec::new();
    for (arm, source) in state.arm_sources(join).into_iter().enumerate() {
        let end = state.end(source);
        let mut facts = state.facts(end).expect("facts");
        facts.extend(if arm == moving {
            to_moving.clone()
        } else {
            to_other.clone()
        });
        ends.push(facts);
    }
    let fork = state.fork(join).expect("a fork");
    let fork_end = state.end(fork);
    for fact in at_fork(a, b) {
        state.add(fork_end, fact);
    }
    (joined(&mut state, join, &ends), [x, a, b])
}

fn same_members<T: PartialEq>(left: &[T], right: &[T]) -> bool {
    left.iter().all(|item| right.contains(item)) && right.iter().all(|item| left.contains(item))
}

/// [STATE-1, STATE-4, REL-1] the property above over combinations: a
/// generated combination of comparisons at the fork, nested to depth three,
/// and another in the input that passes `b`, are each true or false of a
/// valuation by the truth rows alone. Every bound the join records and form
/// it carries holds at each valuation of `a` and `b` in 0..=10 under which an
/// input's facts hold, so a comparison read with the wrong polarity, from a
/// disjunction, or one too tight fails.
#[test]
fn a_join_s_bounds_and_carried_forms_hold_over_generated_combinations() {
    let (kept, records) = checked(MOVED, "moved");
    let mut stream = Stream(0x0899_0b0d);
    let (mut checked_forms, mut carried_seen) = (0, 0);
    for _ in 0..400 {
        let at_fork = Combination::generated(&mut stream, 3);
        let inside = Combination::generated(&mut stream, 2);
        let held = |a, b| Fact::Relation(at_fork.relation(a, b));
        let (Joined { facts, carried, .. }, [x, a, b]) = joined_at_moved(
            &kept,
            &records,
            |a, b| vec![held(a, b)],
            |a, b| {
                [
                    vec![held(a, b), Fact::Relation(inside.relation(a, b))],
                    vec![held(a, b)],
                ]
            },
        );
        carried_seen += carried.len();
        for passes_b in [true, false] {
            for at_a in 0..=10 {
                for at_b in 0..=10 {
                    let value = |of: ValueId| {
                        if of == a {
                            Some(at_a)
                        } else if of == b {
                            Some(at_b)
                        } else if of == x {
                            Some(if passes_b { at_b } else { at_a })
                        } else {
                            None
                        }
                    };
                    if holds(&at_fork.relation(a, b), &value) != Some(true)
                        || passes_b && holds(&inside.relation(a, b), &value) != Some(true)
                    {
                        continue;
                    }
                    for bound in &facts {
                        if let Some(holds) = fact_holds(bound, &value) {
                            checked_forms += 1;
                            assert!(
                                holds,
                                "{bound:?} fails at a = {at_a}, b = {at_b}, x = b: {passes_b}; fork {at_fork:?}, input {inside:?}"
                            );
                        }
                    }
                    for form in &carried {
                        if let Some(holds) = carried_holds(form, &value) {
                            checked_forms += 1;
                            assert!(
                                holds,
                                "carried {form:?} fails at a = {at_a}, b = {at_b}, x = b: {passes_b}; fork {at_fork:?}, input {inside:?}"
                            );
                        }
                    }
                }
            }
        }
    }
    assert!(
        checked_forms > 5_000 && carried_seen > 30,
        "{checked_forms} checked, {carried_seen} carried"
    );
}

/// [STATE-4] a combination at the fork gives the state forms, and one an
/// input holds the arm forms, of exactly the comparisons STATE-4 says it
/// states: the join records and carries the same with the combination there
/// as with each of those comparisons there as a fact of its own. The inputs
/// have the same literals both times, so that only where the forms come from
/// differs: for the arm forms a disjunction of one member, which states
/// nothing, holds the part that is to give none.
#[test]
fn a_combination_gives_a_join_the_forms_of_the_comparisons_it_states() {
    let (kept, records) = checked(MOVED, "moved");
    let mut stream = Stream(0x0899_f0f5);
    let (mut stating, mut silent, mut state_forms, mut arm_forms) = (0, 0, 0, 0);
    for _ in 0..300 {
        let combination = Combination::generated(&mut stream, 3);
        let whole = |a, b| combination.relation(a, b);
        let parts = |a, b| {
            let mut out = Vec::new();
            combination.comparisons(true, a, b, &mut out);
            out
        };
        let mute = |relation| Fact::Relation(Relation::Or(vec![relation]));
        // `a` and `b` are at most 10, so a form over them has a supremum
        // below its range in the input that does not hold the combination.
        let limits = |a, b| {
            vec![
                Fact::Relation(comparison(1, 0, -10, Written::LessEqual, a, b)),
                Fact::Relation(comparison(0, 1, -10, Written::LessEqual, a, b)),
            ]
        };

        let both = |a, b| {
            let mut facts = limits(a, b);
            facts.push(Fact::Relation(whole(a, b)));
            facts.extend(parts(a, b).into_iter().map(Fact::Relation));
            [facts.clone(), facts]
        };
        let (Joined { facts, carried, .. }, [_, a, b]) = joined_at_moved(
            &kept,
            &records,
            |a, b| vec![Fact::Relation(whole(a, b))],
            both,
        );
        let (
            Joined {
                facts: apart,
                carried: carried_apart,
                ..
            },
            _,
        ) = joined_at_moved(
            &kept,
            &records,
            |a, b| parts(a, b).into_iter().map(Fact::Relation).collect(),
            both,
        );
        assert!(
            same_members(&facts, &apart) && same_members(&carried, &carried_apart),
            "state forms of {combination:?}, which states {:?}: {facts:?} and {carried:?}, apart {apart:?} and {carried_apart:?}",
            parts(a, b)
        );
        state_forms += carried.len();

        let (Joined { facts, .. }, _) = joined_at_moved(&kept, &records, limits, |a, b| {
            let mut facts = limits(a, b);
            facts.push(Fact::Relation(whole(a, b)));
            facts.extend(parts(a, b).into_iter().map(mute));
            [facts, limits(a, b)]
        });
        let (Joined { facts: apart, .. }, _) = joined_at_moved(&kept, &records, limits, |a, b| {
            let mut facts = limits(a, b);
            facts.push(mute(whole(a, b)));
            facts.extend(parts(a, b).into_iter().map(Fact::Relation));
            [facts, limits(a, b)]
        });
        assert!(
            same_members(&facts, &apart),
            "arm forms of {combination:?}, which states {:?}: {facts:?}, apart {apart:?}",
            parts(a, b)
        );
        arm_forms += facts
            .iter()
            .filter(|fact| fact.values().contains(&a) && fact.values().contains(&b))
            .count();

        if !matches!(combination, Combination::Compare(..)) {
            if parts(a, b).is_empty() {
                silent += 1;
            } else {
                stating += 1;
            }
        }
    }
    assert!(
        stating > 80 && silent > 50 && state_forms > 50 && arm_forms > 20,
        "{stating} stating, {silent} silent, {state_forms} carried, {arm_forms} arm bounds"
    );
}

/// The program `probe` that requires `needed`, over the definitions
/// `defines`, of `first` and `second`, and then moves their copies `x` and
/// `y` by `body`, with the invariants `owed`.
fn combined(defines: &str, needed: &str, body: &str, owed: &str) -> String {
    format!(
        "fn probe(first: u64, second: u64, p: Bool, q: Bool) -> result: unit pure contract {{\n{defines}  requires first >= 2_u64;\n  requires first <= 1000_u64;\n  requires second <= 9_u64;\n  requires {needed};\n}} {{\n  let x = first;\n  let y = second;\n{body}{owed}  return unit;\n}}\n"
    )
}

/// Two joins that each step `x` and `y` together, the first of which must
/// keep the comparison for the second.
const STEPS: &str = "  if p {\n    set x = x + 1_u64;\n    set y = y + 1_u64;\n  }\n  if q {\n    set x = x + 1_u64;\n    set y = y + 1_u64;\n  }\n";

/// One join that lowers `x` and raises `y`, so that `x <= y` has no positive
/// margin there and a state form of it would be recorded as it is.
const APART: &str = "  if p {\n    set x = 1_u64;\n    set y = 9_u64;\n  }\n";

/// [STATE-4, REL-1] a denied comparison states its opposite, no tighter: the
/// denial of `!=` keeps both orders over two joins, the denial of `>=` the
/// strict order and that of `<` the order that is not strict, and the next
/// tighter bound of each is open, since `first` and `second` may meet the
/// bound exactly or not.
#[test]
fn a_denied_comparison_keeps_its_opposite_over_two_joins_and_nothing_tighter() {
    for (define, proved, tighter) in [
        ("first != second", &["x <= y", "y <= x"][..], None),
        ("first >= second", &["x < y"], Some("x + 1_u64 < y")),
        ("first < second", &["y <= x"], Some("y < x")),
        ("first <= second", &["y < x"], Some("y + 1_u64 < x")),
        ("first > second", &["x <= y"], Some("x < y")),
    ] {
        let mut owed = String::new();
        for (index, relation) in proved.iter().enumerate() {
            owed += &format!("  invariant kept{index}: {relation};\n");
        }
        if let Some(relation) = tighter {
            owed += &format!("  invariant tighter: {relation};\n");
        }
        let items = combined(
            &format!("  define denied = {define};\n"),
            "bnot(denied)",
            STEPS,
            &owed,
        );
        let outcomes = outcomes(&items);
        for index in 0..proved.len() {
            assert_eq!(
                outcomes.get(&format!("kept{index}")),
                Some(&Outcome::Proved),
                "{outcomes:?}\n{items}"
            );
        }
        if tighter.is_some() {
            assert!(
                matches!(outcomes.get("tighter"), Some(Outcome::Open { .. })),
                "{outcomes:?}\n{items}"
            );
        }
    }
}

/// [STATE-1, STATE-4, REL-1] the combinations that state no comparison:
/// each requirement holds with `first` above `second`, where the path that
/// moves nothing makes `x <= y` false, and with `first` below it, so
/// `x <= y` is open after the join.
#[test]
fn a_combination_that_states_no_comparison_proves_none_after_a_join() {
    let defines = [
        ("above", "first > second"),
        ("ordered", "first <= second"),
        ("same", "first == second"),
        ("low", "second <= 5_u64"),
        ("high", "second > 5_u64"),
    ];
    for (needed, inner) in [
        ("bxor(above, low)", None),
        ("bxor(ordered, high)", None),
        ("bor(ordered, low)", None),
        ("bnot(same)", None),
        ("bnot(both)", Some("bxor(above, low)")),
        ("bnot(both)", Some("band(above, high)")),
        ("bnot(both)", Some("bxor(ordered, low)")),
    ] {
        let written = format!("{needed} {}", inner.unwrap_or_default());
        let mut text = defines
            .iter()
            .filter(|(name, _)| written.contains(name))
            .map(|(name, relation)| format!("  define {name} = {relation};\n"))
            .collect::<String>();
        if let Some(inner) = inner {
            text += &format!("  define both = {inner};\n");
        }
        open(
            &combined(&text, needed, APART, "  invariant order: x <= y;\n"),
            &["order"],
        );
    }
}
