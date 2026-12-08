//! The bounds a join records as facts with no condition [STATE-4].
//!
//! The bounded places are the bindings whose remaining inputs pass
//! different integer or truth values, each measure some input reads of a
//! container binding whose inputs pass different values of it, and the
//! values the inputs pass along their edges. A comparison other than a
//! disequality that a remaining input states over values that all exist at
//! the fork, an integer selection's equality among them, is an arm form. The
//! transition forms are v - x0 and x0 - v, and v - E and E - v for each
//! input whose value E is affine over values at the fork and names x0.
//! Each candidate form F is bounded
//! above by the greatest of its suprema over the remaining inputs, each the
//! least c for which the theory step finds F >= c + 1 contradictory with
//! the input's facts connected to F, the input's values in place of the
//! joined ones, with no case split and no joined value's definition opened.
//! A truth value's bound is over its tag, recorded as the selection of the
//! variant it pins.

use std::collections::{BTreeSet, HashSet};

use super::super::relation::{self, Atom, CompareOp, Exact, Relation, Sum, Written};
use super::super::state::facts::{Fact, Selected};
use super::super::state::values::{Node, Step, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::literal::{AtomId, Lin};
use super::number::Num;
use super::problem::{AtomKey, Former};
use super::search::{Given, Work};
use super::theory::{AtomKind, Theory, TheoryWork, Unit};
use crate::IrOperation;
use crate::ir::IrIntegerOperation;
use crate::ir::IrBlockId;
use crate::semantic::model::{CheckedMeasure, CheckedType};

/// Every measure; a place is formed for one the binding's type has and the
/// function reads.
const MEASURES: [CheckedMeasure; 5] = [
    CheckedMeasure::Length,
    CheckedMeasure::Capacity,
    CheckedMeasure::Head,
    CheckedMeasure::Pages,
    CheckedMeasure::Bytes,
];

/// A bounded place: its joined value, the value each input passes, and its
/// value where the inputs fork.
struct Place {
    value: ValueId,
    arms: Vec<ValueId>,
    x0: Option<ValueId>,
    truth: bool,
}

/// A candidate form `sum <= c`, over values or, for a truth value, its tag.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Candidate {
    form: Vec<(ValueId, Num)>,
    tag: bool,
    /// The constant of the fact a state form came from.
    from: Option<Num>,
}

/// The bounds the join at `join` records, given the facts each of its
/// inputs ends with, in arm order, and the derivation's work on them.
pub(crate) fn bounds(state: &mut State<'_>, join: IrBlockId, inputs: &[Vec<Fact>]) -> Result<(Vec<Fact>, Work), StateFailure> {
    let mut work = Work::default();
    let sources = state.arm_sources(join);
    let mut remaining = Vec::new();
    for (arm, facts) in inputs.iter().enumerate() {
        let Some(source) = sources.get(arm) else {
            continue;
        };
        // An input over a ceiling is not contradictory to the derivation,
        // as no state over one is [DER-1, DER-2].
        let point = state.end(*source);
        let (contradictory, spent) = super::contradictory_with(state, point, facts)?;
        work = super::add(work, spent);
        if !contradictory {
            remaining.push(arm);
        }
    }
    if remaining.is_empty() {
        return Ok((Vec::new(), work));
    }
    let Bounded {
        places,
        fork_facts,
        at_fork,
    } = bounded(state, join, inputs, &remaining)?;
    let candidates = candidates(state, &places, &fork_facts, inputs, &remaining, &at_fork);
    let mut suprema: Vec<Option<Num>> = vec![None; candidates.len()];
    let mut bounded = vec![true; candidates.len()];
    let mut theory_work = TheoryWork::default();
    for arm in &remaining {
        let point = state.end(sources[*arm]);
        let mut former = Former::new(state, point);
        for fact in &inputs[*arm] {
            former.fact(fact)?;
        }
        for (index, candidate) in candidates.iter().enumerate() {
            if !bounded[index] {
                continue;
            }
            let mut form = Lin::default();
            for (value, coefficient) in &candidate.form {
                let value = places
                    .iter()
                    .find(|place| place.value == *value)
                    .map_or(*value, |place| place.arms[*arm]);
                let key = if candidate.tag {
                    AtomKey::Tag(value)
                } else {
                    AtomKey::Value(value)
                };
                form = form.plus(&former.lin(key)?.scaled(coefficient));
            }
            former.equalities()?;
            let units = connected(&former.problem.given, &former.problem.atoms, &form);
            let theory = Theory {
                atoms: &former.problem.atoms,
            };
            match theory.bounds(&units, &form, &mut theory_work) {
                // Where the connected facts are contradictory, `F >= c + 1`
                // is for every c, so no c is the least and the input has no
                // supremum; an input left in only for being over a ceiling
                // has such facts.
                None | Some((_, None)) => bounded[index] = false,
                Some((_, Some(high))) => {
                    let greatest = &mut suprema[index];
                    if greatest.as_ref().is_none_or(|known| *known < high) {
                        *greatest = Some(high);
                    }
                }
            }
        }
    }
    work.theory.calls += theory_work.calls;
    work.theory.literals += theory_work.literals;
    let mut facts = Vec::new();
    for ((candidate, supremum), bounded) in candidates.iter().zip(suprema).zip(bounded) {
        let (true, Some(supremum)) = (bounded, supremum) else {
            continue;
        };
        if let Some(fact) = record(candidate, &supremum)
            && !facts.contains(&fact)
            && !kept(inputs, &fact)
        {
            facts.push(fact);
        }
    }
    Ok((facts, work))
}

/// The joined value of each place the join at `join` bounds, every input
/// taken as remaining.
#[cfg(test)]
pub(crate) fn bounded_places(state: &mut State<'_>, join: IrBlockId) -> Result<Vec<ValueId>, StateFailure> {
    let mut inputs = Vec::new();
    for source in state.arm_sources(join) {
        let end = state.end(source);
        inputs.push(state.facts(end)?);
    }
    let remaining = (0..inputs.len()).collect::<Vec<_>>();
    Ok(bounded(state, join, &inputs, &remaining)?
        .places
        .into_iter()
        .map(|place| place.value)
        .collect())
}

/// The places a join bounds, with the facts at its fork and the values that
/// exist there.
struct Bounded {
    places: Vec<Place>,
    fork_facts: Vec<Fact>,
    at_fork: HashSet<ValueId>,
}

/// The join's bounded places over its remaining inputs [STATE-4].
fn bounded(
    state: &mut State<'_>,
    join: IrBlockId,
    inputs: &[Vec<Fact>],
    remaining: &[usize],
) -> Result<Bounded, StateFailure> {
    let fork_end = state.fork(join).map(|fork| state.end(fork));
    let fork_facts = match fork_end {
        Some(end) => state.facts(end)?,
        None => Vec::new(),
    };
    let entry = Point { block: join, index: 0 };
    let mut places = Vec::new();
    let mut at_fork: HashSet<ValueId> = fork_facts.iter().flat_map(Fact::values).collect();
    // Each binding's value at the join, with its value at the fork; each
    // measure of a binding that holds a container, with its value at the
    // fork; and each value the inputs pass along their edges.
    let mut joined = Vec::new();
    for root in state.binding_roots() {
        let x0 = match fork_end {
            Some(end) => state.value_at(end, root, &[])?,
            None => None,
        };
        at_fork.extend(x0);
        let Some(value) = state.value_at(entry, root, &[])? else {
            continue;
        };
        joined.push((value, x0, false));
        for measure in state.root_measures(root, &MEASURES)? {
            let path = [Step::Measure(measure)];
            let x0 = match fork_end {
                Some(end) => state.value_at(end, root, &path)?,
                None => None,
            };
            if let Some(value) = state.value_at(entry, root, &path)? {
                at_fork.extend(x0);
                joined.push((value, x0, true));
            }
        }
    }
    for value in state.parameter_values(join)? {
        joined.push((value, None, false));
    }
    for (value, x0, measure) in joined {
        let Node::Select { join: selected, arms } = state.node(value).clone() else {
            continue;
        };
        // A measure is a place where some input reads it [STATE-4]: where
        // a fact of a remaining input names the value that input passes. The
        // state forms a value, its type noted, wherever one is asked for, a
        // read after the join included, so a type tells no read apart.
        if measure
            && !remaining.iter().any(|arm| {
                arms.get(*arm)
                    .is_some_and(|passed| inputs[*arm].iter().any(|fact| fact.values().contains(passed)))
            })
        {
            continue;
        }
        let ty = state
            .type_of(value)
            .or_else(|| arms.iter().find_map(|arm| state.type_of(*arm)));
        let truth = match ty {
            Some(CheckedType::Integer(_)) => false,
            Some(CheckedType::Bool) => true,
            _ => continue,
        };
        let first = arms.get(remaining[0]).copied();
        if selected != join || remaining.iter().all(|arm| arms.get(*arm).copied() == first) {
            continue;
        }
        match places.iter_mut().find(|place: &&mut Place| place.value == value) {
            Some(place) => place.x0 = place.x0.or(x0),
            None => places.push(Place { value, arms, x0, truth }),
        }
    }
    Ok(Bounded {
        places,
        fork_facts,
        at_fork,
    })
}

/// The candidate forms of the join's bounded places, each once, a state
/// form before any other.
fn candidates(
    state: &State<'_>,
    places: &[Place],
    fork_facts: &[Fact],
    inputs: &[Vec<Fact>],
    remaining: &[usize],
    at_fork: &HashSet<ValueId>,
) -> Vec<Candidate> {
    let mut out: Vec<Candidate> = Vec::new();
    let mut push = |form: Vec<(ValueId, Num)>, tag: bool, from: Option<Num>| {
        let form = merged(form);
        if form.is_empty() {
            return;
        }
        if let Some(known) = out.iter_mut().find(|known| known.form == form && known.tag == tag) {
            if let Some(from) = from
                && known.from.as_ref().is_none_or(|known| *known < from)
            {
                known.from = Some(from);
            }
            return;
        }
        out.push(Candidate { form, tag, from });
    };
    let integers = places.iter().filter(|place| !place.truth).collect::<Vec<_>>();
    // State forms: a fact at the fork naming a bounded place's x0 with the
    // coefficient 1 or -1, the joined value in its place.
    for fact in fork_facts {
        if matches!(fact, Fact::Bound { offered: false, .. }) {
            continue;
        }
        for (terms, constant) in stated(fact) {
            let mut names = false;
            let mut form = Vec::with_capacity(terms.len());
            let mut refused = false;
            for (value, coefficient) in terms {
                match integers.iter().find(|place| place.x0 == Some(value)) {
                    Some(place) => {
                        names = true;
                        refused |= !coefficient.is_one_or_minus_one();
                        form.push((place.value, coefficient));
                    }
                    None => form.push((value, coefficient)),
                }
            }
            if names && !refused {
                push(form, false, Some(constant.neg()));
            }
        }
    }
    for place in &integers {
        if let Some(x0) = place.x0 {
            push(vec![(place.value, Num::ONE), (x0, Num::from(-1))], false, None);
            push(vec![(place.value, Num::from(-1)), (x0, Num::ONE)], false, None);
            // v - E and E - v for each input whose E is affine over values
            // at the fork and names x0; E's constant moves only c.
            for arm in remaining {
                let Some(input) = place.arms.get(*arm) else {
                    continue;
                };
                let Some(terms) = affine(state, *input, at_fork) else {
                    continue;
                };
                if !terms.iter().any(|(value, coefficient)| *value == x0 && !coefficient.is_zero()) {
                    continue;
                }
                let mut below = vec![(place.value, Num::ONE)];
                below.extend(terms.iter().map(|(value, coefficient)| (*value, coefficient.neg())));
                let mut above = vec![(place.value, Num::from(-1))];
                above.extend(terms.iter().cloned());
                push(below, false, None);
                push(above, false, None);
            }
        }
        push(vec![(place.value, Num::ONE)], false, None);
        push(vec![(place.value, Num::from(-1))], false, None);
    }
    for place in places.iter().filter(|place| place.truth) {
        push(vec![(place.value, Num::ONE)], true, None);
        push(vec![(place.value, Num::from(-1))], true, None);
    }
    // Arm forms: each comparison other than a disequality that a remaining
    // input states over values that all exist at the fork. No form is taken
    // from a fact every input holds, which the state's join keeps with no
    // condition; [STATE-4]'s text takes one, and records a tighter bound for
    // it where every remaining input derives one.
    for arm in remaining {
        for fact in &inputs[*arm] {
            if inputs.iter().all(|facts| facts.contains(fact)) {
                continue;
            }
            for (terms, _) in stated(fact) {
                if terms
                    .iter()
                    .all(|(value, _)| at_fork.contains(value) || exists_everywhere(state, *value))
                {
                    push(terms, false, None);
                }
            }
        }
    }
    out
}

/// The terms of `value` as an affine expression [REL-2] over values that
/// exist at the fork, its constant left out: a constant has none, a value at
/// the fork is itself,
/// an offset is its value's, and an exact `+` or `-` row is the sum or
/// difference of its operands'. `None` for any other value.
fn affine(state: &State<'_>, value: ValueId, at_fork: &HashSet<ValueId>) -> Option<Vec<(ValueId, Num)>> {
    match state.node(value) {
        Node::Constant(_) => return Some(Vec::new()),
        Node::Operation { row, operands }
            if operands.is_empty() && matches!(state.operation_row(*row), Some(IrOperation::Constant(_))) =>
        {
            return Some(Vec::new());
        }
        _ => {}
    }
    if at_fork.contains(&value) || exists_everywhere(state, value) {
        return Some(vec![(value, Num::ONE)]);
    }
    match state.node(value) {
        Node::Offset { value, .. } => affine(state, *value, at_fork),
        Node::Operation { row, operands } => {
            let Some(IrOperation::Integer {
                operation: operation @ (IrIntegerOperation::AddExact | IrIntegerOperation::SubtractExact),
                ..
            }) = state.operation_row(*row)
            else {
                return None;
            };
            let [left, right] = operands.as_slice() else {
                return None;
            };
            let mut terms = affine(state, *left, at_fork)?;
            let sign = if *operation == IrIntegerOperation::AddExact {
                Num::ONE
            } else {
                Num::from(-1)
            };
            terms.extend(
                affine(state, *right, at_fork)?
                    .into_iter()
                    .map(|(value, coefficient)| (value, coefficient.times(&sign))),
            );
            Some(merged(terms))
        }
        _ => None,
    }
}

/// A value every point has: a literal, a constant or an entry value.
fn exists_everywhere(state: &State<'_>, value: ValueId) -> bool {
    match state.node(value) {
        Node::Constant(_) | Node::Entry { .. } => true,
        Node::Operation { row, operands } => {
            operands.is_empty() && matches!(state.operation_row(*row), Some(IrOperation::Constant(_)))
        }
        _ => false,
    }
}

/// The bound comparisons a relation states with no case, each `terms <=
/// -constant` as its terms and constant: a bound once, an equality as its two
/// directions.
fn comparisons(relation: &Relation<ValueId>) -> Vec<(Vec<(ValueId, Num)>, Num)> {
    let mut out = Vec::new();
    let atoms = match relation {
        Relation::And(parts) => parts.iter().collect::<Vec<_>>(),
        other => vec![other],
    };
    for atom in atoms {
        let Relation::Atom(Atom::Compare(atom)) = atom else {
            continue;
        };
        let terms = atom
            .terms()
            .iter()
            .map(|(value, coefficient)| (*value, Num::from(*coefficient)))
            .collect::<Vec<_>>();
        let constant = Num::from(atom.constant());
        match atom.op() {
            CompareOp::Le => out.push((terms, constant)),
            CompareOp::Eq => {
                let negated = terms
                    .iter()
                    .map(|(value, coefficient)| (*value, coefficient.neg()))
                    .collect();
                out.push((negated, constant.neg()));
                out.push((terms, constant));
            }
            CompareOp::Ne => {}
        }
    }
    out
}

/// The comparisons other than disequalities a fact states, each
/// `terms + constant <= 0`: a relation's or a bound's, and an integer
/// selection's equality of its scrutinee and the arm's literal as its two
/// sides [STATE-2].
fn stated(fact: &Fact) -> Vec<(Vec<(ValueId, Num)>, Num)> {
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation, .. } => comparisons(relation),
        Fact::Selection {
            value,
            selected: Selected::Integer(literal),
        } => vec![
            (vec![(*value, Num::ONE)], Num::from(*literal).neg()),
            (vec![(*value, Num::from(-1))], Num::from(*literal)),
        ],
        _ => Vec::new(),
    }
}

/// Whether every input holds one fact stating the bound's relation, which
/// the join keeps with no condition, so the bound states nothing new.
fn kept(inputs: &[Vec<Fact>], bound: &Fact) -> bool {
    let Fact::Bound { relation, .. } = bound else {
        return false;
    };
    inputs.first().is_some_and(|first| {
        first.iter().any(|held| {
            matches!(held, Fact::Relation(held) | Fact::Bound { relation: held, .. } if held == relation)
                && inputs.iter().all(|facts| facts.contains(held))
        })
    })
}

/// Terms merged by value and sorted, none zero.
fn merged(form: Vec<(ValueId, Num)>) -> Vec<(ValueId, Num)> {
    let mut out: Vec<(ValueId, Num)> = Vec::with_capacity(form.len());
    for (value, coefficient) in form {
        match out.iter_mut().find(|(known, _)| *known == value) {
            Some((_, known)) => *known = known.plus(&coefficient),
            None => out.push((value, coefficient)),
        }
    }
    out.retain(|(_, coefficient)| !coefficient.is_zero());
    out.sort_by_key(|(value, _)| *value);
    out
}

/// The given literals connected to the form: each naming an atom of it, or
/// an atom a connected literal names, a read's subscripts included.
fn connected(given: &[Given], atoms: &[AtomKind], form: &Lin) -> Vec<Unit> {
    let mut reached: BTreeSet<AtomId> = BTreeSet::new();
    let reach = |atom: AtomId, reached: &mut BTreeSet<AtomId>| {
        let mut pending = vec![atom];
        while let Some(atom) = pending.pop() {
            if reached.insert(atom)
                && let Some(AtomKind::Read { subscripts, .. }) = atoms.get(atom as usize)
            {
                pending.extend(subscripts.iter().flat_map(Lin::atoms));
            }
        }
    };
    for atom in form.atoms() {
        reach(atom, &mut reached);
    }
    let mut taken = vec![false; given.len()];
    loop {
        let mut changed = false;
        for (index, given) in given.iter().enumerate() {
            if !taken[index] && given.literal.atoms().any(|atom| reached.contains(&atom)) {
                taken[index] = true;
                changed = true;
                for atom in given.literal.atoms() {
                    reach(atom, &mut reached);
                }
            }
        }
        if !changed {
            break;
        }
    }
    given
        .iter()
        .zip(taken)
        .filter(|(_, taken)| *taken)
        .map(|(given, _)| Unit::given(given.literal.clone()))
        .collect()
}

/// The fact a bound `form <= c` records: a relation offered as a state
/// form where it came from one and c does not exceed its fact's constant; a
/// truth value's, the selection of the variant it pins, where it pins one.
fn record(candidate: &Candidate, c: &Num) -> Option<Fact> {
    if candidate.tag {
        let [(value, coefficient)] = candidate.form.as_slice() else {
            return None;
        };
        let tag = if coefficient.is_positive() && !c.is_positive() {
            0
        } else if coefficient.is_negative() && *c <= Num::from(-1) {
            1
        } else {
            return None;
        };
        return Some(Fact::Selection {
            value: *value,
            selected: Selected::Tag(tag),
        });
    }
    let mut sum = Sum::constant(Exact::default());
    for (value, coefficient) in &candidate.form {
        sum.add_term(*value, &coefficient.exact());
    }
    let relation = relation::compare(&sum, Written::LessEqual, &Sum::constant(c.exact())).ok()?;
    Some(Fact::Bound {
        relation,
        offered: candidate.from.as_ref().is_some_and(|from| c <= from),
    })
}

