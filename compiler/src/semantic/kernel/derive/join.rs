//! The bounds a join records as facts with no condition, and the forms it
//! carries to later joins [STATE-4].
//!
//! An input is left out where the basis finds its facts contradictory
//! [DER-3]. The bounded places are the bindings whose remaining inputs pass
//! different integer or truth values, each measure some input reads of a
//! container binding whose inputs pass different values of it, and the
//! values the inputs pass along their edges.
//!
//! The candidate forms:
//! - A state form is a comparison that a fact at the fork other than a
//!   join's bound states ([`comparisons`]), under no route, no "when G:" and
//!   no condition that depends on a join, or a form a join that dominates the
//!   fork carries, naming the x0 of a bounded place with the
//!   coefficient 1 or -1, with the joined value in its place.
//! - The transition forms are v - x0 and x0 - v, and v - E and E - v for each
//!   input whose value E is affine over values at the fork and names x0.
//! - The interval forms are v and -v.
//! - An arm form is a comparison other than a disequality that a remaining
//!   input states, the fork's state not stating it, over values that all
//!   exist at the fork, an integer selection's equality among them.
//!
//! A form F's supremum in an input is the least c for which the theory step
//! finds F >= c + 1 contradictory with the input's facts connected to F, the
//! type ranges of the values connected, and the definitions that are
//! equalities, the input's values in place of the joined ones; another
//! join's bound is read where it names a connected value, and connects
//! nothing further. The join records F <= c, c the greatest supremum, where
//! c is below what the type ranges of F's values give F.
//!
//! A state form's margin is the sum of this join's recorded bounds of
//! v - x0, where its place's coefficient is 1, and of x0 - v, where it is
//! -1. A state form F <= k with a margin m of at most 0 is not bounded: the
//! join carries F <= k and, with no theory call, records F <= k + m as it
//! records a bound where every value F names is one of its joined values. Any
//! other state form is bounded, its own source among each input's facts, and
//! the join carries its bound where c is at most k. A truth value's bound is
//! over its tag, recorded as the selection of the variant it pins.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use super::super::relation::{self, Atom, CompareOp, Relation, Sum, Written};
use super::super::state::facts::{Carried, Fact, Selected};
use super::super::state::values::{Node, Path, Step, Unread, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::literal::{AtomId, Lin, Literal};
use super::super::number::Num;
use super::problem::{AtomKey, Former, integer_range, range_of};
use super::search::{Given, Work};
use super::theory::{AtomKind, Theory, TheoryWork, Unit};
use crate::IrOperation;
use crate::ir::{IrBlockId, IrRootId};
use crate::ir::IrIntegerOperation;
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

/// A bounded place: its joined value, the value each input passes, its
/// value where the inputs fork, and its integer type's range.
struct Place {
    value: ValueId,
    arms: Vec<ValueId>,
    x0: Option<ValueId>,
    truth: bool,
    range: Option<(Num, Num)>,
}

/// What a candidate form is [STATE-4]; a form that is a state form and also
/// another is a state form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    State,
    Transition,
    Interval,
    Arm,
}

/// A candidate form `sum <= c`, over values or, for a truth value, its tag.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Candidate {
    form: Vec<(ValueId, Num)>,
    tag: bool,
    kind: Kind,
    /// A state form's source over the values at the fork, `form <= bound`:
    /// of the facts and carried forms it comes from, the one with the least
    /// constant.
    source: Option<Carried>,
}

/// What the join records and carries, what it read, and the derivation's
/// work on it.
pub(crate) struct Joined {
    /// The bounds it records as facts.
    pub(crate) facts: Vec<Fact>,
    /// The forms it carries to later joins.
    pub(crate) carried: Vec<Carried>,
    /// The values whose carried forms it read: its places' x0.
    pub(crate) read_for: Vec<ValueId>,
    /// The carried forms it read.
    pub(crate) read: Vec<Carried>,
    pub(crate) work: Work,
}

/// The inputs of the join at `join` that the basis finds contradictory
/// [DER-3], given the facts each ends with, in arm order, and the
/// derivation's work on them.
pub(crate) fn contradictory_inputs(
    state: &mut State<'_>,
    join: IrBlockId,
    inputs: &[Vec<Fact>],
) -> Result<(Vec<usize>, Work), StateFailure> {
    let mut work = Work::default();
    let mut contradictory = Vec::new();
    for (arm, (source, facts)) in state.arm_sources(join).into_iter().zip(inputs).enumerate() {
        let point = state.end(source);
        let (decided, spent) = super::basis_with(state, point, facts, None)?;
        work.theory.calls += spent.calls;
        work.theory.literals += spent.literals;
        if decided {
            contradictory.push(arm);
        }
    }
    Ok((contradictory, work))
}

/// The bounds the join at `join` records and the forms it carries, given
/// the facts each of its inputs ends with, in arm order, and those of its
/// inputs the basis finds contradictory, which it leaves out
/// ([`contradictory_inputs`]), with the derivation's work on them.
pub(crate) fn bounds(
    state: &mut State<'_>,
    join: IrBlockId,
    inputs: &[Vec<Fact>],
    contradictory: &[usize],
) -> Result<Joined, StateFailure> {
    let sources = state.arm_sources(join);
    let remaining = (0..sources.len()).filter(|arm| !contradictory.contains(arm)).collect::<Vec<_>>();
    let mut joined = Joined {
        facts: Vec::new(),
        carried: Vec::new(),
        read_for: Vec::new(),
        read: Vec::new(),
        work: Work::default(),
    };
    if remaining.is_empty() {
        return Ok(joined);
    }
    let Bounded {
        places,
        fork_facts,
        at_fork,
    } = bounded(state, join, inputs, &remaining)?;
    joined.read_for = places
        .iter()
        .filter(|place| !place.truth)
        .filter_map(|place| place.x0)
        .collect();
    joined.read = state.carried_at(&joined.read_for, state.fork(join));
    let candidates = candidates(state, &places, &fork_facts, &joined.read, inputs, &remaining, &at_fork);
    let mut theory_work = TheoryWork::default();
    let over = Over {
        sources: &sources,
        inputs,
        remaining: &remaining,
        places: &places,
        candidates: &candidates,
    };
    // The transition forms first, which the state forms' margins read.
    let transitions = candidates
        .iter()
        .map(|candidate| candidate.kind == Kind::Transition)
        .collect::<Vec<_>>();
    let mut suprema = over.suprema(state, &transitions, &mut theory_work)?;
    let mut wanted = vec![false; candidates.len()];
    for (index, candidate) in candidates.iter().enumerate() {
        if candidate.kind == Kind::Transition {
            continue;
        }
        match (&candidate.source, margin(state, &places, &candidates, &suprema, candidate)) {
            (Some(source), Some(margin)) if !margin.is_positive() => {
                // A form naming only joined values: a later supremum reaches
                // its x0 through no fact but this join's bounds, which it
                // does not follow, so this records what it reads instead.
                if candidate.form.iter().all(|(value, _)| places.iter().any(|place| place.value == *value))
                    && let Some(fact) = record(state, &places, candidate, &source.bound.plus(&margin))
                    && !joined.facts.contains(&fact)
                    && !kept(inputs, &fact)
                {
                    joined.facts.push(fact);
                }
                let carried = Carried {
                    form: candidate.form.clone(),
                    bound: source.bound.clone(),
                };
                if !joined.carried.contains(&carried) {
                    joined.carried.push(carried);
                }
            }
            _ => wanted[index] = true,
        }
    }
    for (index, supremum) in over.suprema(state, &wanted, &mut theory_work)?.into_iter().enumerate() {
        if wanted[index] {
            suprema[index] = supremum;
        }
    }
    joined.work.theory.calls += theory_work.calls;
    joined.work.theory.literals += theory_work.literals;
    for (candidate, supremum) in candidates.iter().zip(&suprema) {
        let Some(supremum) = supremum else {
            continue;
        };
        if let Some(fact) = record(state, &places, candidate, supremum)
            && !joined.facts.contains(&fact)
            && !kept(inputs, &fact)
        {
            joined.facts.push(fact);
        }
        if let Some(source) = &candidate.source
            && *supremum <= source.bound
        {
            let carried = Carried {
                form: candidate.form.clone(),
                bound: supremum.clone(),
            };
            if !joined.carried.contains(&carried) {
                joined.carried.push(carried);
            }
        }
    }
    Ok(joined)
}

/// What the suprema of a join's forms are computed over.
struct Over<'a> {
    sources: &'a [IrBlockId],
    inputs: &'a [Vec<Fact>],
    remaining: &'a [usize],
    places: &'a [Place],
    candidates: &'a [Candidate],
}

impl Over<'_> {
    /// The greatest of the remaining inputs' suprema of each wanted form,
    /// `None` where some remaining input has none or the form is not wanted.
    fn suprema(&self, state: &mut State<'_>, wanted: &[bool], work: &mut TheoryWork) -> Result<Vec<Option<Num>>, StateFailure> {
        let mut greatest: Vec<Option<Num>> = vec![None; self.candidates.len()];
        let mut bounded = wanted.to_vec();
        for arm in self.remaining {
            if !bounded.iter().any(|bounded| *bounded) {
                break;
            }
            let point = state.end(self.sources[*arm]);
            let mut former = Former::new(state, point);
            for fact in &self.inputs[*arm] {
                former.fact(fact)?;
            }
            for (index, candidate) in self.candidates.iter().enumerate() {
                if !bounded[index] {
                    continue;
                }
                let mut form = Lin::default();
                for (value, coefficient) in &candidate.form {
                    let value = self
                        .places
                        .iter()
                        .find(|place| place.value == *value)
                        .map_or(*value, |place| place.arms[*arm]);
                    let value = if candidate.tag { former.state.tag(value)? } else { value };
                    form = form.plus(&former.lin(AtomKey::Value(value))?.scaled(coefficient));
                }
                // A state form's source holds at the fork, so in each
                // input: a fact there, or a carried form no fact states.
                let own = match &candidate.source {
                    Some(source) => {
                        let mut lin = Lin::default();
                        for (value, coefficient) in &source.form {
                            lin = lin.plus(&former.lin(AtomKey::Value(*value))?.scaled(coefficient));
                        }
                        Some(Literal::at_most(&lin, &Lin::constant(source.bound.clone())))
                    }
                    None => None,
                };
                former.ranges_and_equalities()?;
                let units = connected(&former.problem.given, own.as_ref(), &former.problem.atoms, &form);
                let theory = Theory {
                    atoms: &former.problem.atoms,
                };
                match theory.bounds(&units, &form, work) {
                    // Where the connected facts are contradictory, `F >= c + 1`
                    // is for every c, so no c is the least and the input has
                    // no supremum: an input whose facts only an opened
                    // equality shows contradictory.
                    None | Some((_, None)) => bounded[index] = false,
                    Some((_, Some(high))) => {
                        let greatest = &mut greatest[index];
                        if greatest.as_ref().is_none_or(|known| *known < high) {
                            *greatest = Some(high);
                        }
                    }
                }
            }
        }
        Ok(greatest
            .into_iter()
            .zip(bounded)
            .map(|(greatest, bounded)| greatest.filter(|_| bounded))
            .collect())
    }
}

/// What the type ranges of a form's values give it, `None` where a value
/// is no integer: the greatest value the form takes over them.
fn range_top(state: &State<'_>, places: &[Place], form: &[(ValueId, Num)]) -> Option<Num> {
    let mut top = Num::ZERO;
    for (value, coefficient) in form {
        let (low, high) = match places.iter().find(|place| place.value == *value) {
            Some(place) => place.range.clone()?,
            None => range_of(state, *value)?,
        };
        let end = if coefficient.is_positive() { high } else { low };
        top = top.plus(&end.times(coefficient));
    }
    Some(top)
}

/// The bound this join records of a form of any kind, given its greatest
/// supremum: that supremum where it is below what the type ranges of the
/// form's values give it [STATE-4].
fn recorded(state: &State<'_>, places: &[Place], candidate: &Candidate, supremum: &Num) -> Option<Num> {
    match range_top(state, places, &candidate.form) {
        Some(top) if *supremum >= top => None,
        _ => Some(supremum.clone()),
    }
}

/// A state form's margin: the sum over the bounded places it names of the
/// bound this join records of v - x0 where the place's coefficient is 1, and
/// of x0 - v where it is -1; `None` where one of them is not recorded.
fn margin(
    state: &State<'_>,
    places: &[Place],
    candidates: &[Candidate],
    suprema: &[Option<Num>],
    candidate: &Candidate,
) -> Option<Num> {
    candidate.source.as_ref()?;
    let mut total = Num::ZERO;
    for (value, coefficient) in &candidate.form {
        let Some(place) = places.iter().find(|place| place.value == *value && !place.truth) else {
            continue;
        };
        let x0 = place.x0?;
        let moved = if coefficient.is_positive() {
            merged(vec![(place.value, Num::ONE), (x0, Num::from(-1))])
        } else {
            merged(vec![(place.value, Num::from(-1)), (x0, Num::ONE)])
        };
        let index = candidates
            .iter()
            .position(|known| known.kind == Kind::Transition && !known.tag && known.form == moved)?;
        let bound = recorded(state, places, &candidates[index], suprema[index].as_ref()?)?;
        total = total.plus(&bound);
    }
    Some(total)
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
    // A measure of a part, or of what a reference names, is a place too,
    // where an input's fact names it. Its path is one the fork has: each of
    // its subscripts is a value that exists there.
    for (root, path) in part_measures(state, inputs, remaining) {
        if path.iter().flat_map(Step::values).any(|value| !at_fork.contains(&value) && !exists_everywhere(state, value)) {
            continue;
        }
        let x0 = match fork_end {
            Some(end) => state.value_at(end, root, &path)?,
            None => None,
        };
        if let Some(value) = state.value_at(entry, root, &path)? {
            at_fork.extend(x0);
            joined.push((value, x0, true));
        }
    }
    for value in state.parameter_values(join)? {
        joined.push((value, None, false));
    }
    for (value, x0, measure) in joined {
        if !matches!(state.type_of(value), None | Some(CheckedType::Integer(_) | CheckedType::Bool)) {
            continue;
        }
        let Some((selected, arms)) = state.joined_inputs(value)? else {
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
        let (truth, range) = match ty {
            Some(CheckedType::Integer(ty)) => (false, Some(integer_range(ty))),
            Some(CheckedType::Bool) => (true, None),
            _ => continue,
        };
        let first = arms.get(remaining[0]).copied();
        if selected != join || remaining.iter().all(|arm| arms.get(*arm).copied() == first) {
            continue;
        }
        match places.iter_mut().find(|place: &&mut Place| place.value == value) {
            Some(place) => place.x0 = place.x0.or(x0),
            None => places.push(Place {
                value,
                arms,
                x0,
                truth,
                range,
            }),
        }
    }
    Ok(Bounded {
        places,
        fork_facts,
        at_fork,
    })
}

/// The measures below a root's own that the remaining inputs' facts name,
/// each by its root and path, in the order of the inputs and their facts. A
/// value a join or a write left names each it may be.
fn part_measures(state: &State<'_>, inputs: &[Vec<Fact>], remaining: &[usize]) -> Vec<(IrRootId, Path)> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut pending = remaining
        .iter()
        .flat_map(|arm| inputs[*arm].iter())
        .flat_map(Fact::values)
        .collect::<Vec<_>>();
    pending.reverse();
    while let Some(value) = pending.pop() {
        if !seen.insert(value) {
            continue;
        }
        let named = match state.node(value) {
            Node::Select { arms, .. } | Node::OverCeiling(Unread::Joined { arms, .. }) => {
                pending.extend(arms.iter().rev());
                continue;
            }
            Node::Cond { then, otherwise, .. } => {
                pending.extend([*otherwise, *then]);
                continue;
            }
            Node::Entry { root, path } => Some((*root, path)),
            Node::Leaf { content, path }
            | Node::Header { content, path }
            | Node::Fresh { content, path }
            | Node::OverCeiling(Unread::Leaf { content, path }) => {
                state.content_root(*content).map(|root| (root, path))
            }
            _ => None,
        };
        if let Some((root, path)) = named
            && let [prefix @ .., Step::Measure(_)] = path.as_slice()
            && !prefix.is_empty()
            && prefix
                .iter()
                .all(|step| matches!(step, Step::Field(_) | Step::Payload { .. } | Step::Deref | Step::Index(_)))
            && !found.iter().any(|(known, held)| *known == root && held == path)
        {
            found.push((root, path.clone()));
        }
    }
    found
}

/// The candidate forms of the join's bounded places, each once, a state
/// form before any other.
fn candidates(
    state: &State<'_>,
    places: &[Place],
    fork_facts: &[Fact],
    read: &[Carried],
    inputs: &[Vec<Fact>],
    remaining: &[usize],
    at_fork: &HashSet<ValueId>,
) -> Vec<Candidate> {
    let mut out: Vec<Candidate> = Vec::new();
    let mut push = |form: Vec<(ValueId, Num)>, tag: bool, kind: Kind, source: Option<Carried>| {
        let form = merged(form);
        if form.is_empty() {
            return;
        }
        if let Some(known) = out.iter_mut().find(|known| known.form == form && known.tag == tag) {
            if kind == Kind::State {
                known.kind = Kind::State;
                if let Some(source) = source
                    && known.source.as_ref().is_none_or(|held| source.bound < held.bound)
                {
                    known.source = Some(source);
                }
            }
            return;
        }
        out.push(Candidate {
            form,
            tag,
            kind,
            source,
        });
    };
    let mut affine = Affine {
        at_fork,
        known: HashMap::new(),
    };
    let integers = places.iter().filter(|place| !place.truth).collect::<Vec<_>>();
    // State forms: a comparison that a fact at the fork other than a join's
    // bound states under no condition (`stated`), or a form a join that
    // dominates the fork carries, naming a bounded place's x0 with the
    // coefficient 1 or -1, the joined value in its place.
    let facts = fork_facts
        .iter()
        .filter(|fact| !matches!(fact, Fact::Bound { .. }))
        .flat_map(stated)
        .map(|(terms, constant)| (terms, constant.neg()));
    let carried = read.iter().map(|carried| (carried.form.clone(), carried.bound.clone()));
    for (terms, bound) in facts.chain(carried) {
        let mut names = false;
        let mut form = Vec::with_capacity(terms.len());
        let mut refused = false;
        for (value, coefficient) in &terms {
            match integers.iter().find(|place| place.x0 == Some(*value)) {
                Some(place) => {
                    names = true;
                    refused |= !coefficient.is_one_or_minus_one();
                    form.push((place.value, coefficient.clone()));
                }
                None => form.push((*value, coefficient.clone())),
            }
        }
        if names && !refused {
            push(form, false, Kind::State, Some(Carried { form: terms, bound }));
        }
    }
    for place in &integers {
        if let Some(x0) = place.x0 {
            push(vec![(place.value, Num::ONE), (x0, Num::from(-1))], false, Kind::Transition, None);
            push(vec![(place.value, Num::from(-1)), (x0, Num::ONE)], false, Kind::Transition, None);
            // v - E and E - v for each input whose E is affine over values
            // at the fork and names x0; E's constant moves only c.
            for arm in remaining {
                let Some(input) = place.arms.get(*arm) else {
                    continue;
                };
                let Some(terms) = affine.terms(state, *input) else {
                    continue;
                };
                if !terms.iter().any(|(value, coefficient)| *value == x0 && !coefficient.is_zero()) {
                    continue;
                }
                let mut below = vec![(place.value, Num::ONE)];
                below.extend(terms.iter().map(|(value, coefficient)| (*value, coefficient.neg())));
                let mut above = vec![(place.value, Num::from(-1))];
                above.extend(terms.iter().cloned());
                push(below, false, Kind::Transition, None);
                push(above, false, Kind::Transition, None);
            }
        }
        push(vec![(place.value, Num::ONE)], false, Kind::Interval, None);
        push(vec![(place.value, Num::from(-1))], false, Kind::Interval, None);
    }
    for place in places.iter().filter(|place| place.truth) {
        push(vec![(place.value, Num::ONE)], true, Kind::Interval, None);
        push(vec![(place.value, Num::from(-1))], true, Kind::Interval, None);
    }
    // Arm forms: each comparison other than a disequality that a fact of a
    // remaining input the fork's state does not hold states over values that
    // all exist at the fork.
    for arm in remaining {
        for fact in &inputs[*arm] {
            if fork_facts.contains(fact) {
                continue;
            }
            for (terms, _) in stated(fact) {
                if terms
                    .iter()
                    .all(|(value, _)| at_fork.contains(value) || exists_everywhere(state, *value))
                {
                    push(terms, false, Kind::Arm, None);
                }
            }
        }
    }
    out
}

/// The terms of values as affine expressions over values that exist at one
/// join's fork, each value's computed once.
struct Affine<'a> {
    at_fork: &'a HashSet<ValueId>,
    known: HashMap<ValueId, Option<Rc<Terms>>>,
}

#[cfg(test)]
thread_local! {
    /// How many times a value's terms were computed on this thread.
    pub(crate) static AFFINE_COMPUTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The terms of a sum, its constant left out.
type Terms = Vec<(ValueId, Num)>;

impl Affine<'_> {
    /// The terms of `value` as an affine expression [REL-2], its constant left
    /// out: a constant has none, a value at the fork is itself, a sum is
    /// its terms', and an exact `+` or `-` row is the sum or difference of
    /// its operands'. `None` for any other value.
    fn terms(&mut self, state: &State<'_>, value: ValueId) -> Option<Rc<Terms>> {
        if let Some(known) = self.known.get(&value) {
            return known.clone();
        }
        #[cfg(test)]
        AFFINE_COMPUTED.with(|computed| computed.set(computed.get() + 1));
        let terms = self.compute(state, value);
        self.known.insert(value, terms.clone());
        terms
    }

    fn compute(&mut self, state: &State<'_>, value: ValueId) -> Option<Rc<Terms>> {
        match state.node(value) {
            Node::Constant(_) => return Some(Rc::default()),
            Node::Operation { row, operands }
                if operands.is_empty() && matches!(state.operation_row(*row), Some(IrOperation::Constant(_))) =>
            {
                return Some(Rc::default());
            }
            _ => {}
        }
        if self.at_fork.contains(&value) || exists_everywhere(state, value) {
            return Some(Rc::new(vec![(value, Num::ONE)]));
        }
        match state.node(value) {
            Node::Sum { terms, .. } => {
                let mut out = Vec::new();
                for (value, coefficient) in terms {
                    let inner = self.terms(state, *value)?;
                    out.extend(inner.iter().map(|(value, inner)| (*value, inner.times(coefficient))));
                }
                Some(Rc::new(merged(out)))
            }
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
                let mut terms = self.terms(state, *left)?.to_vec();
                let sign = if *operation == IrIntegerOperation::AddExact {
                    Num::ONE
                } else {
                    Num::from(-1)
                };
                let right = self.terms(state, *right)?;
                terms.extend(right.iter().map(|(value, coefficient)| (*value, coefficient.times(&sign))));
                Some(Rc::new(merged(terms)))
            }
            _ => None,
        }
    }
}

/// A value every point has: a literal, a constant, a const generic, a
/// named constant or an entry value.
fn exists_everywhere(state: &State<'_>, value: ValueId) -> bool {
    match state.node(value) {
        Node::Constant(_)
        | Node::ConstGeneric(_)
        | Node::DerivedConst(_)
        | Node::NamedConst(_)
        | Node::Entry { .. } => true,
        Node::Operation { row, operands } => {
            operands.is_empty() && matches!(state.operation_row(*row), Some(IrOperation::Constant(_)))
        }
        _ => false,
    }
}

/// The comparisons other than disequalities that `relation` states, or that
/// it denies where `holds` is false [STATE-4], each `terms + constant <= 0`
/// as its terms and constant: a bound once, an equality as its two
/// directions. A conjunction states what a member states, a disjunction
/// denies what a member denies, and a negation exchanges the two.
fn comparisons(relation: &Relation<ValueId>, holds: bool, out: &mut Vec<(Vec<(ValueId, Num)>, Num)>) {
    let atom = match (relation, holds) {
        (Relation::Not(inner), _) => return comparisons(inner, !holds, out),
        (Relation::And(parts), true) | (Relation::Or(parts), false) => {
            for part in parts {
                comparisons(part, holds, out);
            }
            return;
        }
        (Relation::Atom(Atom::Compare(atom)), _) => atom,
        _ => return,
    };
    let terms = atom.terms().to_vec();
    let constant = atom.constant().clone();
    let negated = terms
        .iter()
        .map(|(value, coefficient)| (*value, coefficient.neg()))
        .collect::<Vec<_>>();
    match (atom.op(), holds) {
        (CompareOp::Le, true) => out.push((terms, constant)),
        // Not e <= 0 is -e + 1 <= 0 over the integers.
        (CompareOp::Le, false) => out.push((negated, constant.neg().plus(&Num::ONE))),
        (CompareOp::Eq, true) | (CompareOp::Ne, false) => {
            out.push((negated, constant.neg()));
            out.push((terms, constant));
        }
        (CompareOp::Ne, true) | (CompareOp::Eq, false) => {}
    }
}

/// The comparisons other than disequalities a fact states, each
/// `terms + constant <= 0`: a relation's or a bound's, and an integer
/// selection's equality of its scrutinee and the arm's literal as its two
/// sides [STATE-2].
fn stated(fact: &Fact) -> Vec<(Vec<(ValueId, Num)>, Num)> {
    match fact {
        Fact::Relation(relation) | Fact::Bound { relation } => {
            let mut out = Vec::new();
            comparisons(relation, true, &mut out);
            out
        }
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
    let Fact::Bound { relation } = bound else {
        return false;
    };
    inputs.first().is_some_and(|first| {
        first.iter().any(|held| {
            matches!(held, Fact::Relation(held) | Fact::Bound { relation: held } if held == relation)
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

/// The literals connected to the form, `own` among them where there is one:
/// each naming an atom of it, or an atom a connected literal names, a read's
/// subscripts included. A literal that does not reach, a join's bound or a
/// type range, is connected where it names a reached atom and reaches no
/// further [STATE-4].
fn connected(given: &[Given], own: Option<&Literal>, atoms: &[AtomKind], form: &Lin) -> Vec<Unit> {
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
    let literals = given
        .iter()
        .map(|given| (&given.literal, given.reaches))
        .chain(own.map(|own| (own, true)))
        .collect::<Vec<_>>();
    let mut taken = vec![false; literals.len()];
    loop {
        let mut changed = false;
        for (index, (literal, reaches)) in literals.iter().enumerate() {
            if !taken[index] && literal.atoms().any(|atom| reached.contains(&atom)) {
                taken[index] = true;
                if *reaches {
                    changed = true;
                    for atom in literal.atoms() {
                        reach(atom, &mut reached);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    literals
        .iter()
        .zip(taken)
        .filter(|(_, taken)| *taken)
        .map(|((literal, _), _)| Unit::given((*literal).clone()))
        .collect()
}

/// The fact a bound `form <= c` records: a relation where c is below what
/// the type ranges of the form's values give it; a truth value's, the
/// selection of the variant it pins, where it pins one.
fn record(state: &State<'_>, places: &[Place], candidate: &Candidate, c: &Num) -> Option<Fact> {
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
    recorded(state, places, candidate, c)?;
    let mut sum = Sum::constant(Num::ZERO);
    for (value, coefficient) in &candidate.form {
        sum.add_term(*value, coefficient);
    }
    let relation = relation::compare(&sum, Written::LessEqual, &Sum::constant(c.clone()));
    Some(Fact::Bound { relation })
}
