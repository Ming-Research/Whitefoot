//! The bounds a join records as facts, and the forms it carries to later
//! joins [STATE-4].
//!
//! An input is left out where the basis finds its facts contradictory
//! [DER-3]. The bounded places are the bindings whose remaining inputs pass
//! different integer or truth values, each measure some input reads of a
//! container binding, or of an element below a binding, whose inputs pass
//! different values of it, the values the
//! inputs pass along their edges, and the integers and measures these joined
//! values have as parts ([`parts`]). A part in an enum's payload is bounded
//! over the inputs whose value may be of its variant, and its bound holds
//! where the joined value is.
//!
//! The candidate forms:
//! - A state form is a comparison that a fact at the fork other than a
//!   join's bound or a measure's bound by the one beside it states
//!   ([`comparisons`]), under no route, no "when G:" and
//!   no condition that depends on a join, or a form a join that dominates the
//!   fork carries, naming the x0 of a bounded place with the
//!   coefficient 1 or -1. Each bounded place whose x0 it names gives two,
//!   with that place's joined value in the place of that x0: in one every
//!   other x0 it names becomes the joined value of the first place that has
//!   it, and in the other it stays.
//! - The transition forms are v - x0 and x0 - v, and v - E and E - v for each
//!   input whose value E is affine over values at the fork and names x0. A sum
//!   that is a value at the fork itself is read as its operands where x0 is
//!   among them ([`Affine::naming`]).
//! - The interval forms are v and -v.
//! - An arm form is a comparison other than a disequality that a remaining
//!   input states, the fork's state not stating it, over values that all
//!   exist at the fork, an integer selection's equality among them.
//! - The relative forms of a part or a container's own measure are the
//!   comparisons that an input states between the value it passes and values
//!   at the fork that no join made ([`parts::fork_form`]), or values that
//!   other parts of the same joined value pass ([`parts::pair_form`]).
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

mod parts;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use self::parts::Holder;
use super::super::number::Num;
use super::super::relation::{self, Atom, CompareOp, Relation, Sum, Written};
use super::super::state::fact_chain::FactChain;
use super::super::state::facts::{Carried, Fact, Selected};
use super::super::state::type_parts::MEASURES;
use super::super::state::values::{Condition, Node, Path, Reading, Step, Taken, Unread, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::literal::{AtomId, Lin, Literal};
use super::problem::{AtomKey, Former, integer_range, range_of};
use super::search::{Given, Work};
use super::theory::{AtomKind, Theory, TheoryWork, Unit};
use crate::IrOperation;
use crate::ir::IrIntegerOperation;
use crate::ir::{IrBlockId, IrRootId, IrValueId};
use crate::semantic::model::{BindingId, CheckedMeasure, CheckedType};

/// The facts each input ends with, in arm order, and the inputs that remain.
#[derive(Clone, Copy)]
struct Inputs<'a> {
    join: IrBlockId,
    facts: &'a [FactChain],
    remaining: &'a [usize],
}

/// The bounded places with one joined value: that value, the value each input
/// passes, what they held where the inputs fork, and their integer type's
/// range.
struct Place {
    value: ValueId,
    arms: Vec<ValueId>,
    /// Each value one of them held at the fork, once; none for a value an
    /// input passes along its edge.
    forks: Vec<Fork>,
    truth: bool,
    range: Option<(Num, Num)>,
    /// The enum value whose payload has the place, by its place among the
    /// join's holders.
    holder: Option<usize>,
    /// The joined value the place is a part or a measure of, `None` for a
    /// binding's own integer or truth value, which takes no relative form.
    root: Option<ValueId>,
}

/// A binding, then the order of each step below it ([`Fork::new`]).
type PlaceRank = (Option<BindingId>, Vec<(u32, u32, u32)>);

/// What a place held where the inputs fork.
struct Fork {
    x0: ValueId,
    /// The place's rank among those with one `x0` [STATE-4].
    rank: PlaceRank,
}

impl Fork {
    /// What the place along `path` below `root` held, ranked by the bindings
    /// as declared, a binding's own value before the measures below it, and
    /// these by their paths ([`parts::order`]). Paths that differ in their
    /// subscripts alone have one rank. A root's number is no rank: a
    /// reference numbers every binding it may name where it is first passed,
    /// one declared later among them.
    fn new(state: &State<'_>, x0: ValueId, root: IrRootId, path: &[Step]) -> Self {
        Self {
            x0,
            rank: (
                state.root_binding(root),
                path.iter().map(parts::order).collect(),
            ),
        }
    }
}

impl Place {
    /// Adds what another place with this joined value held at the fork; of
    /// two that held one value the first stands for both.
    fn hold(&mut self, fork: Fork) {
        match self.forks.iter_mut().find(|known| known.x0 == fork.x0) {
            Some(known) => {
                if fork.rank < known.rank {
                    *known = fork;
                }
            }
            None => self.forks.push(fork),
        }
    }

    /// Which of its places a form with the joined value for `x0` is of, none
    /// where they all held one value: the form then says it alone.
    fn standing(&self, x0: ValueId, positive: bool) -> Option<Standing> {
        (self.forks.len() > 1).then_some((self.value, x0, positive))
    }
}

/// A joined value of places that held different values at the fork, the one
/// of those values it stands for in a form, and whether that value's
/// coefficient is positive.
type Standing = (ValueId, ValueId, bool);

/// What a candidate form is [STATE-4]; a form that is a state form and also
/// another is a state form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    State,
    Transition,
    Interval,
    Arm,
    Relative,
}

/// The terms of a form, each a value and its coefficient.
type Form = Vec<(ValueId, Num)>;

/// A candidate form `sum <= c`, over values or, for a truth value, its tag.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Candidate {
    form: Vec<(ValueId, Num)>,
    /// What the form's joined values stand for, where that is not one value
    /// ([`Place::standing`]): `v - x` is the transition form of one place and
    /// may be a state form of another with the joined value `v`.
    standing: Vec<Standing>,
    tag: bool,
    kind: Kind,
    /// The holder of the part whose form it is: the bound is over the
    /// holder's inputs and holds where the joined holder is of its variant.
    holder: Option<usize>,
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
    inputs: &[FactChain],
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
    inputs: &[FactChain],
    contradictory: &[usize],
) -> Result<Joined, StateFailure> {
    let sources = state.arm_sources(join);
    let remaining = (0..sources.len())
        .filter(|arm| !contradictory.contains(arm))
        .collect::<Vec<_>>();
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
    let inputs = Inputs {
        join,
        facts: inputs,
        remaining: &remaining,
    };
    let bounded = bounded(state, &inputs)?;
    let holding = bounded
        .holders
        .iter()
        .map(|holder| holder.stated(inputs.facts))
        .collect::<Vec<_>>();
    let Bounded {
        places, holders, ..
    } = &bounded;
    joined.read_for = places
        .iter()
        .filter(|place| !place.truth)
        .flat_map(|place| place.forks.iter().map(|fork| fork.x0))
        .collect();
    joined.read = state.carried_at(&joined.read_for, state.fork(join));
    let candidates = candidates(state, &bounded, &joined.read, &inputs, &holding);
    let mut theory_work = TheoryWork::default();
    let over = Over {
        sources: &sources,
        inputs: &inputs,
        places,
        holders,
        holding: &holding,
        candidates: &candidates,
    };
    // The state forms last: their margins read the transition forms'.
    let first = candidates
        .iter()
        .map(|candidate| candidate.kind != Kind::State)
        .collect::<Vec<_>>();
    let mut suprema = over.suprema(state, &first, &mut theory_work)?;
    let mut wanted = vec![false; candidates.len()];
    for (index, candidate) in candidates.iter().enumerate() {
        if candidate.kind != Kind::State {
            continue;
        }
        match (
            &candidate.source,
            margin(state, places, &candidates, &suprema, candidate),
        ) {
            (Some(source), Some(margin)) if !margin.is_positive() => {
                // A form naming only joined values: a later supremum reaches
                // its x0 through no fact but this join's bounds, which it
                // does not follow, so this records what it reads instead.
                if candidate
                    .form
                    .iter()
                    .all(|(value, _)| places.iter().any(|place| place.value == *value))
                    && let Some(fact) =
                        record(state, &bounded, candidate, &source.bound.plus(&margin))
                    && !joined.facts.contains(&fact)
                    && !kept(inputs.facts, &fact)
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
    for (index, supremum) in over
        .suprema(state, &wanted, &mut theory_work)?
        .into_iter()
        .enumerate()
    {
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
        if let Some(fact) = record(state, &bounded, candidate, supremum)
            && !joined.facts.contains(&fact)
            && !kept(inputs.facts, &fact)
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
    inputs: &'a Inputs<'a>,
    places: &'a [Place],
    holders: &'a [Holder],
    /// What each input states of each holder where it is of the variant.
    holding: &'a [Vec<Vec<Fact>>],
    candidates: &'a [Candidate],
}

impl Over<'_> {
    /// The greatest of the suprema of each wanted form in the inputs it is
    /// bounded over, the remaining ones or its holder's, `None` where one of
    /// them has none or the form is not wanted.
    fn suprema(
        &self,
        state: &mut State<'_>,
        wanted: &[bool],
        work: &mut TheoryWork,
    ) -> Result<Vec<Option<Num>>, StateFailure> {
        let mut greatest: Vec<Option<Num>> = vec![None; self.candidates.len()];
        let mut bounded = wanted.to_vec();
        for arm in self.inputs.remaining {
            if !bounded.iter().any(|bounded| *bounded) {
                break;
            }
            let point = state.end(self.sources[*arm]);
            let mut former = Former::new(state, point);
            former.domain_state(point, &self.inputs.facts[*arm]);
            for fact in &self.inputs.facts[*arm] {
                former.fact(fact)?;
            }
            let mut held: Vec<Option<Vec<Given>>> = vec![None; self.holders.len()];
            let mut lone = Lone::default();
            let mut naming = Naming::default();
            for (index, candidate) in self.candidates.iter().enumerate() {
                if !bounded[index]
                    || candidate
                        .holder
                        .is_some_and(|holder| !self.holders[holder].remaining.contains(arm))
                {
                    continue;
                }
                let mut form = Lin::default();
                let mut terms = Vec::with_capacity(candidate.form.len());
                for (value, coefficient) in &candidate.form {
                    let place = self.places.iter().find(|place| place.value == *value);
                    let passed = place.map_or(*value, |place| place.arms[*arm]);
                    let passed = if candidate.tag {
                        former.state.tag(passed)?
                    } else {
                        passed
                    };
                    let term = former.lin(AtomKey::Value(passed))?;
                    form = form.plus(&term.scaled(coefficient));
                    terms.push((*value, term));
                }
                // A state form's source holds at the fork, so in each
                // input: a fact there, or a carried form no fact states.
                let own = match &candidate.source {
                    Some(source) => {
                        let mut lin = Lin::default();
                        for (value, coefficient) in &source.form {
                            lin =
                                lin.plus(&former.lin(AtomKey::Value(*value))?.scaled(coefficient));
                        }
                        Some(Literal::at_most(&lin, &Lin::constant(source.bound.clone())))
                    }
                    None => None,
                };
                if let Some(holder) = candidate.holder
                    && held[holder].is_none()
                {
                    held[holder] = Some(given(&mut former, &self.holding[holder][*arm])?);
                }
                let holding = candidate
                    .holder
                    .and_then(|holder| held[holder].as_deref())
                    .unwrap_or_default();
                former.ranges_and_equalities()?;
                if own.is_none()
                    && !candidate.tag
                    && lone.are_free(&former, self.places, holding, &terms)
                {
                    bounded[index] = false;
                    continue;
                }
                let units = naming.connected(
                    &former.problem.given,
                    holding,
                    own.as_ref(),
                    &former.problem.atoms,
                    &form,
                );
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

/// The literals `facts` give, which an input's holder holds where it is of
/// its variant.
fn given(former: &mut Former<'_, '_>, facts: &[Fact]) -> Result<Vec<Given>, StateFailure> {
    let mut out = Vec::new();
    for fact in facts {
        let (relation, reaches) = match fact {
            Fact::Relation(relation) | Fact::Measured { relation } => (relation, true),
            Fact::Bound { relation } => (relation, false),
            _ => continue,
        };
        // A disjunction gives only that its truth value holds: a supremum
        // opens no definition.
        out.extend(
            former
                .literals(relation, true)?
                .into_iter()
                .map(|literal| Given { literal, reaches }),
        );
    }
    Ok(out)
}

/// Which atoms an input's literals name beside the range of their type, read
/// as the input's literals grow.
#[derive(Default)]
struct Lone {
    seen: usize,
    named: HashSet<AtomId>,
    ends: HashMap<AtomId, Vec<Literal>>,
}

impl Lone {
    /// Whether the values of a form, given with what this input passes for
    /// each, are atoms apart that no literal names but the ranges of the
    /// values' types. The form's supremum is then what those ranges give it,
    /// below which no other input can bring the greatest supremum, so the join
    /// records no bound of the form and the theory step is spared. Two reads
    /// may be one value where their subscripts agree, so a read is an atom
    /// apart only alone.
    fn are_free(
        &mut self,
        former: &Former<'_, '_>,
        places: &[Place],
        holding: &[Given],
        terms: &[(ValueId, Lin)],
    ) -> bool {
        let given = &former.problem.given;
        for given in &given[self.seen..] {
            let mut atoms = given.literal.atoms();
            match (atoms.next(), atoms.next()) {
                (Some(one), None) if !given.reaches => self
                    .ends
                    .entry(one)
                    .or_default()
                    .push(given.literal.clone()),
                _ => self.named.extend(given.literal.atoms()),
            }
        }
        self.seen = given.len();
        let mut apart = Vec::with_capacity(terms.len());
        terms.iter().all(|(value, term)| {
            let mut atoms = term.atoms();
            let (Some(atom), None) = (atoms.next(), atoms.next()) else {
                return false;
            };
            if self.named.contains(&atom)
                || apart.contains(&atom)
                || holding
                    .iter()
                    .any(|given| given.literal.atoms().any(|other| other == atom))
                || (terms.len() > 1
                    && matches!(
                        former.problem.atoms.get(atom as usize),
                        Some(AtomKind::Read { .. })
                    ))
            {
                return false;
            }
            apart.push(atom);
            let place = places.iter().find(|place| place.value == *value);
            let Some((least, greatest)) = place.map_or_else(
                || range_of(former.state, *value),
                |place| place.range.clone(),
            ) else {
                return false;
            };
            let alone = Lin::atom(atom);
            let sides = [
                Literal::at_most(&Lin::constant(least), &alone),
                Literal::at_most(&alone, &Lin::constant(greatest)),
            ];
            *term == alone
                && self
                    .ends
                    .get(&atom)
                    .is_none_or(|ends| ends.iter().all(|end| sides.contains(end)))
        })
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
fn recorded(
    state: &State<'_>,
    places: &[Place],
    candidate: &Candidate,
    supremum: &Num,
) -> Option<Num> {
    match range_top(state, places, &candidate.form) {
        Some(top) if *supremum >= top => None,
        _ => Some(supremum.clone()),
    }
}

/// A state form's margin: the sum over the bounded places it names of the
/// bound this join records of v - x0 where the place's coefficient is 1, and
/// of x0 - v where it is -1; `None` where one of them is not recorded. A joined
/// value of places that held different values counts for the place it stands
/// for in the form.
fn margin(
    state: &State<'_>,
    places: &[Place],
    candidates: &[Candidate],
    suprema: &[Option<Num>],
    candidate: &Candidate,
) -> Option<Num> {
    candidate.source.as_ref()?;
    let mut total = Num::ZERO;
    let mut moved: Vec<(Option<Standing>, Standing)> = Vec::new();
    for (value, coefficient) in &candidate.form {
        let Some(place) = places
            .iter()
            .find(|place| place.value == *value && !place.truth)
        else {
            continue;
        };
        match place.forks.as_slice() {
            [] => return None,
            [fork] => moved.push((None, (*value, fork.x0, coefficient.is_positive()))),
            _ => {}
        }
    }
    moved.extend(
        candidate
            .standing
            .iter()
            .map(|standing| (Some(*standing), *standing)),
    );
    for (standing, (value, x0, positive)) in moved {
        let form = if positive {
            merged(vec![(value, Num::ONE), (x0, Num::from(-1))])
        } else {
            merged(vec![(value, Num::from(-1)), (x0, Num::ONE)])
        };
        let index = candidates.iter().position(|known| {
            known.kind == Kind::Transition
                && !known.tag
                && known.form == form
                && known.standing.iter().eq(&standing)
        })?;
        let bound = recorded(state, places, &candidates[index], suprema[index].as_ref()?)?;
        total = total.plus(&bound);
    }
    Some(total)
}

/// The joined value of each place the join at `join` bounds, every input
/// taken as remaining.
#[cfg(test)]
pub(crate) fn bounded_places(
    state: &mut State<'_>,
    join: IrBlockId,
) -> Result<Vec<ValueId>, StateFailure> {
    let mut inputs = Vec::new();
    for source in state.arm_sources(join) {
        let end = state.end(source);
        inputs.push(state.facts_at(end)?);
    }
    let remaining = (0..inputs.len()).collect::<Vec<_>>();
    let inputs = Inputs {
        join,
        facts: &inputs,
        remaining: &remaining,
    };
    Ok(bounded(state, &inputs)?
        .places
        .into_iter()
        .map(|place| place.value)
        .collect())
}

/// The values that exist where a join's inputs fork [STATE-4].
pub(super) struct AtFork {
    /// Its end block, `None` where the join has none.
    fork: Option<IrBlockId>,
    /// The values its facts name and its bindings and their measures hold.
    /// A value that only a fact under a condition names is one of them,
    /// though an arrival at the fork may not have computed it. This set
    /// chooses the forms a join tries, not what it records of them. A
    /// supremum reads what its input states under no condition, so the bound
    /// follows from the facts of whichever input an arrival took, whatever
    /// such a value is taken to be there [STATE-1]. For a part of a payload
    /// it also reads what the input states where the value it passes is of
    /// the holder's variant; that bound is recorded under the joined value
    /// being of that variant, where the input taken passed such a value.
    named: HashSet<ValueId>,
}

impl AtFork {
    /// Whether `value` exists at the fork: a value of every point, one named
    /// there, one a definition on every path to the fork gives, or one made
    /// of or read below such values, through a reference among them.
    fn has(&self, state: &State<'_>, value: ValueId) -> bool {
        if self.named.contains(&value) {
            return true;
        }
        let mut seen = HashSet::new();
        let mut pending = vec![value];
        while let Some(value) = pending.pop() {
            if self.named.contains(&value) || exists_everywhere(state, value) || !seen.insert(value)
            {
                continue;
            }
            let (content, path) = match state.node(value) {
                Node::Opaque(content) => (*content, &[][..]),
                Node::Leaf { content, path }
                | Node::Header { content, path }
                | Node::Fresh { content, path }
                | Node::OverCeiling(Unread::Leaf { content, path }) => (*content, path.as_slice()),
                Node::ReadBack { read, .. } | Node::OverCeiling(Unread::Place(read)) => {
                    if !self.reads(state, read, &mut pending) {
                        return false;
                    }
                    continue;
                }
                Node::OverCeiling(Unread::Element {
                    window,
                    taken,
                    below,
                }) => {
                    if !self.reads(state, window, &mut pending) {
                        return false;
                    }
                    pending.extend(below.iter().flat_map(Step::values));
                    if let Taken::At(index) = taken {
                        pending.push(*index);
                    }
                    continue;
                }
                Node::Sub { value, path } | Node::OverCeiling(Unread::Below { value, path }) => {
                    pending.push(*value);
                    pending.extend(path.iter().flat_map(Step::values));
                    continue;
                }
                Node::Construct { fields, .. } => {
                    pending.extend(fields);
                    continue;
                }
                Node::Product(factors) => {
                    pending.extend(factors);
                    continue;
                }
                Node::Cond {
                    conditions,
                    then,
                    otherwise,
                } => {
                    pending.extend([*then, *otherwise]);
                    pending.extend(conditions.iter().flat_map(Condition::operands));
                    continue;
                }
                // A joined value is computed at its join [STATE-4].
                Node::Select { join, .. } => {
                    if !self.passed(state, *join) {
                        return false;
                    }
                    continue;
                }
                _ => return false,
            };
            if !self.defined(state, content) {
                return false;
            }
            pending.extend(path.iter().flat_map(Step::values));
        }
        true
    }

    /// Whether the contents `read` reads, and the join that chose its
    /// reference where one did, are defined on every path to the fork, the
    /// other values it names left to `pending`.
    fn reads(&self, state: &State<'_>, read: &Reading, pending: &mut Vec<ValueId>) -> bool {
        pending.extend(read.path.iter().flat_map(Step::values));
        let chosen = match state.node(read.reference) {
            Node::Select { join, .. } => self.passed(state, *join),
            _ => {
                pending.push(read.reference);
                true
            }
        };
        chosen
            && read
                .contents
                .iter()
                .all(|(_, content)| self.defined(state, *content))
    }

    /// Whether `content` is defined on every path to the fork.
    fn defined(&self, state: &State<'_>, content: IrValueId) -> bool {
        state
            .definition_block(content)
            .is_some_and(|block| self.passed(state, block))
    }

    /// Whether every path to the fork passes `block`.
    fn passed(&self, state: &State<'_>, block: IrBlockId) -> bool {
        self.fork.is_some_and(|fork| state.dominates(block, fork))
    }
}

/// The places a join bounds, with the facts at its fork and the values that
/// exist there.
struct Bounded {
    places: Vec<Place>,
    holders: Vec<Holder>,
    fork_facts: FactChain,
    at_fork: AtFork,
}

/// The join's bounded places over its remaining inputs [STATE-4].
fn bounded(state: &mut State<'_>, inputs: &Inputs<'_>) -> Result<Bounded, StateFailure> {
    let Inputs {
        join,
        facts,
        remaining,
    } = *inputs;
    let fork = state.fork(join);
    let fork_end = fork.map(|fork| state.end(fork));
    let fork_facts = match fork_end {
        Some(end) => state.facts_at(end)?,
        None => FactChain::default(),
    };
    let entry = Point {
        block: join,
        index: 0,
    };
    let mut places = Vec::new();
    let mut named: HashSet<ValueId> = fork_facts.iter().flat_map(Fact::values).collect();
    // Each binding's value at the join, with its value at the fork; each
    // measure of a binding that holds a container, with its value at the
    // fork; and each value the inputs pass along their edges.
    let mut joined = Vec::new();
    let mut wholes = Vec::new();
    for root in state.binding_roots() {
        let x0 = match fork_end {
            Some(end) => state.value_at(end, root, &[])?,
            None => None,
        };
        named.extend(x0);
        let Some(value) = state.value_at(entry, root, &[])? else {
            continue;
        };
        joined.push((value, x0, None, Some((root, Vec::new()))));
        wholes.push((value, x0, Some(root)));
        for measure in state.root_measures(root, &MEASURES)? {
            let path = [Step::Measure(measure)];
            let types = state.types();
            if state
                .type_of(value)
                .is_some_and(|ty| !state.part_counts().bounds(types, ty, &path))
            {
                continue;
            }
            let x0 = match fork_end {
                Some(end) => state.value_at(end, root, &path)?,
                None => None,
            };
            if let Some(measured) = state.value_at(entry, root, &path)? {
                named.extend(x0);
                joined.push((measured, x0, Some(value), Some((root, path.to_vec()))));
            }
        }
    }
    let mut at_fork = AtFork { fork, named };
    // A measure of an element is a place too, though an element is no part,
    // where an input's fact names it and each subscript of its path is a value
    // that exists at the fork.
    for (root, path) in element_measures(state, inputs) {
        if !path
            .iter()
            .flat_map(Step::values)
            .all(|value| at_fork.has(state, value))
        {
            continue;
        }
        let x0 = match fork_end {
            Some(end) => state.value_at(end, root, &path)?,
            None => None,
        };
        if let Some(value) = state.value_at(entry, root, &path)? {
            let whole = state.value_at(entry, root, &[])?;
            at_fork.named.extend(x0);
            joined.push((value, x0, Some(whole.unwrap_or(value)), Some((root, path))));
        }
    }
    // A reference passed along an edge has no parts, whatever type its
    // referent has; the length of a run reference is a measure of it, and a
    // variable that holds one held another at the fork.
    let references = state.parameter_references(join)?;
    for (value, reference) in state.parameter_values(join)?.into_iter().zip(references) {
        joined.push((value, None, None, None));
        let Some(reference) = reference else {
            wholes.push((value, None, None));
            continue;
        };
        let Some(length) = state.reference_measure(reference.value, CheckedMeasure::Length)? else {
            continue;
        };
        let held = match (reference.variable, fork_end) {
            (Some(root), Some(end)) => state.content_at(root, end),
            _ => None,
        };
        let x0 = match held {
            Some(held) => state.reference_measure(held, CheckedMeasure::Length)?,
            None => None,
        };
        at_fork.named.extend(x0);
        let at = reference
            .variable
            .map(|root| (root, vec![Step::Measure(CheckedMeasure::Length)]));
        joined.push((length, x0, Some(value), at));
    }
    let mut read: Option<HashSet<ValueId>> = None;
    for (value, x0, measured, at) in joined {
        if !matches!(
            state.type_of(value),
            None | Some(CheckedType::Integer(_) | CheckedType::Bool)
        ) {
            continue;
        }
        let Some((selected, arms)) = state.joined_inputs(value)? else {
            continue;
        };
        // A measure is a place where some input reads it [STATE-4]. The
        // state forms a value, its type noted, wherever one is asked for, a
        // read after the join included, so a type tells no read apart.
        if measured.is_some() {
            let read = read.get_or_insert_with(|| {
                parts::named_by(state, remaining.iter().flat_map(|arm| &facts[*arm]))
            });
            let passed = remaining
                .iter()
                .filter_map(|arm| arms.get(*arm).copied())
                .collect();
            if !parts::reads_measure(state, read, passed)? {
                continue;
            }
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
        let fork = x0
            .zip(at)
            .map(|(x0, (root, path))| Fork::new(state, x0, root, &path));
        match places
            .iter_mut()
            .find(|place: &&mut Place| place.value == value)
        {
            Some(place) => {
                if let Some(fork) = fork {
                    place.hold(fork);
                }
            }
            None => places.push(Place {
                value,
                arms,
                forks: fork.into_iter().collect(),
                truth,
                range,
                holder: None,
                root: measured,
            }),
        }
    }
    let holders = parts::places(state, inputs, &wholes, &at_fork, &mut places)?;
    Ok(Bounded {
        places,
        holders,
        fork_facts,
        at_fork,
    })
}

/// The measures below an element of a root, in no payload, that the remaining
/// inputs' facts name, each by its root and path, in the order of the inputs
/// and their facts. A value a join or a write left names each it may be. The
/// search for the parts finds every measure with no element above it.
fn element_measures(state: &State<'_>, inputs: &Inputs<'_>) -> Vec<(IrRootId, Path)> {
    let mut found = Vec::new();
    let mut seen = HashSet::new();
    let mut pending = inputs
        .remaining
        .iter()
        .flat_map(|arm| inputs.facts[*arm].iter())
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
            Node::Cond {
                then, otherwise, ..
            } => {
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
            && prefix.iter().any(|step| matches!(step, Step::Index(_)))
            && prefix
                .iter()
                .all(|step| matches!(step, Step::Field(_) | Step::Deref | Step::Index(_)))
            && !found
                .iter()
                .any(|(known, held)| *known == root && held == path)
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
    bounded: &Bounded,
    read: &[Carried],
    inputs: &Inputs<'_>,
    holding: &[Vec<Vec<Fact>>],
) -> Vec<Candidate> {
    let Bounded {
        places,
        holders,
        fork_facts,
        at_fork,
    } = bounded;
    let remaining = inputs.remaining;
    let mut out: Vec<Candidate> = Vec::new();
    let mut formed: HashMap<(Option<usize>, bool, Form, Vec<Standing>), usize> = HashMap::new();
    let mut push_held = |holder: Option<usize>,
                         form: Vec<(ValueId, Num)>,
                         mut standing: Vec<Standing>,
                         tag: bool,
                         kind: Kind,
                         source: Option<Carried>| {
        let form = merged(form);
        standing.sort_unstable();
        if form.is_empty() {
            return;
        }
        let next = out.len();
        let index = *formed
            .entry((holder, tag, form.clone(), standing.clone()))
            .or_insert(next);
        if let Some(known) = out.get_mut(index) {
            if kind == Kind::State {
                known.kind = Kind::State;
                if let Some(source) = source
                    && known
                        .source
                        .as_ref()
                        .is_none_or(|held| source.bound < held.bound)
                {
                    known.source = Some(source);
                }
            }
            return;
        }
        out.push(Candidate {
            form,
            standing,
            tag,
            kind,
            holder,
            source,
        });
    };
    let integers = places
        .iter()
        .filter(|place| !place.truth && place.holder.is_none())
        .collect::<Vec<_>>();
    let mut affine = Affine::new(at_fork);
    // State forms: a comparison that a fact at the fork other than a join's
    // or a measure's bound states under no condition (`stated`), or a form a join that
    // dominates the fork carries, naming a bounded place's x0 with the
    // coefficient 1 or -1. Each such place gives the form with its joined
    // value for its x0, once with the joined value of the first place for
    // every other x0 and once with every other x0 kept.
    let mut ordered = integers
        .iter()
        .flat_map(|place| place.forks.iter().map(move |fork| (fork, *place)))
        .collect::<Vec<_>>();
    ordered.sort_by(|(left, _), (right, _)| left.rank.cmp(&right.rank));
    let facts = fork_facts
        .iter()
        .filter(|fact| !matches!(fact, Fact::Bound { .. } | Fact::Measured { .. }))
        .flat_map(stated)
        .map(|(terms, constant)| (terms, constant.neg()));
    let carried = read
        .iter()
        .map(|carried| (carried.form.clone(), carried.bound.clone()));
    for (terms, bound) in facts.chain(carried) {
        let held = terms
            .iter()
            .map(|(value, _)| {
                ordered
                    .iter()
                    .filter(|(fork, _)| fork.x0 == *value)
                    .map(|(_, place)| *place)
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        if terms
            .iter()
            .zip(&held)
            .any(|((_, coefficient), held)| !held.is_empty() && !coefficient.is_one_or_minus_one())
        {
            continue;
        }
        for (chosen, places) in held.iter().enumerate() {
            for place in places {
                for kept in [false, true] {
                    let mut standing = Vec::new();
                    let form = terms
                        .iter()
                        .enumerate()
                        .map(|(index, (value, coefficient))| {
                            let taken = match held[index].first() {
                                _ if index == chosen => Some(place),
                                first if !kept => first,
                                _ => None,
                            };
                            standing.extend(taken.and_then(|place| {
                                place.standing(*value, coefficient.is_positive())
                            }));
                            (
                                taken.map_or(*value, |place| place.value),
                                coefficient.clone(),
                            )
                        })
                        .collect();
                    push_held(
                        None,
                        form,
                        standing,
                        false,
                        Kind::State,
                        Some(Carried {
                            form: terms.clone(),
                            bound: bound.clone(),
                        }),
                    );
                }
            }
        }
    }
    for place in &integers {
        for Fork { x0, .. } in &place.forks {
            let x0 = *x0;
            let [up, down] = [true, false]
                .map(|positive| place.standing(x0, positive).into_iter().collect::<Vec<_>>());
            push_held(
                None,
                vec![(place.value, Num::ONE), (x0, Num::from(-1))],
                up.clone(),
                false,
                Kind::Transition,
                None,
            );
            push_held(
                None,
                vec![(place.value, Num::from(-1)), (x0, Num::ONE)],
                down.clone(),
                false,
                Kind::Transition,
                None,
            );
            // v - E and E - v for each input whose E is affine over values
            // at the fork and names x0; E's constant moves only c.
            for arm in remaining {
                let Some(input) = place.arms.get(*arm) else {
                    continue;
                };
                let Some(terms) = affine.naming(state, *input, x0) else {
                    continue;
                };
                let mut below = vec![(place.value, Num::ONE)];
                below.extend(
                    terms
                        .iter()
                        .map(|(value, coefficient)| (*value, coefficient.neg())),
                );
                let mut above = vec![(place.value, Num::from(-1))];
                above.extend(terms.iter().cloned());
                push_held(None, below, up.clone(), false, Kind::Transition, None);
                push_held(None, above, down.clone(), false, Kind::Transition, None);
            }
        }
        push_held(
            None,
            vec![(place.value, Num::ONE)],
            Vec::new(),
            false,
            Kind::Interval,
            None,
        );
        push_held(
            None,
            vec![(place.value, Num::from(-1))],
            Vec::new(),
            false,
            Kind::Interval,
            None,
        );
    }
    for place in places.iter().filter(|place| place.truth) {
        push_held(
            None,
            vec![(place.value, Num::ONE)],
            Vec::new(),
            true,
            Kind::Interval,
            None,
        );
        push_held(
            None,
            vec![(place.value, Num::from(-1))],
            Vec::new(),
            true,
            Kind::Interval,
            None,
        );
    }
    // Arm forms: each comparison other than a disequality that a fact of a
    // remaining input the fork's state does not hold states over values that
    // all exist at the fork.
    for arm in remaining {
        let facts = &inputs.facts[*arm];
        let shared = facts.common(fork_facts);
        let continues = shared.is(fork_facts);
        for fact in facts.since(&shared) {
            if !continues && fork_facts.contains(fact) {
                continue;
            }
            for (terms, _) in stated(fact) {
                if terms.iter().all(|(value, _)| at_fork.has(state, *value)) {
                    push_held(None, terms, Vec::new(), false, Kind::Arm, None);
                }
            }
        }
    }
    for place in places.iter().filter(|place| place.holder.is_some()) {
        push_held(
            place.holder,
            vec![(place.value, Num::ONE)],
            Vec::new(),
            false,
            Kind::Interval,
            None,
        );
        push_held(
            place.holder,
            vec![(place.value, Num::from(-1))],
            Vec::new(),
            false,
            Kind::Interval,
            None,
        );
    }
    // The relative forms, last: a form that is another kind's too is of that
    // kind, a transition form among them, which a margin reads.
    let mut related: HashMap<usize, Vec<Form>> = HashMap::new();
    for place in places.iter().filter(|place| place.root.is_some()) {
        for arm in place
            .holder
            .map_or(remaining, |holder| holders[holder].remaining.as_slice())
        {
            let of_input = &*related
                .entry(*arm)
                .or_insert_with(|| relating(&inputs.facts[*arm]));
            let held = place
                .holder
                .map_or_else(Vec::new, |holder| relating(&holding[holder][*arm]));
            for terms in of_input.iter().chain(&held) {
                let forms = [
                    parts::fork_form(state, place, *arm, terms, at_fork),
                    parts::pair_form(state, places, place, *arm, terms, at_fork),
                ];
                for form in forms.into_iter().flatten() {
                    push_held(place.holder, form, Vec::new(), false, Kind::Relative, None);
                }
            }
        }
    }
    out
}

/// The terms of each comparison `facts` state between two or more values: a
/// comparison of one value with a constant gives no relative or pair form.
fn relating<'x>(facts: impl IntoIterator<Item = &'x Fact>) -> Vec<Form> {
    let terms = facts.into_iter().flat_map(stated).map(|(terms, _)| terms);
    terms.filter(|terms| terms.len() > 1).collect()
}

/// The terms of values as affine expressions over values that exist at one
/// join's fork, each value's computed once.
struct Affine<'a> {
    at_fork: &'a AtFork,
    known: HashMap<ValueId, Option<Rc<Terms>>>,
    /// The terms of a value opened down to one x0, by both.
    opened: HashMap<(ValueId, ValueId), Option<Rc<Terms>>>,
}

#[cfg(test)]
thread_local! {
    /// How many times a value's terms were computed on this thread.
    pub(crate) static AFFINE_COMPUTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The terms of a sum, its constant left out.
type Terms = Vec<(ValueId, Num)>;

impl<'a> Affine<'a> {
    fn new(at_fork: &'a AtFork) -> Self {
        Self {
            at_fork,
            known: HashMap::new(),
            opened: HashMap::new(),
        }
    }

    /// The terms of `value` where they name `x0`, `None` where none do. A sum
    /// that is itself a value at the fork, as one an earlier branch computed
    /// too, is opened where its own name hides `x0`.
    fn naming(&mut self, state: &State<'_>, value: ValueId, x0: ValueId) -> Option<Rc<Terms>> {
        let names = |terms: &Rc<Terms>| {
            terms
                .iter()
                .any(|(value, coefficient)| *value == x0 && !coefficient.is_zero())
        };
        let terms = self.terms(state, value)?;
        if names(&terms) {
            return Some(terms);
        }
        self.open(state, value, x0).filter(names)
    }

    /// The terms of `value` with each sum opened whose operands exist at the
    /// fork, `x0` alone left as it is.
    fn open(&mut self, state: &State<'_>, value: ValueId, x0: ValueId) -> Option<Rc<Terms>> {
        if value == x0 {
            return Some(Rc::new(vec![(x0, Num::ONE)]));
        }
        if let Some(known) = self.opened.get(&(value, x0)) {
            return known.clone();
        }
        #[cfg(test)]
        AFFINE_COMPUTED.with(|computed| computed.set(computed.get() + 1));
        let summed = Self::summed(state, value).and_then(|operands| {
            let mut out = Vec::new();
            for (operand, coefficient) in operands {
                let inner = self.open(state, operand, x0)?;
                out.extend(
                    inner
                        .iter()
                        .map(|(value, inner)| (*value, inner.times(&coefficient))),
                );
            }
            Some(Rc::new(merged(out)))
        });
        let terms = summed.or_else(|| self.terms(state, value));
        self.opened.insert((value, x0), terms.clone());
        terms
    }

    /// The operands of a sum, or of an exact `+` or `-` row, with their
    /// coefficients.
    fn summed(state: &State<'_>, value: ValueId) -> Option<Terms> {
        match state.node(value) {
            Node::Sum { terms, .. } => Some(terms.clone()),
            Node::Operation { row, operands } => {
                let Some(IrOperation::Integer { operation, .. }) = state.operation_row(*row) else {
                    return None;
                };
                let sign = match operation {
                    IrIntegerOperation::AddExact => Num::ONE,
                    IrIntegerOperation::SubtractExact => Num::from(-1),
                    _ => return None,
                };
                let [left, right] = operands.as_slice() else {
                    return None;
                };
                Some(vec![(*left, Num::ONE), (*right, sign)])
            }
            _ => None,
        }
    }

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
            Node::Constant(_) | Node::Identity { .. } => return Some(Rc::default()),
            Node::Operation { row, operands }
                if operands.is_empty()
                    && matches!(state.operation_row(*row), Some(IrOperation::Constant(_))) =>
            {
                return Some(Rc::default());
            }
            _ => {}
        }
        if self.at_fork.has(state, value) {
            return Some(Rc::new(vec![(value, Num::ONE)]));
        }
        let mut out = Vec::new();
        for (operand, coefficient) in Self::summed(state, value)? {
            let inner = self.terms(state, operand)?;
            out.extend(
                inner
                    .iter()
                    .map(|(value, inner)| (*value, inner.times(&coefficient))),
            );
        }
        Some(Rc::new(merged(out)))
    }
}

/// A value every point has: a literal, a constant, a const generic, a
/// named constant or an entry value.
fn exists_everywhere(state: &State<'_>, value: ValueId) -> bool {
    match state.node(value) {
        Node::Constant(_)
        | Node::ConstGeneric(_)
        | Node::Identity { .. }
        | Node::DerivedConst(_)
        | Node::NamedConst(_)
        | Node::Entry { .. } => true,
        Node::Product(factors) => factors
            .iter()
            .all(|factor| exists_everywhere(state, *factor)),
        Node::Operation { row, operands } => {
            operands.is_empty()
                && matches!(state.operation_row(*row), Some(IrOperation::Constant(_)))
        }
        _ => false,
    }
}

/// The comparisons other than disequalities that `relation` states, or that
/// it denies where `holds` is false [STATE-4], each `terms + constant <= 0`
/// as its terms and constant: a bound once, an equality as its two
/// directions. A conjunction states what a member states, a disjunction
/// denies what a member denies, and a negation exchanges the two.
fn comparisons(
    relation: &Relation<ValueId>,
    holds: bool,
    out: &mut Vec<(Vec<(ValueId, Num)>, Num)>,
) {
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
        Fact::Relation(relation) | Fact::Bound { relation } | Fact::Measured { relation } => {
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
fn kept(inputs: &[FactChain], bound: &Fact) -> bool {
    let Fact::Bound { relation } = bound else {
        return false;
    };
    let stating = [
        bound,
        &Fact::Relation(relation.clone()),
        &Fact::Measured {
            relation: relation.clone(),
        },
    ];
    !inputs.is_empty()
        && stating
            .iter()
            .any(|fact| inputs.iter().all(|facts| facts.contains(fact)))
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

/// Which of an input's literals name each atom, read as the input's literals
/// grow.
#[derive(Default)]
struct Naming {
    seen: usize,
    literals: HashMap<AtomId, Vec<usize>>,
}

impl Naming {
    /// The literals connected to the form, `holding` among the given ones, and
    /// `own` where there is one: each naming an atom of it, or an atom a
    /// connected literal names, a read's subscripts included. A literal that
    /// does not reach, a join's bound or a type range, is connected where it
    /// names a reached atom and reaches no further [STATE-4].
    fn connected(
        &mut self,
        given: &[Given],
        holding: &[Given],
        own: Option<&Literal>,
        atoms: &[AtomKind],
        form: &Lin,
    ) -> Vec<Unit> {
        for (index, given) in given.iter().enumerate().skip(self.seen) {
            for atom in given.literal.atoms() {
                self.literals.entry(atom).or_default().push(index);
            }
        }
        self.seen = given.len();
        let beside = holding
            .iter()
            .map(|given| (&given.literal, given.reaches))
            .chain(own.map(|own| (own, true)))
            .collect::<Vec<_>>();
        let mut reached: HashSet<AtomId> = HashSet::new();
        let mut taken: BTreeSet<usize> = BTreeSet::new();
        let mut taken_beside = vec![false; beside.len()];
        let mut pending = form.atoms().collect::<Vec<_>>();
        while let Some(atom) = pending.pop() {
            if !reached.insert(atom) {
                continue;
            }
            if let Some(AtomKind::Read { subscripts, .. }) = atoms.get(atom as usize) {
                pending.extend(subscripts.iter().flat_map(Lin::atoms));
            }
            for index in self.literals.get(&atom).into_iter().flatten() {
                if taken.insert(*index) && given[*index].reaches {
                    pending.extend(given[*index].literal.atoms());
                }
            }
            for ((literal, reaches), taken) in beside.iter().zip(&mut taken_beside) {
                if !*taken && literal.atoms().any(|named| named == atom) {
                    *taken = true;
                    if *reaches {
                        pending.extend(literal.atoms());
                    }
                }
            }
        }
        let beside = beside
            .iter()
            .zip(taken_beside)
            .filter(|(_, taken)| *taken)
            .map(|((literal, _), _)| *literal);
        taken
            .into_iter()
            .map(|index| &given[index].literal)
            .chain(beside)
            .map(|literal| Unit::given(literal.clone()))
            .collect()
    }
}

/// The fact a bound `form <= c` records: a relation where c is below what
/// the type ranges of the form's values give it; a truth value's, the
/// selection of the variant it pins, where it pins one. A bound of a part in
/// a payload is under its holder's variant.
fn record(state: &State<'_>, bounded: &Bounded, candidate: &Candidate, c: &Num) -> Option<Fact> {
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
    recorded(state, &bounded.places, candidate, c)?;
    let mut sum = Sum::constant(Num::ZERO);
    for (value, coefficient) in &candidate.form {
        sum.add_term(*value, coefficient);
    }
    let relation = relation::compare(&sum, Written::LessEqual, &Sum::constant(c.clone()));
    let bound = Fact::Bound { relation };
    Some(match candidate.holder {
        Some(holder) => bounded.holders[holder].guard(bound),
        None => bound,
    })
}
