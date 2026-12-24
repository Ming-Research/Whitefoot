//! The basis [DER-3], which judges a branch condition decided [OP-5] and a
//! certificate redundant [PRF-1].
//!
//! The basis decides a relation when the theory step finds its negation
//! contradictory with the facts that hold at the point with no case and the
//! type ranges of the values they name, when one of those facts states it,
//! or when its members decide it: each member of a conjunction, one of a
//! disjunction, a negated combination being the combination of its members'
//! negations. An exclusive disjunction is neither, so no member decides it.
//!
//! What is asked is written over [`Term`]s, one for each relation or truth
//! asked of, however many combinations share it, and each is judged once.
//! One problem holds the facts and every member's negation, so a combination
//! of `n` members asks the theory step at most `n` questions of it, and no
//! case is ever split.

use std::collections::{HashMap, HashSet};

use super::super::number::Num;
use super::super::relation::{Atom, CompareAtom, CompareOp, DomainAtom, Relation, Sum, Written, compare};
use super::super::state::facts::{Fact, Selected};
use super::super::state::values::{Node, Step, ValueId};
use super::super::state::{Point, State, StateFailure, truth_tag};
use super::super::truth::{self, Stated};
use super::literal::Literal;
use super::problem::{AtomKey, Former, constant_of};
use super::search::Problem;
use super::theory::{Tags, Theory, TheoryWork, Unit};
use crate::ir::IrBooleanOperation;
use crate::semantic::model::CheckedType;

/// What the basis is asked to decide.
#[derive(Clone, Copy)]
pub(crate) enum Asked<'a> {
    Relation(&'a Relation<ValueId>),
    /// That a `Bool` value is this truth.
    Truth(ValueId, bool),
}

/// The value of a domain atom over constant operands [OP-17] where the facts
/// numbered hold no more, with the facts that give it; `None` where it has
/// none.
pub(crate) type Constants<'f> = dyn FnMut(&mut State<'_>, &Tags, &DomainAtom<ValueId>) -> Result<Option<(bool, Tags)>, StateFailure> + 'f;

/// A relation's place among the terms; its members' come before it.
pub(crate) type TermId = usize;

/// A relation with every negation read down to its atoms.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Term {
    /// An atom, or a relation that always or never holds.
    Atom(Relation<ValueId>),
    Every(Vec<TermId>),
    Any(Vec<TermId>),
    /// Exactly one of the two holds.
    Differ([TermId; 2]),
}

#[derive(Default)]
struct Terms {
    terms: Vec<Term>,
    /// What holds where an atom does not.
    denials: HashMap<TermId, Relation<ValueId>>,
    ids: HashMap<Term, TermId>,
    /// `None` for a value whose parts are not listed.
    truths: HashMap<(ValueId, bool), Option<TermId>>,
}

impl Terms {
    fn id(&mut self, term: Term) -> TermId {
        if let Some(&id) = self.ids.get(&term) {
            return id;
        }
        let id = self.terms.len();
        self.terms.push(term.clone());
        self.ids.insert(term, id);
        id
    }

    fn atom(&mut self, relation: Relation<ValueId>, denial: Relation<ValueId>) -> TermId {
        let id = self.id(Term::Atom(relation));
        self.denials.entry(id).or_insert(denial);
        id
    }

    /// The conjunction of `members` where `every`, and else their
    /// disjunction; one member is itself.
    fn combination(&mut self, every: bool, members: Vec<TermId>) -> TermId {
        match members.as_slice() {
            [one] => *one,
            _ if every => self.id(Term::Every(members)),
            _ => self.id(Term::Any(members)),
        }
    }

    /// `relation`, or its negation where not `positive`.
    fn relation(
        &mut self,
        state: &mut State<'_>,
        relation: &Relation<ValueId>,
        positive: bool,
    ) -> Result<TermId, StateFailure> {
        Ok(match relation {
            Relation::True | Relation::False => self.constant(matches!(relation, Relation::True) == positive),
            Relation::Not(inner) => self.relation(state, inner, !positive)?,
            Relation::And(parts) | Relation::Or(parts) => {
                let every = matches!(relation, Relation::And(_)) == positive;
                let members = parts.iter().map(|part| self.relation(state, part, positive)).collect::<Result<_, _>>()?;
                self.combination(every, members)
            }
            Relation::Differ(both) => {
                let [left, right] = both.as_ref();
                let left = self.relation(state, left, positive)?;
                let right = self.relation(state, right, true)?;
                self.id(Term::Differ([left, right]))
            }
            Relation::Atom(Atom::Compare(atom)) => {
                if let Some((tag, number, op)) = lone_tag(state, atom) {
                    return self.tag(state, tag, number, (op == CompareOp::Eq) == positive);
                }
                let (holds, fails) = match atom.op() {
                    CompareOp::Le => (Written::LessEqual, Written::Greater),
                    CompareOp::Eq => (Written::Equal, Written::NotEqual),
                    CompareOp::Ne => (Written::NotEqual, Written::Equal),
                };
                let sum = over_values(state, atom.terms(), atom.constant());
                let of = |written| compare(&sum, written, &Sum::constant(Num::ZERO));
                if positive { self.atom(of(holds), of(fails)) } else { self.atom(of(fails), of(holds)) }
            }
            Relation::Atom(Atom::Domain(atom)) => {
                let operands = atom
                    .operands
                    .iter()
                    .map(|operand| over_values(state, &operand.terms, &operand.constant).linear())
                    .collect::<Vec<_>>();
                let of = |positive| Relation::Atom(Atom::Domain(DomainAtom { positive, operands: operands.clone(), ..atom.clone() }));
                self.atom(of(atom.positive == positive), of(atom.positive != positive))
            }
        })
    }

    /// That `tag`, the variant number of a value of a type with two variants,
    /// is `number`, or where not `holds` the other one. A computed `Bool` is
    /// named by what it states.
    fn tag(&mut self, state: &mut State<'_>, tag: ValueId, number: u32, holds: bool) -> Result<TermId, StateFailure> {
        let number = if holds { number } else { 1 - number };
        if let Some(value) = computed(state, tag)?
            && let Some(id) = self.truth(state, value, number == truth_tag(true))?
        {
            return Ok(id);
        }
        let tag = Sum::term(tag);
        let is = |number: u32| compare(&tag, Written::Equal, &Sum::constant(Num::from(i128::from(number))));
        Ok(self.atom(is(number), is(1 - number)))
    }

    fn constant(&mut self, holds: bool) -> TermId {
        if holds {
            self.atom(Relation::True, Relation::False)
        } else {
            self.atom(Relation::False, Relation::True)
        }
    }

    /// What the `Bool` value `value` states where it is `holds` [STATE-2].
    fn truth(&mut self, state: &mut State<'_>, value: ValueId, holds: bool) -> Result<Option<TermId>, StateFailure> {
        if let Some(&known) = self.truths.get(&(value, holds)) {
            return Ok(known);
        }
        let stated = truth::stated(state, value)?;
        let id = match stated.as_ref() {
            Stated::Unlisted => None,
            Stated::Row { operation, operands } => match (operation, operands.as_slice()) {
                (IrBooleanOperation::Not, [inner]) => self.truth(state, *inner, !holds)?,
                (IrBooleanOperation::And | IrBooleanOperation::Or, [left, right]) => {
                    let left = self.truth(state, *left, holds)?;
                    let right = self.truth(state, *right, holds)?;
                    let every = matches!(operation, IrBooleanOperation::And) == holds;
                    left.zip(right).map(|(left, right)| self.combination(every, vec![left, right]))
                }
                (IrBooleanOperation::ExclusiveOr, [left, right]) => {
                    let left = self.truth(state, *left, holds)?;
                    let right = self.truth(state, *right, true)?;
                    left.zip(right).map(|(left, right)| self.id(Term::Differ([left, right])))
                }
                _ => return Err(StateFailure(format!("the truth row {operation:?} has {} operands", operands.len()))),
            },
            Stated::Parts { parts, agrees } => {
                // A part of a payload is stated where its guards hold, so it
                // agrees where one of them fails or it holds.
                let agree = holds == *agrees;
                let mut members = Vec::with_capacity(parts.len());
                for part in parts {
                    let mut ways = Vec::with_capacity(part.guards.len() + 1);
                    for guard in &part.guards {
                        ways.push(self.relation(state, guard, !agree)?);
                    }
                    ways.push(self.relation(state, &part.relation, agree)?);
                    members.push(self.combination(!agree, ways));
                }
                Some(self.combination(agree, members))
            }
            Stated::Nothing => {
                let tag = state.tag(value)?;
                Some(self.tag(state, tag, truth_tag(holds), true)?)
            }
        };
        self.truths.insert((value, holds), id);
        Ok(id)
    }

    /// The relation `fact` states under no condition; `None` where it states
    /// an atom of no computed value, which the theory step reads, or holds
    /// under one.
    fn stated(&mut self, state: &mut State<'_>, fact: &Fact) -> Result<Option<TermId>, StateFailure> {
        match fact {
            Fact::Relation(relation @ (Relation::Not(_) | Relation::And(_) | Relation::Or(_) | Relation::Differ(_))) => {
                self.relation(state, relation, true).map(Some)
            }
            Fact::Relation(relation @ Relation::Atom(Atom::Compare(atom))) => match lone_tag(state, atom) {
                Some((tag, ..)) if computed(state, tag)?.is_some() => self.relation(state, relation, true).map(Some),
                _ => Ok(None),
            },
            Fact::Selection { value, selected: Selected::Tag(tag) } => {
                let Some(holds) = [true, false].into_iter().find(|holds| truth_tag(*holds) == *tag) else {
                    return Ok(None);
                };
                // Only a `Bool` states a combination.
                match truth::stated(state, *value)?.as_ref() {
                    Stated::Row { .. } | Stated::Parts { .. } => self.truth(state, *value, holds),
                    Stated::Unlisted | Stated::Nothing => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }
}

/// `constant` and the `terms`, a literal among the values being its number
/// and a sum its terms [REL-2], as [`Former::lin`] reads them, so that a
/// relation a contract states and the same one a body states are one term.
fn over_values(state: &State<'_>, terms: &[(ValueId, Num)], constant: &Num) -> Sum<ValueId> {
    let mut sum = Sum::constant(constant.clone());
    for (value, coefficient) in terms {
        if let Some(number) = constant_of(state, AtomKey::Value(*value)) {
            sum.add_scaled(&Sum::constant(number), coefficient);
        } else if let Node::Sum { terms, constant } = state.node(*value) {
            sum.add_scaled(&over_values(state, terms, constant), coefficient);
        } else {
            sum.add_term(*value, coefficient);
        }
    }
    sum
}

/// The variant number `atom` compares alone with one of the two of its type,
/// with that number, and whether it equals it or differs.
fn lone_tag(state: &State<'_>, atom: &CompareAtom<ValueId>) -> Option<(ValueId, u32, CompareOp)> {
    let sum = over_values(state, atom.terms(), atom.constant());
    let (terms, constant) = sum.parts();
    let mut terms = terms.into_iter();
    let (Some((tag, coefficient)), None) = (terms.next(), terms.next()) else {
        return None;
    };
    let number = if *coefficient == Num::ONE { constant.neg() } else { constant.clone() };
    let number = u32::try_from(number.small()?).ok().filter(|number| *number < 2)?;
    let unit = *coefficient == Num::ONE || *coefficient == Num::from(-1);
    (unit && atom.op() != CompareOp::Le && state.tags_two(*tag)).then_some((*tag, number, atom.op()))
}

/// The `Bool` whose variant number is `tag`, where rows compute it from what
/// it states [STATE-2].
fn computed(state: &mut State<'_>, tag: ValueId) -> Result<Option<ValueId>, StateFailure> {
    let Node::Sub { value, path } = state.node(tag) else {
        return Ok(None);
    };
    let value = *value;
    if path.as_slice() != [Step::Tag] || state.type_of(value) != Some(CheckedType::Bool) {
        return Ok(None);
    }
    Ok(match truth::stated(state, value)?.as_ref() {
        Stated::Row { .. } | Stated::Parts { .. } => Some(value),
        Stated::Unlisted | Stated::Nothing => None,
    })
}

/// The basis at a point, over what it is asked there. Each decision carries
/// the facts it rests on, by their numbers among the facts at the point, so
/// that leaving one out judges again only what rests on it.
pub(crate) struct Basis {
    terms: Terms,
    /// The facts that state each term under no condition, a conjunction's
    /// members included.
    stated: HashMap<TermId, Vec<usize>>,
    /// The domain atoms asked of that hold over constant operands [OP-17].
    constants: HashMap<TermId, Tags>,
    problem: Problem,
    /// The facts with no case, each with its number, and the type ranges.
    given: Vec<(Option<usize>, Unit)>,
    /// The negation of each atom asked of.
    denied: HashMap<TermId, Vec<Literal>>,
    /// What each term judged rests on, `None` where it is not decided.
    answers: HashMap<TermId, Option<Tags>>,
    /// The disjunctions whose negation the theory step found no contradiction
    /// with; with fewer facts it finds none either.
    open: HashSet<TermId>,
    contradictory: Option<Option<Tags>>,
    /// The facts left out.
    out: Tags,
    pub(crate) work: TheoryWork,
}

impl Basis {
    /// The basis at `point`, `facts` holding there, for `asked`, each with
    /// its term; `None` where a value's parts are not listed, a compiler
    /// limit.
    pub(crate) fn new(
        state: &mut State<'_>,
        point: Point,
        facts: &[Fact],
        asked: &[Asked<'_>],
        constants: &mut Constants<'_>,
    ) -> Result<Option<(Self, Vec<TermId>)>, StateFailure> {
        let mut terms = Terms::default();
        let mut ids = Vec::with_capacity(asked.len());
        for asked in asked {
            let id = match asked {
                Asked::Relation(relation) => Some(terms.relation(state, relation, true)?),
                Asked::Truth(value, holds) => terms.truth(state, *value, *holds)?,
            };
            let Some(id) = id else {
                return Ok(None);
            };
            ids.push(id);
        }
        let mut holding = HashMap::new();
        for (id, term) in terms.terms.iter().enumerate() {
            if let Some(rests) = constant(state, constants, &Tags::default(), term)? {
                holding.insert(id, rests);
            }
        }
        let mut former = Former::new(state, point);
        let mut owners = Vec::new();
        for (number, fact) in facts.iter().enumerate() {
            former.fact(fact)?;
            owners.resize(former.problem.given.len(), Some(number));
        }
        let mut denied = HashMap::new();
        for id in 0..terms.terms.len() {
            if let Some(denial) = terms.denials.get(&id) {
                denied.insert(id, former.stated_by(denial)?);
            }
        }
        former.ranges()?;
        let problem = former.problem;
        owners.resize(problem.given.len(), None);
        let given = owners
            .into_iter()
            .zip(&problem.given)
            .map(|(owner, given)| {
                let tags = owner.map(Tags::single).unwrap_or_default();
                (owner, Unit { literal: given.literal.clone(), tags })
            })
            .collect();
        let mut stated: HashMap<TermId, Vec<usize>> = HashMap::new();
        for (number, fact) in facts.iter().enumerate() {
            let mut pending = Vec::from_iter(terms.stated(state, fact)?);
            while let Some(id) = pending.pop() {
                let by = stated.entry(id).or_default();
                if by.last() == Some(&number) {
                    continue;
                }
                by.push(number);
                if let Term::Every(members) = &terms.terms[id] {
                    pending.extend(members);
                }
            }
        }
        let basis = Self {
            terms,
            stated,
            constants: holding,
            problem,
            given,
            denied,
            answers: HashMap::new(),
            open: HashSet::new(),
            contradictory: None,
            out: Tags::default(),
            work: TheoryWork::default(),
        };
        Ok(Some((basis, ids)))
    }

    /// Whether the basis finds the facts contradictory.
    pub(crate) fn contradictory(&mut self) -> bool {
        self.contradiction().is_some()
    }

    /// Whether the basis decides `id`.
    pub(crate) fn decides(&mut self, id: TermId) -> bool {
        self.decided(id, false).is_some()
    }

    /// The numbers of the facts by which the basis decides `id`, none of
    /// which it decides that without, the others holding: each fact in turn
    /// is left out where `id` stays decided. `count` is how many facts there
    /// are.
    pub(crate) fn deciding(
        &mut self,
        state: &mut State<'_>,
        constants: &mut Constants<'_>,
        id: TermId,
        count: usize,
    ) -> Result<Vec<usize>, StateFailure> {
        let mut needed = Vec::new();
        for fact in 0..count {
            let Some(rests) = self.decided(id, false) else {
                return Ok(Vec::new());
            };
            let before = rests.contains(fact).then(|| {
                (self.answers.clone(), self.open.clone(), self.constants.clone(), self.contradictory.clone(), self.out.clone())
            });
            self.leave_out(state, constants, fact)?;
            if let Some((answers, open, holding, contradictory, out)) = before
                && self.decided(id, false).is_none()
            {
                needed.push(fact);
                (self.answers, self.open, self.constants, self.contradictory, self.out) = (answers, open, holding, contradictory, out);
            }
        }
        Ok(needed)
    }

    /// Leaves `fact` out. What does not rest on it stays decided, and what
    /// is not decided with it is not decided without it.
    fn leave_out(&mut self, state: &mut State<'_>, constants: &mut Constants<'_>, fact: usize) -> Result<(), StateFailure> {
        self.out.insert(fact);
        let rests = |tags: &Option<Tags>| tags.as_ref().is_some_and(|tags| tags.contains(fact));
        self.answers.retain(|_, answer| !rests(answer));
        if self.contradictory.as_ref().is_some_and(rests) {
            self.contradictory = None;
        }
        let again = self.constants.iter().filter(|(_, tags)| tags.contains(fact)).map(|(id, _)| *id).collect::<Vec<_>>();
        for id in again {
            match constant(state, constants, &self.out, &self.terms.terms[id])? {
                Some(rests) => self.constants.insert(id, rests),
                None => self.constants.remove(&id),
            };
        }
        Ok(())
    }

    fn contradiction(&mut self) -> Option<Tags> {
        if let Some(known) = &self.contradictory {
            return known.clone();
        }
        let found = self.theory(&[]);
        self.contradictory = Some(found.clone());
        found
    }

    /// What the decision of `id` rests on. Where `covered`, the theory step
    /// found no contradiction with the negation of `id` and more, so it finds
    /// none with that negation alone.
    fn decided(&mut self, id: TermId, covered: bool) -> Option<Tags> {
        if let Some(known) = self.answers.get(&id) {
            return known.clone();
        }
        let stated = self.stated.get(&id).and_then(|by| by.iter().find(|fact| !self.out.contains(**fact)));
        let decided = match (stated, self.constants.get(&id)) {
            (Some(fact), _) => Some(Tags::single(*fact)),
            (None, Some(rests)) => Some(rests.clone()),
            (None, None) => self.asked(id, covered),
        };
        self.answers.insert(id, decided.clone());
        decided
    }

    fn asked(&mut self, id: TermId, covered: bool) -> Option<Tags> {
        match self.terms.terms[id].clone() {
            Term::Every(members) => {
                let mut rests = Tags::default();
                for member in members {
                    rests.union(&self.decided(member, false)?);
                }
                Some(rests)
            }
            Term::Any(members) => {
                if !covered && !self.open.contains(&id) {
                    let refuted = self.refuted(id);
                    if refuted.is_some() {
                        return refuted;
                    }
                }
                self.open.insert(id);
                members.into_iter().find_map(|member| self.decided(member, true))
            }
            Term::Atom(_) if covered => None,
            Term::Atom(_) => self.refuted(id),
            Term::Differ(_) => self.contradiction(),
        }
    }

    /// What the theory step rests on where it finds the negation of an atom
    /// or a disjunction contradictory: the literals that hold wherever it
    /// does not, a member that fails in one of several ways giving none.
    fn refuted(&mut self, id: TermId) -> Option<Tags> {
        let mut literals = Vec::new();
        let mut seen = HashSet::new();
        let mut pending = vec![id];
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            match &self.terms.terms[at] {
                Term::Atom(_) => literals.extend(self.denied.get(&at).into_iter().flatten().cloned()),
                Term::Any(members) => pending.extend(members.iter().rev()),
                Term::Every(_) | Term::Differ(_) => {}
            }
        }
        if literals.is_empty() { self.contradiction() } else { self.theory(&literals) }
    }

    fn theory(&mut self, denied: &[Literal]) -> Option<Tags> {
        let mut set = self
            .given
            .iter()
            .filter(|(owner, _)| owner.is_none_or(|fact| !self.out.contains(fact)))
            .map(|(_, unit)| unit.clone())
            .collect::<Vec<_>>();
        set.extend(denied.iter().cloned().map(Unit::given));
        let theory = Theory {
            atoms: &self.problem.atoms,
        };
        theory.contradiction(&set, &mut self.work)
    }
}

/// What `term` rests on where it is a domain atom that holds over constant
/// operands [OP-17], the facts `out` holding no more.
fn constant(
    state: &mut State<'_>,
    constants: &mut Constants<'_>,
    out: &Tags,
    term: &Term,
) -> Result<Option<Tags>, StateFailure> {
    let Term::Atom(Relation::Atom(Atom::Domain(atom))) = term else {
        return Ok(None);
    };
    Ok(constants(state, out, atom)?.filter(|(holds, _)| *holds == atom.positive).map(|(_, rests)| rests))
}
