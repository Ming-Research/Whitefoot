//! The basis [DER-3], which judges a branch condition decided [OP-5] and a
//! certificate redundant [PRF-1].
//!
//! The basis decides a relation when the theory step finds each way its
//! negation holds contradictory with the facts that hold at the point with
//! no case and the type ranges of the values they name, when one of those
//! facts states it, or when its members decide it: each member of a
//! conjunction, one of a disjunction, a negated combination being the
//! combination of its members' negations. An exclusive disjunction is
//! neither, so no member decides it. The theory step reads a combination
//! nested in another as the variant of its truth value [DER-1], and nothing
//! of its members.
//!
//! What is asked is written over [`Term`]s, one for each relation or truth
//! asked of, however many combinations share it, and each is judged once.
//! One problem holds the facts and every member's negation, so a combination
//! of `n` members asks the theory step at most three questions for each, and
//! no case is ever tried.

use std::collections::{HashMap, HashSet};

use super::super::number::Num;
use super::super::relation::{
    Atom, CompareAtom, CompareOp, DomainAtom, Relation, Sum, Written, compare,
};
use super::super::state::facts::{Fact, Selected};
use super::super::state::values::{Node, Step, ValueId};
use super::super::state::{Point, State, StateFailure, truth_tag};
use super::super::truth::{self, Stated};
use super::literal::Literal;
use super::problem::{AtomKey, Former, constant_of, ways_of};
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
pub(crate) type Constants<'f> = dyn FnMut(&mut State<'_>, &Tags, &DomainAtom<ValueId>) -> Result<Option<(bool, Tags)>, StateFailure>
    + 'f;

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
    Xor([TermId; 2]),
}

#[derive(Default)]
struct Terms {
    terms: Vec<Term>,
    /// What holds where an atom does not.
    denials: HashMap<TermId, Relation<ValueId>>,
    ids: HashMap<Term, TermId>,
    /// What each `Bool` value asked of states, by the truth asked.
    truths: HashMap<(ValueId, bool), TermId>,
    /// Literals that hold where a term does not, besides its members': the
    /// variant of an exclusive or's truth value, and of a computed `Bool`
    /// that the facts name.
    variants: HashMap<TermId, Vec<Literal>>,
    /// The variant of the truth value a conjunction or a disjunction is as a
    /// member of the other, or as a side of an exclusive or, where it does
    /// not hold.
    nested: HashMap<TermId, Vec<Literal>>,
    /// Whether the terms formed are the facts', of which nothing is asked.
    of_facts: bool,
}

/// Where in a relation a part of it stands.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Within {
    /// It is the whole.
    Nothing,
    Every,
    Any,
    Xor,
}

impl Terms {
    /// The place of `term`, a combination being one whatever the order of its
    /// members [DER-1].
    fn id(&mut self, term: Term) -> TermId {
        let mut key = term.clone();
        if let Term::Every(members) | Term::Any(members) = &mut key {
            members.sort_unstable();
            members.dedup();
        }
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let id = self.terms.len();
        self.terms.push(term);
        self.ids.insert(key, id);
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

    /// Adds what `literal` gives of `id` among `to`, once.
    fn add(to: &mut HashMap<TermId, Vec<Literal>>, id: TermId, literal: Literal) {
        let literals = to.entry(id).or_default();
        if !literals.contains(&literal) {
            literals.push(literal);
        }
    }

    /// `relation`, or its negation where not `positive`, standing in
    /// `within`.
    fn relation(
        &mut self,
        former: &mut Former<'_, '_>,
        relation: &Relation<ValueId>,
        positive: bool,
        within: Within,
    ) -> Result<TermId, StateFailure> {
        Ok(match relation {
            Relation::True | Relation::False => {
                self.constant(matches!(relation, Relation::True) == positive)
            }
            Relation::Not(inner) => self.relation(former, inner, !positive, within)?,
            Relation::And(parts) | Relation::Or(parts) => {
                if let [only] = parts.as_slice() {
                    return self.relation(former, only, positive, within);
                }
                let every = matches!(relation, Relation::And(_)) == positive;
                let kind = if every { Within::Every } else { Within::Any };
                let mut members = Vec::with_capacity(parts.len());
                for part in parts {
                    members.push(self.relation(former, part, positive, kind)?);
                }
                let id = self.combination(every, members);
                if !self.of_facts && within != Within::Nothing && within != kind {
                    Self::add(&mut self.nested, id, former.member(relation, !positive)?);
                }
                id
            }
            Relation::Xor(sides) => {
                let left = self.relation(former, &sides[0], positive, Within::Xor)?;
                let right = self.relation(former, &sides[1], true, Within::Xor)?;
                let id = self.id(Term::Xor([left, right]));
                if !self.of_facts {
                    Self::add(&mut self.variants, id, former.member(relation, !positive)?);
                }
                id
            }
            Relation::Atom(Atom::Compare(atom)) => {
                if let Some((tag, number, op)) = lone_tag(former.state, atom) {
                    return self.tag(former, tag, number, (op == CompareOp::Eq) == positive);
                }
                let (holds, fails) = match atom.op() {
                    CompareOp::Le => (Written::LessEqual, Written::Greater),
                    CompareOp::Eq => (Written::Equal, Written::NotEqual),
                    CompareOp::Ne => (Written::NotEqual, Written::Equal),
                };
                let sum = over_values(former.state, atom.terms(), atom.constant());
                let of = |written| compare(&sum, written, &Sum::constant(Num::ZERO));
                if positive {
                    self.atom(of(holds), of(fails))
                } else {
                    self.atom(of(fails), of(holds))
                }
            }
            Relation::Atom(Atom::Domain(atom)) => {
                let operands = atom
                    .operands
                    .iter()
                    .map(|operand| {
                        over_values(former.state, &operand.terms, &operand.constant).linear()
                    })
                    .collect::<Vec<_>>();
                let of = |positive| {
                    Relation::Atom(Atom::Domain(DomainAtom {
                        positive,
                        operands: operands.clone(),
                        ..atom.clone()
                    }))
                };
                self.atom(of(atom.positive == positive), of(atom.positive != positive))
            }
            Relation::Atom(Atom::Whole(_)) => {
                let holds = relation.map_keys(&mut |value| {
                    over_values(former.state, &[(*value, Num::ONE)], &Num::ZERO).linear()
                });
                let fails = holds.denied();
                if positive {
                    self.atom(holds, fails)
                } else {
                    self.atom(fails, holds)
                }
            }
        })
    }

    /// That `tag`, the variant number of a value of a type with two variants,
    /// is `number`, or where not `holds` the other one. A computed `Bool` is
    /// named by what it states.
    fn tag(
        &mut self,
        former: &mut Former<'_, '_>,
        tag: ValueId,
        number: u32,
        holds: bool,
    ) -> Result<TermId, StateFailure> {
        let number = if holds { number } else { 1 - number };
        if let Some(value) = computed(former.state, tag)? {
            return self.truth(former, value, number == truth_tag(true));
        }
        Ok(self.atom(is_variant(tag, number), is_variant(tag, 1 - number)))
    }

    fn constant(&mut self, holds: bool) -> TermId {
        if holds {
            self.atom(Relation::True, Relation::False)
        } else {
            self.atom(Relation::False, Relation::True)
        }
    }

    /// What the `Bool` value `value` states where it is `holds` [STATE-2].
    fn truth(
        &mut self,
        former: &mut Former<'_, '_>,
        value: ValueId,
        holds: bool,
    ) -> Result<TermId, StateFailure> {
        if let Some(&known) = self.truths.get(&(value, holds)) {
            return Ok(known);
        }
        let stated = truth::stated(former.state, value)?;
        let id = match stated.as_ref() {
            Stated::Row {
                operation,
                operands,
            } => match (operation, operands.as_slice()) {
                (IrBooleanOperation::Not, [inner]) => self.truth(former, *inner, !holds)?,
                (IrBooleanOperation::And | IrBooleanOperation::Or, [left, right]) => {
                    let left = self.truth(former, *left, holds)?;
                    let right = self.truth(former, *right, holds)?;
                    let every = matches!(operation, IrBooleanOperation::And) == holds;
                    self.combination(every, vec![left, right])
                }
                (IrBooleanOperation::ExclusiveOr, [left, right]) => {
                    let left = self.truth(former, *left, holds)?;
                    let right = self.truth(former, *right, true)?;
                    self.id(Term::Xor([left, right]))
                }
                _ => {
                    return Err(StateFailure(format!(
                        "the truth row {operation:?} has {} operands",
                        operands.len()
                    )));
                }
            },
            Stated::Parts { parts, agrees } => {
                // A part of a payload is stated where its guards hold, so it
                // agrees where one of them fails or it holds.
                let agree = holds == *agrees;
                let mut members = Vec::with_capacity(parts.len());
                for part in parts {
                    let mut ways = Vec::with_capacity(part.guards.len() + 1);
                    for guard in &part.guards {
                        ways.push(self.relation(former, guard, !agree, Within::Nothing)?);
                    }
                    ways.push(self.relation(former, &part.relation, agree, Within::Nothing)?);
                    members.push(self.combination(!agree, ways));
                }
                self.combination(agree, members)
            }
            Stated::Nothing => {
                let tag = former.state.tag(value)?;
                self.tag(former, tag, truth_tag(holds), true)?
            }
        };
        if !self.of_facts && matches!(stated.as_ref(), Stated::Row { .. } | Stated::Parts { .. }) {
            let tag = former.state.tag(value)?;
            if former.names(tag) {
                let denied = former.member(&is_variant(tag, truth_tag(!holds)), true)?;
                Self::add(&mut self.variants, id, denied);
            }
        }
        self.truths.insert((value, holds), id);
        Ok(id)
    }

    /// The relation `fact` states under no condition; `None` where it states
    /// an atom of no computed value, which the theory step reads, or holds
    /// under one.
    fn stated(
        &mut self,
        former: &mut Former<'_, '_>,
        fact: &Fact,
    ) -> Result<Option<TermId>, StateFailure> {
        match fact {
            Fact::Relation(
                relation @ (Relation::Not(_)
                | Relation::And(_)
                | Relation::Or(_)
                | Relation::Xor(_)),
            ) => self
                .relation(former, relation, true, Within::Nothing)
                .map(Some),
            Fact::Relation(relation @ Relation::Atom(Atom::Compare(atom))) => {
                match lone_tag(former.state, atom) {
                    Some((tag, ..)) if computed(former.state, tag)?.is_some() => self
                        .relation(former, relation, true, Within::Nothing)
                        .map(Some),
                    _ => Ok(None),
                }
            }
            Fact::Selection {
                value,
                selected: Selected::Tag(tag),
            } => {
                let Some(holds) = [true, false]
                    .into_iter()
                    .find(|holds| truth_tag(*holds) == *tag)
                else {
                    return Ok(None);
                };
                // Only a `Bool` states a combination.
                match truth::stated(former.state, *value)?.as_ref() {
                    Stated::Row { .. } | Stated::Parts { .. } => {
                        self.truth(former, *value, holds).map(Some)
                    }
                    Stated::Nothing => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }
}

/// That the variant number `tag` is `number`.
fn is_variant(tag: ValueId, number: u32) -> Relation<ValueId> {
    compare(
        &Sum::term(tag),
        Written::Equal,
        &Sum::constant(Num::from(i128::from(number))),
    )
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
    let mut terms = terms.iter();
    let (Some((tag, coefficient)), None) = (terms.next(), terms.next()) else {
        return None;
    };
    let number = if *coefficient == Num::ONE {
        constant.neg()
    } else {
        constant.clone()
    };
    let number = u32::try_from(number.small()?)
        .ok()
        .filter(|number| *number < 2)?;
    let unit = *coefficient == Num::ONE || *coefficient == Num::from(-1);
    (unit && atom.op() != CompareOp::Le && state.tags_two(*tag)).then_some((
        *tag,
        number,
        atom.op(),
    ))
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
        Stated::Nothing => None,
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
    denied: HashMap<TermId, Literal>,
    /// How many atoms the facts name: a variant of a truth value beyond them
    /// is contradictory with nothing but the variants asked beside it.
    named: usize,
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
    /// its term.
    pub(crate) fn new(
        state: &mut State<'_>,
        point: Point,
        facts: &[&Fact],
        asked: &[Asked<'_>],
        constants: &mut Constants<'_>,
    ) -> Result<(Self, Vec<TermId>), StateFailure> {
        let mut former = Former::new(state, point);
        let mut owners = Vec::new();
        for (number, fact) in facts.iter().enumerate() {
            former.fact(fact)?;
            owners.resize(former.problem.given.len(), Some(number));
        }
        let named = former.problem.atoms.len();
        let mut terms = Terms::default();
        let mut ids = Vec::with_capacity(asked.len());
        for asked in asked {
            ids.push(match asked {
                Asked::Relation(relation) => {
                    terms.relation(&mut former, relation, true, Within::Nothing)?
                }
                Asked::Truth(value, holds) => terms.truth(&mut former, *value, *holds)?,
            });
        }
        let mut holding = HashMap::new();
        let mut denied = HashMap::new();
        for (id, term) in terms.terms.iter().enumerate() {
            if let Some(rests) = constant(former.state, constants, &Tags::default(), term)? {
                holding.insert(id, rests);
            }
            if let Some(denial) = terms.denials.get(&id) {
                denied.insert(id, former.member(denial, true)?);
            }
        }
        former.ranges()?;
        terms.of_facts = true;
        let mut stated: HashMap<TermId, Vec<usize>> = HashMap::new();
        for (number, fact) in facts.iter().enumerate() {
            let mut pending = Vec::from_iter(terms.stated(&mut former, fact)?);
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
        let problem = former.problem;
        owners.resize(problem.given.len(), None);
        let given = owners
            .into_iter()
            .zip(&problem.given)
            .map(|(owner, given)| {
                let tags = owner.map(Tags::single).unwrap_or_default();
                (
                    owner,
                    Unit {
                        literal: given.literal.clone(),
                        tags,
                    },
                )
            })
            .collect();
        let basis = Self {
            terms,
            stated,
            constants: holding,
            problem,
            given,
            denied,
            named,
            answers: HashMap::new(),
            open: HashSet::new(),
            contradictory: None,
            out: Tags::default(),
            work: TheoryWork::default(),
        };
        Ok((basis, ids))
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
                (
                    self.answers.clone(),
                    self.open.clone(),
                    self.constants.clone(),
                    self.contradictory.clone(),
                    self.out.clone(),
                )
            });
            self.leave_out(state, constants, fact)?;
            if let Some((answers, open, holding, contradictory, out)) = before
                && self.decided(id, false).is_none()
            {
                needed.push(fact);
                (
                    self.answers,
                    self.open,
                    self.constants,
                    self.contradictory,
                    self.out,
                ) = (answers, open, holding, contradictory, out);
            }
        }
        Ok(needed)
    }

    /// Leaves `fact` out. What does not rest on it stays decided, and what
    /// is not decided with it is not decided without it.
    fn leave_out(
        &mut self,
        state: &mut State<'_>,
        constants: &mut Constants<'_>,
        fact: usize,
    ) -> Result<(), StateFailure> {
        self.out.insert(fact);
        let rests = |tags: &Option<Tags>| tags.as_ref().is_some_and(|tags| tags.contains(fact));
        self.answers.retain(|_, answer| !rests(answer));
        if self.contradictory.as_ref().is_some_and(rests) {
            self.contradictory = None;
        }
        let again = self
            .constants
            .iter()
            .filter(|(_, tags)| tags.contains(fact))
            .map(|(id, _)| *id)
            .collect::<Vec<_>>();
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
        let stated = self
            .stated
            .get(&id)
            .and_then(|by| by.iter().find(|fact| !self.out.contains(**fact)));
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
                if !covered && let Some(rests) = self.by_variant(id, false) {
                    return Some(rests);
                }
                let mut rests = Tags::default();
                for member in members {
                    let decided = self
                        .decided(member, false)
                        .or_else(|| self.by_variant(member, true));
                    rests.union(&decided?);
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
                members
                    .into_iter()
                    .find_map(|member| self.decided(member, true))
            }
            // Each side of a disequality is more than the disequality, which
            // is all the theory step read beside the other members.
            Term::Atom(_)
                if covered
                    && self
                        .denied
                        .get(&id)
                        .is_none_or(|denied| ways_of(denied).len() == 1) =>
            {
                None
            }
            Term::Atom(_) => self.refuted(id),
            Term::Xor(_) if covered => None,
            Term::Xor(_) => self.by_variant(id, false).or_else(|| self.contradiction()),
        }
    }

    /// What the theory step rests on where it finds contradictory a variant
    /// that `id` holds where the relation does not: one of its own, or where
    /// `nested` the one it has as a member. A variant of an atom the facts do
    /// not name is contradictory only where the facts are.
    fn by_variant(&mut self, id: TermId, nested: bool) -> Option<Tags> {
        let from = if nested {
            &self.terms.nested
        } else {
            &self.terms.variants
        };
        let named = |literal: &Literal| literal.atoms().any(|atom| (atom as usize) < self.named);
        let literals = from
            .get(&id)
            .into_iter()
            .flatten()
            .filter(|literal| named(literal))
            .cloned()
            .collect::<Vec<_>>();
        if literals.is_empty() {
            None
        } else {
            self.theory(&literals)
        }
    }

    /// What the theory step rests on where it finds the negation of an atom
    /// or a disjunction contradictory, in each of its ways: a disjunction's
    /// is that each member fails, a member that is another combination being
    /// the variant its truth value holds then.
    fn refuted(&mut self, id: TermId) -> Option<Tags> {
        let mut literals = Vec::new();
        let mut seen = HashSet::new();
        let mut pending = vec![id];
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            let mut add = |literal: &Literal| {
                if !literals.contains(literal) {
                    literals.push(literal.clone());
                }
            };
            self.terms
                .variants
                .get(&at)
                .into_iter()
                .flatten()
                .for_each(&mut add);
            match &self.terms.terms[at] {
                // Its negation always holds.
                Term::Atom(Relation::False) => {}
                Term::Atom(_) => self.denied.get(&at).into_iter().for_each(&mut add),
                Term::Any(members) => pending.extend(members.iter().rev()),
                Term::Every(_) => self
                    .terms
                    .nested
                    .get(&at)
                    .into_iter()
                    .flatten()
                    .for_each(&mut add),
                Term::Xor(_) => {}
            }
        }
        // An atom's negation comes last, after the variants that say the same.
        let ways = match literals.split_last() {
            None => return self.contradiction(),
            Some((last, others))
                if others.is_empty() || matches!(self.terms.terms[id], Term::Atom(_)) =>
            {
                ways_of(last)
                    .into_iter()
                    .map(|way| [others, way.as_slice()].concat())
                    .collect()
            }
            Some(_) => vec![literals],
        };
        let mut rests = Tags::default();
        for way in ways {
            rests.union(&self.theory(&way)?);
        }
        Some(rests)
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
    Ok(constants(state, out, atom)?
        .filter(|(holds, _)| *holds == atom.positive)
        .map(|(_, rests)| rests))
}
