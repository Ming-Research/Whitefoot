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
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure, truth_tag};
use super::super::truth::{self, Stated};
use super::literal::Literal;
use super::problem::Former;
use super::search::Problem;
use super::theory::{Theory, TheoryWork, Unit};
use crate::ir::IrBooleanOperation;

/// What the basis is asked to decide.
#[derive(Clone, Copy)]
pub(crate) enum Asked<'a> {
    Relation(&'a Relation<ValueId>),
    /// That a `Bool` value is this truth.
    Truth(ValueId, bool),
}

/// The value of a domain atom over constant operands [OP-17], `None` where
/// it has none.
pub(crate) type Constants<'f> = dyn FnMut(&mut State<'_>, &DomainAtom<ValueId>) -> Result<Option<bool>, StateFailure> + 'f;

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
    /// The operands of the domain atoms read as their values.
    folded: Vec<ValueId>,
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
        constants: &mut Constants<'_>,
        relation: &Relation<ValueId>,
        positive: bool,
    ) -> Result<TermId, StateFailure> {
        Ok(match relation {
            Relation::True | Relation::False => self.constant(matches!(relation, Relation::True) == positive),
            Relation::Not(inner) => self.relation(state, constants, inner, !positive)?,
            Relation::And(parts) | Relation::Or(parts) => {
                let every = matches!(relation, Relation::And(_)) == positive;
                let members = parts
                    .iter()
                    .map(|part| self.relation(state, constants, part, positive))
                    .collect::<Result<_, _>>()?;
                self.combination(every, members)
            }
            Relation::Differ(both) => {
                let [left, right] = both.as_ref();
                let left = self.relation(state, constants, left, positive)?;
                let right = self.relation(state, constants, right, true)?;
                self.id(Term::Differ([left, right]))
            }
            Relation::Atom(Atom::Compare(atom)) => {
                let (same, opposite) = (relation.clone(), opposite(atom));
                if positive { self.atom(same, opposite) } else { self.atom(opposite, same) }
            }
            Relation::Atom(Atom::Domain(atom)) => {
                if let Some(holds) = constants(state, atom)? {
                    self.folded
                        .extend(atom.operands.iter().flat_map(|operand| operand.terms.iter().map(|(value, _)| *value)));
                    return Ok(self.constant((holds == atom.positive) == positive));
                }
                let of = |positive| Relation::Atom(Atom::Domain(DomainAtom { positive, ..atom.clone() }));
                self.atom(of(atom.positive == positive), of(atom.positive != positive))
            }
        })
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
        state: &mut State<'_>,
        constants: &mut Constants<'_>,
        value: ValueId,
        holds: bool,
    ) -> Result<Option<TermId>, StateFailure> {
        if let Some(&known) = self.truths.get(&(value, holds)) {
            return Ok(known);
        }
        let stated = truth::stated(state, value)?;
        let id = match stated.as_ref() {
            Stated::Unlisted => None,
            Stated::Row { operation, operands } => match (operation, operands.as_slice()) {
                (IrBooleanOperation::Not, [inner]) => self.truth(state, constants, *inner, !holds)?,
                (IrBooleanOperation::And | IrBooleanOperation::Or, [left, right]) => {
                    let left = self.truth(state, constants, *left, holds)?;
                    let right = self.truth(state, constants, *right, holds)?;
                    let every = matches!(operation, IrBooleanOperation::And) == holds;
                    left.zip(right).map(|(left, right)| self.combination(every, vec![left, right]))
                }
                (IrBooleanOperation::ExclusiveOr, [left, right]) => {
                    let left = self.truth(state, constants, *left, holds)?;
                    let right = self.truth(state, constants, *right, true)?;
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
                        ways.push(self.relation(state, constants, guard, !agree)?);
                    }
                    ways.push(self.relation(state, constants, &part.relation, agree)?);
                    members.push(self.combination(!agree, ways));
                }
                Some(self.combination(agree, members))
            }
            Stated::Nothing => {
                let tag = Sum::term(state.tag(value)?);
                let is = |truth| compare(&tag, Written::Equal, &Sum::constant(Num::from(i128::from(truth_tag(truth)))));
                let id = self.atom(is(holds), is(!holds));
                // A `Bool` that is not one truth is the other, whichever
                // relation named the atom first.
                self.denials.insert(id, is(!holds));
                Some(id)
            }
        };
        self.truths.insert((value, holds), id);
        Ok(id)
    }

    /// The combination `fact` states under no condition; `None` where it
    /// states an atom, which the theory step reads, or holds under one.
    fn stated(&mut self, state: &mut State<'_>, constants: &mut Constants<'_>, fact: &Fact) -> Result<Option<TermId>, StateFailure> {
        match fact {
            Fact::Relation(relation @ (Relation::Not(_) | Relation::And(_) | Relation::Or(_) | Relation::Differ(_))) => {
                Ok(Some(self.relation(state, constants, relation, true)?))
            }
            Fact::Selection { value, selected: Selected::Tag(tag) } => {
                let Some(holds) = [true, false].into_iter().find(|holds| truth_tag(*holds) == *tag) else {
                    return Ok(None);
                };
                // Only a `Bool` states a combination.
                match truth::stated(state, *value)?.as_ref() {
                    Stated::Row { .. } | Stated::Parts { .. } => self.truth(state, constants, *value, holds),
                    Stated::Unlisted | Stated::Nothing => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }
}

/// The comparison that holds where `atom` does not.
fn opposite(atom: &CompareAtom<ValueId>) -> Relation<ValueId> {
    let mut sum = Sum::constant(atom.constant().clone());
    for (value, coefficient) in atom.terms() {
        sum.add_term(*value, coefficient);
    }
    let written = match atom.op() {
        CompareOp::Le => Written::Greater,
        CompareOp::Eq => Written::NotEqual,
        CompareOp::Ne => Written::Equal,
    };
    compare(&sum, written, &Sum::constant(Num::ZERO))
}

/// The basis at a point, over what it is asked there.
pub(crate) struct Basis {
    terms: Terms,
    /// The terms a fact states under no condition, a conjunction's members
    /// included.
    stated: HashSet<TermId>,
    problem: Problem,
    /// The facts with no case, and the type ranges.
    given: Vec<Unit>,
    /// The negation of each atom asked of.
    denied: HashMap<TermId, Vec<Literal>>,
    answers: HashMap<TermId, bool>,
    contradictory: Option<bool>,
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
                Asked::Relation(relation) => Some(terms.relation(state, constants, relation, true)?),
                Asked::Truth(value, holds) => terms.truth(state, constants, *value, *holds)?,
            };
            let Some(id) = id else {
                return Ok(None);
            };
            ids.push(id);
        }
        let mut former = Former::new(state, point);
        for fact in facts {
            former.fact(fact)?;
        }
        let mut denied = HashMap::new();
        for id in 0..terms.terms.len() {
            if let Some(denial) = terms.denials.get(&id) {
                denied.insert(id, former.stated_by(denial)?);
            }
        }
        former.ranges()?;
        let problem = former.problem;
        let given = super::units(&problem);
        // Atoms are the theory step's to read, so the facts matter by what
        // they state only where a combination is asked of.
        let mut stated = HashSet::new();
        if terms.terms.iter().any(|term| !matches!(term, Term::Atom(_))) {
            let folded = terms.folded.len();
            let mut pending = Vec::new();
            for fact in facts {
                pending.extend(terms.stated(state, constants, fact)?);
            }
            terms.folded.truncate(folded);
            while let Some(id) = pending.pop() {
                if stated.insert(id)
                    && let Term::Every(members) = &terms.terms[id]
                {
                    pending.extend(members);
                }
            }
        }
        let basis = Self {
            terms,
            stated,
            problem,
            given,
            denied,
            answers: HashMap::new(),
            contradictory: None,
            work: TheoryWork::default(),
        };
        Ok(Some((basis, ids)))
    }

    /// The values the domain atoms asked of name that were read as their
    /// values.
    pub(crate) fn folded(&self) -> &[ValueId] {
        &self.terms.folded
    }

    /// Whether the basis finds the facts contradictory.
    pub(crate) fn contradictory(&mut self) -> bool {
        if let Some(known) = self.contradictory {
            return known;
        }
        let found = self.theory(&[]);
        self.contradictory = Some(found);
        found
    }

    /// Whether the basis decides `id`.
    pub(crate) fn decides(&mut self, id: TermId) -> bool {
        self.decided(id, false)
    }

    /// TRIAL: whether the theory step on the whole negation decides it.
    pub(crate) fn whole(&mut self, id: TermId) -> bool {
        match self.terms.terms[id] {
            Term::Every(_) | Term::Differ(_) => false,
            Term::Any(_) | Term::Atom(_) => self.refuted(id),
        }
    }

    /// Where `covered`, the theory step found no contradiction with the
    /// negation of `id` and more, so it finds none with that negation alone.
    fn decided(&mut self, id: TermId, covered: bool) -> bool {
        if let Some(&known) = self.answers.get(&id) {
            return known;
        }
        let decided = self.stated.contains(&id) || self.asked(id, covered);
        self.answers.insert(id, decided);
        decided
    }

    fn asked(&mut self, id: TermId, covered: bool) -> bool {
        match self.terms.terms[id].clone() {
            Term::Every(members) => members.into_iter().all(|member| self.decided(member, false)),
            Term::Any(members) => {
                (!covered && self.refuted(id)) || members.into_iter().any(|member| self.decided(member, true))
            }
            Term::Atom(_) => !covered && self.refuted(id),
            Term::Differ(_) => self.contradictory(),
        }
    }

    /// Whether the theory step finds the negation of an atom or a
    /// disjunction contradictory: the literals that hold wherever it does
    /// not, a member that fails in one of several ways giving none.
    fn refuted(&mut self, id: TermId) -> bool {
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
        if literals.is_empty() { self.contradictory() } else { self.theory(&literals) }
    }

    fn theory(&mut self, denied: &[Literal]) -> bool {
        let mut set = self.given.clone();
        set.extend(denied.iter().cloned().map(Unit::given));
        let theory = Theory {
            atoms: &self.problem.atoms,
        };
        theory.contradiction(&set, &mut self.work).is_some()
    }
}
