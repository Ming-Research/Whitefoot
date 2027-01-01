//! What the fact sources ask of the one derivation (C3) [DER-1]: the
//! interval of a value [OP-18], the outcome of a goal with what remains of
//! it, whether a point's facts are contradictory with no case tried, which an
//! operation row asks before it publishes [OP-17], and whether a point's
//! state is contradictory [STATE-1].
//!
//! An outcome and a residual are those of the one derivation's own
//! [`Judgment`](super::super::derive::Judgment): [`One`] gives them over the
//! one derivation ([`super::super::derive`]), and the corpus test's
//! exhaustive audit runs give them over the types' ranges alone
//! (`TypeRanges`).

use std::borrow::Cow;

use super::super::derive::basis::{Asked, Basis, TermId};
use super::super::derive::problem::{AtomKey, constant_of};
use super::super::derive::search::Work;
use super::super::derive::theory::Tags;
use super::super::derive::{self, Outcome, Shortcuts};
use super::super::number::Num;
use super::super::relation::{
    Application, Atom, DomainAtom, Linear, RangeClause, Read, Relation, Root, SelectedRow, Shared,
    Sum, computed,
};
use super::super::state::facts::{ClauseRoots, Fact, Instance};
use super::super::state::loops::CountedLoop;
use super::super::state::values::{Condition, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::operations::{
    DomainCell, cell_decides, constant_domain_value, constant_operand, domain_cell, within_range,
};
use super::{Claim, Goal};

/// One goal judged: its outcome and what remains of it [DIAG-1], as the one
/// derivation's judgment holds them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Judged {
    pub(crate) outcome: Outcome,
    /// Nothing where the goal is proved, the conjuncts not proved of a
    /// conjunction, and otherwise the goal; a range clause's goal, which no
    /// relation over values states, leaves nothing.
    pub(crate) residual: Vec<Relation<ValueId>>,
    /// A failed endpoint atom can name bound variables, which have no
    /// state value. Keep its source spelling for REL-6.
    pub(crate) endpoint: Option<String>,
    /// For a range clause's goal of several conclusions, the first of them
    /// not derived, in written order [REL-6].
    pub(crate) conclusion: Option<usize>,
}

impl Judged {
    /// `outcome` of `goal`, whose residual is the whole goal where it is not
    /// proved.
    pub(crate) fn whole(outcome: Outcome, goal: &Goal) -> Self {
        let residual = match (&outcome, &goal.claim) {
            (Outcome::Proved, _)
            | (
                _,
                Claim::Clause { .. }
                | Claim::Instance(_)
                | Claim::Defined(_)
                | Claim::Separation(_),
            ) => Vec::new(),
            (_, Claim::Relation(relation)) => vec![relation.clone()],
        };
        Self {
            outcome,
            residual,
            endpoint: None,
            conclusion: None,
        }
    }
}

/// The most conclusions of one range clause a rejection looks through for the
/// first not derived; past it the payload names the whole clause.
const NAMED: usize = 64;

/// What the basis finds of a branch condition [OP-5, DER-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Tested {
    /// Decided, to this truth.
    Decided(bool),
    /// Not decided, or tested in a state the basis finds contradictory.
    Admitted,
}

/// The one derivation, as the fact sources read it.
pub(crate) trait Derivation {
    /// The interval of an integer value at `point` [OP-18]; `None` where the
    /// point is contradictory or the value has none.
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure>;

    /// The outcome of `goal` in the state at `point`, with what remains of
    /// it [DER-1]. A fact or goal the problem cannot express gives
    /// `None`, which the walk records as an unsupported stop.
    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure>;

    /// Whether the facts at `point` are contradictory by the theory step
    /// with no case tried [OP-18], where an operation row publishes
    /// nothing [OP-17].
    fn contradictory_with_no_case(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, StateFailure>;

    /// Whether the basis at `point` decides `relation` [DER-3], which makes
    /// a certificate written for it redundant [PRF-1].
    fn basis(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        relation: &Relation<ValueId>,
    ) -> Result<bool, StateFailure>;

    /// The two iterations every goal is judged over, where they are.
    fn iterations(&self) -> Option<&CountedLoop> {
        None
    }

    /// What the basis at `point` finds of the condition that tests `value`
    /// [OP-5]. A derivation that reads no facts decides none.
    fn condition(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: ValueId,
    ) -> Result<Tested, StateFailure> {
        Ok(Tested::Admitted)
    }

    /// The facts at `point` by which the basis decides that `value` is
    /// `truth` there [DIAG-1], which [`Derivation::condition`] found: none is
    /// one it decides that without, the others holding.
    fn deciding(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: ValueId,
        _: bool,
    ) -> Result<Vec<Fact>, StateFailure> {
        Ok(Vec::new())
    }

    /// Whether the state at `point` is contradictory [STATE-1].
    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure>;

    /// Whether two steps that meet where `condition` holds are apart in the
    /// state at `point` [OWN-7], as [`derive::meeting`] says it.
    fn meeting(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        condition: &Condition,
    ) -> Result<Outcome, StateFailure> {
        derive::meeting(state, point, None, &[], &(condition.clone(), (0, 0)))
            .map(|(outcome, _)| outcome)
    }
}

/// The one derivation [DER-1], with the work it did for the sources.
#[derive(Debug)]
pub(crate) struct One {
    pub(crate) shortcuts: Shortcuts,
    /// Every judgment's and contradiction's work so far.
    pub(crate) work: Work,
    /// The two iterations of a counted loop every goal is judged over, where
    /// there are any [PAR-3]: a goal's values name each iteration's own
    /// binder, within the loop's range, and the two differ.
    iterations: Option<CountedLoop>,
}

/// What a range clause's goal gives, with the clause last posed.
type JudgedClause<'c> = (Judged, Cow<'c, RangeClause<Read>>);

/// A way to judge a range clause over the reads `AtTuple` gives: each tuple
/// of its ranges, or the one it holds.
type PoseClause = fn(
    &mut One,
    &mut State<'_>,
    Point,
    &Goal,
    &RangeClause<Read>,
    &AtTuple<'_>,
) -> Result<Option<Judged>, StateFailure>;

impl One {
    /// What a range clause's goal, one of its instances or one of its reads'
    /// conditions gives in the state at `point`.
    fn range(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
        posed: derive::Posed<'_>,
    ) -> Result<Option<Judged>, StateFailure> {
        let Some(judgment) = derive::decide_goal_in(
            state,
            point,
            self.iterations.as_ref(),
            &goal.assuming,
            posed,
            self.shortcuts,
        )?
        else {
            return Ok(None);
        };
        self.work = derive::add(self.work, judgment.work);
        Ok(Some(Judged {
            endpoint: judgment.endpoint,
            ..Judged::whole(judgment.outcome, goal)
        }))
    }

    fn clause(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
        clause: &RangeClause<Read>,
        terms: &AtTuple<'_>,
    ) -> Result<Option<Judged>, StateFailure> {
        self.range(
            state,
            point,
            goal,
            derive::Posed::Clause(clause, terms.at, terms.roots),
        )
    }

    fn instance(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
        clause: &RangeClause<Read>,
        terms: &AtTuple<'_>,
    ) -> Result<Option<Judged>, StateFailure> {
        let instance = Instance {
            clause: clause.clone(),
            at: terms.at,
            roots: terms.roots.clone(),
            values: terms.bound.clone(),
        };
        self.range(state, point, goal, derive::Posed::Instance(&instance))
    }

    /// `clause` posed by `pose`, derived as a goal over the state's values
    /// is: by its rows' Domain cells as well, and where that does not prove
    /// it, with each domain atom over constant operands as its value [OP-17];
    /// and the clause last posed. `terms` gives its reads at the goal's own
    /// values of its bound variables.
    fn judge_clause<'c>(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
        terms: &AtTuple<'_>,
        clause: &'c RangeClause<Read>,
        pose: PoseClause,
    ) -> Result<Option<JudgedClause<'c>>, StateFailure> {
        if !clause
            .guards
            .iter()
            .chain(&clause.conclusions)
            .any(Relation::names_domain)
        {
            return Ok(pose(self, state, point, goal, clause, terms)?
                .map(|judged| (judged, Cow::Borrowed(clause))));
        }
        let posed = self.clause_with_cells(state, point, terms, clause)?;
        let Some(judged) = pose(self, state, point, goal, &posed, terms)? else {
            return Ok(None);
        };
        if judged.outcome == Outcome::Proved || judged.endpoint.is_some() {
            return Ok(Some((judged, Cow::Owned(posed))));
        }
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let mut folded = clause.clone();
        for relation in folded.guards.iter_mut().chain(&mut folded.conclusions) {
            *relation = with_constants(state, point, &facts, terms, relation)?;
        }
        if folded == *clause {
            return Ok(Some((judged, Cow::Owned(posed))));
        }
        let posed = self.clause_with_cells(state, point, terms, &folded)?;
        Ok(
            pose(self, state, point, goal, &posed, terms)?
                .map(|judged| (judged, Cow::Owned(posed))),
        )
    }

    /// `clause` with each conclusion as [`Self::with_cells`] gives it, and
    /// each guard as the negation of what that gives for the guard's own: an
    /// owed clause says that a guard fails or its conclusions hold, so a
    /// query that a guard denies is in a positive place [DER-1].
    fn clause_with_cells(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        terms: &AtTuple<'_>,
        clause: &RangeClause<Read>,
    ) -> Result<RangeClause<Read>, StateFailure> {
        let mut derived = clause.clone();
        for guard in &mut derived.guards {
            let fails = guard.denied();
            let by_cells = self.with_cells(state, point, terms, &fails)?;
            if by_cells != fails {
                *guard = by_cells.denied();
            }
        }
        for conclusion in &mut derived.conclusions {
            *conclusion = self.with_cells(state, point, terms, conclusion)?;
        }
        Ok(derived)
    }

    pub(crate) fn new(shortcuts: Shortcuts) -> Self {
        Self {
            shortcuts,
            work: Work::default(),
            iterations: None,
        }
    }

    /// The derivation over the two iterations of `counted`.
    pub(crate) fn over_iterations(shortcuts: Shortcuts, counted: CountedLoop) -> Self {
        Self {
            iterations: Some(counted),
            ..Self::new(shortcuts)
        }
    }
}

/// The terms of a goal's relations, and the state's value of each.
trait Terms<K> {
    /// The value `term` is; `None` where the state names none.
    fn value(&self, state: &mut State<'_>, term: &K) -> Result<Option<ValueId>, StateFailure>;

    /// The product of `left` and `right`, one of them a constant expression
    /// over const generics.
    fn product(&self, state: &mut State<'_>, left: K, right: K) -> Result<K, StateFailure>;
}

/// The terms of a relation over the state's values.
struct Values;

impl Terms<ValueId> for Values {
    fn value(&self, _: &mut State<'_>, term: &ValueId) -> Result<Option<ValueId>, StateFailure> {
        Ok(Some(*term))
    }

    fn product(
        &self,
        state: &mut State<'_>,
        left: ValueId,
        right: ValueId,
    ) -> Result<ValueId, StateFailure> {
        state.product(left, right)
    }
}

/// The reads of a range clause at one value of each bound variable.
struct AtTuple<'c> {
    at: Point,
    roots: &'c ClauseRoots,
    bound: Vec<ValueId>,
}

impl Terms<Read> for AtTuple<'_> {
    fn value(&self, state: &mut State<'_>, term: &Read) -> Result<Option<ValueId>, StateFailure> {
        state.clause_value(self.at, self.roots, &self.bound, term)
    }

    fn product(&self, _: &mut State<'_>, left: Read, right: Read) -> Result<Read, StateFailure> {
        Ok(computed(Root::Apply(Shared::new(Application {
            row: SelectedRow::product(),
            operands: vec![Linear::term(left), Linear::term(right)],
        }))))
    }
}

/// `atom` over the values its terms are; `None` where one is none.
fn atom_values<K>(
    state: &mut State<'_>,
    terms: &impl Terms<K>,
    atom: &DomainAtom<K>,
) -> Result<Option<DomainAtom<ValueId>>, StateFailure> {
    let mut operands = Vec::with_capacity(atom.operands.len());
    for operand in &atom.operands {
        let mut sum = Sum::constant(operand.constant.clone());
        for (term, coefficient) in &operand.terms {
            let Some(value) = terms.value(state, term)? else {
                return Ok(None);
            };
            sum.add_term(value, coefficient);
        }
        operands.push(sum.linear());
    }
    Ok(Some(DomainAtom {
        row: atom.row.clone(),
        operands,
        positive: atom.positive,
    }))
}

impl One {
    /// `relation` with each domain atom that is positive once its negations
    /// are moved to its atoms [DER-1] derived by its row's Domain cell as
    /// well as by a fact [OP-17]: the atom or the cell's relation, or the
    /// cell alone where every operand is constant and the cell equals the
    /// domain, the atom then having the cell's value. `relation` itself where
    /// no cell adds a way to derive it.
    fn with_cells<K: Ord + Clone>(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        terms: &impl Terms<K>,
        relation: &Relation<K>,
    ) -> Result<Relation<K>, StateFailure> {
        Ok(match relation {
            Relation::Atom(Atom::Domain(atom)) if atom.positive => {
                // An operand is constant where each value it names is a
                // literal's, as the problem folds it [REL-2].
                let mut constant = true;
                for (term, _) in atom.operands.iter().flat_map(|operand| &operand.terms) {
                    let value = terms.value(state, term)?;
                    constant &= value
                        .is_some_and(|value| constant_of(state, AtomKey::Value(value)).is_some());
                }
                match self.cell_of(state, point, terms, atom)? {
                    Some(cell) if constant && cell_decides(atom) => cell,
                    Some(cell) => Relation::Or(vec![relation.clone(), cell]),
                    None => relation.clone(),
                }
            }
            Relation::And(parts) => Relation::And(
                parts
                    .iter()
                    .map(|part| self.with_cells(state, point, terms, part))
                    .collect::<Result<_, _>>()?,
            ),
            Relation::Or(parts) => Relation::Or(
                parts
                    .iter()
                    .map(|part| self.with_cells(state, point, terms, part))
                    .collect::<Result<_, _>>()?,
            ),
            Relation::Xor(sides) => self.with_cells_of(state, point, terms, relation, sides)?,
            Relation::Not(inner) => {
                let moved = match inner.as_ref() {
                    Relation::Xor(sides) => {
                        return self.with_cells_of(state, point, terms, relation, sides);
                    }
                    Relation::Not(relation) => Relation::clone(relation),
                    Relation::And(parts) => {
                        Relation::Or(parts.iter().map(Relation::denied).collect())
                    }
                    Relation::Or(parts) => {
                        Relation::And(parts.iter().map(Relation::denied).collect())
                    }
                    Relation::True | Relation::False | Relation::Atom(_) => {
                        return Ok(relation.clone());
                    }
                };
                let derived = self.with_cells(state, point, terms, &moved)?;
                if derived == moved {
                    relation.clone()
                } else {
                    derived
                }
            }
            Relation::True | Relation::False | Relation::Atom(_) => relation.clone(),
        })
    }

    /// `relation`, which is the exclusive or of `sides` or its negation, or
    /// some domain atom of the sides failing where its cell holds, which no
    /// state allows [OP-17]. Such an atom is positive in one way the relation
    /// holds and negative in another, so no one place of it takes the cell.
    fn with_cells_of<K: Ord + Clone>(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        terms: &impl Terms<K>,
        relation: &Relation<K>,
        sides: &[Relation<K>; 2],
    ) -> Result<Relation<K>, StateFailure> {
        let mut atoms = Vec::new();
        for side in sides {
            domain_atoms(side, &mut atoms);
        }
        let mut ways = vec![relation.clone()];
        for atom in atoms {
            if let Some(cell) = self.cell_of(state, point, terms, atom)? {
                let fails = Relation::Not(Box::new(Relation::Atom(Atom::Domain(atom.clone()))));
                ways.push(Relation::And(vec![cell, fails]));
            }
        }
        Ok(if ways.len() == 1 {
            ways.remove(0)
        } else {
            Relation::Or(ways)
        })
    }

    /// The relation that derives `atom`'s row defined [OP-17], where its
    /// Domain cell gives one. A multiplication of two values is derived where
    /// the products of their intervals' endpoints lie in the type's range, and
    /// by the relation over the multiple where one interval is one value.
    fn cell_of<K: Ord + Clone>(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        terms: &impl Terms<K>,
        atom: &DomainAtom<K>,
    ) -> Result<Option<Relation<K>>, StateFailure> {
        Ok(match domain_cell(atom) {
            DomainCell::Relation(cell) => Some(cell),
            DomainCell::Products { a, b, range } => {
                let (Some(va), Some(vb)) = (terms.value(state, &a)?, terms.value(state, &b)?)
                else {
                    return Ok(None);
                };
                let (ia, ib) = (
                    self.interval(state, point, va)?,
                    self.interval(state, point, vb)?,
                );
                let within = ia.zip(ib).is_some_and(|((a0, a1), (b0, b1))| {
                    [(a0, b0), (a0, b1), (a1, b0), (a1, b1)]
                        .iter()
                        .all(|(x, y)| {
                            x.checked_mul(*y)
                                .is_some_and(|product| (range.0..=range.1).contains(&product))
                        })
                });
                // An operand whose interval is one value is constant.
                let one = |interval: Option<(i128, i128)>| {
                    interval
                        .filter(|(low, high)| low == high)
                        .map(|(value, _)| Num::from(value))
                };
                let scaled = |term: &K, by: &Num| {
                    let mut product = Sum::constant(Num::ZERO);
                    product.add_term(term.clone(), by);
                    within_range(&product, range)
                };
                if within {
                    Some(Relation::True)
                } else if let Some(by) = one(ia) {
                    Some(scaled(&b, &by))
                } else if let Some(by) = one(ib) {
                    Some(scaled(&a, &by))
                } else if state.is_symbolic_constant(va) || state.is_symbolic_constant(vb) {
                    Some(within_range(&Sum::term(terms.product(state, a, b)?), range))
                } else {
                    None
                }
            }
            DomainCell::None => None,
        })
    }
}

/// Adds each domain atom of `relation` to `atoms`, once.
fn domain_atoms<'r, K: PartialEq>(relation: &'r Relation<K>, atoms: &mut Vec<&'r DomainAtom<K>>) {
    match relation {
        Relation::True | Relation::False | Relation::Atom(Atom::Compare(_) | Atom::Whole(_)) => {}
        Relation::Atom(Atom::Domain(atom)) => {
            if !atoms.contains(&atom) {
                atoms.push(atom);
            }
        }
        Relation::Not(inner) => domain_atoms(inner, atoms),
        Relation::And(parts) | Relation::Or(parts) => {
            parts.iter().for_each(|part| domain_atoms(part, atoms))
        }
        Relation::Xor(sides) => sides.iter().for_each(|side| domain_atoms(side, atoms)),
    }
}

/// `relation` with each domain atom over constant operands as its value, of
/// either sign [OP-17]: an operand is constant where `facts` give it one
/// value.
fn with_constants<K: Clone>(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    terms: &impl Terms<K>,
    relation: &Relation<K>,
) -> Result<Relation<K>, StateFailure> {
    Ok(match relation {
        Relation::Atom(Atom::Domain(atom)) => {
            let value = match atom_values(state, terms, atom)? {
                Some(atom) => constant_atom(state, point, facts, &Tags::default(), &atom)?,
                None => None,
            };
            match value {
                Some((holds, _)) if holds == atom.positive => Relation::True,
                Some(_) => Relation::False,
                None => relation.clone(),
            }
        }
        Relation::Not(inner) => {
            Relation::Not(Box::new(with_constants(state, point, facts, terms, inner)?))
        }
        Relation::And(parts) => Relation::And(
            parts
                .iter()
                .map(|part| with_constants(state, point, facts, terms, part))
                .collect::<Result<_, _>>()?,
        ),
        Relation::Or(parts) => Relation::Or(
            parts
                .iter()
                .map(|part| with_constants(state, point, facts, terms, part))
                .collect::<Result<_, _>>()?,
        ),
        Relation::Xor(sides) => Relation::xor(
            with_constants(state, point, facts, terms, &sides[0])?,
            with_constants(state, point, facts, terms, &sides[1])?,
        ),
        other => other.clone(),
    })
}

/// The value of `atom` over operands that `facts`, but those numbered `out`,
/// give one value each [OP-17], with the numbers of the facts that do.
fn constant_atom(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    out: &Tags,
    atom: &DomainAtom<ValueId>,
) -> Result<Option<(bool, Tags)>, StateFailure> {
    let mut rests = Tags::default();
    let mut values = Vec::with_capacity(atom.operands.len());
    for operand in &atom.operands {
        if let [(value, Num::Small(1))] = operand.terms.as_slice()
            && operand.constant.is_zero()
            && let Some(constant) = state.constant_value(*value)
        {
            values.push(constant);
            continue;
        }
        let mut total = operand.constant.clone();
        for (value, coefficient) in &operand.terms {
            let Some(range) = state.range_of(*value) else {
                return Ok(None);
            };
            let Some((part, by)) = derive::constant_with(state, point, facts, out, *value, range)?
            else {
                return Ok(None);
            };
            total = total.plus(&coefficient.times(&part));
            rests.union(&by);
        }
        let Some(constant) = constant_operand(&atom.row, values.len(), &total) else {
            return Ok(None);
        };
        values.push(constant);
    }
    Ok(constant_domain_value(&atom.row, &values).map(|holds| (holds, rests)))
}

/// The basis at `point`, `facts` holding there, for `asked` [DER-3].
fn basis_of(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    asked: &[Asked<'_>],
) -> Result<(Basis, Vec<TermId>), StateFailure> {
    Basis::new(state, point, facts, asked, &mut |state: &mut State<'_>,
                                                 out: &Tags,
                                                 atom: &DomainAtom<
        ValueId,
    >| {
        constant_atom(state, point, facts, out, atom)
    })
}

impl One {
    fn spend(&mut self, basis: &Basis) {
        self.work = derive::add(
            self.work,
            Work {
                theory: basis.work,
                ..Work::default()
            },
        );
    }

    /// The judgment of `form`, which is `relation` or has some of its atoms
    /// as their values, under what `goal` assumes. What remains is spelled as
    /// `relation` is, conjunct by conjunct.
    fn judge_as(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
        relation: &Relation<ValueId>,
        form: &Relation<ValueId>,
    ) -> Result<Option<Judged>, StateFailure> {
        let conjuncts = |relation: &Relation<ValueId>| match relation {
            Relation::And(parts) => parts.clone(),
            other => vec![other.clone()],
        };
        let parts = conjuncts(relation);
        let mut derived = Vec::with_capacity(parts.len());
        for part in conjuncts(form) {
            derived.push(self.with_cells(state, point, &Values, &part)?);
        }
        let posed = match relation {
            Relation::And(_) => Relation::And(derived.clone()),
            _ => derived[0].clone(),
        };
        let Some(judgment) = derive::try_judge_in(
            state,
            point,
            self.iterations.as_ref(),
            &goal.assuming,
            &posed,
            self.shortcuts,
        )?
        else {
            return Ok(None);
        };
        self.work = derive::add(self.work, judgment.work);
        // The conjuncts left are in the goal's order, and two may have one
        // derived form, so each is looked for after the one before it.
        // A goal that is no conjunction may have one for its derived form.
        let mut from = 0;
        let mut residual = judgment
            .residual
            .into_iter()
            .map(
                |left| match derived.iter().skip(from).position(|part| *part == left) {
                    Some(offset) => {
                        from += offset + 1;
                        parts[from - 1].clone()
                    }
                    None => relation.clone(),
                },
            )
            .collect::<Vec<_>>();
        if parts.len() == 1 {
            residual.truncate(1);
        }
        Ok(Some(Judged {
            outcome: judgment.outcome,
            residual,
            endpoint: None,
            conclusion: None,
        }))
    }
}

impl Derivation for One {
    fn iterations(&self) -> Option<&CountedLoop> {
        self.iterations.as_ref()
    }

    /// The interval [OP-18] the one derivation gives the value, each side
    /// within the range of what the value is read as.
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        let Some((least, greatest)) = state.range_of(value) else {
            return Ok(None);
        };
        let Some((low, high)) = derive::interval(state, point, value)? else {
            return Ok(None);
        };
        // An integer type is at most 64 bits wide, so a side within its
        // range fits i128; a side past it is the range's end.
        let side = |bound: Option<Num>, missing: i128| match bound {
            None => missing,
            Some(Num::Small(value)) => value.clamp(least, greatest),
            Some(big) if big.is_negative() => least,
            Some(_) => greatest,
        };
        let (low, high) = (side(low, least), side(high, greatest));
        Ok((low <= high).then_some((low, high)))
    }

    /// The goal's positive domain atoms, a range clause's among them, are
    /// derived by their rows' Domain cells as well [OP-17]; what remains is
    /// spelled as the goal is. An instance of a range clause at written values
    /// is derived whole [PRF-2].
    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure> {
        let relation = match &goal.claim {
            Claim::Relation(relation) => relation,
            Claim::Defined(check) => {
                return self.range(state, point, goal, derive::Posed::Argument(check));
            }
            Claim::Instance(instance) => {
                let terms = AtTuple {
                    at: instance.at,
                    roots: &instance.roots,
                    bound: instance.values.clone(),
                };
                let judged = self.judge_clause(
                    state,
                    point,
                    goal,
                    &terms,
                    &instance.clause,
                    Self::instance,
                )?;
                return Ok(judged.map(|(judged, _)| judged));
            }
            Claim::Clause { clause, at, roots } => {
                let mut bound = Vec::with_capacity(clause.binders.len());
                for position in 0..clause.binders.len() {
                    let position = u32::try_from(position)
                        .map_err(|_| StateFailure("too many bound variables".to_owned()))?;
                    bound.push(state.binder(position)?);
                }
                let terms = AtTuple {
                    at: *at,
                    roots,
                    bound,
                };
                let Some((mut judged, posed)) =
                    self.judge_clause(state, point, goal, &terms, clause, Self::clause)?
                else {
                    return Ok(None);
                };
                // The clause is derived whole. What remains of one that is
                // not is found by deriving each conclusion on its own.
                if judged.outcome != Outcome::Proved
                    && judged.endpoint.is_none()
                    && (2..=NAMED).contains(&clause.conclusions.len())
                {
                    for index in 0..clause.conclusions.len() {
                        let one = RangeClause {
                            conclusions: posed.conclusions[index..=index].to_vec(),
                            conclusion_reads: clause
                                .conclusion_reads
                                .get(index..=index)
                                .map_or_else(Vec::new, <[_]>::to_vec),
                            ..RangeClause::clone(&posed)
                        };
                        if self
                            .clause(state, point, goal, &one, &terms)?
                            .is_some_and(|judged| judged.outcome != Outcome::Proved)
                        {
                            judged.conclusion = Some(index);
                            break;
                        }
                    }
                }
                return Ok(Some(judged));
            }
            // Its conditions are asked one by one ([`Derivation::meeting`]).
            Claim::Separation(_) => return Ok(None),
        };
        let judged = self.judge_as(state, point, goal, relation, relation)?;
        if judged
            .as_ref()
            .is_none_or(|judged| judged.outcome == Outcome::Proved)
        {
            return Ok(judged);
        }
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let folded = with_constants(state, point, &facts, &Values, relation)?;
        if folded == *relation {
            return Ok(judged);
        }
        self.judge_as(state, point, goal, relation, &folded)
    }

    fn contradictory_with_no_case(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, StateFailure> {
        if !state.may_be_contradictory(point) {
            return Ok(false);
        }
        let (contradictory, theory) = derive::contradictory_with_no_case(state, point)?;
        self.work = derive::add(
            self.work,
            Work {
                theory,
                ..Work::default()
            },
        );
        if contradictory {
            state.note_contradictory(point);
        }
        Ok(contradictory)
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        let (contradictory, work) = derive::contradictory(state, point)?;
        self.work = derive::add(self.work, work);
        Ok(contradictory)
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        relation: &Relation<ValueId>,
    ) -> Result<bool, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let (mut basis, ids) = basis_of(state, point, &facts, &[Asked::Relation(relation)])?;
        let decided = ids.iter().all(|id| basis.decides(*id));
        self.spend(&basis);
        Ok(decided)
    }

    /// Each truth is asked of one problem, true first. A state the basis
    /// finds contradictory decides both and admits the condition.
    fn condition(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Tested, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let truths = [true, false];
        let (mut basis, ids) = basis_of(
            state,
            point,
            &facts,
            &truths.map(|truth| Asked::Truth(value, truth)),
        )?;
        let decided = truths
            .into_iter()
            .zip(ids)
            .find(|(_, id)| basis.decides(*id));
        let tested = match decided {
            Some((truth, _)) if !basis.contradictory() => Tested::Decided(truth),
            _ => Tested::Admitted,
        };
        self.spend(&basis);
        Ok(tested)
    }

    fn deciding(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
        truth: bool,
    ) -> Result<Vec<Fact>, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let (mut basis, ids) = basis_of(state, point, &facts, &[Asked::Truth(value, truth)])?;
        let mut constants = |state: &mut State<'_>, out: &Tags, atom: &DomainAtom<ValueId>| {
            constant_atom(state, point, &facts, out, atom)
        };
        let needed = basis.deciding(state, &mut constants, ids[0], facts.len())?;
        self.spend(&basis);
        Ok(needed
            .into_iter()
            .map(|number| facts[number].clone())
            .collect())
    }

    fn meeting(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        condition: &Condition,
    ) -> Result<Outcome, StateFailure> {
        let (outcome, work) =
            derive::meeting(state, point, None, &[], &(condition.clone(), (0, 0)))?;
        self.work = derive::add(self.work, work);
        Ok(outcome)
    }
}

/// The derivation the corpus test runs the sources under: each integer value
/// lies in its type's range, an integer constant is its one value, no point
/// is contradictory, and every goal has one fixed outcome.
#[cfg(test)]
pub(crate) struct TypeRanges {
    pub(crate) outcome: Outcome,
}

#[cfg(test)]
impl Derivation for TypeRanges {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        _: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        Ok(type_interval(state, value))
    }

    fn judge(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure> {
        Ok(Some(Judged::whole(self.outcome.clone(), goal)))
    }

    fn contradictory_with_no_case(
        &mut self,
        _: &mut State<'_>,
        _: Point,
    ) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn contradictory(&mut self, _: &mut State<'_>, _: Point) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn meeting(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: &Condition,
    ) -> Result<Outcome, StateFailure> {
        Ok(self.outcome.clone())
    }

    /// The types' ranges alone decide no target of a certificate.
    fn basis(
        &mut self,
        _: &mut State<'_>,
        _: Point,
        _: &Relation<ValueId>,
    ) -> Result<bool, StateFailure> {
        Ok(false)
    }
}

/// A value's interval from its type alone, or its one value where it is an
/// integer constant of the program.
#[cfg(test)]
pub(crate) fn type_interval(state: &State<'_>, value: ValueId) -> Option<(i128, i128)> {
    use crate::ir::{IrConstant, IrOperation};
    use crate::semantic::model::CheckedType;
    let Some(CheckedType::Integer(ty)) = state.type_of(value) else {
        return None;
    };
    if let Some(IrOperation::Constant(IrConstant::Integer { bits, .. })) = state.row(value) {
        let constant = crate::semantic::constant_conversion::integer_value(ty, *bits);
        return Some((constant, constant));
    }
    Some(super::super::state::integer_range(ty))
}
