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

use super::super::number::Num;
use super::super::derive::basis::{Asked, Basis, TermId};
use super::super::derive::search::Work;
use super::super::derive::problem::{AtomKey, constant_of};
use super::super::derive::theory::Tags;
use super::super::derive::{self, Outcome, Shortcuts};
use super::super::relation::{Atom, DomainAtom, RangeClause, Relation, Sum};
use super::super::state::facts::Fact;
use super::super::state::loops::CountedLoop;
use super::super::state::values::{Condition, ValueId};
use super::super::state::{Point, State, StateFailure};
use super::operations::{DomainCell, cell_decides, constant_domain_value, domain_cell, integer_operand, within_range};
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
            | (_, Claim::Clause { .. } | Claim::Instance(_) | Claim::Defined(_) | Claim::Separation(_)) => Vec::new(),
            (_, Claim::Relation(relation)) => vec![relation.clone()],
        };
        Self { outcome, residual, endpoint: None, conclusion: None }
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
    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure>;

    /// Whether the facts at `point` are contradictory by the theory step
    /// with no case tried [OP-18], where an operation row publishes
    /// nothing [OP-17].
    fn contradictory_with_no_case(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure>;

    /// Whether the basis at `point` decides `relation` [DER-3], which makes
    /// a certificate written for it redundant [PRF-1].
    fn basis(&mut self, state: &mut State<'_>, point: Point, relation: &Relation<ValueId>) -> Result<bool, StateFailure>;

    /// The two iterations every goal is judged over, where they are.
    fn iterations(&self) -> Option<&CountedLoop> {
        None
    }

    /// What the basis at `point` finds of the condition that tests `value`
    /// [OP-5]. A derivation that reads no facts decides none.
    fn condition(&mut self, _: &mut State<'_>, _: Point, _: ValueId) -> Result<Tested, StateFailure> {
        Ok(Tested::Admitted)
    }

    /// The facts at `point` by which the basis decides that `value` is
    /// `truth` there [DIAG-1], which [`Derivation::condition`] found: none is
    /// one it decides that without, the others holding.
    fn deciding(&mut self, _: &mut State<'_>, _: Point, _: ValueId, _: bool) -> Result<Vec<Fact>, StateFailure> {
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
        derive::meeting(state, point, None, &[], &(condition.clone(), (0, 0))).map(|(outcome, _)| outcome)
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
        let Some(judgment) = derive::decide_goal_in(state, point, self.iterations.as_ref(), &goal.assuming, posed, self.shortcuts)? else {
            return Ok(None);
        };
        self.work = derive::add(self.work, judgment.work);
        Ok(Some(Judged {
            endpoint: judgment.endpoint,
            ..Judged::whole(judgment.outcome, goal)
        }))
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

impl One {
    /// `relation` with each positive domain atom it states in a positive
    /// place derived by its row's Domain cell as well as by a fact [OP-17]:
    /// the atom or the cell's relation, or the cell alone where every operand
    /// is constant and the cell equals the domain, the atom then having the
    /// cell's value. A multiplication of two values is derived where the
    /// products of their intervals' endpoints lie in the type's range, and
    /// by the relation over the multiple where one interval is one value.
    fn with_cells(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        relation: &Relation<ValueId>,
    ) -> Result<Relation<ValueId>, StateFailure> {
        Ok(match relation {
            Relation::Atom(Atom::Domain(atom)) if atom.positive => {
                // An operand is constant where each value it names is a
                // literal's, as the problem folds it [REL-2].
                let constant = atom.operands.iter().all(|operand| {
                    operand
                        .terms
                        .iter()
                        .all(|(value, _)| constant_of(state, AtomKey::Value(*value)).is_some())
                });
                let cell = match domain_cell(atom) {
                    DomainCell::Relation(cell) => Some(cell),
                    DomainCell::Products { a, b, range } => {
                        let (ia, ib) = (self.interval(state, point, a)?, self.interval(state, point, b)?);
                        let within = ia.zip(ib).is_some_and(|((a0, a1), (b0, b1))| {
                            [(a0, b0), (a0, b1), (a1, b0), (a1, b1)].iter().all(|(x, y)| {
                                x.checked_mul(*y)
                                    .is_some_and(|product| (range.0..=range.1).contains(&product))
                            })
                        });
                        // An operand whose interval is one value is constant.
                        let one = |interval: Option<(i128, i128)>| interval.filter(|(low, high)| low == high).map(|(value, _)| Num::from(value));
                        let scaled = |value: ValueId, by: &Num| {
                            let mut product = Sum::constant(Num::ZERO);
                            product.add_term(value, by);
                            within_range(&product, range)
                        };
                        if within {
                            Some(Relation::True)
                        } else if let Some(by) = one(ia) {
                            Some(scaled(b, &by))
                        } else if let Some(by) = one(ib) {
                            Some(scaled(a, &by))
                        } else if state.is_symbolic_constant(a) || state.is_symbolic_constant(b) {
                            Some(within_range(&Sum::term(state.product(a, b)?), range))
                        } else {
                            None
                        }
                    }
                    DomainCell::None => None,
                };
                match cell {
                    Some(cell) if constant && cell_decides(atom) => cell,
                    Some(cell) => Relation::Or(vec![relation.clone(), cell]),
                    None => relation.clone(),
                }
            }
            Relation::And(parts) => Relation::And(
                parts
                    .iter()
                    .map(|part| self.with_cells(state, point, part))
                    .collect::<Result<_, _>>()?,
            ),
            Relation::Or(parts) => Relation::Or(
                parts
                    .iter()
                    .map(|part| self.with_cells(state, point, part))
                    .collect::<Result<_, _>>()?,
            ),
            // A side holds positively in one of the ways each combination
            // holds: for an exclusive or that side and not the other, for its
            // negation both. A way is added where a cell gives a side more.
            Relation::Xor(sides) => {
                let (left, right) = (self.with_cells(state, point, &sides[0])?, self.with_cells(state, point, &sides[1])?);
                let mut ways = vec![relation.clone()];
                if left != sides[0] {
                    ways.push(Relation::And(vec![left, sides[1].denied()]));
                }
                if right != sides[1] {
                    ways.push(Relation::And(vec![sides[0].denied(), right]));
                }
                one_or_any(ways)
            }
            Relation::Not(inner) => {
                let Relation::Xor(sides) = inner.as_ref() else {
                    return Ok(relation.clone());
                };
                let (left, right) = (self.with_cells(state, point, &sides[0])?, self.with_cells(state, point, &sides[1])?);
                let mut ways = vec![relation.clone()];
                if left != sides[0] || right != sides[1] {
                    ways.push(Relation::And(vec![left, right]));
                }
                one_or_any(ways)
            }
            other => other.clone(),
        })
    }
}

/// The one relation of `ways`, or their disjunction.
fn one_or_any(mut ways: Vec<Relation<ValueId>>) -> Relation<ValueId> {
    if ways.len() == 1 { ways.remove(0) } else { Relation::Or(ways) }
}

/// `relation` with each domain atom over constant operands as its value, of
/// either sign [OP-17]: an operand is constant where `facts` give it one
/// value.
fn with_constants(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    relation: &Relation<ValueId>,
) -> Result<Relation<ValueId>, StateFailure> {
    Ok(match relation {
        Relation::Atom(Atom::Domain(atom)) => match constant_atom(state, point, facts, &Tags::default(), atom)? {
            Some((holds, _)) if holds == atom.positive => Relation::True,
            Some(_) => Relation::False,
            None => relation.clone(),
        },
        Relation::Not(inner) => Relation::Not(Box::new(with_constants(state, point, facts, inner)?)),
        Relation::And(parts) => Relation::And(
            parts
                .iter()
                .map(|part| with_constants(state, point, facts, part))
                .collect::<Result<_, _>>()?,
        ),
        Relation::Or(parts) => Relation::Or(
            parts
                .iter()
                .map(|part| with_constants(state, point, facts, part))
                .collect::<Result<_, _>>()?,
        ),
        Relation::Xor(sides) => Relation::xor(
            with_constants(state, point, facts, &sides[0])?,
            with_constants(state, point, facts, &sides[1])?,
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
            let Some((part, by)) = derive::constant_with(state, point, facts, out, *value, range)? else {
                return Ok(None);
            };
            total = total.plus(&coefficient.times(&part));
            rests.union(&by);
        }
        let Some(value) = integer_operand(atom, values.len(), &total) else {
            return Ok(None);
        };
        values.push(value);
    }
    Ok(constant_domain_value(atom, &values).map(|holds| (holds, rests)))
}

/// The basis at `point`, `facts` holding there, for `asked` [DER-3].
fn basis_of(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    asked: &[Asked<'_>],
) -> Result<(Basis, Vec<TermId>), StateFailure> {
    Basis::new(state, point, facts, asked, &mut |state: &mut State<'_>, out: &Tags, atom: &DomainAtom<ValueId>| {
        constant_atom(state, point, facts, out, atom)
    })
}

impl One {
    fn spend(&mut self, basis: &Basis) {
        self.work = derive::add(self.work, Work { theory: basis.work, ..Work::default() });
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
            derived.push(self.with_cells(state, point, &part)?);
        }
        let posed = match relation {
            Relation::And(_) => Relation::And(derived.clone()),
            _ => derived[0].clone(),
        };
        let Some(judgment) = derive::try_judge_in(state, point, self.iterations.as_ref(), &goal.assuming, &posed, self.shortcuts)? else {
            return Ok(None);
        };
        self.work = derive::add(self.work, judgment.work);
        // The conjuncts left are in the goal's order, and two may have one
        // derived form, so each is looked for after the one before it.
        let mut from = 0;
        let residual = judgment
            .residual
            .into_iter()
            .map(|left| match derived.iter().skip(from).position(|part| *part == left) {
                Some(offset) => {
                    from += offset + 1;
                    parts[from - 1].clone()
                }
                None => relation.clone(),
            })
            .collect();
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

    /// The goal's positive domain atoms are derived by their rows' Domain
    /// cells as well [OP-17]; what remains is spelled as the goal is. An
    /// instance of a range clause at written values is derived whole [PRF-2].
    fn judge(&mut self, state: &mut State<'_>, point: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure> {
        let relation = match &goal.claim {
            Claim::Relation(relation) => relation,
            Claim::Defined(check) => return self.range(state, point, goal, derive::Posed::Argument(check)),
            Claim::Instance(instance) => return self.range(state, point, goal, derive::Posed::Instance(instance)),
            Claim::Clause { clause, at, roots } => {
                let Some(mut judged) = self.range(state, point, goal, derive::Posed::Clause(clause, *at, roots))? else {
                    return Ok(None);
                };
                // The clause is derived whole. What remains of one that is
                // not is found by deriving each conclusion on its own.
                if judged.outcome != Outcome::Proved && judged.endpoint.is_none() && (2..=NAMED).contains(&clause.conclusions.len()) {
                    for index in 0..clause.conclusions.len() {
                        let one = RangeClause {
                            conclusions: clause.conclusions[index..=index].to_vec(),
                            conclusion_reads: clause.conclusion_reads.get(index..=index).map_or_else(Vec::new, <[_]>::to_vec),
                            ..clause.clone()
                        };
                        let posed = derive::Posed::Clause(&one, *at, roots);
                        if self.range(state, point, goal, posed)?.is_some_and(|judged| judged.outcome != Outcome::Proved) {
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
        if judged.as_ref().is_none_or(|judged| judged.outcome == Outcome::Proved) {
            return Ok(judged);
        }
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let folded = with_constants(state, point, &facts, relation)?;
        if folded == *relation {
            return Ok(judged);
        }
        self.judge_as(state, point, goal, relation, &folded)
    }

    fn contradictory_with_no_case(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        if !state.may_be_contradictory(point) {
            return Ok(false);
        }
        let (contradictory, theory) = derive::contradictory_with_no_case(state, point)?;
        self.work = derive::add(self.work, Work { theory, ..Work::default() });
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

    fn basis(&mut self, state: &mut State<'_>, point: Point, relation: &Relation<ValueId>) -> Result<bool, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let (mut basis, ids) = basis_of(state, point, &facts, &[Asked::Relation(relation)])?;
        let decided = ids.iter().all(|id| basis.decides(*id));
        self.spend(&basis);
        Ok(decided)
    }

    /// Each truth is asked of one problem, true first. A state the basis
    /// finds contradictory decides both and admits the condition.
    fn condition(&mut self, state: &mut State<'_>, point: Point, value: ValueId) -> Result<Tested, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let truths = [true, false];
        let (mut basis, ids) = basis_of(state, point, &facts, &truths.map(|truth| Asked::Truth(value, truth)))?;
        let decided = truths.into_iter().zip(ids).find(|(_, id)| basis.decides(*id));
        let tested = match decided {
            Some((truth, _)) if !basis.contradictory() => Tested::Decided(truth),
            _ => Tested::Admitted,
        };
        self.spend(&basis);
        Ok(tested)
    }

    fn deciding(&mut self, state: &mut State<'_>, point: Point, value: ValueId, truth: bool) -> Result<Vec<Fact>, StateFailure> {
        let facts = state.facts_at(point)?;
        let facts = facts.iter().collect::<Vec<_>>();
        let (mut basis, ids) = basis_of(state, point, &facts, &[Asked::Truth(value, truth)])?;
        let mut constants =
            |state: &mut State<'_>, out: &Tags, atom: &DomainAtom<ValueId>| constant_atom(state, point, &facts, out, atom);
        let needed = basis.deciding(state, &mut constants, ids[0], facts.len())?;
        self.spend(&basis);
        Ok(needed.into_iter().map(|number| facts[number].clone()).collect())
    }

    fn meeting(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        condition: &Condition,
    ) -> Result<Outcome, StateFailure> {
        let (outcome, work) = derive::meeting(state, point, None, &[], &(condition.clone(), (0, 0)))?;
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

    fn judge(&mut self, _: &mut State<'_>, _: Point, goal: &Goal) -> Result<Option<Judged>, StateFailure> {
        Ok(Some(Judged::whole(self.outcome.clone(), goal)))
    }

    fn contradictory_with_no_case(&mut self, _: &mut State<'_>, _: Point) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn contradictory(&mut self, _: &mut State<'_>, _: Point) -> Result<bool, StateFailure> {
        Ok(false)
    }

    fn meeting(&mut self, _: &mut State<'_>, _: Point, _: &Condition) -> Result<Outcome, StateFailure> {
        Ok(self.outcome.clone())
    }

    /// The types' ranges alone decide no target of a certificate.
    fn basis(&mut self, _: &mut State<'_>, _: Point, _: &Relation<ValueId>) -> Result<bool, StateFailure> {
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
        let constant = crate::semantic::entailment::integer_value(ty, *bits);
        return Some((constant, constant));
    }
    Some(super::super::state::integer_range(ty))
}
