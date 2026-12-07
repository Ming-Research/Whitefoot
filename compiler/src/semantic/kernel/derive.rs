//! C3, the one derivation [DER-1]: whether an obligation follows from the
//! facts of the state (C2) at its point, by four fixed steps that always run
//! to completion: instances, definitions, the theory, and the decision.
//!
//! - [`problem`] forms the problem of an obligation from the state: its
//!   facts under their conditions, each value's type range, step 2's
//!   definitions, and the obligation's negation.
//! - [`instances`] is step 1 and the two ceilings [DER-2].
//! - [`search`] decides a finite problem: saturation, probing of a join's
//!   choice while it is near, splits on every other open item, backjumping.
//! - [`theory`] is step 3: equalities solved over the integers, read
//!   congruence, and Fourier-Motzkin over the inequalities, each tightened
//!   as it is written.
//! - [`number`] holds the exact integers every step computes with, so no
//!   problem stops on the size of a number.
//! - [`join`] records each join's bounds [STATE-4].
//!
//! A problem's two structural ceilings [DER-2] are the only bounds; nothing
//! counts the derivation's work to select an outcome.

pub(crate) mod instances;
pub(crate) mod join;
pub(crate) mod literal;
pub(crate) mod number;
pub(crate) mod problem;
#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod search;
pub(crate) mod theory;

#[cfg(test)]
mod tests;

use super::relation::Relation;
use super::state::facts::Fact;
use super::state::values::ValueId;
use super::state::{Point, State, StateFailure};
use crate::ir::IrBlockId;
use instances::Ceiling;
use literal::Lin;
use number::Num;
use problem::{AtomKey, Former, hold};
use search::{Problem, Work};
use theory::{Theory, TheoryWork, Unit};

/// What the derivation found of one obligation [DER-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    Proved,
    Refuted,
    /// Neither derived: the joins whose choice is undecided once the
    /// problem's root is probed, newest first.
    Open { undecided: Vec<IrBlockId> },
    OverCeiling(Ceiling),
}

/// The outcome of one obligation with what a rejection's payload carries of
/// it [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Judgment {
    pub(crate) outcome: Outcome,
    /// What remains of the goal: nothing where it is proved, the conjuncts
    /// not proved of a conjunction, and otherwise the goal.
    pub(crate) residual: Vec<Relation<ValueId>>,
    pub(crate) work: Work,
}

/// Derives `goal` at `point` [DER-1].
pub(crate) fn judge(state: &mut State<'_>, point: Point, goal: &Relation<ValueId>) -> Result<Judgment, StateFailure> {
    let (outcome, work) = decide(state, point, Some(goal))?;
    let residual = match (&outcome, goal) {
        (Outcome::Proved, _) => Vec::new(),
        (_, Relation::And(parts)) if parts.len() > 1 => {
            let mut left = Vec::new();
            for part in parts {
                if decide(state, point, Some(part))?.0 != Outcome::Proved {
                    left.push(part.clone());
                }
            }
            left
        }
        _ => vec![goal.clone()],
    };
    Ok(Judgment {
        outcome,
        residual,
        work,
    })
}

/// Whether the state at `point` is contradictory to the derivation: its
/// problem with no obligation is contradictory in every branch [DER-1].
pub(crate) fn contradictory(state: &mut State<'_>, point: Point) -> Result<(bool, Work), StateFailure> {
    let facts = state.facts(point)?;
    contradictory_with(state, point, &facts)
}

/// Whether a state with these facts at `point` is contradictory to the
/// derivation [DER-1]; one whose problem is over a ceiling is not [DER-2].
pub(crate) fn contradictory_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
) -> Result<(bool, Work), StateFailure> {
    match form(state, point, facts, None)? {
        Formed::Over(_) => Ok((false, Work::default())),
        Formed::Problems { negation, .. } => Ok(negation.contradictory()),
    }
}

/// An obligation's problems at a point, or the ceiling they are over.
enum Formed {
    Over(Ceiling),
    /// The problem with the goal's negation, and with the goal held where
    /// there is a goal.
    Problems { negation: Problem, affirmed: Option<Problem> },
}

/// The problems of `goal`, or of none, over these facts at `point`.
fn form(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
    goal: Option<&Relation<ValueId>>,
) -> Result<Formed, StateFailure> {
    let mut former = Former::new(state, point);
    for fact in facts {
        former.fact(fact)?;
    }
    let (negated, held) = match goal {
        Some(goal) => (former.alternatives(goal, false)?, Some(former.alternatives(goal, true)?)),
        None => (vec![Vec::new()], None),
    };
    former.open()?;
    let base = former.problem;
    let mut negation = base.clone();
    hold(&mut negation, negated, true);
    // The state holds no range clause, so step 1 has none to instantiate.
    if let Some(ceiling) = negation.ceiling(&[]) {
        return Ok(Formed::Over(ceiling));
    }
    let affirmed = held.map(|held| {
        let mut affirmed = base;
        hold(&mut affirmed, held, true);
        affirmed
    });
    Ok(Formed::Problems { negation, affirmed })
}

/// The problem of `goal` at `point`, or of none, decided: proved where the
/// problem with the goal's negation is contradictory, refuted where the one
/// with the goal is.
fn decide(state: &mut State<'_>, point: Point, goal: Option<&Relation<ValueId>>) -> Result<(Outcome, Work), StateFailure> {
    let facts = state.facts(point)?;
    decide_with(state, point, &facts, goal)
}

/// `decide` over the given facts of the state at `point`.
fn decide_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
    goal: Option<&Relation<ValueId>>,
) -> Result<(Outcome, Work), StateFailure> {
    let (negation, affirmed) = match form(state, point, facts, goal)? {
        Formed::Over(ceiling) => return Ok((Outcome::OverCeiling(ceiling), Work::default())),
        Formed::Problems { negation, affirmed } => (negation, affirmed),
    };
    let (proved, mut work) = negation.contradictory();
    if proved {
        return Ok((Outcome::Proved, work));
    }
    if let Some(affirmed) = affirmed {
        let (refuted, more) = affirmed.contradictory();
        work = add(work, more);
        if refuted {
            return Ok((Outcome::Refuted, work));
        }
    }
    let (undecided, more) = negation.undecided();
    work = add(work, more);
    Ok((
        Outcome::Open {
            undecided: undecided.into_iter().map(IrBlockId).collect(),
        },
        work,
    ))
}

/// The work of two decisions together.
pub(crate) fn add(left: Work, right: Work) -> Work {
    Work {
        probes_root: left.probes_root + right.probes_root,
        probes_below: left.probes_below + right.probes_below,
        decided_by_probes: left.decided_by_probes + right.decided_by_probes,
        splits: left.splits + right.splits,
        theory: TheoryWork {
            calls: left.theory.calls + right.theory.calls,
            literals: left.theory.literals + right.theory.literals,
        },
    }
}

/// An interval's least and greatest integers; a side with no bound is
/// `None`.
pub(crate) type Interval = (Option<Num>, Option<Num>);

/// The interval of an integer value at `point` [OP-18]: the bounds the
/// theory step gives it under the facts that hold there with no case, the
/// definitions that are equalities among them, and the type ranges of the
/// values they name. `None` where those are contradictory; a side with no
/// bound is `None`.
pub(crate) fn interval(
    state: &mut State<'_>,
    point: Point,
    value: ValueId,
) -> Result<Option<Interval>, StateFailure> {
    let facts = state.facts(point)?;
    let mut former = Former::new(state, point);
    let atom = former.atom(AtomKey::Value(value))?;
    for fact in &facts {
        former.fact(fact)?;
    }
    former.open()?;
    let units = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    Ok(theory.bounds(&units, &Lin::atom(atom), &mut TheoryWork::default()))
}

/// Whether the basis at `point` decides `relation` [DER-3]: the theory step
/// finds its negation contradictory with the facts that hold there with no
/// case and the type ranges of the values they name, no definition opened.
/// With no relation, whether the basis finds the state contradictory.
pub(crate) fn basis(state: &mut State<'_>, point: Point, relation: Option<&Relation<ValueId>>) -> Result<bool, StateFailure> {
    let facts = state.facts(point)?;
    basis_with(state, point, &facts, relation)
}

/// Whether the basis over these facts at `point` decides `relation`, as
/// [`basis`] asks over every fact there: the facts that decide a redundant
/// judgment are a part of them [DIAG-1].
pub(crate) fn basis_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
    relation: Option<&Relation<ValueId>>,
) -> Result<bool, StateFailure> {
    let mut former = Former::new(state, point);
    for fact in facts {
        former.fact(fact)?;
    }
    let negated = match relation {
        Some(relation) => former.alternatives(relation, false)?,
        None => vec![Vec::new()],
    };
    former.ranges()?;
    let given = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    let mut work = TheoryWork::default();
    Ok(negated.into_iter().all(|alternative| {
        let mut set = given.clone();
        set.extend(alternative.into_iter().map(Unit::given));
        theory.contradiction(&set, &mut work).is_some()
    }))
}

/// The literals a problem gives with no case.
fn units(problem: &Problem) -> Vec<Unit> {
    problem
        .given
        .iter()
        .map(|given| Unit::given(given.literal.clone()))
        .collect()
}
