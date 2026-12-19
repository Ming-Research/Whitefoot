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
//! - [`shortcut`] is the decision on the part of a problem connected to its
//!   goal, tried before the search of the whole problem; it changes which
//!   work answers proved, never the outcome.
//!
//! A problem's two structural ceilings [DER-2] are the only bounds; nothing
//! counts the derivation's work to select an outcome.

#[cfg_attr(not(test), expect(dead_code, reason = "a certificate's exact multiplication is judged by its domain only where certificates are judged beside the active checker, and only the compiler's tests read their verdicts"))]
pub(crate) mod domain;
pub(crate) mod instances;
pub(crate) mod join;
pub(crate) mod literal;
pub(crate) mod number;
pub(crate) mod problem;
#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod search;
pub(crate) mod shortcut;
pub(crate) mod theory;

#[cfg(test)]
mod tests;

use super::relation::Relation;
use super::state::facts::Fact;
use super::state::loops::CountedLoop;
use super::state::values::{Condition, ValueId};
use super::state::{Point, State, StateFailure};
use crate::ir::IrBlockId;
use instances::Ceiling;
use literal::{Lin, Literal};
use number::Num;
use problem::{AtomKey, Former, hold};
use search::{Problem, Work};
pub(crate) use shortcut::Shortcuts;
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

/// Derives `goal` at `point` [DER-1], the shortcut tried first.
#[cfg_attr(not(test), expect(dead_code, reason = "the derivation's tests and the certificate comparison judge a relation at a point; the checker judges through the fact sources' adapter"))]
pub(crate) fn judge(state: &mut State<'_>, point: Point, goal: &Relation<ValueId>) -> Result<Judgment, StateFailure> {
    judge_with(state, point, &[], goal, Shortcuts::On)
}

/// Derives `goal` at `point` with every fact of `extra` holding as well as
/// the state's [DER-1], the shortcut tried first where `shortcuts` is on: a
/// certificate adds its steps to its target's problem this way [PRF-1], and
/// a routed postcondition is judged where its result holds its variant
/// [REL-6]. The extra facts enter this problem alone, the state keeps none of
/// them, and the residual's conjuncts are judged over the same facts.
pub(crate) fn judge_with(
    state: &mut State<'_>,
    point: Point,
    extra: &[Fact],
    goal: &Relation<ValueId>,
    shortcuts: Shortcuts,
) -> Result<Judgment, StateFailure> {
    let mut facts = state.facts(point)?;
    for fact in extra {
        if !facts.contains(fact) {
            facts.push(fact.clone());
        }
    }
    let (outcome, mut work) = decide_with(state, point, &facts, Some(goal), shortcuts)?;
    let residual = match (&outcome, goal) {
        (Outcome::Proved, _) => Vec::new(),
        (_, Relation::And(parts)) if parts.len() > 1 => {
            let mut left = Vec::new();
            for part in parts {
                let (part_outcome, more) = decide_with(state, point, &facts, Some(part), shortcuts)?;
                work = add(work, more);
                if part_outcome != Outcome::Proved {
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
/// One whose problem is over a ceiling is not [DER-2].
pub(crate) fn contradictory(state: &mut State<'_>, point: Point) -> Result<(bool, Work), StateFailure> {
    let facts = state.facts(point)?;
    contradictory_from(state, point, &facts)
}

#[cfg(test)]
pub(crate) fn contradictory_with(state: &mut State<'_>, point: Point, extra: &[Fact]) -> Result<bool, StateFailure> {
    let mut facts = state.facts(point)?;
    facts.extend_from_slice(extra);
    Ok(contradictory_from(state, point, &facts)?.0)
}

fn contradictory_from(state: &mut State<'_>, point: Point, facts: &[Fact]) -> Result<(bool, Work), StateFailure> {
    match form(state, point, facts, None)? {
        Formed::Over(_) => Ok((false, Work::default())),
        Formed::Problems(problems) => Ok(problems.negation.contradictory()),
    }
}

/// An obligation's problems at a point, or the ceiling they are over.
enum Formed {
    Over(Ceiling),
    Problems(Box<Problems>),
}

/// The problem with the goal's negation, and with the goal held where there
/// is a goal; and the negation's alternatives.
struct Problems {
    negation: Problem,
    affirmed: Option<Problem>,
    negated: Vec<Vec<Literal>>,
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
    let sides = match goal {
        Some(goal) => Some((former.alternatives(goal, false)?, former.alternatives(goal, true)?)),
        None => None,
    };
    close(former, sides)
}

/// A goal's alternatives where it fails, and where it holds.
type Sides = (Vec<Vec<Literal>>, Vec<Vec<Literal>>);

/// A formed problem's two problems: with the alternatives where its goal
/// fails, and with those where it holds; with no goal, the problem alone.
fn close(mut former: Former<'_, '_>, sides: Option<Sides>) -> Result<Formed, StateFailure> {
    let (negated, held) = match sides {
        Some((negated, held)) => (negated, Some(held)),
        None => (vec![Vec::new()], None),
    };
    // Step 1's families are instantiated at the values the goal's literals
    // compare too, its negation's and its own alike; the state's clauses
    // "when G:" are rules already (`Former::fact`), and its range clauses
    // form no instance (C6).
    let mut compared = negated.clone();
    compared.extend(held.iter().flatten().cloned());
    former.open_with(&compared)?;
    let over_instances = former.over_instances;
    let base = former.problem;
    let mut negation = base.clone();
    hold(&mut negation, negated.clone(), true);
    match negation.ceiling(&[]) {
        Some(ceiling) => return Ok(Formed::Over(ceiling)),
        None if over_instances => return Ok(Formed::Over(Ceiling::Instances)),
        None => {}
    }
    let affirmed = held.map(|held| {
        let mut affirmed = base;
        hold(&mut affirmed, held, true);
        affirmed
    });
    Ok(Formed::Problems(Box::new(Problems {
        negation,
        affirmed,
        negated,
    })))
}

/// The problem of `goal`, or of none, over the given facts of the state at
/// `point`, decided: proved where the problem with the goal's negation is
/// contradictory, refuted where the one with the goal is. Within the
/// ceilings, with a goal and the shortcut on, the part of the negation's
/// problem connected to the goal is decided first, and proved where it is
/// contradictory; a build with debug assertions then decides the whole
/// problem too, and a whole problem that is not contradictory is an internal
/// failure, never an outcome. Otherwise the whole problem is decided as with
/// the shortcut off, so the two settings can differ only where the shortcut
/// answers proved.
fn decide_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
    goal: Option<&Relation<ValueId>>,
    shortcuts: Shortcuts,
) -> Result<(Outcome, Work), StateFailure> {
    let formed = form(state, point, facts, goal)?;
    decide_formed(formed, shortcuts == Shortcuts::On && goal.is_some(), || {
        format!("{goal:?} at {point:?}")
    })
}

/// A formed problem decided: proved where the problem with the goal's
/// negation is contradictory, refuted where the one with the goal is. Where
/// `try_shortcut`, the shortcut is tried first, as `decide_with` says; `goal`
/// names the goal in the internal failure a build with debug assertions
/// reports.
fn decide_formed(
    formed: Formed,
    try_shortcut: bool,
    goal: impl Fn() -> String,
) -> Result<(Outcome, Work), StateFailure> {
    let Problems {
        negation,
        affirmed,
        negated,
    } = match formed {
        Formed::Over(ceiling) => return Ok((Outcome::OverCeiling(ceiling), Work::default())),
        Formed::Problems(problems) => *problems,
    };
    let mut work = Work::default();
    if try_shortcut && let Some((proved, more)) = shortcut::decide(&negation, &negated) {
        work = add(work, more);
        if proved {
            work.shortcut += 1;
            if cfg!(debug_assertions) && !negation.contradictory().0 {
                return Err(StateFailure(format!(
                    "the shortcut proves {}, and the whole problem is not contradictory",
                    goal()
                )));
            }
            return Ok((Outcome::Proved, work));
        }
    }
    let (proved, more) = negation.contradictory();
    work = add(work, more);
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

/// Whether two paths that meet where `conditions` all hold are apart
/// [PAR-1, PAR-2]: `Proved` where the one derivation finds the conditions
/// contradictory with the facts, so the places are disjoint; `Refuted` where
/// it derives them all, so the places meet. Each condition's two operand
/// groups are named in the iterations its pair gives, 0 outside two
/// iterations.
///
/// With `iterations`, the problem is formed over two iterations of that loop
/// at the point after its endpoints [PAR-2]: the facts there, and each
/// iteration's binder within the range and different from the other's.
pub(crate) fn meeting(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    conditions: &[(Condition, (u8, u8))],
) -> Result<(Outcome, Work), StateFailure> {
    let (point, mut former) = match iterations {
        Some(iterations) => (iterations.entry, Former::over_iterations(state, iterations.clone())),
        None => (point, Former::new(state, point)),
    };
    let facts = former.state.facts(point)?;
    for fact in &facts {
        former.fact(fact)?;
    }
    if let Some(iterations) = iterations {
        let lower = former.lin(AtomKey::Value(iterations.lower))?;
        let upper = former.lin(AtomKey::Value(iterations.upper))?;
        let mut binders = Vec::with_capacity(2);
        for copy in [1, 2] {
            former.set_copy(copy);
            let binder = former.lin(AtomKey::Value(iterations.counter))?;
            former.hold(
                vec![vec![Literal::at_most(&lower, &binder), Literal::below(&binder, &upper)]],
                true,
            );
            binders.push(binder);
        }
        former.set_copy(0);
        former.hold(vec![vec![Literal::unequal(&binders[0], &binders[1])]], true);
    }
    let mut all = vec![Vec::new()];
    let mut failing = Vec::new();
    for (condition, copies) in conditions {
        let holds = former.condition(*copies, condition, true)?;
        all = all
            .iter()
            .flat_map(|left: &Vec<Literal>| {
                holds.iter().map(move |right| {
                    let mut both = left.clone();
                    both.extend(right.iter().cloned());
                    both
                })
            })
            .collect();
        failing.extend(former.condition(*copies, condition, false)?);
    }
    let goal = || format!("the meeting of {conditions:?} at {point:?}");
    decide_formed(close(former, Some((all, failing)))?, true, goal)
}

/// The work of two decisions together.
pub(crate) fn add(left: Work, right: Work) -> Work {
    Work {
        probes_root: left.probes_root + right.probes_root,
        probes_below: left.probes_below + right.probes_below,
        decided_by_probes: left.decided_by_probes + right.decided_by_probes,
        splits: left.splits + right.splits,
        shortcut: left.shortcut + right.shortcut,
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

/// Whether the facts that hold at `point` are contradictory by the theory
/// step with no branch split [OP-18], over the problem an interval is read
/// from, with the theory step's work: where they are, no interval is read
/// and an operation row publishes nothing [OP-17].
pub(crate) fn contradictory_with_no_split(state: &mut State<'_>, point: Point) -> Result<(bool, TheoryWork), StateFailure> {
    let facts = state.facts(point)?;
    let mut former = Former::new(state, point);
    for fact in &facts {
        former.fact(fact)?;
    }
    former.open()?;
    let units = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    let mut work = TheoryWork::default();
    let contradictory = theory.contradiction(&units, &mut work).is_some();
    Ok((contradictory, work))
}

/// Whether the basis at `point` decides `relation` [DER-3]: the theory step
/// finds its negation contradictory with the facts that hold there with no
/// case and the type ranges of the values they name, no definition opened.
/// With no relation, whether the basis finds the state contradictory.
#[cfg_attr(not(test), expect(dead_code, reason = "the corpus recording and the certificate comparison read the basis; the checker judges through the fact sources' adapter"))]
pub(crate) fn basis(state: &mut State<'_>, point: Point, relation: Option<&Relation<ValueId>>) -> Result<bool, StateFailure> {
    let facts = state.facts(point)?;
    Ok(basis_with(state, point, &facts, relation)?.0)
}

/// Whether the basis at `point`, these facts holding there, decides
/// `relation` [DER-3], or with none finds the facts contradictory, with the
/// theory step's work. The facts that decide a redundant judgment are a part
/// of those at its point [DIAG-1].
pub(crate) fn basis_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[Fact],
    relation: Option<&Relation<ValueId>>,
) -> Result<(bool, TheoryWork), StateFailure> {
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
    let decided = negated.into_iter().all(|alternative| {
        let mut set = given.clone();
        set.extend(alternative.into_iter().map(Unit::given));
        theory.contradiction(&set, &mut work).is_some()
    });
    Ok((decided, work))
}

/// The literals a problem gives with no case.
fn units(problem: &Problem) -> Vec<Unit> {
    problem
        .given
        .iter()
        .map(|given| Unit::given(given.literal.clone()))
        .collect()
}
