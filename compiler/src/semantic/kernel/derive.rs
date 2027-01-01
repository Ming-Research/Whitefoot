//! C3, the one derivation [DER-1]: whether an obligation follows from the
//! facts of the state (C2) at its point, by four fixed steps that always run
//! to completion: instances, definitions, the theory, and the decision.
//!
//! - [`problem`] forms the problem of an obligation from the state: its
//!   facts under their conditions, each value's type range, step 2's
//!   definitions, and the obligation's negation.
//! - [`instances`] is step 1 and the two ceilings [DER-2].
//! - [`search`] decides a finite problem: it settles what follows with no
//!   case assumed, probing a join's choice while it is near, and tries the
//!   cases of every other open item to a fixed depth.
//! - [`theory`] is step 3: equalities solved over the integers, read
//!   congruence, and Fourier-Motzkin over the inequalities, each tightened
//!   as it is written.
//! - [`points`] keeps integer points that answer for the theory step.
//! - [`join`] records each join's bounds [STATE-4].
//! - [`mod@basis`] is the weaker judgment that makes a condition decided and a
//!   certificate redundant [DER-3]: the theory step alone, with no case.
//! - [`shortcut`] is the decision on the part of a problem connected to its
//!   goal, tried before the search of the whole problem; it changes which
//!   work answers proved, never the outcome.
//!
//! A problem's two structural ceilings [DER-2] are the only bounds; nothing
//! counts the derivation's work to select an outcome.

pub(crate) mod basis;
#[cfg(test)]
pub(crate) mod census;
mod held;
pub(crate) mod instances;
pub(crate) mod join;
pub(crate) mod literal;
mod points;
pub(crate) mod problem;
#[cfg(test)]
pub(crate) mod recording;
pub(crate) mod search;
pub(crate) mod shortcut;
pub(crate) mod theory;

#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::rc::Rc;

use super::number::Num;
use super::relation::{DomainAtom, RangeClause, Read, ReadCheck, Relation, Sum, Written, compare};
use super::sources::operations::{constant_domain_value, constant_operand};
use super::state::fact_chain::FactChain;
use super::state::facts::{ClauseRoots, Fact, Instance};
use super::state::loops::CountedLoop;
use super::state::values::{Condition, ValueId};
use super::state::{Point, State, StateFailure};
use crate::ir::IrBlockId;
use basis::{Asked, Basis};
use instances::{ATOMS, Ceiling, Clause, Reads};
use literal::{Lin, Literal};
use problem::{AtomKey, Former, Forming};
use search::{Problem, Work};
pub(crate) use shortcut::Shortcuts;
use theory::{Tags, Theory, TheoryWork, Unit};

/// The facts at one point of a state as the derivation forms them, shared by
/// the obligations judged there one after another: each starts its problem
/// as this one and adds its own goal.
#[derive(Clone, Default)]
pub(crate) struct Judged {
    /// The point, and the state's revision its facts were read at.
    at: Option<(Point, usize)>,
    pub(super) facts: FactChain,
    formed: Option<Rc<Forming<()>>>,
    /// Whether the facts are contradictory, once asked.
    contradictory: Option<bool>,
    /// How many facts were taken from the state, how many problems were
    /// formed over it, and how often it was asked for a contradiction.
    #[cfg(test)]
    pub(crate) taken: usize,
    #[cfg(test)]
    pub(crate) problems: usize,
    #[cfg(test)]
    pub(crate) asked: usize,
}

/// Forms the state's facts at `point`, where they are not those formed last.
fn take_facts(state: &mut State<'_>, point: Point) -> Result<(), StateFailure> {
    let at = Some((point, state.revision()));
    if state.judged.at == at && state.judged.formed.is_some() {
        return Ok(());
    }
    let facts = state.facts_at(point)?;
    let mut former = Former::new(state, point);
    former.domain_state(point, &facts);
    for fact in &facts {
        former.fact(fact)?;
    }
    let (state, formed) = former.over(());
    #[cfg(test)]
    {
        state.judged.taken += facts.len();
    }
    state.judged.at = at;
    state.judged.facts = facts;
    state.judged.formed = Some(Rc::new(formed));
    state.judged.contradictory = None;
    Ok(())
}

/// The problem every obligation at `point` starts as, and the state's facts
/// there.
fn at_point<'s, 'f>(
    state: &'s mut State<'f>,
    point: Point,
) -> Result<(Former<'s, 'f>, FactChain), StateFailure> {
    take_facts(state, point)?;
    let facts = state.judged.facts.clone();
    let formed = match &state.judged.formed {
        Some(formed) => formed.as_ref().clone(),
        None => {
            return Err(StateFailure(
                "the facts at a point are not formed".to_owned(),
            ));
        }
    };
    Ok((formed.over(state).1, facts))
}

/// What the derivation found of one obligation [DER-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Outcome {
    Proved,
    Refuted,
    /// Neither derived: the joins whose choice is undecided once the
    /// problem's own literals have settled, newest first.
    Open {
        undecided: Vec<IrBlockId>,
    },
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
#[cfg(test)]
pub(crate) fn judge(
    state: &mut State<'_>,
    point: Point,
    goal: &Relation<ValueId>,
) -> Result<Judgment, StateFailure> {
    judge_with(state, point, &[], goal, Shortcuts::On)
}

/// The derivation's tests with facts known to translate.
#[cfg(test)]
pub(crate) fn judge_with(
    state: &mut State<'_>,
    point: Point,
    extra: &[Fact],
    goal: &Relation<ValueId>,
    shortcuts: Shortcuts,
) -> Result<Judgment, StateFailure> {
    try_judge_in(state, point, None, extra, goal, shortcuts)?
        .ok_or_else(|| StateFailure("the problem has an unsupported range clause".to_owned()))
}

/// Derives `goal` at `point` with every fact of `extra` holding as well as
/// the state's [DER-1], the shortcut tried first where `shortcuts` is on: a
/// certificate adds its steps to its target's problem this way [PRF-1], and
/// a routed postcondition is judged where its result holds its variant
/// [REL-6]. The extra facts enter this problem alone, the state keeps none of
/// them, and the residual's conjuncts are judged over the same facts. Over
/// two iterations of `iterations`, where there are any [PAR-2]: each
/// iteration's binder is within the loop's range, the two differ, and a value
/// that names an iteration's binder names its own.
pub(crate) fn try_judge_in(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    extra: &[Fact],
    goal: &Relation<ValueId>,
    shortcuts: Shortcuts,
) -> Result<Option<Judgment>, StateFailure> {
    let Some((outcome, mut work)) = decide_with(
        state,
        point,
        iterations,
        extra,
        Some(Posed::Relation(goal)),
        shortcuts,
    )?
    else {
        return Ok(None);
    };
    let residual = match (&outcome, goal) {
        (Outcome::Proved, _) => Vec::new(),
        (_, Relation::And(parts)) if parts.len() > 1 => {
            let mut left = Vec::new();
            for part in parts {
                let Some((part_outcome, more)) = decide_with(
                    state,
                    point,
                    iterations,
                    extra,
                    Some(Posed::Relation(part)),
                    shortcuts,
                )?
                else {
                    return Ok(None);
                };
                work = add(work, more);
                if part_outcome != Outcome::Proved {
                    left.push(part.clone());
                }
            }
            left
        }
        _ => vec![goal.clone()],
    };
    Ok(Some(Judgment {
        outcome,
        residual,
        work,
    }))
}

/// What a problem is formed to derive. A clause is checked at arbitrary
/// bound variables, an instance at its written values [REL-6, PRF-2].
#[derive(Clone, Copy, Debug)]
pub(crate) enum Posed<'g> {
    Relation(&'g Relation<ValueId>),
    Instance(&'g Instance),
    Argument(&'g ReadCheck<Read>),
    Clause(&'g RangeClause<Read>, Point, &'g ClauseRoots),
    Endpoint {
        clause: &'g RangeClause<Read>,
        at: Point,
        roots: &'g ClauseRoots,
        scope: usize,
        check: &'g ReadCheck<Read>,
    },
}

/// A range judgment retains the first failed endpoint condition even
/// when its two sides would normalize to a constant [REL-6].
pub(crate) struct RangeJudgment {
    pub(crate) outcome: Outcome,
    pub(crate) endpoint: Option<String>,
    pub(crate) work: Work,
}

/// A fact or goal outside the template language stops the whole judgment.
/// Over two iterations of `iterations`, where there are any [PAR-2], as
/// [`try_judge_in`] says.
pub(crate) fn decide_goal_in(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    extra: &[Fact],
    goal: Posed<'_>,
    shortcuts: Shortcuts,
) -> Result<Option<RangeJudgment>, StateFailure> {
    // Each endpoint is owed before the clause, in the same state and
    // with its own DER-2 ceilings. Neither an assumed fact nor a written
    // instance has this obligation again [REL-4, REL-6, PRF-2].
    let mut work = Work::default();
    if let Posed::Clause(clause, at, roots) = goal {
        for endpoint in &clause.endpoints {
            for check in &endpoint.checks {
                let atom = Posed::Endpoint {
                    clause,
                    at,
                    roots,
                    scope: endpoint.scope,
                    check,
                };
                let Some((outcome, more)) =
                    decide_with(state, point, iterations, extra, Some(atom), shortcuts)?
                else {
                    return Ok(None);
                };
                work = add(work, more);
                if outcome != Outcome::Proved {
                    return Ok(Some(RangeJudgment {
                        outcome,
                        endpoint: Some(check.spelling.clone()),
                        work,
                    }));
                }
            }
        }
        // A clause of ranges alone owes nothing more.
        if clause.conclusions.is_empty() {
            return Ok(Some(RangeJudgment {
                outcome: Outcome::Proved,
                endpoint: None,
                work,
            }));
        }
    }
    Ok(
        decide_with(state, point, iterations, extra, Some(goal), shortcuts)?.map(
            |(outcome, more)| RangeJudgment {
                outcome,
                endpoint: None,
                work: add(work, more),
            },
        ),
    )
}

/// Whether the state at `point` is contradictory to the derivation: its
/// problem with no obligation is refuted [DER-1]. One state is asked once.
/// One whose problem is over a ceiling is not [DER-2].
pub(crate) fn contradictory(
    state: &mut State<'_>,
    point: Point,
) -> Result<(bool, Work), StateFailure> {
    take_facts(state, point)?;
    if let Some(contradictory) = state.judged.contradictory {
        return Ok((contradictory, Work::default()));
    }
    let (contradictory, work) = contradictory_from(state, point, &[])?.unwrap_or_default();
    #[cfg(test)]
    {
        state.judged.asked += 1;
    }
    state.judged.contradictory = Some(contradictory);
    Ok((contradictory, work))
}

/// [`contradictory`] with the facts `extra` beside those that hold there.
pub(crate) fn contradictory_with(
    state: &mut State<'_>,
    point: Point,
    extra: &[Fact],
) -> Result<bool, StateFailure> {
    Ok(expressed_contradiction(state, point, extra)?.unwrap_or_default())
}

/// [`contradictory_with`]; `None` where the problem cannot express a fact, so
/// that the state may be contradictory without its being found.
pub(crate) fn expressed_contradiction(
    state: &mut State<'_>,
    point: Point,
    extra: &[Fact],
) -> Result<Option<bool>, StateFailure> {
    Ok(contradictory_from(state, point, extra)?.map(|(contradictory, _)| contradictory))
}

/// Whether the state's facts at `point` and `extra` are contradictory; `None`
/// where the problem cannot express one of them.
fn contradictory_from(
    state: &mut State<'_>,
    point: Point,
    extra: &[Fact],
) -> Result<Option<(bool, Work)>, StateFailure> {
    match form(state, point, None, extra, None)? {
        None => Ok(None),
        Some(Formed::Over(_)) => Ok(Some((false, Work::default()))),
        Some(Formed::Problems(problems)) => {
            #[cfg(test)]
            census::problem(false, problems.negation.size());
            Ok(Some(problems.negation.contradictory()))
        }
    }
}

/// The problem of the negation of `goal` at `point`, as the derivation
/// decides it.
#[cfg(test)]
pub(crate) fn negated_problem(
    state: &mut State<'_>,
    point: Point,
    goal: &Relation<ValueId>,
) -> Result<Problem, StateFailure> {
    match form(state, point, None, &[], Some(Posed::Relation(goal)))? {
        Some(Formed::Problems(problems)) => Ok(problems.negation),
        _ => Err(StateFailure(
            "the goal has no problem within the ceilings".to_owned(),
        )),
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

/// The problems of `goal`, or of none, over the state's facts at `point` and
/// `extra`; `None` for a range clause the problem cannot express.
fn form(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    extra: &[Fact],
    goal: Option<Posed<'_>>,
) -> Result<Option<Formed>, StateFailure> {
    #[cfg(test)]
    {
        state.judged.problems += 1;
    }
    let (mut former, facts) = match iterations {
        Some(iterations) => {
            let facts = state.facts_at(point)?;
            let mut former = Former::over_iterations(state, iterations.clone());
            former.domain_state(point, &facts);
            for fact in &facts {
                former.fact(fact)?;
            }
            (former, facts)
        }
        None => at_point(state, point)?,
    };
    let mut added = HashSet::new();
    for fact in extra {
        if !facts.contains(fact) && added.insert(fact) {
            former.fact(fact)?;
        }
    }
    if let Some(iterations) = iterations {
        hold_iterations(&mut former, iterations)?;
    }
    let closing = match goal {
        Some(Posed::Relation(goal)) => Closing::Relation(goal),
        Some(Posed::Instance(instance)) => match former.instance_goal(instance)? {
            Some((clause, tuple)) => Closing::Instance(clause, tuple),
            None => return Ok(None),
        },
        Some(Posed::Clause(clause, at, roots)) => match former.clause(clause, at, roots)? {
            Some(clause) => Closing::Clause(clause),
            None => return Ok(None),
        },
        Some(Posed::Argument(check)) => match former.read_goal(None, point, &Vec::new(), check)? {
            Some(clause) => Closing::Instance(clause, Vec::new()),
            None => return Ok(None),
        },
        Some(Posed::Endpoint {
            clause,
            at,
            roots,
            scope,
            check,
        }) => match former.read_goal(Some((clause, scope)), at, roots, check)? {
            Some(clause) => Closing::Clause(clause),
            None => return Ok(None),
        },
        None => Closing::Alone,
    };
    close(former, closing)
}

/// A goal's alternatives where it fails, and where it holds.
type Sides = (Vec<Vec<Literal>>, Vec<Vec<Literal>>);

/// What a formed problem is closed with.
enum Closing<'g> {
    /// No goal: the problem alone.
    Alone,
    Relation(&'g Relation<ValueId>),
    /// Alternatives over the atoms the problem already names.
    Sides(Sides),
    /// An instance of a clause at its values' expressions, whose
    /// alternatives are formed once the problem's atoms are.
    Instance(Clause, Vec<Lin>),
    Clause(Clause),
}

impl Closing<'_> {
    /// The alternatives where the goal holds, or where it fails, named in
    /// `former`: a combination one side names is no atom of the other's
    /// problem [DER-1, DER-2]. `None` for a goal over a range clause, and for
    /// none.
    fn side(
        &self,
        former: &mut Former<'_, '_>,
        holds: bool,
    ) -> Result<Option<Vec<Vec<Literal>>>, StateFailure> {
        Ok(match self {
            Closing::Relation(goal) => Some(vec![former.literals(goal, holds)?]),
            Closing::Sides((fails, held)) => {
                Some(former.one_way(if holds { held } else { fails }.clone())?)
            }
            Closing::Alone | Closing::Instance(..) | Closing::Clause(_) => None,
        })
    }
}

/// An obligation whose problem with the goal's negation is over `ceiling`.
#[cfg_attr(
    not(test),
    expect(unused_variables, reason = "only the test counts read the problem")
)]
fn formed_over(negation: &Problem, ceiling: Ceiling) -> Formed {
    #[cfg(test)]
    census::problem(true, negation.size());
    Formed::Over(ceiling)
}

/// A formed problem's two problems: with the alternatives where its goal
/// fails, and with those where it holds; with no goal, the problem alone.
/// With no range clause the facts' values are opened once for both, and each
/// problem then names and opens its own side of the goal.
fn close(mut former: Former<'_, '_>, closing: Closing<'_>) -> Result<Option<Formed>, StateFailure> {
    let Some((clauses, instances)) = former.range_clauses()? else {
        return Ok(None);
    };
    if !clauses.is_empty()
        || !instances.is_empty()
        || matches!(closing, Closing::Instance(..) | Closing::Clause(_))
    {
        return close_ranged(former, closing, &clauses, &instances);
    }
    former.open_values()?;
    let most_atoms = former.state.ceiling();
    let (state, formed) = former.over(());
    let mut negation = formed.clone().over(&mut *state).1;
    let negated = match closing.side(&mut negation, false)? {
        Some(negated) => {
            negation.open_with(&negated)?;
            negation.hold(negated.clone(), true);
            negated
        }
        None => {
            negation.open_with(&[])?;
            vec![Vec::new()]
        }
    };
    if negation.over_atoms || negation.problem.size() > most_atoms {
        return Ok(Some(formed_over(&negation.problem, Ceiling::Atoms)));
    }
    if negation.over_instances {
        return Ok(Some(formed_over(&negation.problem, Ceiling::Instances)));
    }
    let negation = negation.problem;
    let mut former = formed.over(state).1;
    let affirmed = match closing.side(&mut former, true)? {
        Some(held) => {
            former.open_with(&held)?;
            former.hold(held, true);
            // One over a ceiling refutes nothing.
            let over =
                former.over_atoms || former.over_instances || former.problem.size() > most_atoms;
            (!over).then_some(former.problem)
        }
        None => None,
    };
    Ok(Some(Formed::Problems(Box::new(Problems {
        negation,
        affirmed,
        negated,
    }))))
}

/// [`close`] where a fact or the goal is a range clause. Step 1 forms the
/// instances of the state's clauses at the reads the problem holds, and the
/// instances its facts state at written values. The goal's own literals
/// select reads too, so the problem where it fails and the one where it holds
/// each form their own instances and open their own values.
fn close_ranged(
    former: Former<'_, '_>,
    closing: Closing<'_>,
    clauses: &[Clause],
    instances: &[(Clause, Vec<Lin>)],
) -> Result<Option<Formed>, StateFailure> {
    let most_atoms = former.state.ceiling();
    // The problem with the goal's negation and the one with the goal name
    // different values, so each opens its own.
    let (state, formed) = former.over(());
    let mut negation = formed.clone().over(&mut *state).1;
    let own = closing.side(&mut negation, false)?;
    hold_written(&mut negation, instances)?;
    let fails = match &closing {
        Closing::Alone | Closing::Relation(_) | Closing::Sides(_) => {
            own.unwrap_or_else(|| vec![Vec::new()])
        }
        // Each alternative names a conclusion's guards and its negation.
        // This includes an argument's own read condition [REL-4].
        Closing::Instance(clause, tuple) => negation.instance_fails(clause, tuple)?,
        Closing::Clause(clause) => {
            // A counterexample chooses one tuple in the ranges where the
            // guards and definedness hold and a conclusion fails [REL-4].
            let mut tuple = Vec::with_capacity(clause.ranges.len());
            for position in 0..clause.ranges.len() {
                let position = u32::try_from(position)
                    .map_err(|_| StateFailure("too many bound variables".to_owned()))?;
                let binder = negation.state.binder(position)?;
                tuple.push(negation.lin(AtomKey::Value(binder))?);
            }
            negation.instance_fails(clause, &tuple)?
        }
    };
    // Written instances are already part of the problem when step 1
    // selects the values for each family [DER-1, PRF-1]. A goal's
    // literals select values too, without being assumed as facts.
    let compared = match &closing {
        Closing::Relation(_) | Closing::Sides(_) | Closing::Instance(..) => fails.clone(),
        Closing::Alone | Closing::Clause(_) => Vec::new(),
    };
    let negated = negation.one_way(fails)?;
    negation.open_values()?;
    negation.hold(negated.clone(), true);
    let ceiling = negation.ceiling(clauses, most_atoms, &compared)?;
    if negation.over_atoms {
        return Ok(Some(formed_over(&negation.problem, Ceiling::Atoms)));
    }
    if let Some(ceiling) = ceiling.or(negation.over_instances.then_some(Ceiling::Instances)) {
        return Ok(Some(formed_over(&negation.problem, ceiling)));
    }
    negation.bypasses()?;
    let negation = negation.problem;
    if matches!(closing, Closing::Alone) {
        return Ok(Some(Formed::Problems(Box::new(Problems {
            negation,
            affirmed: None,
            negated,
        }))));
    }
    let mut former = formed.over(state).1;
    let held = closing.side(&mut former, true)?;
    hold_written(&mut former, instances)?;
    let compared = match (&closing, &held) {
        (Closing::Instance(clause, tuple), _) => former.instance_fails(clause, tuple)?,
        (_, held) => held.clone().unwrap_or_default(),
    };
    former.open_values()?;
    let ceiling = match closing {
        Closing::Alone => None,
        Closing::Relation(_) | Closing::Sides(_) => {
            former.hold(held.unwrap_or_default(), true);
            former.ceiling(clauses, most_atoms, &compared)?
        }
        Closing::Instance(clause, tuple) => {
            hold_written(&mut former, &[(clause, tuple)])?;
            former.ceiling(clauses, most_atoms, &compared)?
        }
        Closing::Clause(clause) => {
            let clauses = clauses.iter().cloned().chain([clause]).collect::<Vec<_>>();
            former.ceiling(&clauses, most_atoms, &compared)?
        }
    };
    // One over a ceiling refutes nothing.
    let affirmed = if ceiling.is_none() && !former.over_atoms && !former.over_instances {
        former.bypasses()?;
        Some(former.problem)
    } else {
        None
    };
    Ok(Some(Formed::Problems(Box::new(Problems {
        negation,
        affirmed,
        negated,
    }))))
}

/// Adds the instances the facts state at written values [PRF-2]. Definitions
/// are opened first, so an instance reuses a read they name, one reached
/// through a join included.
fn hold_written(
    former: &mut Former<'_, '_>,
    instances: &[(Clause, Vec<Lin>)],
) -> Result<(), StateFailure> {
    former.open_values()?;
    for (clause, tuple) in instances {
        let rules = former.instance(clause, tuple)?;
        former
            .problem
            .rules
            .extend(rules.into_iter().map(|(_, rule)| rule));
    }
    Ok(())
}

/// The problem of `goal`, or of none, over the facts of the state at `point`
/// and `extra`, decided: proved where the problem with the goal's negation is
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
    iterations: Option<&CountedLoop>,
    extra: &[Fact],
    goal: Option<Posed<'_>>,
    shortcuts: Shortcuts,
) -> Result<Option<(Outcome, Work)>, StateFailure> {
    // A clause whose conclusions are more than a problem's atoms holds only
    // where no tuple of its ranges meets its guards: each other tuple's
    // problem names every conclusion [DER-2].
    if let Some(Posed::Clause(clause, at, roots)) = goal
        && (clause.conclusions.len() > ATOMS
            || clause.conclusions.iter().any(Relation::names_unlisted))
    {
        let empty = RangeClause {
            conclusions: vec![compare(
                &Sum::constant(Num::ONE),
                Written::LessEqual,
                &Sum::constant(Num::from(0)),
            )],
            conclusion_reads: vec![Vec::new()],
            ..clause.clone()
        };
        let empty = decide_with(
            state,
            point,
            iterations,
            extra,
            Some(Posed::Clause(&empty, at, roots)),
            shortcuts,
        )?;
        return Ok(empty.map(|(outcome, work)| match outcome {
            Outcome::Proved => (outcome, work),
            _ => {
                #[cfg(test)]
                census::problem(true, clause.conclusions.len());
                (Outcome::OverCeiling(Ceiling::Atoms), work)
            }
        }));
    }
    let Some(formed) = form(state, point, iterations, extra, goal)? else {
        return Ok(None);
    };
    decide_formed(formed, shortcuts == Shortcuts::On && goal.is_some(), || {
        format!("{goal:?} at {point:?}")
    })
    .map(Some)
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
    #[cfg(test)]
    census::problem(false, negation.size());
    let mut work = Work::default();
    if try_shortcut && let Some((proved, more)) = shortcut::decide(&negation, &negated) {
        work = add(work, more);
        if proved {
            work.shortcut += 1;
            if cfg!(debug_assertions) && !contradictory_again(&negation) {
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

/// Whether the whole of a problem the shortcut proved is contradictory, asked
/// by a build with debug assertions alone: no work of the derivation.
fn contradictory_again(negation: &Problem) -> bool {
    #[cfg(test)]
    let before = theory::counted::take();
    let contradictory = negation.contradictory().0;
    #[cfg(test)]
    theory::counted::put(before);
    contradictory
}

/// Whether two steps that meet where `condition` holds are apart [OWN-7,
/// PAR-1, PAR-2]: `Proved` where the one derivation finds the condition
/// contradictory with the facts, so the steps are apart; `Refuted` where it
/// derives it, so they meet. The condition's two operand groups are named in
/// the iterations it is given with, 0 outside two iterations.
///
/// With `iterations`, the problem is formed over two iterations of that loop
/// at the point after its endpoints [PAR-2]: the facts there, and each
/// iteration's binder within the range and different from the other's. Each
/// entry of `reached` is an iteration and a point in it, the iteration's own
/// access, whose facts hold of that iteration as well [PAR-1].
pub(crate) fn meeting(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    reached: &[(u8, Point)],
    condition: &(Condition, (u8, u8)),
) -> Result<(Outcome, Work), StateFailure> {
    meeting_with(state, point, iterations, reached, &[], condition)
}

/// Whether steps of two adjacent statements surely meet at `point` where
/// `condition` holds, as [`meeting`] answers `Refuted`, asked first of the
/// part of the problem connected to the condition: where that part does not
/// derive the condition the answer is no, though the whole problem might. So a
/// condition most problems leave open costs no search of the facts that do not
/// name its operands.
pub(crate) fn surely_meeting(
    state: &mut State<'_>,
    point: Point,
    condition: &(Condition, (u8, u8)),
) -> Result<bool, StateFailure> {
    let (point, mut former) = meeting_former(state, point, None, &[], &[])?;
    let (all, failing) = meeting_sides(&mut former, condition)?;
    let formed = close(former, Closing::Sides((all, failing.clone())))?.ok_or_else(|| {
        StateFailure("a permission problem has an unsupported range clause".to_owned())
    })?;
    let Formed::Problems(problems) = &formed else {
        return Ok(false);
    };
    let Some(affirmed) = &problems.affirmed else {
        return Ok(false);
    };
    if matches!(shortcut::decide(affirmed, &failing), Some((false, _))) {
        return Ok(false);
    }
    // Contradictory facts derive the condition and its negation, and then the
    // steps are apart.
    let goal = || format!("the meeting of {condition:?} at {point:?}");
    Ok(decide_formed(formed, true, goal)?.0 == Outcome::Refuted)
}

/// The iterations' range and distinctness [PAR-2]: each iteration's binder
/// within the loop's range, and the two binders different.
fn hold_iterations(
    former: &mut Former<'_, '_>,
    iterations: &CountedLoop,
) -> Result<(), StateFailure> {
    let lower = former.lin(AtomKey::Value(iterations.lower))?;
    let upper = former.lin(AtomKey::Value(iterations.upper))?;
    let mut binders = Vec::with_capacity(2);
    for copy in [1, 2] {
        former.set_copy(copy);
        let binder = former.lin(AtomKey::Value(iterations.counter))?;
        former.hold(
            vec![vec![
                Literal::at_most(&lower, &binder),
                Literal::below(&binder, &upper),
            ]],
            true,
        );
        binders.push(binder);
    }
    former.set_copy(0);
    let apart = if iterations.ordered {
        Literal::below(&binders[0], &binders[1])
    } else {
        Literal::unequal(&binders[0], &binders[1])
    };
    former.hold(vec![vec![apart]], true);
    Ok(())
}

/// The problem a meeting is formed over: the facts of the state at the
/// point of `iterations`' entry, or at `point` with none, those each
/// iteration has at its point of `reached` [PAR-1], and the instances of
/// `extra` holding as well [PRF-1], the iterations' range and distinctness
/// [PAR-2].
fn meeting_former<'s, 'f>(
    state: &'s mut State<'f>,
    point: Point,
    iterations: Option<&CountedLoop>,
    reached: &[(u8, Point)],
    extra: &[Fact],
) -> Result<(Point, Former<'s, 'f>), StateFailure> {
    let (point, mut former) = match iterations {
        Some(iterations) => (
            iterations.entry,
            Former::over_iterations(state, iterations.clone()),
        ),
        None => (point, Former::new(state, point)),
    };
    let facts = former.state.facts_at(point)?;
    former.domain_state(point, &facts);
    for fact in facts
        .iter()
        .chain(extra.iter().filter(|fact| !facts.contains(fact)))
    {
        former.fact(fact)?;
    }
    // Each access's own iteration's facts, named in that iteration.
    for (copy, at) in reached {
        former.set_copy(*copy);
        former.reach(at.block);
        let own = former.state.facts_at(*at)?;
        former.domain_state(*at, &own);
        for fact in own.since(&own.common(&facts)) {
            if !facts.contains(fact) {
                former.fact(fact)?;
            }
        }
    }
    former.set_copy(0);
    if let Some(iterations) = iterations {
        hold_iterations(&mut former, iterations)?;
    }
    Ok((point, former))
}

/// The alternatives where the condition holds, and where it fails.
fn meeting_sides(
    former: &mut Former<'_, '_>,
    (condition, copies): &(Condition, (u8, u8)),
) -> Result<Sides, StateFailure> {
    Ok((
        former.condition(*copies, condition, true)?,
        former.condition(*copies, condition, false)?,
    ))
}

/// [`meeting`] with the facts of `extra` holding as well as the state's: a
/// separation certificate's steps [PRF-1, PAR-3].
pub(crate) fn meeting_with(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    reached: &[(u8, Point)],
    extra: &[Fact],
    condition: &(Condition, (u8, u8)),
) -> Result<(Outcome, Work), StateFailure> {
    let (point, mut former) = meeting_former(state, point, iterations, reached, extra)?;
    let (all, failing) = meeting_sides(&mut former, condition)?;
    let goal = || format!("the meeting of {condition:?} at {point:?}");
    let problem = close(former, Closing::Sides((all, failing)))?.ok_or_else(|| {
        StateFailure("a permission problem has an unsupported range clause".to_owned())
    })?;
    decide_formed(problem, true, goal)
}

/// Whether the basis decides that two steps that meet where `condition` holds
/// do not meet over two iterations of `iterations` [DER-3, PRF-1]: the
/// theory step finds each alternative where it holds contradictory with the
/// facts that hold with no case, those each iteration has at its point of
/// `reached` among them [PAR-1], the iterations' range and distinctness and
/// the type ranges, no definition opened.
pub(crate) fn meeting_basis(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    reached: &[(u8, Point)],
    condition: &(Condition, (u8, u8)),
) -> Result<bool, StateFailure> {
    let (_, mut former) = meeting_former(state, point, iterations, reached, &[])?;
    let (all, _) = meeting_sides(&mut former, condition)?;
    former.ranges()?;
    let given = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    let mut work = TheoryWork::default();
    Ok(all.into_iter().all(|alternative| {
        let mut set = given.clone();
        set.extend(alternative.into_iter().map(Unit::given));
        theory.contradiction(&set, &mut work).is_some()
    }))
}

/// Whether the facts two accesses are judged with are contradictory, so that
/// the members cannot make both [PAR-1, DER-1]: with the facts
/// of `steps` as [`meeting_with`] forms them, and with none by the basis as
/// [`meeting_basis`] asks it. Facts over a ceiling, which is given beside the
/// answer, or with a range clause no problem expresses, are not [DER-2].
pub(crate) fn never_together(
    state: &mut State<'_>,
    point: Point,
    iterations: Option<&CountedLoop>,
    reached: &[(u8, Point)],
    steps: Option<&[Fact]>,
) -> Result<(bool, Option<Ceiling>), StateFailure> {
    let (_, mut former) =
        meeting_former(state, point, iterations, reached, steps.unwrap_or_default())?;
    if steps.is_none() {
        former.ranges()?;
        let theory = Theory {
            atoms: &former.problem.atoms,
        };
        let contradiction =
            theory.contradiction(&units(&former.problem), &mut TheoryWork::default());
        return Ok((contradiction.is_some(), None));
    }
    Ok(match close(former, Closing::Alone)? {
        None => (false, None),
        Some(Formed::Over(ceiling)) => (false, Some(ceiling)),
        Some(Formed::Problems(problems)) => (problems.negation.contradictory().0, None),
    })
}

/// The work of two decisions together.
pub(crate) fn add(left: Work, right: Work) -> Work {
    Work {
        probes: left.probes + right.probes,
        decided_by_probes: left.decided_by_probes + right.decided_by_probes,
        trials: left.trials + right.trials,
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
    let mut former = at_point(state, point)?.0.with_no_truths();
    let form = former.lin(AtomKey::Value(value))?;
    former.open()?;
    let units = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    Ok(theory.bounds(&units, &form, &mut TheoryWork::default()))
}

/// The value of `atom` over operands that `facts`, but those numbered `out`,
/// give one value each [OP-17], with the numbers of the facts that do.
pub(crate) fn constant_atom(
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
            let Some((part, by)) = constant_with(state, point, facts, out, *value, range)? else {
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

/// The one integer in `range` that `value` can be by its [`interval`], where
/// `facts` hold but those numbered `out`, with the numbers of the facts that
/// bound it so; `None` where it can be another or none.
pub(crate) fn constant_with(
    state: &mut State<'_>,
    point: Point,
    facts: &[&Fact],
    out: &Tags,
    value: ValueId,
    range: (i128, i128),
) -> Result<Option<(Num, Tags)>, StateFailure> {
    let mut former = Former::new(state, point).with_no_truths();
    let form = former.lin(AtomKey::Value(value))?;
    let mut owners = Vec::new();
    for (number, fact) in facts
        .iter()
        .enumerate()
        .filter(|(number, _)| !out.contains(*number))
    {
        former.fact(fact)?;
        owners.resize(former.problem.given.len(), Some(number));
    }
    former.open()?;
    let mut units = units(&former.problem);
    for (unit, owner) in units.iter_mut().zip(owners) {
        unit.tags = owner.map(Tags::single).unwrap_or_default();
    }
    let at = |bound: &Num| Lin::constant(bound.clone());
    units.push(Unit::given(Literal::at_most(
        &at(&Num::from(range.0)),
        &form,
    )));
    units.push(Unit::given(Literal::at_most(
        &form,
        &at(&Num::from(range.1)),
    )));
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    let mut work = TheoryWork::default();
    let Some((Some(low), Some(high))) = theory.bounds(&units, &form, &mut work) else {
        return Ok(None);
    };
    if low != high {
        return Ok(None);
    }
    // Each side rests on what refutes the values past it.
    let one = Num::from(1);
    let mut rests = Tags::default();
    for past in [
        Literal::at_most(&form, &at(&low.minus(&one))),
        Literal::at_most(&at(&high.plus(&one)), &form),
    ] {
        let mut set = units.clone();
        set.push(Unit::given(past));
        let Some(side) = theory.contradiction(&set, &mut work) else {
            return Err(StateFailure(
                "a value past its interval is not refuted".to_owned(),
            ));
        };
        rests.union(&side);
    }
    Ok(Some((low, rests)))
}

/// Whether the facts that hold at `point` are contradictory by the theory
/// step with no case tried [OP-18], over the problem an interval is read
/// from, with the theory step's work: where they are, no interval is read
/// and an operation row publishes nothing [OP-17].
pub(crate) fn contradictory_with_no_case(
    state: &mut State<'_>,
    point: Point,
) -> Result<(bool, TheoryWork), StateFailure> {
    let mut former = at_point(state, point)?.0.with_no_truths();
    former.open()?;
    let units = units(&former.problem);
    let theory = Theory {
        atoms: &former.problem.atoms,
    };
    let mut work = TheoryWork::default();
    let contradictory = theory.contradiction(&units, &mut work).is_some();
    Ok((contradictory, work))
}

/// Whether the basis at `point` decides `relation` [DER-3], or with no
/// relation, whether it finds the state contradictory.
#[cfg(test)]
pub(crate) fn basis(
    state: &mut State<'_>,
    point: Point,
    relation: Option<&Relation<ValueId>>,
) -> Result<bool, StateFailure> {
    let facts = state.facts_at(point)?;
    Ok(basis_with(state, point, &facts, relation)?.0)
}

/// Whether the basis at `point`, these facts holding there, decides
/// `relation` [DER-3], or with none finds the facts contradictory, with the
/// theory step's work.
pub(crate) fn basis_with<'x>(
    state: &mut State<'_>,
    point: Point,
    facts: impl IntoIterator<Item = &'x Fact>,
    relation: Option<&Relation<ValueId>>,
) -> Result<(bool, TheoryWork), StateFailure> {
    let facts = facts.into_iter().collect::<Vec<_>>();
    let asked = relation.map(Asked::Relation);
    let (mut basis, ids) = Basis::new(state, point, &facts, asked.as_slice(), &mut |_, _, _| {
        Ok(None)
    })?;
    let decided = match ids.as_slice() {
        [id] => basis.decides(*id),
        _ => basis.contradictory(),
    };
    Ok((decided, basis.work))
}

/// The literals a problem gives with no case.
fn units(problem: &Problem) -> Vec<Unit> {
    problem
        .given
        .iter()
        .map(|given| Unit::given(given.literal.clone()))
        .collect()
}
