//! A counted loop's separation certificate [PAR-3]: the obligation that, for
//! any two distinct values of the binder within its range, each pair of
//! accesses of the two iterations of which one writes is disjoint or a pair
//! of accumulating accesses of one cell whose reads and writes lie in the
//! loop body. A call's accesses are its declared row, and no other
//! function's body bears on the verdict.
//!
//! A certificate is judged in a state of its own that the fact sources have
//! been run over: each pair of accesses is judged under what its two
//! iterations themselves establish, their branch conditions included
//! [PAR-1], and a step names a range requirement or a loop's range
//! invariant, which are facts of that state [PRF-1]. The certified loop's own
//! header invariants are no facts of it, since they hold at an iteration
//! because the iterations before it completed [PAR-2], and an invariant of a
//! loop inside it or what a call in it ensures is a fact only where the
//! iteration derives what that rests on itself [PAR-1]. The steps are formed
//! with the certificate's two iteration names, each derived in the problem
//! of the two iterations, and then added to the problem of each pair of
//! accesses. A certificate that does not hold rejects, at the certificate,
//! with the first pair of accesses left overlapping in the order the pairs
//! are judged, whose own disposition selects the repair. Where a source could
//! not form a fact the state holds fewer facts than the function's, so only
//! what no fact decides is a verdict: what a fact could change is unproved.

use std::collections::HashSet;

use super::super::super::check::repairs::apart_overlap_repair;
use super::super::certificate::recording::NotPosed;
use super::super::certificate::rejection::{Condition, Rejection as Prf};
use super::super::certificate::{self, Owed};
use super::super::derive::{self, Shortcuts};
use super::super::sources::derivation::{Derivation as Deriving, Judged, One};
use super::super::sources::{self, Alone, Context, Vacuity};
use super::super::state::facts::Fact;
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::{Point, State, StateFailure};
use super::accumulate::{Met, Tags, accumulating};
use super::judge::{Decide, Members, iteration_roots, mets, pairs};
use super::members::Tree;
use super::{AccessSite, Apart, Body, Disposition, Overlapping, Program, Verdict};
use crate::NodePath;
use crate::ir::{IrRegionId, IrRootId};
use crate::semantic::model::CheckedLoopId;
use crate::semantic::range_facts::CheckedApart;

/// The counted loop a certificate is written on.
pub(super) struct Loop {
    pub(super) id: CheckedLoopId,
    pub(super) region: IrRegionId,
    /// Whether the permission's state freed the loop's binder [PAR-2].
    pub(super) freed: bool,
}

/// The verdict of the certificate the loop `at` carries, if it carries one. A
/// failure of the state it is judged in is the certificate's gap, and the
/// result is no `Result`, so no failure reaches the function's other
/// verdicts.
pub(super) fn judge(program: &Program<'_>, body: &Body, tree: &Tree<'_>, at: Loop) -> Option<Apart> {
    let certificate = body.function.range_facts.loops.get(&at.id)?.apart.as_ref()?;
    Some(contained(attempt(program, body, tree, (at.region, at.freed), certificate)))
}

/// The verdict of a certificate from the result of judging it in
/// the state of its own: a failure of that state is the certificate's gap and
/// reaches no other verdict of the function.
pub(crate) fn contained(result: Result<Apart, StateFailure>) -> Apart {
    result.unwrap_or_else(|failure| Apart::Gap(failure.0))
}

/// Whether a pair of the verdict is refuted.
fn refuted(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::NotGranted(Overlapping {
            disposition: Disposition::Refuted,
            ..
        })
    )
}

/// The verdict of a certificate, judged in the state of the function's fact
/// sources [PRF-1], where a failure of that state is the caller's to contain.
fn attempt(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    (region, freed): (IrRegionId, bool),
    certificate: &CheckedApart,
) -> Result<Apart, StateFailure> {
    let function = &body.function;
    let Some(read) = &body.sourced else {
        return Ok(Apart::Gap("the fact sources of the function were not kept".to_owned()));
    };
    // The unit's contract table keeps a certificate that has steps, whether or
    // not the active checker's instance of the function states anything for it.
    let written = read.contracts.certificate(function.id, &certificate.node);
    if written.is_none() && !certificate.uses.is_empty() {
        return Ok(Apart::Gap("the unit's contract table holds no certificate for it".to_owned()));
    }
    let steps = match written.map_or_else(|| Ok(Vec::new()), |written| read.contracts.steps(function.id, written)) {
        Ok(steps) => steps,
        Err(NotPosed::Retired(retired)) => {
            return Ok(Apart::Gap(format!(
                "a step written {retired:?}, which the draft's grammar does not admit"
            )));
        }
    };
    // An invariant of a loop inside the iteration that the iteration does not
    // derive itself is no fact, and what was derived with it is judged again,
    // until each one kept is derived with those kept: at most one more walk
    // for each such invariant. An invariant withheld is not judged again, so
    // why one could not be judged is kept from every walk.
    let (mut withheld, mut unformed) = (Vec::new(), Vec::new());
    let mut state = loop {
        let mut state = State::new(&body.form, function.id, program.callees, program.types)?;
        if freed {
            state.free_binder(region)?;
        }
        let context = Context {
            function,
            contracts: &read.contracts,
            names: &read.names,
            vacuity: Vacuity::Unasked,
            alone: state.counted_header(region)?.map(|header| Alone {
                header,
                withheld: withheld.clone(),
            }),
        };
        let (judged, _) = sources::judge_state(&mut state, &context, Shortcuts::On)?;
        unformed.extend(judged.unformed);
        if judged.underived.is_empty() {
            break state;
        }
        withheld.extend(judged.underived);
    };
    let Iterations::Counted(counted) = state.counted_loop(region)? else {
        return Ok(Apart::Gap(
            "the loop has no two iterations in the state of the fact sources".to_owned(),
        ));
    };
    let points = tree.iteration(region);
    let member = mets(&mut state, &points)?;
    let own = iteration_roots(&state, &points);
    let tags = accumulating(&mut state, &[(points.as_slice(), member.as_slice())], None)?;
    let mut owed = Separation {
        tree,
        counted: &counted,
        own: &own,
        member: &member,
        tags: &tags,
        node: certificate.node.clone(),
        first: None,
        refuted: false,
    };
    let mut derivation = One::over_iterations(Shortcuts::On, counted.clone());
    let outcome = certificate::judge_owed(
        &mut state,
        &mut derivation,
        counted.entry,
        &mut owed,
        &steps,
        read.names.judged_at_template,
    )?;
    let unformed = unformed.first().map(|unsupported| format!("{unsupported:?}"));
    Ok(settled(outcome, unformed, (&certificate.node, owed.first, owed.refuted)))
}

/// The verdict of a certificate from what the certificates' check
/// found, `unformed` naming the first fact a source could not form. Such a
/// fact leaves the state with fewer facts than the function's: a rejection
/// that no fact can undo stands, and whatever a further fact could change is
/// unproved. `first` and `refuted` are the pair the last derivation left
/// overlapping, with whether any pair is refuted.
pub(crate) fn settled(
    outcome: certificate::Outcome,
    unformed: Option<String>,
    (node, first, refuted): (&NodePath, Option<Overlapping>, bool),
) -> Apart {
    if let Some(unformed) = unformed {
        return match outcome {
            certificate::Outcome::Unsupported(why) => Apart::Gap(why),
            certificate::Outcome::Rejected(rejection) if fact_free(&rejection) => Apart::Rejected(rejection),
            _ => Apart::Unproved(unformed),
        };
    }
    match outcome {
        certificate::Outcome::Holds => Apart::Holds,
        certificate::Outcome::Rejected(rejection) => Apart::Rejected(rejection),
        certificate::Outcome::Unsupported(why) => Apart::Gap(why),
        certificate::Outcome::TargetNotDerived(_) => match first {
            Some(overlapping) => Apart::Rejects {
                at: node.clone(),
                overlapping,
                refuted,
            },
            None => Apart::Gap("the target was not derived and no pair of accesses is left overlapping".to_owned()),
        },
    }
}

/// Whether a rejection holds whatever facts the function states: what a step
/// forms as, its multiplicity, its name's lookups, how many steps there are
/// and whether one repeats another do not read a fact [PRF-1, PRF-2].
fn fact_free(rejection: &Prf) -> bool {
    match rejection {
        Prf::Prf2(_) => true,
        Prf::Prf1(prf1) => matches!(
            prf1.condition,
            Condition::Pending(_)
                | Condition::Formation
                | Condition::Multiplicity { .. }
                | Condition::Count { .. }
                | Condition::Repeated { .. }
        ),
    }
}

/// The obligation of a loop's separation certificate: every pair of the
/// iterations' accesses of which one writes is disjoint [PAR-3].
struct Separation<'a, 'f> {
    tree: &'a Tree<'f>,
    counted: &'a CountedLoop,
    own: &'a HashSet<IrRootId>,
    member: &'a [Met],
    tags: &'a Tags,
    node: NodePath,
    /// The first pair left overlapping by the last derivation.
    first: Option<Overlapping>,
    /// Whether the last derivation left a pair refuted.
    refuted: bool,
}

impl Owed for Separation<'_, '_> {
    fn node(&self) -> NodePath {
        self.node.clone()
    }

    fn spelling(&self) -> String {
        "the separation of the accesses of two iterations".to_owned()
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        _: &mut dyn Deriving,
        _: Point,
    ) -> Result<bool, StateFailure> {
        let judged = pairs(
            state,
            self.tree,
            self.counted.entry,
            Members::Iterations(self.counted),
            self.own,
            (self.member, self.member),
            (self.tags, Decide::Basis),
        )?;
        Ok(judged.first.is_none())
    }

    fn derive(
        &mut self,
        state: &mut State<'_>,
        _: &mut dyn Deriving,
        _: Point,
        added: Vec<Fact>,
    ) -> Result<certificate::Outcome, StateFailure> {
        let judged = pairs(
            state,
            self.tree,
            self.counted.entry,
            Members::Iterations(self.counted),
            self.own,
            (self.member, self.member),
            (self.tags, Decide::WithSteps(&added)),
        )?;
        self.refuted = refuted(&judged.verdict);
        self.first = judged.first;
        Ok(if self.first.is_none() {
            certificate::Outcome::Holds
        } else {
            certificate::Outcome::TargetNotDerived(Judged {
                outcome: derive::Outcome::Open { undecided: Vec::new() },
                residual: Vec::new(),
                endpoint: None,
            })
        })
    }
}

/// A rejection of a separation certificate as the writer reads it [DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Rejection {
    pub(crate) rule: &'static str,
    /// The certificate.
    pub(crate) at: NodePath,
    /// The first pair of accesses left overlapping [PAR-3].
    pub(crate) payload: String,
    /// The one alternative a refuted pair carries: change one of the two
    /// accesses.
    pub(crate) repair: Option<String>,
}

/// The rejection of a certificate that does not hold, each access spelled
/// by `spell` as the writer wrote it.
pub(crate) fn rejection(at: &NodePath, overlapping: &Overlapping, spell: impl Fn(&NodePath) -> String) -> Rejection {
    let access = |site: &AccessSite| {
        let kind = if site.kind.writes() { "write" } else { "read" };
        format!("the {kind} {}", spell(&site.node))
    };
    let (first, second) = (spell(&overlapping.first.node), spell(&overlapping.second.node));
    Rejection {
        rule: "PAR-3",
        at: at.clone(),
        payload: format!(
            "{} and {} of another iteration",
            access(&overlapping.first),
            access(&overlapping.second)
        ),
        repair: (overlapping.disposition == Disposition::Refuted).then(|| apart_overlap_repair(&first, &second)),
    }
}

/// Temporary (#1767): what of a loop's own obligations its iteration alone
/// does not derive.
pub(super) fn obligations_probe(program: &Program<'_>, body: &Body, tree: &Tree<'_>, at: Loop) -> String {
    if body.sourced.is_none() { return "none-sourced".to_owned(); }
    let read = body.sourced.as_ref().unwrap();
    let function = &body.function;
    let started = std::time::Instant::now();
    let (mut withheld, mut walks) = (Vec::new(), 0);
    let (judged, mut state) = loop {
        walks += 1;
        let Ok(mut state) = State::new(&body.form, function.id, program.callees, program.types) else { return "fail state".to_owned() };
        if at.freed && state.free_binder(at.region).is_err() { return "fail free".to_owned() }
        let Ok(header) = state.counted_header(at.region) else { return "fail header".to_owned() };
        let context = Context { function, contracts: &read.contracts, names: &read.names, vacuity: Vacuity::Unasked,
            alone: header.map(|header| Alone { header, withheld: withheld.clone() }) };
        match sources::judge_state(&mut state, &context, Shortcuts::On) {
            Ok((judged, _)) => if judged.underived.is_empty() { break (judged, state) } else { withheld.extend(judged.underived) },
            Err(why) => { return format!("fail walk {why:?}") }
        }
    };
    let bodies = tree.body(at.region).iter().filter_map(|region| tree.node(*region)).collect::<Vec<_>>();
    let inside = |site: &NodePath| bodies.iter().any(|node| site.components.starts_with(&node.components));
    let full = State::new(&body.form, function.id, program.callees, program.types).and_then(|mut state| {
        let context = Context { function, contracts: &read.contracts, names: &read.names, vacuity: Vacuity::Unasked, alone: None };
        sources::judge_state(&mut state, &context, Shortcuts::On)
    }).ok().map(|(sources, _)| sources);
    let ordinary = |position: usize| match full.as_ref().and_then(|full| full.answers.get(position)) {
        Some(sources::Slot::One(answer)) => format!("{:?}", answer.outcome),
        Some(sources::Slot::Unanswered) => "unanswered".to_owned(),
        _ => "none".to_owned(),
    };
    let spelled = |site: &NodePath| site.components.iter().map(u32::to_string).collect::<Vec<_>>().join(".");
    let mut left = Vec::new();
    let mut other = 0;
    let mut asked: Vec<String> = Vec::new();
    let invariants = function.obligations.iter().filter(|record| matches!(record.subject, crate::semantic::obligations::ObligationSubject::LoopInvariant { .. }) && tree.node(at.region).is_some_and(|node| record.site.components.starts_with(&node.components)) && !inside(&record.site)).count() + function.range_facts.loops.get(&at.id).map_or(0, |range| range.invariants.len());
    for (position, (record, slot)) in function.obligations.iter().zip(&judged.answers).enumerate() {
        if !inside(&record.site) { continue }
        let kind = sources::obligations::kind(function, record);
        let proved = |outcome: &derive::Outcome| matches!(outcome, derive::Outcome::Proved);
        match slot {
            sources::Slot::One(answer) if proved(&answer.outcome) => {}
            sources::Slot::Inputs(inputs) if inputs.iter().all(|(_, answer)| proved(&answer.outcome)) => {}
            sources::Slot::Certified => {}
            sources::Slot::Other => {
                let crate::semantic::obligations::ObligationSubject::Source { family, .. } = &record.subject else { continue };
                other += 1;
                use crate::semantic::entailment::ObligationFamily as F;
                let id = match family { F::CallSeparation(id) | F::ExchangeSeparation(id) | F::AtomicTargetSeparation(id) | F::ReferencePreservation(id) => *id, _ => { asked.push(format!("{family:?}")); continue } };
                let separation = &function.call_separations[id as usize];
                let sites = tree.iteration(at.region).into_iter().filter(|point| tree.origin(*point) == separation.site).collect::<Vec<_>>();
                let found = super::judge::separated_probe(&mut state, tree, &sites);
                asked.push(format!("{family:?} [{} | {}] points {} {found:?}", separation.left_spelling, separation.right_spelling, sites.len()));
            }
            sources::Slot::Unanswered => left.push(format!("{kind:?} unanswered {} ordinary {}", spelled(&record.site), ordinary(position))),
            sources::Slot::One(answer) => left.push(format!("{kind:?} {:?} {} ordinary {}", answer.outcome, spelled(&record.site), ordinary(position))),
            _ => left.push(format!("{kind:?} other slot")),
        }
    }
    let points = tree.iteration(at.region);
    for drafted in judged.draft_only.iter().chain(&judged.unrecorded) {
        if points.contains(&drafted.point) && !matches!(drafted.answer.outcome, derive::Outcome::Proved) {
            left.push(format!("draft {:?} {:?}", drafted.kind, drafted.answer.outcome));
        }
    }
    let _ = started;
    format!("walks {walks} withheld {} unformed {} freed {} invariants {invariants} separations {other} asked {asked:?} left {left:?}", withheld.len(), judged.unformed.len(), at.freed)
}
