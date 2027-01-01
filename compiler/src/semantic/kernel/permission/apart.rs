//! A counted loop's separation certificate [PAR-3]: the obligation that, for
//! any two values of the binder within its range, the certificate's first
//! name the lower and its second the higher, each pair of accesses, one of
//! each iteration, of which one writes is disjoint or a pair of accumulating
//! accesses of one cell whose reads and writes lie in the loop body. A call's
//! accesses are its declared row, and no other function's body bears on the
//! verdict.
//!
//! A certificate is judged in a state the fact sources have been run over:
//! each pair of accesses is judged under what its two
//! iterations themselves establish, their branch conditions included
//! [PAR-1], and a step names a range requirement or a loop's range
//! invariant, which are facts of that state [PRF-1]. The certified loop is
//! judged alone in it (`alone`), so its own header invariants, which hold at
//! an iteration because the iterations before it completed [PAR-2], are no
//! facts of it. A permission that rests on a certificate asks it again with
//! the members of every layer permitted together with this one judged alone
//! (`layers`). The steps are formed
//! with the certificate's two iteration names, each derived in the problem
//! of the two iterations, and then added to the problem of each pair of
//! accesses. A certificate that does not hold rejects, at the certificate,
//! with the first pair of accesses left overlapping in the order the pairs
//! are judged, whose own disposition selects the repair. Where a source could
//! not form a fact the state holds fewer facts than the function's, so only
//! what no fact decides is a verdict: what a fact could change is unproved.

use std::collections::HashSet;

use super::super::super::check::repairs::apart_overlap_repair;
use super::super::certificate::rejection::{Condition, Rejection as Prf};
use super::super::certificate::{self, Owed};
use super::super::derive::{self, Shortcuts};
use super::super::sources::derivation::{Derivation as Deriving, Judged as Derived, One};
use super::super::state::facts::Fact;
use super::super::state::loops::{CountedLoop, Iterations};
use super::super::state::{Point, State, StateFailure};
use super::accumulate::{Met, Tags, accumulating};
use super::alone::Judged;
use super::judge::{
    Decide, Early, Members, early_reads, iteration_roots, mets, pairs, shared_cells,
};
use super::members::Tree;
use super::{AccessSite, Apart, Disposition, Overlapping, Read, Verdict};
use crate::NodePath;
use crate::ir::{IrRegionId, IrRootId};
use crate::semantic::model::CheckedLoopId;
use crate::semantic::overlap::{AddedConflict, SharedWrite};
use crate::semantic::range_facts::CheckedApart;

/// The verdict of the certificate the loop of `region` carries, if it carries
/// one, in the state `judged`, where the loop is cut. A failure of the state
/// is the certificate's gap, and the result is no `Result`, so no failure
/// reaches the function's other verdicts.
pub(super) fn judge(
    read: Read<'_>,
    tree: &Tree<'_>,
    (region, id): (IrRegionId, CheckedLoopId),
    judged: &mut Judged<'_, '_, '_>,
) -> Option<Apart> {
    let certificate = read.function.range_facts.loops.get(&id)?.apart.as_ref()?;
    Some(contained(
        attempt(read, tree, region, judged, certificate, None).map(|(verdict, _)| verdict),
    ))
}

/// What a loop whose certificate holds is asked with its steps.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Answered {
    /// The writes that accumulate a cell two iterations may both access. A
    /// call's accesses are no such write, as the certificate separates them
    /// all.
    pub(super) shared: Vec<SharedWrite>,
    /// The reads asked of that are not shown apart from a write of another
    /// iteration.
    pub(super) added: Vec<AddedConflict>,
}

/// What the loop of `region` is asked, of the reads `early` too, with what its
/// certificate's steps separate; none where the certificate does not hold in
/// the state `judged`.
pub(super) fn shared(
    read: Read<'_>,
    tree: &Tree<'_>,
    (region, id): (IrRegionId, CheckedLoopId),
    judged: &mut Judged<'_, '_, '_>,
    early: &[Early],
) -> Result<Option<Answered>, StateFailure> {
    let Some(certificate) = read
        .function
        .range_facts
        .loops
        .get(&id)
        .and_then(|counted| counted.apart.as_ref())
    else {
        return Ok(None);
    };
    let (verdict, answered) = attempt(read, tree, region, judged, certificate, Some(early))?;
    Ok(answered.filter(|_| verdict == Apart::Holds))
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
/// sources [PRF-1], where a failure of that state is the caller's to contain,
/// and, where `asks` gives reads to ask of, the answers of one that holds.
fn attempt(
    read: Read<'_>,
    tree: &Tree<'_>,
    region: IrRegionId,
    judged: &mut Judged<'_, '_, '_>,
    certificate: &CheckedApart,
    asks: Option<&[Early]>,
) -> Result<(Apart, Option<Answered>), StateFailure> {
    let gap = |why: String| Ok((Apart::Gap(why), None));
    let function = read.function;
    // The table holds a certificate where steps are written.
    let written = read.contracts.certificate(function.id, &certificate.node);
    let steps = written.map_or_else(Vec::new, |written| {
        read.contracts.steps(function.id, written)
    });
    let state = &mut *judged.state;
    let Iterations::Counted(mut counted) = state.counted_loop(region)? else {
        return gap("the loop has no two iterations in the state of the fact sources".to_owned());
    };
    counted.ordered = true;
    let points = tree.iteration(region);
    let member = mets(state, &points)?;
    let own = iteration_roots(state, &points);
    let tags = accumulating(
        state,
        tree.uses(),
        &[(points.as_slice(), member.as_slice(), &own)],
        None,
    )?;
    let mut owed = Separation {
        tree,
        counted: &counted,
        own: &own,
        member: &member,
        tags: &tags,
        node: certificate.node.clone(),
        first: None,
        refuted: false,
        asks,
        answered: None,
    };
    let mut derivation = One::over_iterations(Shortcuts::On, counted.clone());
    let outcome = certificate::judge_owed(
        state,
        &mut derivation,
        counted.entry,
        &mut owed,
        &steps,
        read.names.judged_at_template,
    )?;
    let unformed = judged.unformed.first().map(|gap| format!("{:?}", gap.why));
    let answered = owed.answered.take();
    Ok((
        settled(
            outcome,
            unformed,
            (&certificate.node, owed.first, owed.refuted),
        ),
        answered,
    ))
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
            certificate::Outcome::Unsupported { why, .. } => Apart::Gap(why),
            certificate::Outcome::Rejected(rejection) if fact_free(&rejection) => {
                Apart::Rejected(rejection)
            }
            _ => Apart::Unproved(unformed),
        };
    }
    match outcome {
        certificate::Outcome::Holds => Apart::Holds,
        certificate::Outcome::Rejected(rejection) => Apart::Rejected(rejection),
        certificate::Outcome::Unsupported { why, .. } => Apart::Gap(why),
        certificate::Outcome::TargetNotDerived(_) => match first {
            Some(overlapping) => Apart::Rejects {
                at: node.clone(),
                overlapping,
                refuted,
            },
            None => Apart::Gap(
                "the target was not derived and no pair of accesses is left overlapping".to_owned(),
            ),
        },
    }
}

/// Whether a rejection holds whatever facts the function states: what a step
/// forms as, its multiplicity, its name's lookups, how many steps there are
/// and whether one repeats another do not read a fact [PRF-1, PRF-2].
pub(crate) fn fact_free(rejection: &Prf) -> bool {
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
    /// The reads asked of, where the cells two iterations may share are asked
    /// for too.
    asks: Option<&'a [Early]>,
    /// What the last derivation answered, where it held.
    answered: Option<Answered>,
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
        if let Some(early) = self.asks
            && self.first.is_none()
        {
            let shared = shared_cells(
                state,
                self.tree,
                self.counted,
                self.own,
                self.member,
                (self.tags, Decide::WithSteps(&added)),
            )?;
            let added = early_reads(
                state,
                self.tree,
                (self.counted, self.own),
                early,
                self.member,
                (self.tags, Decide::WithSteps(&added)),
            )?;
            self.answered = Some(Answered { shared, added });
        }
        Ok(if self.first.is_none() {
            certificate::Outcome::Holds
        } else {
            certificate::Outcome::TargetNotDerived(Derived {
                outcome: derive::Outcome::Open {
                    undecided: Vec::new(),
                },
                residual: Vec::new(),
                endpoint: None,
                conclusion: None,
            })
        })
    }
}

/// What a rejection of a separation certificate says of the pair of accesses
/// it names, beside the pair's disposition [PAR-3, DIAG-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Payload {
    /// The first pair of accesses left overlapping.
    pub(crate) pair: String,
    /// The one alternative a refuted pair carries: change one of the two
    /// accesses.
    pub(crate) repair: Option<String>,
}

/// The payload of the rejection of a certificate that leaves `overlapping`,
/// each access spelled by `spell` as the writer wrote it.
pub(crate) fn payload(overlapping: &Overlapping, spell: impl Fn(&NodePath) -> String) -> Payload {
    let access = |site: &AccessSite| {
        let kind = if site.kind.writes() { "write" } else { "read" };
        format!("the {kind} {}", spell(&site.node))
    };
    let (first, second) = (
        spell(&overlapping.first.node),
        spell(&overlapping.second.node),
    );
    Payload {
        pair: format!(
            "{} and {} of another iteration",
            access(&overlapping.first),
            access(&overlapping.second)
        ),
        repair: (overlapping.disposition == Disposition::Refuted)
            .then(|| apart_overlap_repair(&first, &second)),
    }
}
