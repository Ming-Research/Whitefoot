//! What a counted loop's iteration establishes itself [PAR-1, PAR-2]: the
//! state of an iteration judged alone, and whether what a loop's permission
//! and the permissions kept beside it rest on is derived there.
//!
//! In order a loop's header invariants hold at an iteration because the
//! iterations before it completed; overlapped, they may not have. A set of
//! loops is judged alone in a state where no header invariant of one of them
//! is a fact of its body, and every fact that rests on an obligation of an
//! iteration holds only where that obligation is derived without them too.
//! After a loop of the set has ended, its iterations have all completed, so
//! there its invariants hold again, as far as the iteration around it derives
//! them itself.
//!
//! A loop whose accesses are apart is permitted only where every obligation
//! of its body is derived with the loop and every permitted loop around it
//! judged alone. The loops of a function are judged from the outside in, so
//! where several of them may not be overlapped together the outer one keeps
//! its permission. A loop also takes the facts its header invariants give
//! away from the loops around it, so each separation certificate that such a
//! loop's permission rests on is judged again without them. Only a loop with
//! header invariants takes a fact away: the obligations of any other were
//! judged with those of the loops around it.
//!
//! An obligation of the body that cannot be judged is not proved, so its loop
//! has no permission.

use std::collections::HashSet;

use super::super::derive::{Outcome, Shortcuts};
use super::super::sources::obligations::{self, DraftKind, RecordKind};
use super::super::sources::{self, Context, Slot, Sources, Unsupported, Vacuity};
use super::super::state::{Point, State, StateFailure};
use super::members::Tree;
use super::{Apart, Body, Program, Resting, Sourced, apart, judge};
use crate::NodePath;
use crate::ir::{IrAnalysisInstruction, IrBlockId, IrInstruction, IrRegionId, IrTerminator};
use crate::semantic::entailment::ObligationFamily;
use crate::semantic::model::{CheckedLoopId, CheckedSeparationOccasion};
use crate::semantic::obligations::ObligationSubject;

/// A counted loop of the function whose accesses are apart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Loop {
    pub(super) id: CheckedLoopId,
    pub(super) region: IrRegionId,
    /// Whether its separation certificate holds, which its permission then
    /// rests on [PAR-3].
    pub(super) certified: bool,
}

/// One iteration of each of a set of loops, judged alone.
pub(super) struct Iteration<'f> {
    pub(super) state: State<'f>,
    sources: Sources,
    /// The invariants of loops inside them that the iterations do not derive
    /// themselves, by the node each is written at: no facts of the state.
    withheld: Vec<NodePath>,
    /// Each fact a source could not form in any walk, with why.
    pub(super) unformed: Vec<Unsupported>,
}

/// The state of one iteration of each loop of `regions`, in source order,
/// with `kept_after` the header invariants of theirs that hold once their
/// loop has ended.
///
/// An invariant of another loop inside them that they do not derive
/// themselves is no fact, and what was derived with it is judged again, until
/// each one kept is derived with those kept: at most one more walk for each
/// such invariant. One withheld is not judged again, so why one could not be
/// judged is kept from every walk.
pub(super) fn iteration<'f>(
    program: &Program<'f>,
    body: &'f Body,
    read: &Sourced,
    regions: &[IrRegionId],
    kept_after: &[NodePath],
) -> Result<Iteration<'f>, StateFailure> {
    let function = &body.function;
    let (mut withheld, mut unformed) = (Vec::new(), Vec::new());
    loop {
        let mut state = State::new(&body.form, function.id, program.callees, program.types)?;
        let mut headers = Vec::with_capacity(regions.len());
        for region in regions {
            headers.extend(state.counted_header(*region)?);
        }
        let context = Context {
            function,
            contracts: &read.contracts,
            names: &read.names,
            taken: None,
            vacuity: Vacuity::Unasked,
            alone: (!headers.is_empty()).then(|| sources::Alone {
                headers,
                withheld: withheld.clone(),
                kept_after: kept_after.to_vec(),
            }),
        };
        let (mut judged, _) = sources::judge_state(&mut state, &context, Shortcuts::On)?;
        unformed.extend(std::mem::take(&mut judged.unformed));
        if judged.underived.is_empty() {
            return Ok(Iteration { state, sources: judged, withheld, unformed });
        }
        withheld.append(&mut judged.underived);
    }
}

/// What the permission of `candidate`, whose accesses are apart, and those of
/// the loops of `granted` may rest on that a member before one of their
/// iterations establishes, where they are taken together: none where each
/// obligation of its body, and each certificate a permission around it rests
/// on, is derived without any such fact [PAR-1].
pub(super) fn resting(
    program: &Program<'_>,
    body: &Body,
    tree: &Tree<'_>,
    granted: &[Loop],
    candidate: Loop,
) -> Option<Resting> {
    let nest = Nest { program, body, tree, granted, candidate };
    if nest.invariants(candidate.region, candidate.id).is_empty() {
        return None;
    }
    let Some(read) = &body.sourced else {
        return Some(Resting::Unjudged("the fact sources of the function were not kept".to_owned()));
    };
    nest.resting(read).unwrap_or_else(|failure| Some(Resting::Unjudged(failure.0)))
}

/// A loop beside the permitted loops of its function.
struct Nest<'a, 'f> {
    program: &'a Program<'f>,
    body: &'f Body,
    tree: &'a Tree<'f>,
    granted: &'a [Loop],
    candidate: Loop,
}

impl Nest<'_, '_> {
    fn resting(&self, read: &Sourced) -> Result<Option<Resting>, StateFailure> {
        let candidate = self.candidate;
        let around = self
            .granted
            .iter()
            .copied()
            .filter(|outer| self.tree.within(candidate.region, outer.region))
            .collect::<Vec<_>>();
        let mut members = around.iter().map(|outer| outer.region).collect::<Vec<_>>();
        members.push(candidate.region);
        let kept_after = self.kept_after(read, &members)?;
        let mut iteration = iteration(self.program, self.body, read, &members, &kept_after)?;
        if let Some(open) = self.obligation(&mut iteration)? {
            return Ok(Some(open));
        }
        for (region, id) in self.tree.counted_loops() {
            if !self.tree.within(region, candidate.region) || self.certificate(id).is_none() {
                continue;
            }
            // The certificate's own loop is judged alone too [PAR-3].
            let members = members.iter().copied().chain([region]).collect::<Vec<_>>();
            let kept_after = self.kept_after(read, &members)?;
            let verdict = apart::judge(self.program, self.body, self.tree, (region, id), (&members, &kept_after));
            if let Some(resting) = self.separation(region, verdict) {
                return Ok(Some(resting));
            }
        }
        for outer in around.iter().filter(|outer| outer.certified) {
            let (members, kept_after) = self.together(read, *outer)?;
            let verdict = apart::judge(self.program, self.body, self.tree, (outer.region, outer.id), (&members, &kept_after));
            if let Some(resting) = self.separation(outer.region, verdict) {
                return Ok(Some(resting));
            }
        }
        Ok(None)
    }

    /// The loops judged alone where the certificate of `outer` is judged with
    /// every permission taken: the permitted loops around it, itself and
    /// those inside it, the candidate among them; and their invariants kept
    /// once their loop has ended.
    fn together(&self, read: &Sourced, outer: Loop) -> Result<(Vec<IrRegionId>, Vec<NodePath>), StateFailure> {
        let related = |inner: &Loop| {
            inner.region == outer.region
                || self.tree.within(inner.region, outer.region)
                || self.tree.within(outer.region, inner.region)
        };
        let mut members = self.granted.iter().copied().filter(related).map(|member| member.region).collect::<Vec<_>>();
        members.push(self.candidate.region);
        members.sort_by_key(|member| member.0);
        let kept_after = self.kept_after(read, &members)?;
        Ok((members, kept_after))
    }

    /// The header invariants of the loops of `members` that hold once their
    /// loop has ended: those that the iterations of `members` around it
    /// derive themselves. What holds after a loop with none around it is no
    /// matter of an iteration of `members`.
    fn kept_after(&self, read: &Sourced, members: &[IrRegionId]) -> Result<Vec<NodePath>, StateFailure> {
        let mut kept_after = Vec::new();
        for (region, id) in self.tree.counted_loops() {
            if !members.contains(&region) {
                continue;
            }
            let own = self.invariants(region, id);
            let around = members
                .iter()
                .copied()
                .filter(|around| self.tree.within(region, *around))
                .collect::<Vec<_>>();
            if own.is_empty() || around.is_empty() {
                continue;
            }
            // The loops around come first, so what holds after each is listed.
            let withheld = iteration(self.program, self.body, read, &around, &kept_after)?.withheld;
            kept_after.extend(own.into_iter().filter(|site| !withheld.contains(site)));
        }
        Ok(kept_after)
    }

    /// What `verdict`, of the certificate of `region`'s loop judged without
    /// what the members before give, leaves its separation resting on.
    fn separation(&self, region: IrRegionId, verdict: Option<Apart>) -> Option<Resting> {
        let overlapping = match verdict {
            None | Some(Apart::Holds) => return None,
            Some(Apart::Rejects { overlapping, .. }) => Some(overlapping),
            Some(Apart::Rejected(_) | Apart::Unproved(_) | Apart::Gap(_)) => None,
        };
        Some(Resting::Separation {
            of: self.tree.node(region).unwrap_or(NodePath { components: Vec::new() }),
            overlapping,
        })
    }

    fn certificate(&self, id: CheckedLoopId) -> Option<&NodePath> {
        Some(&self.body.function.range_facts.loops.get(&id)?.apart.as_ref()?.node)
    }

    /// Whether `site` is written in the body of `region`'s loop.
    fn inside(&self, region: IrRegionId, site: &NodePath) -> bool {
        self.tree
            .body(region)
            .iter()
            .filter_map(|statement| self.tree.node(*statement))
            .any(|statement| site.components().starts_with(statement.components()))
    }

    /// The node each header invariant of the loop `id` of `region` is written
    /// at.
    fn invariants(&self, region: IrRegionId, id: CheckedLoopId) -> Vec<NodePath> {
        let function = &self.body.function;
        let Some(node) = self.tree.node(region) else {
            return Vec::new();
        };
        let recorded = function
            .obligations
            .iter()
            .filter(|record| {
                obligations::kind(function, record) == RecordKind::HeaderInvariant
                    && record.site.components().starts_with(node.components())
                    && !self.inside(region, &record.site)
            })
            .map(|record| record.site.clone());
        let ranges = function
            .range_facts
            .loops
            .get(&id)
            .into_iter()
            .flat_map(|range| range.invariants.iter().map(|clause| clause.node.clone()));
        recorded.chain(ranges).collect()
    }

    /// The first obligation of the candidate's body that `iteration` does not
    /// derive, its certificates apart: each record's, each goal posed with no
    /// record, and each invariant of a loop inside it that was withheld. A
    /// fact that a source could not form leaves the state weaker, so what is
    /// derived without it stands.
    fn obligation(&self, iteration: &mut Iteration<'_>) -> Result<Option<Resting>, StateFailure> {
        let function = &self.body.function;
        let region = self.candidate.region;
        let points = self.tree.iteration(region);
        let origins = points.iter().map(|point| (*point, self.tree.origin(*point))).collect::<Vec<_>>();
        let reached = |site: &NodePath| {
            origins.iter().any(|(_, origin)| origin.components().starts_with(site.components()))
        };
        for (number, record) in function.obligations.iter().enumerate() {
            if !self.inside(region, &record.site) {
                continue;
            }
            let kind = obligations::kind(function, record);
            let proved = match &iteration.sources.answers[number] {
                Slot::One(answer) => answer.outcome == Outcome::Proved,
                Slot::Inputs(inputs) => inputs.iter().all(|(_, answer)| answer.outcome == Outcome::Proved),
                // The local invariant's record covers it.
                Slot::Certified => true,
                // Whether a test is redundant is no obligation of its
                // iteration [OP-5].
                Slot::Condition(_) => true,
                // The draft's exchange owes no invariant [REL-3, OP-11].
                Slot::Unowed => true,
                // One no path reaches is not owed.
                Slot::Unanswered => iteration.sources.unanswered.iter().any(|(unanswered, why)| {
                    usize::try_from(*unanswered) == Ok(number)
                        && match why {
                            Unsupported::Unreached => true,
                            Unsupported::NoInstruction => !reached(&record.site),
                            _ => false,
                        }
                }),
                Slot::Exits(_) => false,
                Slot::Other => {
                    if let Some(resting) = self.paths_apart(iteration, &origins, &record.site, &record.subject)? {
                        return Ok(Some(resting));
                    }
                    true
                }
            };
            if !proved {
                return Ok(Some(Resting::Obligation { at: record.site.clone(), what: record_name(kind) }));
            }
        }
        let entry = self.body_entry(&iteration.state)?;
        for drafted in iteration.sources.draft_only.iter().chain(&iteration.sources.unrecorded) {
            if drafted.answer.outcome == Outcome::Proved {
                continue;
            }
            let inside = match &drafted.owed {
                Some(owed) => self.inside(region, &owed.site),
                None => entry.is_some_and(|entry| iteration.state.dominates(entry, drafted.point.block)),
            };
            if inside {
                // The clause of a callee or of a type is not of this
                // function, so the construct that owes it is named.
                let at = match &drafted.owed {
                    Some(owed)
                        if !matches!(
                            drafted.kind,
                            DraftKind::RangeRequirement | DraftKind::MovedRequirement | DraftKind::CarriedInvariant
                        ) =>
                    {
                        owed.clause.clone()
                    }
                    _ => self.tree.origin(drafted.point),
                };
                return Ok(Some(Resting::Obligation { at, what: draft_name(drafted.kind) }));
            }
        }
        if let Some(site) = iteration.withheld.iter().find(|site| self.inside(region, site)) {
            return Ok(Some(Resting::Obligation {
                at: site.clone(),
                what: record_name(RecordKind::HeaderInvariant),
            }));
        }
        let unjudged = iteration
            .sources
            .unjudged
            .iter()
            .find(|(point, _)| entry.is_some_and(|entry| iteration.state.dominates(entry, point.block)));
        Ok(unjudged.map(|(_, why)| Resting::Unjudged(format!("{why:?}"))))
    }

    /// The first block of the candidate's body, where its test holds.
    fn body_entry(&self, state: &State<'_>) -> Result<Option<IrBlockId>, StateFailure> {
        let Some(header) = state.counted_header(self.candidate.region)? else {
            return Ok(None);
        };
        Ok(match &self.body.form.blocks[header.index()].terminator {
            IrTerminator::Match { targets, .. } => targets.iter().find(|target| target.tag == 1).map(|target| target.block),
            _ => None,
        })
    }

    /// What the separation `subject` asks at `site` rests on, none where it
    /// asks nothing no path of `origins` reaches or where `iteration` derives
    /// it. The accesses of a call hold each declared entry of its callee's row
    /// by the argument that supplies it, so two arguments' are compared there
    /// [OWN-7, EFF-5]; any other separation is not judged by the state yet.
    fn paths_apart(
        &self,
        iteration: &mut Iteration<'_>,
        origins: &[(Point, NodePath)],
        site: &NodePath,
        subject: &ObligationSubject,
    ) -> Result<Option<Resting>, StateFailure> {
        let ObligationSubject::Source { family, .. } = subject else {
            // [OP-5] whether a condition is redundant is no obligation of the
            // execution.
            return Ok(None);
        };
        let (ObligationFamily::CallSeparation(query)
        | ObligationFamily::ExchangeSeparation(query)
        | ObligationFamily::AtomicTargetSeparation(query)
        | ObligationFamily::ReferencePreservation(query)) = family
        else {
            return Ok(None);
        };
        let Some(separation) = self.body.function.call_separations.get(*query as usize) else {
            return Err(StateFailure(format!("separation {query} is not the function's")));
        };
        if !origins.iter().any(|(_, origin)| origin.components().starts_with(separation.site.components())) {
            return Ok(None);
        }
        let called = matches!(separation.occasion, CheckedSeparationOccasion::Call | CheckedSeparationOccasion::Exchange);
        if called && separation.declared_entries {
            let calls = origins
                .iter()
                .filter(|(point, origin)| *origin == separation.site && self.is_call(*point))
                .map(|(point, _)| *point)
                .collect::<HashSet<_>>();
            if !calls.is_empty() && judge::arguments_apart(&mut iteration.state, &calls)? {
                return Ok(None);
            }
        }
        Ok(Some(Resting::Paths {
            at: site.clone(),
            first: separation.left_spelling.clone(),
            second: separation.right_spelling.clone(),
        }))
    }

    fn is_call(&self, point: Point) -> bool {
        matches!(
            self.body.form.blocks[point.block.index()].instructions.get(point.index),
            Some(IrInstruction::Analysis(IrAnalysisInstruction::Call { .. } | IrAnalysisInstruction::ContextStart { .. }))
        )
    }
}

/// What a record's obligation is, for the permission report.
const fn record_name(kind: RecordKind) -> &'static str {
    match kind {
        RecordKind::Bounds | RecordKind::RelationBounds(_) | RecordKind::CertificateBounds => "the bound of a subscript",
        RecordKind::IntegerDomain | RecordKind::ConversionDomain => "the domain of an operation",
        RecordKind::RangeFormation(_) | RecordKind::RangeEndpoints => "the bounds of a range",
        RecordKind::CallRequirement | RecordKind::CarriedRequirement => "a requirement of a call",
        RecordKind::Postcondition | RecordKind::CarriedPostcondition => "a postcondition",
        RecordKind::Construction | RecordKind::AtomicExit => "an invariant of a type",
        RecordKind::HeaderInvariant => "an invariant of an inner loop",
        RecordKind::LocalInvariant => "a local invariant",
        RecordKind::Condition => "a condition",
        RecordKind::Other => "a separation",
    }
}

/// What the obligation of a goal with no record is.
const fn draft_name(kind: DraftKind) -> &'static str {
    match kind {
        DraftKind::RequirementReads
        | DraftKind::PostconditionReads
        | DraftKind::MovedRequirementReads
        | DraftKind::MovedPostconditionReads => record_name(RecordKind::Bounds),
        DraftKind::IntegerDomain | DraftKind::ConversionDomain => record_name(RecordKind::IntegerDomain),
        DraftKind::CallRequirement | DraftKind::RangeRequirement | DraftKind::MovedRequirement => {
            record_name(RecordKind::CallRequirement)
        }
        DraftKind::CarriedInvariant => record_name(RecordKind::Construction),
        DraftKind::RangeEndpoints => record_name(RecordKind::RangeEndpoints),
        DraftKind::RangeHeaderInvariant => record_name(RecordKind::HeaderInvariant),
        DraftKind::RangePostcondition | DraftKind::MovedPostcondition => record_name(RecordKind::Postcondition),
    }
}
