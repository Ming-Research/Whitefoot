//! Under [`crate::RuleSet::Draft`], [`decides`] selects the records whose
//! answers may decide a function. These cover subscript bounds [OP-4],
//! in the body or in a requirement, a postcondition or an invariant of the
//! function [REL-6] or a step of its certificates [PRF-1], operation and
//! conversion domains [OP-17], range formation [REF-4], places that may
//! overlap [EFF-5, OP-11, REF-2],
//! written call requirements and postconditions, and loop header and local
//! invariants, a local invariant's certificate included [REL-6, PRF-1,
//! PRF-2], and the clauses among them without a record, the range clauses
//! and the clauses only the new formation forms
//! ([`crate::semantic::model::MovedClause`]): a callee's requirement at each call, a range invariant
//! at each input of its loop's header and a postcondition at each exit it
//! selects [REL-3]; and each invariant a type carries, at each call,
//! formation, exit and edge that leaves an atomic block [REL-3, INV-2], which
//! the walk judges as a goal of its own whether or not the active checker
//! forms a record of it. A kept rejection of a subscript a relation reads is
//! cited as REL-6 too.
//!
//! A function that keeps the active verdict (decision
//! `draft-shared-state-rules-run-beside-the-active-ones`), but owes a carried
//! invariant the active checker does not judge, stops as unsupported unless
//! the active checker rejects it: accepting it would leave the invariant
//! unjudged.
//!
//! A function at one of whose positions a type is over the limit on carried
//! invariants [INV-2, REL-3] is rejected before any of this, whichever
//! records it has: the limit is a rule about types and waits on no answer.
//!
//! So is one whose contract is contradictory at its declaration [CALL-6]
//! ([`super::contradictory_contracts`]), type invariants included.
//!
//! A function whose contract or body has a clause only the new formation
//! forms, or that calls a function whose contract has one, reports that
//! clause's stop where the new checker does not decide it, unless a
//! postcondition has no exit: the active checker judged the clause nowhere, so
//! its verdict does not speak for the function.
//!
//! The front end uses the selected answers only when the walk formed its
//! fact sources, posed every goal, answered its records and found an exit
//! for each postcondition [REL-5]. A postcondition no exit selects, a range
//! clause's too, rejects a function the active checker accepts: that checker
//! counts an exit whose value it does not know to hold another variant. The
//! active checker must have discharged every remaining condition or source
//! record.
//!
//! The separation certificates of a function it decides are judged beside the
//! walk [PAR-3] (`kernel::permission::layers::certificates`). The function is
//! accepted only where each of them holds; one the new checker cannot judge
//! stops it as unsupported, unless something else rejects it.
//!
//! The callee's own records check reads in its requirements at entry after
//! the earlier requirements [REL-3, REL-4], and no call owes them again. A
//! signature has no records, so where its contract has a clause the active
//! checker has no form of, [`TypeContext::entry_verdict`] judges those reads
//! by the walk alone, and the reads of a type's invariants too, at the type's
//! declaration. A return without an admitted postcondition datum [FN-9]
//! is judged under REL-6 when the new checker decides the function. Otherwise
//! the active rejection stands.

use std::collections::{BTreeMap, HashMap};
use std::sync::PoisonError;

use super::acceptance::unpreserved_use;
use super::references::InvalidationEvent;
use super::{CheckStop, TypeContext, repairs};
use crate::diagnostic_repairs::redundant::condition_fix;
use crate::syntax::{NodeId, SyntaxCoordinate, kept_branch};
use crate::{NodePath, Production};
use crate::semantic::analysis_form::DraftStop;
use crate::semantic::entailment::ObligationFamily;
use crate::semantic::kernel::certificate::Outcome as Certificate;
use crate::semantic::kernel::certificate::rejection::{Disposition as CertificateDisposition, Rejection};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::permission::{self, Apart, Overlapping};
use crate::semantic::kernel::redundancy::{Deletion, Repair};
use crate::semantic::kernel::sources::contracts::{Contract, ContractOf, is_local, length_text, reads_local};
use crate::semantic::kernel::sources::obligations::{self, DraftKind, RecordKind};
use crate::semantic::kernel::sources::payloads::{Disposition, Payload};
use crate::semantic::kernel::sources::{Answer, Claim, DecidedCondition, Drafted, ExitAnswer, OwedBy, Slot, Sources, separations};
use crate::semantic::model::{CheckedFunction, CheckedLoopId, CheckedSeparationJudgment, MovedClause};
use crate::semantic::obligations::{ObligationRecord, ObligationSubject, OwedIn};
use crate::semantic::range_facts::CheckedRangeLoop;
use crate::semantic::range_judgment::{RangeJudgment, for_each_call};
use crate::semantic::{
    DerivedDisposition, RelationPlace, SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticLocation,
    SemanticRule, SemanticUnsupported, StaticObligationDisposition, UnsupportedSemanticFeature,
};

/// What owes a goal the new checker judges.
#[derive(Clone, Copy)]
enum Owed<'s> {
    Record(&'s ObligationRecord),
    /// The goal of a clause without a record or of a carried invariant, which
    /// is listed beside its record where it has one, and the place the clause
    /// is written in.
    Clause { place: RelationPlace, by: &'s OwedBy },
}

/// One goal the new checker does not prove, with what owes it.
struct Failure<'s> {
    answer: &'s Answer,
    owed: Owed<'s>,
    kind: RecordKind,
    /// The rejection of the local invariant's certificate, where the walk
    /// rejected it and so answered the record with no payload of its own
    /// [PRF-1, PRF-2].
    certificate: Option<&'s Rejection>,
}

impl<'s> Failure<'s> {
    /// The construct that owes the goal.
    fn site(&self) -> &'s NodePath {
        match self.owed {
            Owed::Record(record) => &record.site,
            Owed::Clause { by, .. } => &by.site,
        }
    }

    /// The call and the clause of a callee's written requirement; `None` for
    /// any other goal.
    fn called(&self) -> Option<(&'s NodePath, &'s NodePath)> {
        if self.kind != RecordKind::CallRequirement {
            return None;
        }
        match self.owed {
            Owed::Clause { by, .. } => Some((&by.site, &by.clause)),
            Owed::Record(record) => match &record.subject {
                ObligationSubject::CallRequirement { requires_clause, .. } => Some((&record.site, requires_clause)),
                _ => None,
            },
        }
    }
}

/// What the new checker rejects a function for.
enum Rejected<'s> {
    Goal(Failure<'s>),
    /// [OP-5] a condition it decides, with the condition's record.
    Condition(&'s ObligationRecord, &'s DecidedCondition),
}

/// Why a function keeps the active verdict under the draft's rules.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Kept {
    /// The new checker gave nothing of it: a bodyless function, or one
    /// settled from a receipt.
    NoRun,
    /// Its state did not form.
    StateFailure,
    /// A record of the new checker's kinds it left unanswered.
    Unanswered(u32),
    /// A fact source it could not form.
    Unformed,
    /// A postcondition no exit of the body selects: the function is rejected
    /// [REL-5], by the active verdict where that rejects it.
    Unselected(u32),
    /// A postcondition without a record or a carried invariant no exit of the
    /// body selects, by its clause, and so rejected as the one before.
    UnselectedClause(NodePath),
    /// Fewer requirements without a record posed than the function's calls
    /// owe, or such a clause of its own contract the contract table does not
    /// hold.
    Unposed,
    /// A record outside the draft verdict's selection.
    NotJudged(usize),
    /// A record the active checker left unanswered or did not discharge.
    Active(usize),
}

impl TypeContext<'_> {
    /// Under the draft's rules, the verdict the new checker's answers give
    /// `function`, where they decide it; `None` where the function keeps the
    /// active verdict. `range` is what the range walk judged of it, and
    /// `functions` the program's functions by id.
    pub(super) fn draft_verdict(
        &self,
        function: &CheckedFunction,
        functions: &[&CheckedFunction],
        range: &RangeJudgment,
    ) -> Option<Result<(), CheckStop>> {
        if self.declarations.rule_set() != crate::RuleSet::Draft {
            return None;
        }
        // [INV-2] the limit holds at every position, whatever else keeps the
        // function's active verdict.
        let run = self.draft_runs.get(&function.id);
        if let Some(Err(DraftStop::OverLimit(over))) = run.map(|run| &run.sources) {
            return Some(Err(match self.over_limit_issue(over) {
                Ok(issue) => CheckStop::source_issue(issue),
                Err(stop) => stop,
            }));
        }
        // The rules give every place such a judgment compares, so one the new
        // checker's state does not name leaves no verdict to give: the active
        // checker answers other questions.
        if let Some(Ok(sources)) = run.map(|run| &run.sources)
            && let Some(site) = separations::unresolved(sources)
        {
            return Some(Err(match self.declarations.node_location(site) {
                Ok(node) => CheckStop::Unsupported(SemanticUnsupported {
                    feature: UnsupportedSemanticFeature::UnresolvedPlace,
                    node,
                }),
                Err(stop) => stop,
            }));
        }
        // [REL-3, INV-2] the active checker formed a record of a type's
        // invariant that the carried set does not owe at the record's site:
        // one of the two is wrong, so no verdict is given.
        if let Some(Ok(sources)) = run.map(|run| &run.sources)
            && !sources.unmatched.is_empty()
        {
            return Some(Err(SemanticCompilerFailure::ObligationContract.into()));
        }
        // [CALL-6] the contract is judged before anything its body owes.
        if let Err(stop) = self.contract_verdict(function) {
            return Some(Err(stop));
        }
        let deciding = self.deciding(function, functions, range);
        #[cfg(test)]
        if let Err(kept) = &deciding {
            log::kept(self, function, kept);
        }
        let sources = match deciding {
            Ok(sources) => sources,
            Err(kept) => {
                let unselected = match kept {
                    Kept::Unselected(record) => Some(self.unselected(function, record)),
                    Kept::UnselectedClause(clause) => Some(self.unselected_at(&clause)),
                    _ => None,
                };
                // Nothing the active checker found of the function counts
                // beside such a clause, whose facts it never had.
                if let Some(stop) = unjudged_clause(function, functions) {
                    return Some(Err(unselected.unwrap_or(CheckStop::Unsupported(stop))));
                }
                if let Some(stop) = self.unadmitted_return(function) {
                    return Some(Err(stop));
                }
                let Some(unselected) = unselected else {
                    return self.unjudged_invariant(function, range);
                };
                return Some(
                    self.active_rejection(function, &range.discharged, &range.inconclusive)
                        .and(Err(unselected)),
                );
            }
        };
        if !sources.unrecorded.is_empty()
            || !separations::unrecorded(function).is_empty()
            || sources.answers.len() != function.obligations.len() {
            return Some(Err(SemanticCompilerFailure::ObligationContract.into()));
        }
        let mut untaken = Vec::new();
        if let Some((_, decided)) = first_condition(function, sources) {
            untaken = match self.untaken(decided) {
                Ok(found) => found,
                Err(stop) => return Some(Err(stop)),
            };
        }
        let never = |site: &NodePath| {
            untaken.iter().any(|branch| {
                let tree = &self.declarations.tree;
                tree.node_with_path(site)
                    .and_then(|node| tree.coordinate(node).ok())
                    .is_some_and(|at| {
                        at.source() == branch.source() && branch.start() <= at.start() && at.end() <= branch.end()
                    })
            })
        };
        let verdicts = run.map(|run| &run.certificates)?;
        let certificates = Certificates::of(&function.range_facts.loops, verdicts, &sources.certificate_orders, &never);
        let Some(reported) = certificates.and_then(|certificates| first_reported(function, sources, certificates, &never)) else {
            return Some(Err(SemanticCompilerFailure::ObligationContract.into()));
        };
        #[cfg(test)]
        {
            log::decided(self, function, reported.is_none());
            self.note_contradictions(function, sources);
        }
        let issue = match reported {
            None => return Some(Ok(())),
            Some(Reported::Goal(rejected)) => self.rejection(function, sources, &rejected),
            Some(Reported::Overlapping(at, overlapping)) => self.overlapping_issue(at, overlapping),
            Some(Reported::Rejected(rejection)) => self.certificate_issue(rejection),
            Some(Reported::Unjudged(at)) => self.declarations.node_location(at).and_then(|node| {
                Err(CheckStop::Unsupported(SemanticUnsupported {
                    feature: UnsupportedSemanticFeature::UnjudgedSeparationCertificate,
                    node,
                }))
            }),
        };
        Some(Err(issue.map_or_else(|stop| stop, CheckStop::source_issue)))
    }

    /// The verdict of the reads of the relations written in `place` that
    /// `member`, a signature or a type declared at `declaration`, has as its
    /// requirements, by `sources`, which judged them at the entry
    /// [REL-3, REL-4]: the first not proved is rejected, and a clause the walk
    /// has no form of stops as unsupported.
    pub(super) fn entry_verdict(
        &self,
        declaration: NodeId,
        member: &CheckedFunction,
        place: RelationPlace,
        sources: &Sources,
    ) -> Result<(), CheckStop> {
        let failed = sources
            .draft_only
            .iter()
            .filter(|drafted| matches!(drafted.kind, DraftKind::MovedRequirementReads | DraftKind::RangeEndpoints))
            .filter(|drafted| drafted.answer.outcome != Outcome::Proved)
            .min_by_key(|drafted| drafted.answer.order);
        if let Some(drafted) = failed {
            let missing = SemanticCompilerFailure::ObligationContract;
            let kind = match drafted.kind {
                DraftKind::RangeEndpoints => RecordKind::RangeEndpoints,
                _ => RecordKind::RelationBounds(place),
            };
            let by = drafted.owed.as_ref().ok_or(missing)?;
            let failure = Failure { answer: &drafted.answer, owed: Owed::Clause { place, by }, kind, certificate: None };
            return Err(CheckStop::source_issue(self.draft_issue(member, sources, &failure)?));
        }
        if !sources.unformed.is_empty() {
            let stop = member.moved_clauses.first().map(|clause| clause.stop.clone());
            return match stop {
                Some(stop) => Err(CheckStop::Unsupported(stop)),
                None => self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedClause, declaration),
            };
        }
        Ok(())
    }

    /// The stop of `function`, which keeps the active verdict, where it owes
    /// a carried invariant neither checker judges [REL-3, INV-2]; `None` where
    /// it owes none, or where the active checker rejects it. The active range
    /// judgment judges a struct's own range invariants, with no record
    /// [TYPE-11, RANGE-2].
    fn unjudged_invariant(&self, function: &CheckedFunction, range: &RangeJudgment) -> Option<Result<(), CheckStop>> {
        let run = self.draft_runs.get(&function.id)?;
        let unjudged = run.unrecorded.iter().find(|owed| {
            let judged = owed.own && self.range_type_invariants.values().flatten().any(|clause| clause.node == owed.clause);
            !judged
        })?;
        if !range.issues.is_empty() {
            return None;
        }
        Some(
            self.active_rejection(function, &range.discharged, &range.inconclusive)
                .and_then(|()| {
                    let node = self
                        .declarations
                        .tree
                        .node_with_path(&unjudged.site)
                        .ok_or(SemanticCompilerFailure::ObligationContract)?;
                    self.declarations.unsupported(UnsupportedSemanticFeature::UnjudgedTypeInvariant, node)
                }),
        )
    }

    /// Keeps, for a test, each goal of `function` the new checker proved only
    /// because the state at its point is contradictory [STATE-1].
    #[cfg(test)]
    fn note_contradictions(&self, function: &CheckedFunction, sources: &Sources) {
        let mut found = Vec::new();
        for (record, slot) in function.obligations.iter().zip(&sources.answers) {
            // A carried record's answer is its member's, counted below.
            if obligations::kind(function, record).carried() {
                continue;
            }
            let answers = match slot {
                Slot::One(answer) => vec![answer.as_ref()],
                Slot::Exits(exits) => exits
                    .iter()
                    .filter_map(|exit| match exit {
                        ExitAnswer::Judged { answer, .. } => Some(answer.as_ref()),
                        ExitAnswer::NotSelected { .. } => None,
                    })
                    .collect(),
                Slot::Inputs(inputs) => inputs.iter().map(|(_, answer)| answer).collect(),
                Slot::Unanswered | Slot::Condition(_) | Slot::Certified | Slot::Unowed => Vec::new(),
            };
            let kind = obligations::kind(function, record);
            found.extend(
                answers
                    .into_iter()
                    .filter(|answer| answer.outcome == Outcome::Proved && answer.contradictory == Some(true))
                    .map(|_| format!("a {kind:?} goal of the {} record", record.rule.id())),
            );
        }
        found.extend(
            sources
                .draft_only
                .iter()
                .filter(|drafted| drafted.answer.outcome == Outcome::Proved && drafted.answer.contradictory == Some(true))
                .map(|drafted| format!("a {:?} goal", drafted.kind)),
        );
        if let Ok(mut kept) = self.draft_contradictions.lock() {
            kept.extend(found.into_iter().map(|found| (function.id, found)));
        }
    }

    /// [FN-9] the active rejection of the first return, in source order,
    /// that gives a result a postcondition names no datum the active rules
    /// admit, which the active rules met before acceptance and the draft's
    /// leave to the new checker (`CheckedPostcondition::unadmitted`): a
    /// function the new checker does not decide keeps it.
    fn unadmitted_return(&self, function: &CheckedFunction) -> Option<CheckStop> {
        function
            .postconditions
            .iter()
            .flat_map(|postcondition| &postcondition.unadmitted)
            .min_by(|left, right| left.components().cmp(right.components()))
            .map(|path| self.declarations.invalid_postcondition_return_stop(path))
    }

    /// Under the draft's rules, drops from `ranges` the active range issues
    /// of each function the new checker decides: its answers give those
    /// functions' verdicts.
    pub(super) fn drop_decided_range_issues(&self, functions: &[&CheckedFunction], ranges: &mut [RangeJudgment]) {
        if self.declarations.rule_set() != crate::RuleSet::Draft {
            return;
        }
        for (function, range) in functions.iter().zip(ranges) {
            if !range.issues.is_empty() && self.deciding(function, functions, range).is_ok() {
                range.issues.clear();
            }
        }
    }

    /// [REL-5] the rejection of the postcondition of `record`, which no exit
    /// selects.
    fn unselected(&self, function: &CheckedFunction, record: u32) -> CheckStop {
        let postcondition = function
            .obligations
            .get(record as usize)
            .and_then(|record| match record.subject {
                ObligationSubject::Postcondition { relation_ordinal } => {
                    function.postconditions.get(relation_ordinal as usize)
                }
                _ => None,
            });
        let Some(postcondition) = postcondition else {
            return SemanticCompilerFailure::ObligationContract.into();
        };
        self.unselected_at(&postcondition.selector.selector)
    }

    /// [REL-5] the rejection at `node` of a postcondition no exit selects.
    fn unselected_at(&self, node: &NodePath) -> CheckStop {
        match self.no_selected_exit(node) {
            Ok(issue) => CheckStop::source_issue(issue),
            Err(stop) => stop,
        }
    }

    /// The new checker's sources of `function` where they decide it, and
    /// otherwise why it keeps the active verdict.
    fn deciding(
        &self,
        function: &CheckedFunction,
        functions: &[&CheckedFunction],
        range: &RangeJudgment,
    ) -> Result<&Sources, Kept> {
        #[cfg(test)]
        if log::keeps(function) {
            return Err(Kept::NoRun);
        }
        let Ok(sources) = &self.draft_runs.get(&function.id).ok_or(Kept::NoRun)?.sources else {
            return Err(Kept::StateFailure);
        };
        // A question the draft has no rule for waits on the active checker's
        // answer alone.
        if let Some((record, _)) = sources.unanswered.iter().find(|(record, _)| {
            function
                .obligations
                .get(*record as usize)
                .is_none_or(|entry| !undrafted(obligations::kind(function, entry)))
        }) {
            return Err(Kept::Unanswered(*record));
        }
        if !sources.unformed.is_empty() {
            return Err(Kept::Unformed);
        }
        if let Some(record) = sources.unselected.first() {
            return Err(Kept::Unselected(*record));
        }
        if let Some(clause) = sources.unselected_clauses.first() {
            return Err(Kept::UnselectedClause(clause.clone()));
        }
        if !self.holds_unrecorded_clauses(function) {
            return Err(Kept::Unposed);
        }
        let mut owed = 0;
        let contracts = self.contracts.lock().unwrap_or_else(PoisonError::into_inner);
        for_each_call(function.body.as_deref().unwrap_or_default(), &mut |callee, _, bound| {
            // [FN-5] a call through a function parameter owes the formal's.
            if let Some(bound) = bound {
                owed += bound.formal.map_or(0, |formal| {
                    contracts
                        .requirements(ContractOf::Formal(formal))
                        .iter()
                        .filter(|contract| !contract.recorded())
                        .count()
                });
                return;
            }
            owed += functions.get(callee.0 as usize).map_or(0, |callee| {
                callee.range_facts.requirements.iter().filter(|clause| !clause.carried).count()
                    + moved(callee, RelationPlace::Requirement)
            });
        });
        drop(contracts);
        let posed = sources
            .draft_only
            .iter()
            .filter(|drafted| matches!(drafted.kind, DraftKind::RangeRequirement | DraftKind::MovedRequirement))
            .count();
        if posed < owed {
            return Err(Kept::Unposed);
        }
        let entailment = &function.entailment;
        for (index, record) in function.obligations.iter().enumerate() {
            match obligations::kind(function, record) {
                kind if decides(kind) => continue,
                kind if undrafted(kind) => {}
                _ => return Err(Kept::NotJudged(index)),
            }
            match &record.subject {
                ObligationSubject::Source { .. } => {}
                ObligationSubject::Condition
                | ObligationSubject::CallRequirement { .. }
                | ObligationSubject::AtomicExit { .. }
                | ObligationSubject::LoopInvariant { .. }
                | ObligationSubject::SourceProof
                | ObligationSubject::Postcondition { .. } => return Err(Kept::NotJudged(index)),
            }
            let answered = range.discharged.contains(&index)
                || entailment
                    .answers
                    .get(index)
                    .copied()
                    .flatten()
                    .is_some_and(|answer| answer.discharged(entailment));
            if !answered {
                return Err(Kept::Active(index));
            }
        }
        Ok(sources)
    }

    /// Whether the contract table holds each clause of `function`'s contract
    /// that has no record: a range clause the active checker formed, and one
    /// it stopped at. The walk poses, selects or reports only what the table
    /// holds, so a clause missing there would be owed by nothing.
    fn holds_unrecorded_clauses(&self, function: &CheckedFunction) -> bool {
        let contracts = self.contracts.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let unrecorded = |kept: &[Contract]| kept.iter().filter(|contract| !contract.recorded()).count();
        let facts = &function.range_facts;
        let requirements = facts.requirements.iter().filter(|clause| !clause.carried).count()
            + moved(function, RelationPlace::Requirement);
        let postconditions = facts.postconditions.iter().filter(|post| post.owed && !post.clause.carried).count()
            + moved(function, RelationPlace::Postcondition);
        unrecorded(contracts.requirements(function.id)) >= requirements
            && unrecorded(contracts.postconditions(function.id)) >= postconditions
    }

    /// The extents of what the condition `decided` never reaches: the
    /// statements of its dead branch, or the chain's links after it.
    fn untaken(&self, decided: &DecidedCondition) -> Result<Vec<SyntaxCoordinate>, CheckStop> {
        let tree = &self.declarations.tree;
        let nodes = kept_branch::dropped(tree, self.link(decided)?.0, decided.truth)?;
        nodes.into_iter().map(|node| Ok(tree.coordinate(node)?)).collect()
    }

    /// The link whose test `decided` is, with the repair that deletes it.
    fn link<'d>(&self, decided: &'d DecidedCondition) -> Result<(NodeId, &'d Repair<NodePath>), CheckStop> {
        let tree = &self.declarations.tree;
        let repair = decided.repair.as_ref().ok_or(SemanticCompilerFailure::ObligationContract)?;
        let (Deletion::RemoveTest { link, .. } | Deletion::ResolveValueIf { link, .. }) = &repair.deletion else {
            return Err(SemanticCompilerFailure::ObligationContract.into());
        };
        let link = tree.node_with_path(link).ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok((kept_branch::link_of(tree, link)?, repair))
    }

    /// The rejection of what the new checker rejects `function` for.
    fn rejection(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        rejected: &Rejected<'_>,
    ) -> Result<SemanticIssue, CheckStop> {
        match rejected {
            Rejected::Goal(failure) => self.draft_issue(function, sources, failure),
            Rejected::Condition(record, decided) => self.condition_issue(record, decided),
        }
    }

    /// [OP-5, DIAG-1] the rejection of a condition the basis decides, whose
    /// repair deletes its test where that alone does what the program did.
    fn condition_issue(&self, record: &ObligationRecord, decided: &DecidedCondition) -> Result<SemanticIssue, CheckStop> {
        let tree = &self.declarations.tree;
        let (link, repair) = self.link(decided)?;
        let mut unreachable = Vec::new();
        let mut gone = Vec::new();
        for statement in &repair.then_unreachable {
            let node = tree.node_with_path(statement).ok_or(SemanticCompilerFailure::InvalidResolution)?;
            unreachable.push(tree.source_spelling(node)?);
            gone.push(tree.coordinate(node)?);
        }
        let goes = |statement| tree.coordinate(statement).is_ok_and(|at| gone.contains(&at));
        let left = kept_branch::left(tree, link, decided.truth, &goes)?;
        let (disposition, mechanical_fix) = condition_fix(&decided.condition, repair, &left, &unreachable);
        Ok(SemanticIssue {
            rule: SemanticRule::Op5,
            location: self.declarations.node_location(&record.site)?,
            kind: SemanticIssueKind::RedundantCondition {
                residual: decided.condition.clone(),
                decided: if decided.truth { "True" } else { "False" }.to_owned(),
                disposition: Some(disposition),
                facts: decided.facts.clone(),
                mechanical_fix,
            },
            request: None,
            unformed: None,
        })
    }

    /// The rejection of one goal the new checker does not prove, at the
    /// construct that owes it, with its payload and repair.
    fn draft_issue(&self, function: &CheckedFunction, sources: &Sources, failure: &Failure<'_>) -> Result<SemanticIssue, CheckStop> {
        if let Some(rejection) = failure.certificate {
            return self.certificate_issue(rejection);
        }
        if failure.kind.separation() {
            return self.separation_issue(function, sources, failure);
        }
        let payload = failure
            .answer
            .payload
            .as_ref()
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let location = self.declarations.node_location(failure.site())?;
        let disposition = derived(payload);
        let mechanical_fix = match (failure.kind, failure.owed) {
            (RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant), Owed::Record(record)) => {
                self.header_read_repair(function, record, payload)
            }
            _ => payload.repairs.join("; or "),
        };
        let rule = match failure.kind {
            RecordKind::Bounds => SemanticRule::Op4,
            RecordKind::IntegerDomain | RecordKind::ConversionDomain => SemanticRule::Op17,
            RecordKind::RangeFormation(_) => SemanticRule::Ref4,
            RecordKind::RelationBounds(_)
            | RecordKind::CallRequirement
            | RecordKind::RangeEndpoints
            | RecordKind::Postcondition
            | RecordKind::HeaderInvariant
            | RecordKind::LocalInvariant
            | RecordKind::CarriedRequirement
            | RecordKind::CarriedPostcondition
            | RecordKind::Construction
            | RecordKind::AtomicExit => {
                return self.undischarged_relation(function, failure, payload, location, disposition, mechanical_fix);
            }
            RecordKind::CertificateBounds
            | RecordKind::CallSeparation
            | RecordKind::ExchangeSeparation
            | RecordKind::ReferencePreservation
            | RecordKind::HeldSeparation
            | RecordKind::AtomicTargets
            | RecordKind::Condition => return Err(SemanticCompilerFailure::ObligationContract.into()),
        };
        Ok(SemanticIssue {
            rule,
            location,
            kind: SemanticIssueKind::UnprovedObligation {
                obligation: payload.obligation.clone(),
                disposition,
                mechanical_fix,
            },
            request: None,
            unformed: None,
        })
    }

    /// The rejection of a judgment of places the new checker does not prove
    /// [EFF-5, OP-11, REF-2], by the pair of them it kept as open.
    fn separation_issue(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        failure: &Failure<'_>,
    ) -> Result<SemanticIssue, CheckStop> {
        let missing = SemanticCompilerFailure::ObligationContract;
        let (Owed::Record(record), Claim::Separation(number)) = (failure.owed, &failure.answer.goal.claim) else {
            return Err(missing.into());
        };
        let judgment = function.separations.get(*number as usize).ok_or(missing)?;
        let open = match sources.separations.get(*number as usize) {
            Some(Some(Ok(settled))) => settled.open.as_ref().ok_or(missing)?,
            _ => return Err(missing.into()),
        };
        let kind = match &judgment.judgment {
            CheckedSeparationJudgment::Call { exchange, names, .. } => SemanticIssueKind::UndischargedCallSeparation {
                residual: open
                    .form
                    .render(&self.render_open_place(&open.left, names)?, &self.render_open_place(&open.right, names)?),
                mechanical_fix: if *exchange {
                    repairs::EXCHANGE_SEPARATION
                } else {
                    repairs::call_separation(open.form, open.one_argument)
                }
                .to_owned(),
            },
            CheckedSeparationJudgment::Preserved { happened, .. } => {
                let ObligationSubject::Source {
                    family: ObligationFamily::ReferencePreservation(query),
                    ..
                } = record.subject
                else {
                    return Err(missing.into());
                };
                let used = function
                    .call_separations
                    .get(query as usize)
                    .and_then(|question| question.reference_use.as_ref())
                    .ok_or(missing)?;
                let event = if open.key_sets { InvalidationEvent::KeySetEnded.phrase() } else { happened };
                unpreserved_use(used, event)
            }
            CheckedSeparationJudgment::Held | CheckedSeparationJudgment::AtomicTargets => return Err(missing.into()),
        };
        Ok(SemanticIssue {
            rule: record.rule,
            location: self.declarations.node_location(&record.site)?,
            kind,
            request: None,
            unformed: None,
        })
    }

    /// The repair of a subscript of a loop header invariant whose bound the
    /// new checker does not prove. At the counted loop's own binder, whose
    /// element need not exist at a header, the relation is stated over a
    /// range (decision `counted-loop-binder-bound-gets-range-forms`); at any
    /// other subscript the bound is to be proved at each input, beside the
    /// payload's own routes. No guard reaches a header.
    fn header_read_repair(&self, function: &CheckedFunction, record: &ObligationRecord, payload: &Payload) -> String {
        let Some((_, clause)) = relation_of(record) else {
            return payload.repairs.join("; or ");
        };
        let contracts = self.contracts.lock().unwrap_or_else(PoisonError::into_inner);
        let contract = contracts.header_invariant(function.id, &clause);
        let subscript = contract
            .and_then(|contract| contract.subscripts.iter().find(|subscript| subscript.node == record.site));
        let outcome = function
            .entailment
            .loop_invariants
            .iter()
            .find(|outcome| outcome.node_path == clause);
        if let (Some(outcome), Some(subscript)) = (outcome, subscript)
            && let Some(element) = &outcome.element
            && is_local(&subscript.offset, element.binder)
        {
            // The requirement names the run's length, so the run must not be
            // one the binder selects.
            let extent = (!reads_local(&subscript.base, element.binder)).then(|| length_text(subscript));
            return repairs::counted_element_invariant(&outcome.name, element, extent.as_deref());
        }
        let name = outcome.map_or_else(
            || contract.map_or_else(String::new, |contract| contract.spelling.clone()),
            |outcome| outcome.name.clone(),
        );
        std::iter::once(repairs::loop_invariant_formation(&name))
            .chain(payload.repairs.iter().cloned())
            .collect::<Vec<_>>()
            .join("; or ")
    }

    /// The active rejection `issue` of `record`, as the draft's rules cite
    /// it: a subscript a relation reads whose bound is not derived is owed
    /// under REL-6 in the relation's place, and OP-4 judges the subscripts
    /// the body evaluates.
    pub(super) fn cited(&self, record: &ObligationRecord, issue: SemanticIssue) -> Result<SemanticIssue, CheckStop> {
        if self.declarations.rule_set() != crate::RuleSet::Draft {
            return Ok(issue);
        }
        let Some((place, clause)) = relation_of(record) else {
            return Ok(issue);
        };
        let SemanticIssue { rule, location, kind, request, unformed } = issue;
        Ok(match kind {
            SemanticIssueKind::UndischargedBoundsObligation {
                residual,
                disposition,
                mechanical_fix,
            } => SemanticIssue {
                rule: SemanticRule::Rel6,
                location,
                kind: SemanticIssueKind::UndischargedRelation {
                    place,
                    clause: self.declarations.node_location(&clause)?,
                    instance: residual.clone(),
                    atom: residual,
                    disposition: match disposition {
                        StaticObligationDisposition::Refuted => DerivedDisposition::Refuted,
                        StaticObligationDisposition::Unproved => DerivedDisposition::Unproved,
                    },
                    mechanical_fix,
                },
                request,
                unformed: None,
            },
            kind => SemanticIssue { rule, location, kind, request, unformed },
        })
    }

    /// The rejection of the separation certificate at `at`, which leaves
    /// `overlapping` [PAR-3].
    fn overlapping_issue(&self, at: &NodePath, overlapping: &Overlapping) -> Result<SemanticIssue, CheckStop> {
        let permission::apart::Payload { pair, repair } =
            permission::apart::payload(overlapping, |node| self.declarations.quoted(node));
        Ok(SemanticIssue {
            rule: SemanticRule::Par3,
            location: self.declarations.node_location(at)?,
            kind: SemanticIssueKind::UndischargedApart {
                pair,
                disposition: Some(match overlapping.disposition {
                    permission::Disposition::Refuted => DerivedDisposition::Refuted,
                    permission::Disposition::Open => DerivedDisposition::Unproved,
                    permission::Disposition::OverCeiling(ceiling) => over_ceiling(ceiling),
                }),
                mechanical_fix: repair,
            },
            request: None,
            unformed: None,
        })
    }

    /// The rejection of a certificate at its steps or as a whole, at the
    /// smallest node of its failure, with its payload and repair [PRF-1,
    /// PRF-2].
    fn certificate_issue(&self, rejection: &Rejection) -> Result<SemanticIssue, CheckStop> {
        let (rule, node) = certificate_rule(rejection);
        let step = match rejection {
            Rejection::Prf1(payload) => Some(payload),
            Rejection::Prf2(_) => None,
        };
        let pending = step.and_then(|payload| payload.condition.pending());
        let derivation = step.and_then(|payload| payload.derivation.as_ref());
        Ok(SemanticIssue {
            rule,
            location: self.declarations.node_location(node)?,
            kind: SemanticIssueKind::RejectedCertificate {
                step: step.and_then(|payload| payload.step.clone()),
                condition: rejection.condition(),
                binding: pending.map(|read| read.binding.clone()),
                declared_at: pending.map(|read| read.declaration_text.clone()),
                join: pending.map(|read| read.join_text.clone()),
                goal: derivation.map(|derivation| derivation.goal.clone()),
                residual: derivation
                    .map(|derivation| derivation.residual.join(", "))
                    .filter(|residual| !residual.is_empty()),
                disposition: certificate_disposition(rejection),
                mechanical_fix: rejection
                    .repair()
                    .iter()
                    .map(|alternative| alternative.words())
                    .collect::<Vec<_>>()
                    .join("; or "),
            },
            request: None,
            unformed: None,
        })
    }

    /// [REL-6] a relation's instance or a read's bound not derived: at a
    /// subscript of the function's own requirement, that requirement; at a
    /// call, a requirement of the callee; at an exit, a postcondition of the function; at a loop
    /// header's input or at its point, an invariant, its clause being the
    /// invariant itself; at each site that owes a value of a type whole, an
    /// invariant the type carries.
    fn undischarged_relation(
        &self,
        function: &CheckedFunction,
        failure: &Failure<'_>,
        payload: &Payload,
        location: SemanticLocation,
        disposition: DerivedDisposition,
        mechanical_fix: String,
    ) -> Result<SemanticIssue, CheckStop> {
        let (place, clause) = match failure.owed {
            Owed::Clause { place: RelationPlace::Requirement, by } => {
                (RelationPlace::Requirement, self.requires_clause(&by.clause)?)
            }
            Owed::Clause { place, by } => (place, by.clause.clone()),
            Owed::Record(record) => match &record.subject {
                ObligationSubject::Source { .. } => {
                    relation_of(record).ok_or(SemanticCompilerFailure::ObligationContract)?
                }
                ObligationSubject::CallRequirement { requires_clause, .. } => {
                    (RelationPlace::Requirement, requires_clause.clone())
                }
                ObligationSubject::Postcondition { .. } => (
                    RelationPlace::Postcondition,
                    postcondition_block(function, record).ok_or(SemanticCompilerFailure::ObligationContract)?.clone(),
                ),
                ObligationSubject::LoopInvariant { .. } => (RelationPlace::LoopHeaderInvariant, record.site.clone()),
                ObligationSubject::SourceProof => (RelationPlace::LocalInvariant, record.site.clone()),
                _ => return Err(SemanticCompilerFailure::ObligationContract.into()),
            },
        };
        Ok(SemanticIssue {
            rule: SemanticRule::Rel6,
            location,
            kind: SemanticIssueKind::UndischargedRelation {
                place,
                clause: self.declarations.node_location(&clause)?,
                instance: payload.obligation.clone(),
                atom: payload
                    .first_not_derived
                    .clone()
                    .unwrap_or_else(|| payload.obligation.clone()),
                disposition,
                mechanical_fix,
            },
            request: None,
            unformed: None,
        })
    }

    /// The whole `requires` clause the relation at `path` is written in,
    /// which a requirement's record names too.
    pub(super) fn requires_clause(&self, path: &NodePath) -> Result<NodePath, CheckStop> {
        let tree = &self.declarations.tree;
        let mut node = tree.node_with_path(path).ok_or(SemanticCompilerFailure::InvalidResolution)?;
        while tree.production(node)? != Production::RequiresClause {
            node = tree.parent(node)?.ok_or(SemanticCompilerFailure::InvalidResolution)?;
        }
        Ok(tree.path(node)?.clone())
    }
}

/// Whether `clause` is of its function's contract, which a caller rests on,
/// and not of its body.
const fn of_contract(clause: &MovedClause) -> bool {
    matches!(clause.place, RelationPlace::Requirement | RelationPlace::Postcondition)
}

/// How many clauses of `function`'s contract in `place` the active formation
/// stopped at.
fn moved(function: &CheckedFunction, place: RelationPlace) -> usize {
    function.moved_clauses.iter().filter(|clause| clause.place == place).count()
}

/// The active formation's stop at a clause the verdict of `function` rests on
/// and the active checker judged nowhere: that of its first contract
/// definition with one, else the first of its own contract and body, and else
/// the first of the contract of the first function it calls with one, in
/// source order. A function with no body owes its contract to no walk, and its
/// callers answer for it.
fn unjudged_clause(function: &CheckedFunction, functions: &[&CheckedFunction]) -> Option<SemanticUnsupported> {
    let body = function.body.as_deref()?;
    let first = |function: &CheckedFunction, owed: fn(&MovedClause) -> bool| {
        function
            .moved_clauses
            .iter()
            .filter(|clause| owed(clause))
            .min_by(|left, right| left.node.components().cmp(right.node.components()))
            .map(|clause| clause.stop.clone())
    };
    if let Some(stop) = function.stopped_definition.clone().or_else(|| first(function, |_| true)) {
        return Some(stop);
    }
    let mut called: Option<(NodePath, SemanticUnsupported)> = None;
    for_each_call(body, &mut |callee, site, bound| {
        // [FN-5] a call through a function parameter rests on the formal's
        // contract alone.
        let stop = match bound {
            Some(formal) => formal.unjudged.clone(),
            None => functions.get(callee.0 as usize).and_then(|callee| first(callee, of_contract)),
        };
        if let Some(stop) = stop
            && called.as_ref().is_none_or(|(at, _)| site.components() < at.components())
        {
            called = Some((site.clone(), stop));
        }
    });
    called.map(|(_, stop)| stop)
}

/// The place and clause of the relation whose read the record is of, where
/// it is of one: a loop header invariant's own record also names the reads its
/// inputs form.
fn relation_of(record: &ObligationRecord) -> Option<(RelationPlace, NodePath)> {
    match (&record.owed_in, &record.subject) {
        (OwedIn::Relation { place, clause }, _) => Some((*place, clause.clone())),
        (_, ObligationSubject::LoopInvariant { .. }) => {
            Some((RelationPlace::LoopHeaderInvariant, record.site.clone()))
        }
        _ => None,
    }
}

/// Whether the new checker's answer to a record of `kind` decides it under
/// the draft's rules: an operation's domain, a subscript's bounds in the
/// body, in a requirement, a postcondition or an invariant of the function
/// or in a certificate's step, whose certificate answers it [PRF-1], a range
/// formation, two places that may overlap [EFF-5, OP-11, REF-2], a call's
/// written requirement, a written postcondition, a loop
/// header's invariant [STATE-5], a local invariant with its certificate
/// [PRF-1] and an invariant a type carries [INV-2], whose member of the
/// walk's list answers its record.
const fn decides(kind: RecordKind) -> bool {
    match kind {
        RecordKind::Bounds
        | RecordKind::RelationBounds(
            RelationPlace::Requirement
            | RelationPlace::Postcondition
            | RelationPlace::LoopHeaderInvariant
            | RelationPlace::LocalInvariant,
        )
        | RecordKind::CertificateBounds
        | RecordKind::IntegerDomain
        | RecordKind::ConversionDomain
        | RecordKind::RangeFormation(_)
        | RecordKind::CallRequirement
        | RecordKind::RangeEndpoints
        | RecordKind::Postcondition
        | RecordKind::HeaderInvariant
        | RecordKind::LocalInvariant
        | RecordKind::CallSeparation
        | RecordKind::ExchangeSeparation
        | RecordKind::ReferencePreservation
        | RecordKind::CarriedRequirement
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::AtomicExit
        | RecordKind::Condition => true,
        RecordKind::RelationBounds(RelationPlace::TypeInvariant)
        | RecordKind::HeldSeparation
        | RecordKind::AtomicTargets => false,
    }
}

/// Whether the active checker alone answers a record of `kind`, which the new
/// checker's verdict then rests on: a condition, or a question about places
/// no rule of the draft asks [HOLD-1, SHARE-2].
const fn undrafted(kind: RecordKind) -> bool {
    matches!(
        kind,
        RecordKind::Condition | RecordKind::HeldSeparation | RecordKind::AtomicTargets
    )
}

/// The disposition a payload states.
pub(super) const fn derived(payload: &Payload) -> DerivedDisposition {
    match payload.disposition {
        Disposition::Refuted => DerivedDisposition::Refuted,
        Disposition::Unproved => DerivedDisposition::Unproved,
        Disposition::OverCeiling(ceiling) => over_ceiling(ceiling),
    }
}

/// The first condition of `function` the basis decides, in the order the walk
/// judged them in, with its record.
fn first_condition<'s>(
    function: &'s CheckedFunction,
    sources: &'s Sources,
) -> Option<(&'s ObligationRecord, &'s DecidedCondition)> {
    function
        .obligations
        .iter()
        .zip(&sources.answers)
        .filter_map(|(record, slot)| match slot {
            Slot::Condition(Some(decided)) => Some((record, decided.as_ref())),
            _ => None,
        })
        .min_by_key(|(_, decided)| decided.order)
}

/// The disposition of a problem over `ceiling` [DER-2].
const fn over_ceiling(ceiling: Ceiling) -> DerivedDisposition {
    match ceiling {
        Ceiling::Atoms => DerivedDisposition::OverAtoms,
        Ceiling::Instances => DerivedDisposition::OverInstances,
    }
}

/// What the separation certificates of one function came to, beside those
/// that hold [PAR-3].
struct Certificates<'s> {
    /// The rejected one that stands first in the walk's order, with its place
    /// there.
    rejected: Option<(usize, &'s NodePath, &'s Apart)>,
    /// The first in source order that the new checker does not judge.
    unjudged: Option<&'s NodePath>,
}

impl<'s> Certificates<'s> {
    /// The certificates of `loops` by their `verdicts`; one with no verdict is
    /// not judged, and one at a site `never` names is left out. `None` where a
    /// rejected one has no place in `orders`.
    fn of(
        loops: &'s BTreeMap<CheckedLoopId, CheckedRangeLoop>,
        verdicts: &'s BTreeMap<CheckedLoopId, Apart>,
        orders: &BTreeMap<CheckedLoopId, usize>,
        never: &dyn Fn(&NodePath) -> bool,
    ) -> Option<Self> {
        let mut found = Self { rejected: None, unjudged: None };
        for (id, certificate) in loops.iter().filter_map(|(id, counted)| Some((id, counted.apart.as_ref()?))) {
            let at = &certificate.node;
            if never(at) {
                continue;
            }
            match verdicts.get(id) {
                Some(Apart::Holds) => {}
                Some(verdict @ (Apart::Rejects { .. } | Apart::Rejected(_))) => {
                    let order = *orders.get(id)?;
                    if found.rejected.is_none_or(|(first, ..)| order < first) {
                        found.rejected = Some((order, at, verdict));
                    }
                }
                Some(Apart::Unproved(_) | Apart::Gap(_)) | None => {
                    if found.unjudged.is_none_or(|first| at.components() < first.components()) {
                        found.unjudged = Some(at);
                    }
                }
            }
        }
        Some(found)
    }

    /// What is reported of a function whose first goal not proved in its body
    /// is `body`, with its place in the walk's order, and whose first one at an
    /// exit, or else its first decided condition, is `exit`: a rejected
    /// certificate stands among the body's goals by its own place, and one not
    /// judged after every rejection. A certificate publishes no fact, so no
    /// goal's answer rests on one not judged.
    fn beside<Goal>(self, body: Option<(usize, Goal)>, exit: Option<Goal>) -> Option<Reported<'s, Goal>> {
        match (body, self.rejected) {
            (Some((order, goal)), Some((place, ..))) if order < place => Some(Reported::Goal(goal)),
            (_, Some((_, _, Apart::Rejected(rejection)))) => Some(Reported::Rejected(rejection)),
            (_, Some((_, at, Apart::Rejects { overlapping, .. }))) => Some(Reported::Overlapping(at, overlapping)),
            (Some((_, goal)), _) => Some(Reported::Goal(goal)),
            (None, _) => exit.map(Reported::Goal).or(self.unjudged.map(Reported::Unjudged)),
        }
    }
}

/// What stops a function from being accepted.
#[derive(Clone, Debug, PartialEq)]
enum Reported<'s, Goal> {
    Goal(Goal),
    /// The certificate at the node leaves two accesses overlapping [PAR-3].
    Overlapping(&'s NodePath, &'s Overlapping),
    /// A certificate rejected at its steps or as a whole [PRF-1, PRF-2].
    Rejected(&'s Rejection),
    /// The certificate at the node is not judged.
    Unjudged(&'s NodePath),
}

/// The failure reported of `function`'s goals the new checker does not prove
/// [DIAG-4]: the first in the order the walk judged the body's goals in, a
/// loop header invariant's inputs, a local invariant's certificate and the
/// invariants a call, a formation or an edge that leaves an atomic block owes
/// included, of the requirements one call owes the first in written order
/// [REL-6]; else that of the first written postcondition in source order: the
/// first subscript it reads whose bound fails at an exit, in the order of the
/// exits, and else its instance [REL-4]; and else the first carried one at
/// the first exit in source order, as the active checker reports a body's
/// obligation before its postconditions; and else the first condition the
/// basis decides [OP-5], since a goal that is not proved may be the fact that
/// decides it. A rejected separation certificate stands where the walk enters
/// its loop's header, after the goals of the loop's endpoints and before every
/// goal of its body, and so before every postcondition and condition; one not
/// judged is reported where nothing is rejected. A goal of the body or a
/// certificate at a site `never` names, in the branch that condition never
/// takes, is not reported: the condition's repair deletes it.
/// `Some(None)` where every goal is proved, no condition is decided and every
/// certificate holds, and `None` where a record of these kinds has no answer.
fn first_reported<'s>(
    function: &'s CheckedFunction,
    sources: &'s Sources,
    certificates: Certificates<'s>,
    never: &dyn Fn(&NodePath) -> bool,
) -> Option<Option<Reported<'s, Rejected<'s>>>> {
    let mut body = Vec::new();
    let mut exits = Vec::new();
    let mut carried_exits = Vec::new();
    for (record, slot) in function.obligations.iter().zip(&sources.answers) {
        let kind = obligations::kind(function, record);
        // A carried record's member reports it.
        if !decides(kind) || kind.carried() {
            continue;
        }
        let failed = match slot {
            Slot::One(answer) => (answer.outcome != Outcome::Proved).then_some(answer.as_ref()),
            Slot::Exits(answers) => answers.iter().find_map(|exit| match exit {
                ExitAnswer::Judged { answer, .. } if answer.outcome != Outcome::Proved => Some(answer.as_ref()),
                ExitAnswer::Judged { .. } | ExitAnswer::NotSelected { .. } => None,
            }),
            Slot::Inputs(inputs) => inputs
                .iter()
                .map(|(_, answer)| answer)
                .filter(|answer| answer.outcome != Outcome::Proved)
                .min_by_key(|answer| answer.order),
            // The certificate's own record reports it.
            Slot::Certified => None,
            // [FN-2] a generic body's conditions are its template's.
            Slot::Unowed if kind == RecordKind::Condition => None,
            // Reported after every goal.
            Slot::Condition(_) => None,
            Slot::Unanswered | Slot::Unowed => return None,
        };
        let Some(answer) = failed else {
            continue;
        };
        let certificate = match kind {
            RecordKind::LocalInvariant if answer.payload.is_none() => Some(rejected_certificate(sources, record)?),
            _ => None,
        };
        let failure = Failure {
            answer,
            owed: Owed::Record(record),
            kind,
            certificate,
        };
        match exit_clause(function, record) {
            Some(clause) => exits.push((clause?, failure)),
            None => body.push(failure),
        }
    }
    for drafted in &sources.draft_only {
        let Some((kind, place)) = clause_kind(drafted) else {
            continue;
        };
        if drafted.answer.outcome == Outcome::Proved {
            continue;
        }
        let by = drafted.owed.as_ref()?;
        let failure = Failure {
            answer: &drafted.answer,
            owed: Owed::Clause { place, by },
            kind,
            certificate: None,
        };
        if place == RelationPlace::Postcondition {
            exits.push((&by.clause, failure));
        } else if kind == RecordKind::CarriedPostcondition {
            carried_exits.push((&by.site, failure));
        } else {
            body.push(failure);
        }
    }
    // [REL-3, REL-6] a call owes its requirements in written order, though the
    // walk judges the ones without a record after the others: they stand where
    // the first of them was judged, by their clauses. The records of one
    // judgment of places share its answer and its order, and stay as listed.
    let mut calls: HashMap<&NodePath, usize> = HashMap::new();
    for failure in &body {
        if let Some((site, _)) = failure.called() {
            let first = calls.entry(site).or_insert(failure.answer.order);
            *first = failure.answer.order.min(*first);
        }
    }
    let place = |failure: &Failure<'_>| failure.called().map_or(failure.answer.order, |(site, _)| calls[site]);
    let first = body.into_iter().filter(|failure| !never(failure.site())).min_by_key(|failure| {
        let clause = failure.called().map_or(&[][..], |(_, clause)| clause.components());
        (place(failure), clause, failure.answer.order)
    });
    exits.sort_by_key(|(clause, failure)| {
        let exit = match failure.owed {
            Owed::Record(record) => record.exit.as_ref(),
            Owed::Clause { by, .. } => by.exit.as_ref(),
        };
        (
            clause.components(),
            failure.kind == RecordKind::Postcondition,
            exit.map(NodePath::components),
            failure.answer.order,
        )
    });
    carried_exits.sort_by(|(left, first), (right, second)| {
        left.components()
            .cmp(right.components())
            .then(first.answer.order.cmp(&second.answer.order))
    });
    let last = exits
        .into_iter()
        .map(|(_, failure)| failure)
        .next()
        .or_else(|| carried_exits.into_iter().map(|(_, failure)| failure).next())
        .map(Rejected::Goal)
        .or_else(|| first_condition(function, sources).map(|(record, decided)| Rejected::Condition(record, decided)));
    Some(certificates.beside(first.map(|failure| (place(&failure), Rejected::Goal(failure))), last))
}

/// The block of the postcondition a record of `function` owes, or reads a
/// subscript of; `None` where the record is of neither, and `Some(None)`
/// where the function has no such postcondition.
fn exit_clause<'s>(function: &'s CheckedFunction, record: &'s ObligationRecord) -> Option<Option<&'s NodePath>> {
    match (&record.subject, &record.owed_in) {
        (ObligationSubject::Postcondition { .. }, _) => Some(postcondition_block(function, record)),
        (_, OwedIn::Relation { place: RelationPlace::Postcondition, clause }) => Some(Some(clause)),
        _ => None,
    }
}

/// The block of the postcondition a record of `function` owes.
fn postcondition_block<'s>(function: &'s CheckedFunction, record: &ObligationRecord) -> Option<&'s NodePath> {
    let ObligationSubject::Postcondition { relation_ordinal } = &record.subject else {
        return None;
    };
    function
        .postconditions
        .get(*relation_ordinal as usize)
        .map(|postcondition| &postcondition.selector.block)
}

/// The kind of record the goal of a clause without one or of a carried
/// invariant stands for and the place the clause is written in; `None` for a
/// goal that decides no verdict.
fn clause_kind(drafted: &Drafted) -> Option<(RecordKind, RelationPlace)> {
    match drafted.kind {
        DraftKind::CarriedInvariant => {
            let carried = drafted.carried.as_ref()?;
            Some((carried.position.kind(), RelationPlace::TypeInvariant))
        }
        DraftKind::RangeRequirement => Some((RecordKind::CallRequirement, RelationPlace::Requirement)),
        DraftKind::RangeEndpoints => Some((RecordKind::RangeEndpoints, RelationPlace::Requirement)),
        DraftKind::RangeHeaderInvariant | DraftKind::MovedHeaderInvariant => Some((RecordKind::HeaderInvariant, RelationPlace::LoopHeaderInvariant)),
        DraftKind::RangePostcondition => Some((RecordKind::Postcondition, RelationPlace::Postcondition)),
        DraftKind::MovedRequirement => Some((RecordKind::CallRequirement, RelationPlace::Requirement)),
        DraftKind::MovedRequirementReads => {
            Some((RecordKind::RelationBounds(RelationPlace::Requirement), RelationPlace::Requirement))
        }
        DraftKind::MovedHeaderReads => Some((
            RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant),
            RelationPlace::LoopHeaderInvariant,
        )),
        DraftKind::MovedLocalReads => {
            Some((RecordKind::RelationBounds(RelationPlace::LocalInvariant), RelationPlace::LocalInvariant))
        }
        DraftKind::MovedPostcondition => Some((RecordKind::Postcondition, RelationPlace::Postcondition)),
        DraftKind::MovedPostconditionReads => {
            Some((RecordKind::RelationBounds(RelationPlace::Postcondition), RelationPlace::Postcondition))
        }
        DraftKind::PostconditionReads
        | DraftKind::IntegerDomain
        | DraftKind::ConversionDomain
        | DraftKind::CallRequirement => None,
    }
}

/// The rejection of the certificate of the local invariant `record` owes,
/// the last the walk judged at its node; `None` where the walk rejected none
/// there, so the record's answer has no payload to report.
fn rejected_certificate<'s>(sources: &'s Sources, record: &ObligationRecord) -> Option<&'s Rejection> {
    sources
        .certificates
        .iter()
        .rev()
        .find(|certified| certified.node == record.site)
        .and_then(|certified| match &certified.verdict {
            Ok(Certificate::Rejected(rejection)) => Some(rejection),
            _ => None,
        })
}

/// The rule a certificate's rejection cites and the node it stands at.
const fn certificate_rule(rejection: &Rejection) -> (SemanticRule, &NodePath) {
    match rejection {
        Rejection::Prf1(payload) => (SemanticRule::Prf1, &payload.node),
        Rejection::Prf2(payload) => (SemanticRule::Prf2, &payload.node),
    }
}

/// The disposition a certificate's rejection names [PRF-1, DIAG-1]: its
/// derivation's, and none where the failed condition derives nothing.
fn certificate_disposition(rejection: &Rejection) -> Option<DerivedDisposition> {
    let Rejection::Prf1(payload) = rejection else {
        return None;
    };
    payload.derivation.as_ref().map(|derivation| match derivation.disposition {
        CertificateDisposition::Unproved => DerivedDisposition::Unproved,
        CertificateDisposition::Refuted => DerivedDisposition::Refuted,
        CertificateDisposition::OverCeiling(ceiling) => over_ceiling(ceiling),
        CertificateDisposition::Redundant => DerivedDisposition::Redundant,
    })
}

/// What the draft's acceptance did with each function it judged, on this
/// thread, for a test that reads which functions the new checker decides.
#[cfg(test)]
pub(crate) mod log {
    use std::cell::{Cell, RefCell};

    use super::{Kept, TypeContext};
    use crate::semantic::model::CheckedFunction;

    /// What the draft's acceptance did with one function.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub(crate) enum Decision {
        /// The new checker's answers decided it: accepted or not.
        Decided { accepted: bool },
        /// It kept the active verdict, with the record that kept it,
        /// described, where one did.
        Kept { why: Kept, record: Option<String> },
    }

    thread_local! {
        static DECISIONS: RefCell<Option<Vec<(String, Decision)>>> = const { RefCell::new(None) };
        static KEEPING: Cell<Option<&'static str>> = const { Cell::new(None) };
    }

    /// `run`'s result, where each function with a parameter named
    /// `parameter` keeps the active verdict on this thread, as one the new
    /// checker gives nothing of does.
    pub(crate) fn keeping<T>(parameter: &'static str, run: impl FnOnce() -> T) -> T {
        let before = KEEPING.with(|keeping| keeping.replace(Some(parameter)));
        let result = run();
        KEEPING.with(|keeping| keeping.set(before));
        result
    }

    pub(super) fn keeps(function: &CheckedFunction) -> bool {
        KEEPING.with(Cell::get).is_some_and(|name| function.parameters.iter().any(|parameter| parameter.name == name))
    }

    /// `run`'s result, with each decision the draft's acceptance made on
    /// this thread while it ran, by function instance.
    pub(crate) fn decisions<T>(run: impl FnOnce() -> T) -> (T, Vec<(String, Decision)>) {
        DECISIONS.with(|decisions| *decisions.borrow_mut() = Some(Vec::new()));
        let result = run();
        let decisions = DECISIONS.with(|decisions| decisions.borrow_mut().take()).unwrap_or_default();
        (result, decisions)
    }

    fn push(types: &TypeContext<'_>, function: &CheckedFunction, decision: Decision) {
        DECISIONS.with(|decisions| {
            if let Some(decisions) = decisions.borrow_mut().as_mut() {
                let signature = &types.signatures[function.id.0 as usize];
                let instance = types
                    .render_function_instance(signature)
                    .unwrap_or_else(|_| panic!("cannot spell the instance of {}", function.name));
                decisions.push((instance, decision));
            }
        });
    }

    pub(super) fn kept(types: &TypeContext<'_>, function: &CheckedFunction, why: &Kept) {
        let index = match why {
            Kept::Unanswered(record) | Kept::Unselected(record) => Some(*record as usize),
            Kept::NotJudged(record) | Kept::Active(record) => Some(*record),
            Kept::NoRun
            | Kept::StateFailure
            | Kept::Unformed
            | Kept::UnselectedClause(_)
            | Kept::Unposed => None,
        };
        let record = index.and_then(|index| function.obligations.get(index)).map(|record| {
            format!(
                "{} {:?} at {:?}, answered {:?}",
                record.rule.id(),
                record.subject,
                record.site.components(),
                index.and_then(|index| function.entailment.answers.get(index))
            )
        });
        push(types, function, Decision::Kept { why: why.clone(), record });
    }

    pub(super) fn decided(types: &TypeContext<'_>, function: &CheckedFunction, accepted: bool) {
        push(types, function, Decision::Decided { accepted });
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{Certificates, Reported, certificate_disposition, certificate_rule};
    use crate::NodePath;
    use crate::semantic::SemanticRule;
    use crate::semantic::kernel::certificate::rejection::{Prf2, Rejection};
    use crate::semantic::kernel::permission::{AccessSite, Apart, Disposition, Overlapping};
    use crate::semantic::kernel::state::accesses::AccessKind;
    use crate::semantic::model::CheckedLoopId;
    use crate::semantic::range_facts::{CheckedApart, CheckedRangeLoop};

    /// The node of the certificate of loop `id`.
    fn node(id: u32) -> NodePath {
        NodePath { components: vec![id] }
    }

    /// A rejection of the certificate of loop `id`.
    fn rejects(id: u32) -> Apart {
        let site = AccessSite { node: node(id), kind: AccessKind::Write };
        let overlapping = Overlapping { first: site.clone(), second: site, disposition: Disposition::Open };
        Apart::Rejects { at: node(id), overlapping, refuted: false }
    }

    /// What is reported beside `body` and `exit`, a goal named by its text,
    /// of a function whose loop `n` has the `n`th of `verdicts`, one with none
    /// left out, and stands in the walk at the `n`th of `orders`.
    fn reported(
        verdicts: &[Option<Apart>],
        orders: &[usize],
        body: Option<(usize, &'static str)>,
        exit: Option<&'static str>,
    ) -> String {
        let ids = || (0..).map(CheckedLoopId);
        let counted = |id: CheckedLoopId| CheckedRangeLoop {
            invariants: Vec::new(),
            moved: Vec::new(),
            apart: Some(CheckedApart { node: node(id.0), uses: Vec::new() }),
        };
        let loops: BTreeMap<_, _> = ids().take(verdicts.len()).map(|id| (id, counted(id))).collect();
        let verdicts: BTreeMap<_, _> =
            ids().zip(verdicts).filter_map(|(id, verdict)| Some((id, verdict.clone()?))).collect();
        let orders = ids().zip(orders.iter().copied()).collect();
        let certificates = Certificates::of(&loops, &verdicts, &orders, &|_| false).expect("each rejected one has a place");
        match certificates.beside(body, exit) {
            None => "accepted".to_owned(),
            Some(Reported::Goal(goal)) => goal.to_owned(),
            Some(Reported::Overlapping(at, _)) => format!("overlapping {:?}", at.components()),
            Some(Reported::Rejected(_)) => "steps".to_owned(),
            Some(Reported::Unjudged(at)) => format!("unjudged {:?}", at.components()),
        }
    }

    /// [PAR-3, DIAG-4] a function is accepted only where each of its
    /// certificates holds: one whose facts are not all formed, one of a form
    /// the new checker does not judge and one with no verdict stop it, and
    /// any rejection of the function is reported first. No source the front
    /// end admits reaches the three together, so only this test does.
    #[test]
    fn a_certificate_not_judged_never_accepts() {
        let unproved = || Some(Apart::Unproved("a fact".to_owned()));
        let gap = || Some(Apart::Gap("a form".to_owned()));
        let holds = || Some(Apart::Holds);
        assert_eq!(reported(&[], &[], None, None), "accepted");
        assert_eq!(reported(&[holds()], &[], None, None), "accepted");
        for verdict in [unproved(), gap(), None] {
            assert_eq!(reported(&[holds(), verdict.clone()], &[], None, None), "unjudged [1]", "{verdict:?}");
            let alone = std::slice::from_ref(&verdict);
            assert_eq!(reported(alone, &[], Some((3, "goal")), None), "goal", "{verdict:?}");
            assert_eq!(reported(alone, &[], None, Some("exit")), "exit", "{verdict:?}");
            assert_eq!(reported(&[verdict.clone(), Some(rejects(1))], &[0, 1], None, None), "overlapping [1]", "{verdict:?}");
        }
        assert_eq!(reported(&[gap(), unproved()], &[], None, None), "unjudged [0]");
    }

    /// [DIAG-4] a rejected certificate stands among the goals of the body by
    /// its place in the walk, before every goal at an exit, and of two the one
    /// the walk meets first is reported.
    #[test]
    fn a_rejected_certificate_stands_at_its_place_in_the_walk() {
        let steps = Apart::Rejected(Rejection::Prf2(Prf2 {
            node: node(0),
            name: "within".to_owned(),
            found_by: Vec::new(),
            takes: None,
            repair: Vec::new(),
        }));
        for (verdict, name) in [(rejects(0), "overlapping [0]"), (steps, "steps")] {
            let one = |body, exit| reported(&[Some(verdict.clone())], &[5], body, exit);
            assert_eq!(one(None, None), name);
            assert_eq!(one(Some((4, "before")), Some("exit")), "before");
            assert_eq!(one(Some((6, "after")), Some("exit")), name);
            assert_eq!(one(None, Some("exit")), name);
        }
        assert_eq!(reported(&[Some(rejects(0)), Some(rejects(1))], &[7, 2], None, None), "overlapping [1]");
    }

    /// [PRF-2] a named step's rejection cites the active RANGE-4 at the
    /// step's own node, with no disposition, since a lookup derives nothing.
    /// The active formation refuses a step whose name or number of values is
    /// wrong before the walk, so only this test reads the mapping.
    #[test]
    fn a_prf_2_rejection_cites_the_active_range_4_at_its_step() {
        let node = NodePath { components: vec![3, 1] };
        let rejection = Rejection::Prf2(Prf2 {
            node: node.clone(),
            name: "within".to_owned(),
            found_by: Vec::new(),
            takes: None,
            repair: Vec::new(),
        });
        assert_eq!(certificate_rule(&rejection), (SemanticRule::Prf2, &node));
        assert_eq!(certificate_disposition(&rejection), None);
    }
}
