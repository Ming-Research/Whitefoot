//! [`decides`] selects the records whose answers may decide a function. These cover subscript bounds
//! [OP-4], in the body or in a requirement, a postcondition or an invariant of the function [REL-6]
//! or a step of its certificates [PRF-1], operation and conversion domains [OP-17], range formation
//! [REF-4], places that may overlap [EFF-5, OP-11, REF-2], written call requirements and
//! postconditions, and loop header and local invariants, a local invariant's certificate included
//! [REL-6, PRF-1, PRF-2], and the clauses among them without a shared record, such as the range
//! clauses: a callee's requirement at each call, a range invariant at each input of its loop's
//! header and a postcondition at each exit it selects [REL-3]; and each invariant a type carries, at
//! each call, formation, exit and edge that leaves an atomic block [REL-3, INV-2], which the walk
//! judges as a goal of its own whether or not it has a shared record. A kept rejection of a
//! subscript a relation reads is cited as REL-6 too.
//!
//! What the walk could not form or judge of a function stops it as unsupported at the clause or the
//! construct, unless something else rejects it: a goal not proved does where every fact of the
//! state was formed, and where one was not, only a goal the facts refute, since the missing one may
//! prove any other. A state that did not form, a record the walk passed over and one of a kind this
//! file does not list are failures of the compiler.
//!
//! A function at one of whose positions a type is over the limit on carried
//! invariants [INV-2, REL-3] is rejected before any of this, whichever
//! records it has: the limit is a rule about types and waits on no answer.
//!
//! So is one whose contract is contradictory at its declaration [CALL-6]
//! ([`super::contradictory_contracts`]), type invariants included.
//!
//! A postcondition no exit selects rejects a function before any goal
//! [REL-5], a range clause's too.
//!
//! The separation certificates of a function are judged beside the walk [PAR-3]
//! (`kernel::permission::layers::certificates`). The function is accepted only where each of them
//! holds; one the checker cannot judge stops it as unsupported, unless something else rejects it.
//!
//! The callee's own records check reads in its requirements at entry after
//! the earlier requirements [REL-3, REL-4], and no call owes them again. A
//! declaration with no body, a function's or an interface member's, has no
//! walk of its own: [`TypeContext::entry_verdict`] judges those reads, and the
//! reads of a type's invariants too, at the type's declaration.

use std::collections::{BTreeMap, HashMap};
use std::sync::PoisonError;

use super::acceptance::unpreserved_use;
use super::references::InvalidationEvent;
use super::{CheckStop, TypeContext, repairs};
use crate::diagnostic_repairs::redundant::condition_fix;
use crate::semantic::analysis_form::FormStop;
use crate::semantic::explanations::CountedElementRelation;
use crate::semantic::explanations::LostHeaderRelationNote;
use crate::semantic::kernel::certificate::Outcome as Certificate;
use crate::semantic::kernel::certificate::rejection::{
    Disposition as CertificateDisposition, Rejection,
};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::permission::{self, Apart, Overlapping};
use crate::semantic::kernel::redundancy::{Deletion, Repair};
use crate::semantic::kernel::relation::{Root, Subscript};
use crate::semantic::kernel::sources::contracts::{
    Contract, is_local, length_text, read_reads, reads_local,
};
use crate::semantic::kernel::sources::lost_facts::Lost;
use crate::semantic::kernel::sources::obligations::{self, OwnKind, RecordKind};
use crate::semantic::kernel::sources::own;
use crate::semantic::kernel::sources::payloads::{Disposition, Payload};
use crate::semantic::kernel::sources::range_text;
use crate::semantic::kernel::sources::{
    Answer, Claim, DecidedCondition, ExitAnswer, OwedBy, Slot, Sources, Unsupported, separations,
};
use crate::semantic::model::{CheckedFunction, CheckedLoopId, CheckedSeparationJudgment};
use crate::semantic::obligations::ObligationFamily;
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::range_facts::CheckedRangeLoop;
use crate::semantic::{
    DerivedDisposition, RelationPlace, SemanticCompilerFailure, SemanticIssue, SemanticIssueKind,
    SemanticLocation, SemanticRule, UnsupportedSemanticFeature,
};
use crate::syntax::{NodeId, SyntaxCoordinate, kept_branch};
use crate::{DeclarationRecord, DeclarationRole, NodePath, Production};

/// What owes a goal the checker judges.
#[derive(Clone, Copy)]
enum Owed<'s> {
    Record(&'s ObligationRecord),
    /// The goal of a clause without a record or of a carried invariant, which
    /// is listed beside its record where it has one, and the place the clause
    /// is written in.
    Clause {
        place: RelationPlace,
        by: &'s OwedBy,
    },
}

/// One goal the checker does not prove, with what owes it.
struct Failure<'s> {
    answer: &'s Answer,
    owed: Owed<'s>,
    /// The statement of the exit a postcondition's goal is owed at.
    exit: Option<&'s NodePath>,
    kind: RecordKind,
    /// The rejection of the local invariant's certificate, where the walk
    /// rejected it and so answered the record with no payload of its own
    /// [PRF-1, PRF-2].
    certificate: Option<&'s Rejection>,
}

impl<'s> Failure<'s> {
    /// The construct that owes the goal: of a postcondition's instance, the
    /// exit [REL-6].
    fn site(&self) -> &'s NodePath {
        match self.owed {
            Owed::Record(record) => self.exit.unwrap_or(&record.site),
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
                ObligationSubject::CallRequirement {
                    requires_clause, ..
                } => Some((&record.site, requires_clause)),
                _ => None,
            },
        }
    }

    /// Whether it is a place a callee's contract reads that `function` does
    /// not name [EFF-5].
    fn unnamed(&self, function: &CheckedFunction) -> bool {
        let Claim::Separation(number) = self.answer.goal.claim else {
            return false;
        };
        function
            .separations
            .get(number as usize)
            .is_some_and(|separation| {
                matches!(separation.judgment, CheckedSeparationJudgment::Named { .. })
            })
    }
}

/// What the checker rejects a function for.
enum Rejected<'s> {
    Goal(Failure<'s>),
    /// [OP-5] a condition it decides, with the condition's record.
    Condition(&'s ObligationRecord, &'s DecidedCondition),
}

/// What the walk could not form or judge of a function.
#[derive(Default)]
struct Gaps {
    /// The first in source order, as it is reported.
    first: Option<(NodePath, UnsupportedSemanticFeature)>,
    /// Whether the state is without a fact, so that a goal not proved may be
    /// one the fact proves.
    facts: bool,
}

impl Gaps {
    fn add(&mut self, at: &NodePath, feature: UnsupportedSemanticFeature) {
        if self
            .first
            .as_ref()
            .is_none_or(|(first, _)| at.components() < first.components())
        {
            self.first = Some((at.clone(), feature));
        }
    }

    /// The gaps of `sources`, the sources of `function` declared at
    /// `declaration`; `None` where the walk passed one of the checker's own
    /// records over, giving no reason, or one is of a kind the shared list
    /// should hold.
    fn of(function: &CheckedFunction, sources: &Sources, declaration: &NodePath) -> Option<Self> {
        let mut gaps = Self::default();
        for (record, why) in &sources.unanswered {
            let entry = function.obligations.get(*record as usize)?;
            let kind = obligations::kind(function, entry);
            gaps.facts |= kind.adds_a_fact();
            match why {
                Unsupported::UnresolvedPlace(site) => {
                    gaps.add(site, UnsupportedSemanticFeature::UnresolvedPlace)
                }
                _ => gaps.add(&entry.site, unjudged(kind)),
            }
        }
        for (record, why) in sources.unanswered_own() {
            why?;
            let position = record
                .key
                .carried
                .as_ref()
                .map(|(carried, _)| carried.position);
            let kind = own::stands_for(record.kind, position)?.0;
            gaps.facts |= kind.adds_a_fact();
            gaps.add(&record.site, unjudged(kind));
        }
        for gap in &sources.unformed {
            gaps.facts |= gap.fact;
            gaps.add(
                gap.at.as_ref().unwrap_or(declaration),
                UnsupportedSemanticFeature::UnjudgedClause,
            );
        }
        Some(gaps)
    }
}

/// What an obligation of `kind` that is not judged is reported as.
const fn unjudged(kind: RecordKind) -> UnsupportedSemanticFeature {
    if kind.carried() {
        return UnsupportedSemanticFeature::UnjudgedTypeInvariant;
    }
    match kind {
        RecordKind::RelationBounds(_)
        | RecordKind::CallRequirement
        | RecordKind::RangeEndpoints
        | RecordKind::Postcondition
        | RecordKind::HeaderInvariant
        | RecordKind::LocalInvariant => UnsupportedSemanticFeature::UnjudgedClause,
        _ => UnsupportedSemanticFeature::UnjudgedObligation,
    }
}

impl TypeContext<'_> {
    /// The verdict of `function`, which the checker's answers alone give.
    pub(super) fn function_verdict(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        if function.body.is_some() {
            self.body_verdict(function)
        } else {
            self.declaration_verdict(function)
        }
    }

    /// The verdict of `function`, which has no body: its contract is not
    /// contradictory [CALL-6], and each read of its requirements is defined
    /// where those before it hold [REL-3, REL-4].
    fn declaration_verdict(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        self.contract_rejection(function)?;
        self.judge_declared_reads(function)?;
        self.contract_stop(function)?;
        #[cfg(test)]
        log::decided(self, function, true);
        Ok(())
    }

    fn body_verdict(&self, function: &CheckedFunction) -> Result<(), CheckStop> {
        let defect = SemanticCompilerFailure::ObligationContract;
        let run = self.judged_runs.get(&function.id).ok_or(defect)?;
        // [INV-2] the limit holds at every position, whatever else the
        // function owes.
        if let Err(stop @ FormStop::OverLimit(_)) = &run.sources {
            return Err(self.form_stop(stop));
        }
        // [CALL-6] the contract is judged before anything its body owes.
        self.contract_rejection(function)?;
        let sources = run.sources.as_ref().map_err(|stop| self.form_stop(stop))?;
        // An unmatched record is of a type's invariant that the carried set
        // does not owe at the record's site [REL-3, INV-2]: one of the two is
        // wrong.
        if !sources.unmatched.is_empty()
            || !separations::unrecorded(function).is_empty()
            || sources.answers.len() != function.obligations.len()
        {
            return Err(defect.into());
        }
        let signature = self.signatures.get(function.id.0 as usize).ok_or(defect)?;
        let gaps = Gaps::of(
            function,
            sources,
            self.declarations.tree.path(signature.node)?,
        )
        .ok_or(defect)?;
        let reported = match self.reported(function, sources, &run.certificates, &gaps)? {
            Ok(()) => self.contract_stop(function),
            rejected => rejected,
        };
        #[cfg(test)]
        {
            match &reported {
                Err(CheckStop::Unsupported(stop)) => log::unsupported(self, function, stop.feature),
                Err(CheckStop::Compiler(_)) => {}
                verdict => log::decided(self, function, verdict.is_ok()),
            }
            self.note_contradictions(function, sources);
        }
        reported
    }

    /// The first of what rejects `function` in the order rejections are
    /// reported in [DIAG-4], and else the first of `gaps`. The outer failure is
    /// the compiler's.
    fn reported(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        certificates: &BTreeMap<CheckedLoopId, Apart>,
        gaps: &Gaps,
    ) -> Result<Result<(), CheckStop>, CheckStop> {
        let defect = SemanticCompilerFailure::ObligationContract;
        if let Some(record) = sources.unselected.first() {
            return Ok(Err(self.unselected(function, *record)));
        }
        if let Some(clause) = sources.unselected_clauses.first() {
            return Ok(Err(self.unselected_at(clause)));
        }
        let untaken = match first_condition(function, sources) {
            Some((_, decided)) => self.untaken(decided)?,
            None => Vec::new(),
        };
        let never = |site: &NodePath| {
            untaken.iter().any(|branch| {
                let tree = &self.declarations.tree;
                tree.node_with_path(site)
                    .and_then(|node| tree.coordinate(node).ok())
                    .is_some_and(|at| {
                        at.source() == branch.source()
                            && branch.start() <= at.start()
                            && at.end() <= branch.end()
                    })
            })
        };
        let certificates = Certificates::of(
            &function.range_facts.loops,
            certificates,
            &sources.certificate_orders,
            &never,
        )
        .ok_or(defect)?;
        let reported =
            first_reported(function, sources, certificates, gaps, &never).ok_or(defect)?;
        let stop = |at: &NodePath, feature: UnsupportedSemanticFeature| -> Result<(), CheckStop> {
            let node = self.declarations.tree.node_with_path(at).ok_or(defect)?;
            self.declarations.unsupported(feature, node)
        };
        let issue = match (reported, &gaps.first) {
            (Some(Reported::Goal(rejected)), _) => self.rejection(function, sources, &rejected),
            (Some(Reported::Overlapping(at, overlapping)), _) => {
                self.overlapping_issue(at, overlapping)
            }
            (Some(Reported::Rejected(rejection)), _) => self.certificate_issue(rejection),
            (_, Some((at, feature))) => return Ok(stop(at, *feature)),
            (Some(Reported::Unjudged(at)), None) => {
                return Ok(stop(
                    at,
                    UnsupportedSemanticFeature::UnjudgedSeparationCertificate,
                ));
            }
            (None, None) => return Ok(Ok(())),
        };
        issue.map(|issue| Err(CheckStop::source_issue(issue)))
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
        let read = |kind| matches!(kind, OwnKind::RequirementReads | OwnKind::RangeEndpoints);
        let failed = sources
            .own_goals()
            .filter(|own_goal| read(own_goal.kind))
            .filter(|own_goal| own_goal.answer.outcome != Outcome::Proved)
            .filter(|own_goal| sources.unformed.is_empty() || refuted(&own_goal.answer))
            .min_by_key(|own_goal| own_goal.answer.order);
        if let Some(own_goal) = failed {
            let missing = SemanticCompilerFailure::ObligationContract;
            let kind = match own_goal.kind {
                OwnKind::RangeEndpoints => RecordKind::RangeEndpoints,
                _ => RecordKind::RelationBounds(place),
            };
            let by = own_goal.owed.as_ref().ok_or(missing)?;
            let failure = Failure {
                answer: &own_goal.answer,
                owed: Owed::Clause { place, by },
                exit: None,
                kind,
                certificate: None,
            };
            return Err(CheckStop::source_issue(
                self.goal_issue(member, sources, &failure)?,
            ));
        }
        if let Some(gap) = sources.unformed.first() {
            let node = match &gap.at {
                Some(at) => self
                    .declarations
                    .tree
                    .node_with_path(at)
                    .ok_or(SemanticCompilerFailure::ObligationContract)?,
                None => declaration,
            };
            return self
                .declarations
                .unsupported(UnsupportedSemanticFeature::UnjudgedClause, node);
        }
        if sources
            .unanswered_own()
            .any(|(record, _)| read(record.kind))
        {
            return Err(SemanticCompilerFailure::ObligationContract.into());
        }
        Ok(())
    }

    /// Keeps, for a test, each goal of `function` the checker proved only because the state at its
    /// point is contradictory [STATE-1].
    #[cfg(test)]
    fn note_contradictions(&self, function: &CheckedFunction, sources: &Sources) {
        let mut found = Vec::new();
        for (record, slot) in function.obligations.iter().zip(&sources.answers) {
            // A carried record's answer is its member's, counted below.
            if obligations::kind(function, record).carried() {
                continue;
            }
            let kind = obligations::kind(function, record);
            found.extend(
                slot.answers()
                    .into_iter()
                    .filter(|answer| {
                        answer.outcome == Outcome::Proved && answer.contradictory == Some(true)
                    })
                    .map(|_| format!("a {kind:?} goal of the {} record", record.rule.id())),
            );
        }
        found.extend(
            sources
                .own_goals()
                .filter(|own_goal| {
                    own_goal.answer.outcome == Outcome::Proved
                        && own_goal.answer.contradictory == Some(true)
                })
                .map(|own_goal| format!("a {:?} goal", own_goal.kind)),
        );
        if let Ok(mut kept) = self.contradictions.lock() {
            kept.extend(found.into_iter().map(|found| (function.id, found)));
        }
    }

    /// [REL-5] the rejection of the postcondition of `record`, which no exit
    /// selects.
    fn unselected(&self, function: &CheckedFunction, record: u32) -> CheckStop {
        let postcondition =
            function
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

    /// The extents of what the condition `decided` never reaches: the
    /// statements of its dead branch, or the chain's links after it.
    fn untaken(&self, decided: &DecidedCondition) -> Result<Vec<SyntaxCoordinate>, CheckStop> {
        let tree = &self.declarations.tree;
        let nodes = kept_branch::dropped(tree, self.link(decided)?.0, decided.truth)?;
        nodes
            .into_iter()
            .map(|node| Ok(tree.coordinate(node)?))
            .collect()
    }

    /// The link whose test `decided` is, with the repair that deletes it.
    fn link<'d>(
        &self,
        decided: &'d DecidedCondition,
    ) -> Result<(NodeId, &'d Repair<NodePath>), CheckStop> {
        let tree = &self.declarations.tree;
        let repair = decided
            .repair
            .as_ref()
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let (Deletion::RemoveTest { link, .. } | Deletion::ResolveValueIf { link, .. }) =
            &repair.deletion
        else {
            return Err(SemanticCompilerFailure::ObligationContract.into());
        };
        let link = tree
            .node_with_path(link)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        Ok((kept_branch::link_of(tree, link)?, repair))
    }

    /// The rejection of what the checker rejects `function` for.
    fn rejection(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        rejected: &Rejected<'_>,
    ) -> Result<SemanticIssue, CheckStop> {
        match rejected {
            Rejected::Goal(failure) => self.goal_issue(function, sources, failure),
            Rejected::Condition(record, decided) => self.condition_issue(sources, record, decided),
        }
    }

    /// What lifting the kept branch would leave, excluding the statements
    /// that the deletion makes unreachable.
    fn kept_condition(
        &self,
        link: NodeId,
        repair: &Repair<NodePath>,
        truth: bool,
    ) -> Result<(kept_branch::Left, Vec<String>), CheckStop> {
        let tree = &self.declarations.tree;
        let mut unreachable = Vec::new();
        let mut gone = Vec::new();
        for statement in &repair.then_unreachable {
            let node = tree
                .node_with_path(statement)
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
            unreachable.push(tree.source_spelling(node)?);
            gone.push(tree.coordinate(node)?);
        }
        let goes = |statement| {
            tree.coordinate(statement)
                .is_ok_and(|at| gone.contains(&at))
        };
        let left = kept_branch::left(tree, link, truth, &goes)?;
        Ok((left, unreachable))
    }

    /// [OP-5, DIAG-1] Report the first test alone. For [DIAG-3], pass over
    /// tests that require a rewrite until one can be deleted. Recheck after
    /// that deletion before deciding what else can safely go in this body.
    fn condition_issue(
        &self,
        sources: &Sources,
        record: &ObligationRecord,
        decided: &DecidedCondition,
    ) -> Result<SemanticIssue, CheckStop> {
        let (link, repair) = self.link(decided)?;
        let (left, unreachable) = self.kept_condition(link, repair, decided.truth)?;
        let (disposition, mechanical_fix) =
            condition_fix(&decided.condition, repair, &left, &unreachable);
        let mut repairs = vec![repair.clone()];
        if repair.is_decided(&left) {
            let mut later = sources
                .answers
                .iter()
                .filter_map(|slot| match slot {
                    Slot::Condition(Some(test)) if test.order > decided.order => Some(test),
                    _ => None,
                })
                .collect::<Vec<_>>();
            later.sort_unstable_by_key(|test| test.order);
            for test in later {
                let (link, repair) = self.link(test)?;
                let (left, _) = self.kept_condition(link, repair, test.truth)?;
                repairs.push(repair.clone());
                if !repair.is_decided(&left) {
                    break;
                }
            }
        }
        Ok(SemanticIssue {
            rule: SemanticRule::Op5,
            location: self.declarations.node_location(&record.site)?,
            kind: SemanticIssueKind::RedundantCondition {
                residual: decided.condition.clone(),
                decided: if decided.truth { "True" } else { "False" }.to_owned(),
                disposition: Some(disposition),
                facts: decided.facts.clone(),
                mechanical_fix,
                repairs,
            },
            request: None,
            further: Vec::new(),
            unformed: None,
        })
    }

    /// The rejection of one goal the checker does not prove, at the construct that owes it, with
    /// its payload and repair.
    fn goal_issue(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        failure: &Failure<'_>,
    ) -> Result<SemanticIssue, CheckStop> {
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
            (
                RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant),
                Owed::Clause { by, .. },
            ) => self.header_read_repair(function, by, payload)?,
            _ => match self.restoring_repair(function, payload)? {
                Some(repair) => repair,
                None => payload.repairs.join("; or "),
            },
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
                return self.undischarged_relation(
                    function,
                    failure,
                    payload,
                    location,
                    disposition,
                    mechanical_fix,
                );
            }
            RecordKind::CallSeparation
            | RecordKind::ExchangeSeparation
            | RecordKind::ReferencePreservation
            | RecordKind::Condition => {
                return Err(SemanticCompilerFailure::ObligationContract.into());
            }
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
            further: Vec::new(),
            unformed: None,
        })
    }

    /// The repair that puts back what `payload`'s goal lost on the way to it
    /// (decisions `lost-header-relation-named-at-the-join` and
    /// `lost-subscript-facts-name-the-writing-call`); `None` where it lost
    /// nothing a writer can put back.
    fn restoring_repair(
        &self,
        function: &CheckedFunction,
        payload: &Payload,
    ) -> Result<Option<String>, CheckStop> {
        let header = match payload.lost.as_deref() {
            None => return Ok(None),
            Some(Lost::Calls(notes)) => {
                let calls = self.killing_calls(function, notes)?;
                let Some(note) = notes.first().filter(|_| !calls.is_empty()) else {
                    return Ok(None);
                };
                return Ok(Some(repairs::bounds_after_kill(
                    &payload.obligation,
                    payload.obligation.contains('^'),
                    &note.measure,
                    &calls,
                )));
            }
            Some(Lost::Header(header)) => header,
        };
        let missing = SemanticCompilerFailure::ObligationContract;
        let tree = &self.declarations.tree;
        let mut written = tree.node_with_path(&header.invariant).ok_or(missing)?;
        while tree.production(written)? != Production::HeaderInvariant {
            written = tree.parent(written)?.ok_or(missing)?;
        }
        let Some(name) = self
            .declarations
            .optional_declaration_at(written, DeclarationRole::Invariant)?
        else {
            return Ok(None);
        };
        let relation = {
            let contracts = self
                .contracts
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            contracts
                .header_invariant(function.id, &header.invariant)
                .ok_or(missing)?
                .spelling
                .clone()
        };
        let note = LostHeaderRelationNote {
            name: name.spelling().to_owned(),
            relation,
            conjunct: header.conjunct.clone(),
            incoming: header.incoming.clone(),
            calls: header.calls.clone(),
        };
        self.lost_header_repair(function, &note).map(Some)
    }

    /// The rejection of a judgment of places the checker does not prove [EFF-5, OP-11, REF-2], by
    /// the pair of them it kept as open, or by the place the function does not name.
    fn separation_issue(
        &self,
        function: &CheckedFunction,
        sources: &Sources,
        failure: &Failure<'_>,
    ) -> Result<SemanticIssue, CheckStop> {
        let missing = SemanticCompilerFailure::ObligationContract;
        let (Owed::Record(record), Claim::Separation(number)) =
            (failure.owed, &failure.answer.goal.claim)
        else {
            return Err(missing.into());
        };
        let judgment = function.separations.get(*number as usize).ok_or(missing)?;
        let open = match sources.separations.get(*number as usize) {
            Some(Some(Ok(settled))) => settled.open.as_ref().ok_or(missing)?,
            _ => return Err(missing.into()),
        };
        let kind = match (&judgment.judgment, open) {
            (
                CheckedSeparationJudgment::Named {
                    callee,
                    repair,
                    names,
                    ..
                },
                separations::Unsettled::Unnamed(place),
            ) => SemanticIssueKind::UnpassedContractRead {
                unnamed: self.render_open_place(place, names)?,
                callee: callee.clone(),
                mechanical_fix: repair,
            },
            (
                CheckedSeparationJudgment::Call {
                    exchange, names, ..
                },
                separations::Unsettled::Pair(open),
            ) => SemanticIssueKind::UndischargedCallSeparation {
                residual: open.form.render(
                    &self.render_open_place(&open.left, names)?,
                    &self.render_open_place(&open.right, names)?,
                ),
                mechanical_fix: if open.borrow_offset {
                    repairs::BIND_CALL_OFFSET
                } else if *exchange {
                    repairs::EXCHANGE_SEPARATION
                } else {
                    repairs::call_separation(open.form, open.one_argument)
                }
                .to_owned(),
            },
            (
                CheckedSeparationJudgment::Preserved { happened, .. },
                separations::Unsettled::Pair(open),
            ) => {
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
                let event = if open.key_sets {
                    InvalidationEvent::KeySetEnded.phrase()
                } else {
                    happened
                };
                unpreserved_use(used, event)
            }
            _ => return Err(missing.into()),
        };
        Ok(SemanticIssue {
            rule: record.rule,
            location: self.declarations.node_location(&record.site)?,
            kind,
            request: None,
            further: Vec::new(),
            unformed: None,
        })
    }

    /// The repair of a subscript of a loop header invariant whose bound the checker does not prove.
    /// At the counted loop's own binder, whose element need not exist at a header, the relation is
    /// stated over a range (decision `counted-loop-binder-bound-gets-range-forms`); at any other
    /// subscript the bound is to be proved at each input, beside the payload's own routes. No guard
    /// reaches a header.
    fn header_read_repair(
        &self,
        function: &CheckedFunction,
        read: &OwedBy,
        payload: &Payload,
    ) -> Result<String, CheckStop> {
        let missing = SemanticCompilerFailure::ObligationContract;
        let contracts = self
            .contracts
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let contract = contracts
            .header_invariant(function.id, &read.clause)
            .ok_or(missing)?;
        let subscript = contract
            .subscripts
            .iter()
            .find(|subscript| subscript.node == read.site);
        let tree = &self.declarations.tree;
        let mut header = tree.node_with_path(&read.clause).ok_or(missing)?;
        while tree.production(header)? != Production::HeaderInvariant {
            header = tree.parent(header)?.ok_or(missing)?;
        }
        // A range clause already states its relation over a range.
        let named = self
            .declarations
            .optional_declaration_at(header, DeclarationRole::Invariant)?;
        let element = match (subscript, named) {
            (Some(subscript), Some(named)) => {
                self.counted_element(function, header, contract, subscript, named.spelling())?
            }
            _ => None,
        };
        if let (Some(element), Some(subscript), Some(named)) = (element, subscript, named) {
            // The requirement names the run's length, so the run must not be
            // one the binder selects.
            let extent =
                (!reads_local(&subscript.base, element.binder)).then(|| length_text(subscript));
            return Ok(repairs::counted_element_invariant(
                named.spelling(),
                &element,
                extent.as_deref(),
            ));
        }
        let name = named.map_or(contract.spelling.as_str(), DeclarationRecord::spelling);
        Ok(std::iter::once(repairs::loop_invariant_formation(name))
            .chain(payload.repairs.iter().cloned())
            .collect::<Vec<_>>()
            .join("; or "))
    }

    /// The relation of the header invariant `name` at one element, where
    /// `subscript` is at the binder of the counted loop that writes it at
    /// `header`; `None` at any other subscript. No binding of a function
    /// shadows another [TYPE-6], so the binder's spelling names it alone.
    fn counted_element(
        &self,
        function: &CheckedFunction,
        header: NodeId,
        contract: &Contract,
        subscript: &Subscript,
        name: &str,
    ) -> Result<Option<CountedElementRelation>, CheckStop> {
        let missing = SemanticCompilerFailure::InvalidResolution;
        let tree = &self.declarations.tree;
        let header_loop = tree.parent(header)?.ok_or(missing)?;
        let Some(range) = tree.first_child_with(header_loop, Production::ForBinding)? else {
            return Ok(None);
        };
        let binder_name = self
            .declarations
            .declaration_at(range, DeclarationRole::CountedBinder)?
            .spelling();
        let [(read, _)] = subscript.offset.terms.as_slice() else {
            return Ok(None);
        };
        let Root::Local(binder) = read.root else {
            return Ok(None);
        };
        if subscript.offset_text != binder_name || !is_local(&subscript.offset, binder) {
            return Ok(None);
        }
        let lower = tree
            .first_child_with(range, Production::Atom)?
            .ok_or(missing)?;
        let mut declared = header_loop;
        while tree.production(declared)? != Production::FnDecl {
            declared = tree.parent(declared)?.ok_or(missing)?;
        }
        let written = tree.source_spelling(declared)?;
        let taken = |name: &str| {
            written
                .split(|character: char| !character.is_ascii_alphanumeric() && character != '_')
                .any(|word| word == name)
                || self
                    .declarations
                    .resolved
                    .declarations()
                    .iter()
                    .any(|record| {
                        record.spelling() == name && repairs::keeps_its_name(record.role())
                    })
        };
        let variable = repairs::fresh_repair_name("k", taken);
        let mut reads = Vec::new();
        for (read, _) in &contract.reads {
            read_reads(read, &mut reads);
        }
        let requirement_in_scope = reads.iter().all(|read| match read.root {
            Root::Local(binding) => {
                binding == binder
                    || function
                        .parameters
                        .iter()
                        .any(|parameter| parameter.binding == binding)
            }
            _ => true,
        });
        Ok(Some(CountedElementRelation {
            binder,
            binder_name: binder_name.to_owned(),
            lower: tree.source_spelling(lower)?,
            relation: range_text::at_element(&contract.spelling, binder_name, &variable),
            requirement: repairs::fresh_repair_name(&format!("{name}_all"), taken),
            requirement_in_scope,
            variable,
        }))
    }

    /// The rejection of the separation certificate at `at`, which leaves
    /// `overlapping` [PAR-3].
    fn overlapping_issue(
        &self,
        at: &NodePath,
        overlapping: &Overlapping,
    ) -> Result<SemanticIssue, CheckStop> {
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
            further: Vec::new(),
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
        let location = match pending {
            Some(read) => read.read.clone(),
            None => self.declarations.node_location(node)?,
        };
        Ok(SemanticIssue {
            rule,
            location,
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
            further: Vec::new(),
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
            Owed::Clause {
                place: RelationPlace::Requirement,
                by,
            } => (
                RelationPlace::Requirement,
                self.requires_clause(&by.clause)?,
            ),
            Owed::Clause { place, by } => (place, by.clause.clone()),
            Owed::Record(record) => match &record.subject {
                ObligationSubject::CallRequirement {
                    requires_clause, ..
                } => (RelationPlace::Requirement, requires_clause.clone()),
                ObligationSubject::Postcondition { .. } => (
                    RelationPlace::Postcondition,
                    postcondition_block(function, record)
                        .ok_or(SemanticCompilerFailure::ObligationContract)?
                        .clone(),
                ),
                ObligationSubject::LoopInvariant { .. } => {
                    (RelationPlace::LoopHeaderInvariant, record.site.clone())
                }
                ObligationSubject::SourceProof => {
                    (RelationPlace::LocalInvariant, record.site.clone())
                }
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
            further: Vec::new(),
            unformed: None,
        })
    }

    /// The whole `requires` clause the relation at `path` is written in,
    /// which a requirement's record names too.
    pub(super) fn requires_clause(&self, path: &NodePath) -> Result<NodePath, CheckStop> {
        let tree = &self.declarations.tree;
        let mut node = tree
            .node_with_path(path)
            .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        while tree.production(node)? != Production::RequiresClause {
            node = tree
                .parent(node)?
                .ok_or(SemanticCompilerFailure::InvalidResolution)?;
        }
        Ok(tree.path(node)?.clone())
    }
}

/// The disposition a payload states.
pub(super) const fn derived(payload: &Payload) -> DerivedDisposition {
    match payload.disposition {
        Disposition::Refuted => DerivedDisposition::Refuted,
        Disposition::Unproved => DerivedDisposition::Unproved,
        Disposition::OverCeiling(ceiling) => over_ceiling(ceiling),
    }
}

/// Whether the facts there are contradict the goal of `answer`, which no
/// further fact proves but by a contradiction.
fn refuted(answer: &Answer) -> bool {
    answer
        .payload
        .as_ref()
        .is_some_and(|payload| matches!(payload.disposition, Disposition::Refuted))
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
    /// The first in source order that the checker does not judge.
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
        let mut found = Self {
            rejected: None,
            unjudged: None,
        };
        for (id, certificate) in loops
            .iter()
            .filter_map(|(id, counted)| Some((id, counted.apart.as_ref()?)))
        {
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
                    if found
                        .unjudged
                        .is_none_or(|first| at.components() < first.components())
                    {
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
    fn beside<Goal>(
        self,
        body: Option<(usize, Goal)>,
        exit: Option<Goal>,
    ) -> Option<Reported<'s, Goal>> {
        match (body, self.rejected) {
            (Some((order, goal)), Some((place, ..))) if order < place => Some(Reported::Goal(goal)),
            (_, Some((_, _, Apart::Rejected(rejection)))) => Some(Reported::Rejected(rejection)),
            (_, Some((_, at, Apart::Rejects { overlapping, .. }))) => {
                Some(Reported::Overlapping(at, overlapping))
            }
            (Some((_, goal)), _) => Some(Reported::Goal(goal)),
            (None, _) => exit
                .map(Reported::Goal)
                .or(self.unjudged.map(Reported::Unjudged)),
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

/// The failure reported of `function`'s goals the checker does not prove [DIAG-4]: the first in the
/// order the walk judged the body's goals in, a loop header invariant's inputs, a local invariant's
/// certificate and the invariants a call, a formation or an edge that leaves an atomic block owes
/// included, of the requirements one call owes the first in written order [REL-6]; else that of the
/// first written postcondition in source order: the first subscript it reads whose bound fails at
/// an exit, in the order of the exits, and else its instance [REL-4]; and else the first carried
/// one at the first exit in source order, so that a body's obligation comes before its
/// postconditions; and else the first condition the basis decides [OP-5], since a goal that is not
/// proved may be the fact that decides it. A rejected separation certificate stands where the walk
/// enters its loop's header, after the goals of the loop's endpoints and before every goal of its
/// body, and so before every postcondition and condition; one not judged is reported where nothing
/// is rejected. A goal of the body or a certificate at a site `never` names, in the branch that
/// condition never takes, is not reported: the condition's repair deletes it. A record with no
/// answer is one of `gaps`, and is passed over here. Where `gaps` holds a fact, a goal not proved
/// is reported only where the facts refute it, or where its certificate fails by a condition no
/// fact changes. `Some(None)` where nothing is reported, and `None` where a record's answer is not
/// of its kind.
fn first_reported<'s>(
    function: &'s CheckedFunction,
    sources: &'s Sources,
    certificates: Certificates<'s>,
    gaps: &Gaps,
    never: &dyn Fn(&NodePath) -> bool,
) -> Option<Option<Reported<'s, Rejected<'s>>>> {
    let stands = |failure: &Failure<'_>| {
        !gaps.facts
            || failure
                .certificate
                .map_or_else(|| refuted(failure.answer), permission::apart::fact_free)
    };
    let mut body = Vec::new();
    let mut exits = Vec::new();
    let mut carried_exits = Vec::new();
    for (record, slot) in function.obligations.iter().zip(&sources.answers) {
        let kind = obligations::kind(function, record);
        // A carried record's member reports it.
        if kind.carried() {
            continue;
        }
        let mut left = None;
        let failed = match slot {
            Slot::One(answer) => (answer.outcome != Outcome::Proved).then_some(answer.as_ref()),
            Slot::Exits(answers) => answers.iter().find_map(|exit| match exit {
                ExitAnswer::Judged { answer, exit, .. } if answer.outcome != Outcome::Proved => {
                    left = exit.as_ref();
                    Some(answer.as_ref())
                }
                ExitAnswer::Judged { .. } | ExitAnswer::NotSelected { .. } => None,
            }),
            Slot::Inputs(inputs) => inputs
                .iter()
                .map(|(_, answer)| answer)
                .filter(|answer| answer.outcome != Outcome::Proved)
                .min_by_key(|answer| answer.order),
            // [FN-2] a generic body's conditions are its template's.
            Slot::Unowed if kind == RecordKind::Condition => None,
            // Reported after every goal.
            Slot::Condition(_) => None,
            Slot::Unanswered => None,
            Slot::Unowed => return None,
        };
        let Some(answer) = failed else {
            continue;
        };
        let certificate = match kind {
            RecordKind::LocalInvariant if answer.payload.is_none() => {
                Some(rejected_certificate(sources, record)?)
            }
            _ => None,
        };
        let failure = Failure {
            answer,
            owed: Owed::Record(record),
            exit: left,
            kind,
            certificate,
        };
        if !stands(&failure) {
            continue;
        }
        match exit_clause(function, record) {
            Some(clause) => exits.push((clause?, failure)),
            None => body.push(failure),
        }
    }
    for own_goal in sources.own_goals() {
        // The shared list has a record of every obligation of the other
        // kinds, so one here is a fault of that list.
        let (kind, place) = own::stands_for(
            own_goal.kind,
            own_goal.carried.as_ref().map(|carried| carried.position),
        )?;
        if own_goal.answer.outcome == Outcome::Proved {
            continue;
        }
        let by = own_goal.owed.as_ref()?;
        let failure = Failure {
            answer: &own_goal.answer,
            owed: Owed::Clause { place, by },
            exit: by.exit.as_ref(),
            kind,
            certificate: None,
        };
        if !stands(&failure) {
            continue;
        }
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
    // judgment of places share its answer and its order, and stay as listed. A
    // place a requirement of the call reads that the function does not name is
    // rejected before the requirement: of two rejections at one node, the one
    // whose rule is defined first stands [DIAG-4, EFF-5].
    let mut calls: HashMap<&NodePath, usize> = HashMap::new();
    for failure in &body {
        if let Some((site, _)) = failure.called() {
            let first = calls.entry(site).or_insert(failure.answer.order);
            *first = failure.answer.order.min(*first);
        }
    }
    let place = |failure: &Failure<'_>| {
        let call = match failure.called() {
            Some((site, _)) => calls.get(site),
            None if failure.unnamed(function) => calls.get(failure.site()),
            None => None,
        };
        let order = failure.answer.order;
        call.map_or(order, |first| order.min(*first))
    };
    let first = body
        .into_iter()
        .filter(|failure| !never(failure.site()))
        .min_by_key(|failure| {
            let clause = failure
                .called()
                .map_or(&[][..], |(_, clause)| clause.components());
            (place(failure), clause, failure.answer.order)
        });
    exits.sort_by_key(|(clause, failure)| {
        (
            clause.components(),
            failure.kind == RecordKind::Postcondition,
            failure.exit.map(NodePath::components),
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
        .or_else(|| {
            first_condition(function, sources)
                .map(|(record, decided)| Rejected::Condition(record, decided))
        });
    Some(certificates.beside(
        first.map(|failure| (place(&failure), Rejected::Goal(failure))),
        last,
    ))
}

/// The block of the postcondition a record of `function` owes; `None` where it
/// owes none, and `Some(None)` where the function has no such postcondition.
fn exit_clause<'s>(
    function: &'s CheckedFunction,
    record: &'s ObligationRecord,
) -> Option<Option<&'s NodePath>> {
    matches!(record.subject, ObligationSubject::Postcondition { .. })
        .then(|| postcondition_block(function, record))
}

/// The block of the postcondition a record of `function` owes.
fn postcondition_block<'s>(
    function: &'s CheckedFunction,
    record: &ObligationRecord,
) -> Option<&'s NodePath> {
    let ObligationSubject::Postcondition { relation_ordinal } = &record.subject else {
        return None;
    };
    function
        .postconditions
        .get(*relation_ordinal as usize)
        .map(|postcondition| &postcondition.selector.block)
}

/// The rejection of the certificate of the local invariant `record` owes,
/// the last the walk judged at its node; `None` where the walk rejected none
/// there, so the record's answer has no payload to report.
fn rejected_certificate<'s>(
    sources: &'s Sources,
    record: &ObligationRecord,
) -> Option<&'s Rejection> {
    sources
        .certificates
        .iter()
        .rev()
        .find(|certified| certified.node == record.site)
        .and_then(|certified| match &certified.verdict {
            Certificate::Rejected(rejection) => Some(rejection),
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
    payload
        .derivation
        .as_ref()
        .map(|derivation| match derivation.disposition {
            CertificateDisposition::Unproved => DerivedDisposition::Unproved,
            CertificateDisposition::Refuted => DerivedDisposition::Refuted,
            CertificateDisposition::OverCeiling(ceiling) => over_ceiling(ceiling),
            CertificateDisposition::Redundant => DerivedDisposition::Redundant,
        })
}

/// What the specification's acceptance did with each function it judged, on this thread, for a test
/// that reads which functions the checker decides.
#[cfg(test)]
pub(crate) mod log {
    use std::cell::RefCell;

    use super::TypeContext;
    use crate::semantic::UnsupportedSemanticFeature;
    use crate::semantic::model::CheckedFunction;

    /// What the specification's acceptance gave one function.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub(crate) enum Decision {
        /// The checker's answers decided it: accepted or not.
        Decided { accepted: bool },
        /// The checker has no judgment yet of something it owes, and nothing rejects it.
        Unsupported(UnsupportedSemanticFeature),
    }

    thread_local! {
        static DECISIONS: RefCell<Option<Vec<(String, Decision)>>> = const { RefCell::new(None) };
    }

    /// `run`'s result, with each decision the specification's acceptance made on this thread while
    /// it ran, by function instance.
    pub(crate) fn decisions<T>(run: impl FnOnce() -> T) -> (T, Vec<(String, Decision)>) {
        DECISIONS.with(|decisions| *decisions.borrow_mut() = Some(Vec::new()));
        let result = run();
        let decisions = DECISIONS
            .with(|decisions| decisions.borrow_mut().take())
            .unwrap_or_default();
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

    pub(super) fn unsupported(
        types: &TypeContext<'_>,
        function: &CheckedFunction,
        feature: UnsupportedSemanticFeature,
    ) {
        push(types, function, Decision::Unsupported(feature));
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
        NodePath {
            components: vec![id],
        }
    }

    /// A rejection of the certificate of loop `id`.
    fn rejects(id: u32) -> Apart {
        let site = AccessSite {
            node: node(id),
            kind: AccessKind::Write,
        };
        let overlapping = Overlapping {
            first: site.clone(),
            second: site,
            disposition: Disposition::Open,
        };
        Apart::Rejects {
            at: node(id),
            overlapping,
            refuted: false,
        }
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
            apart: Some(CheckedApart { node: node(id.0) }),
        };
        let loops: BTreeMap<_, _> = ids()
            .take(verdicts.len())
            .map(|id| (id, counted(id)))
            .collect();
        let verdicts: BTreeMap<_, _> = ids()
            .zip(verdicts)
            .filter_map(|(id, verdict)| Some((id, verdict.clone()?)))
            .collect();
        let orders = ids().zip(orders.iter().copied()).collect();
        let certificates = Certificates::of(&loops, &verdicts, &orders, &|_| false)
            .expect("each rejected one has a place");
        match certificates.beside(body, exit) {
            None => "accepted".to_owned(),
            Some(Reported::Goal(goal)) => goal.to_owned(),
            Some(Reported::Overlapping(at, _)) => format!("overlapping {:?}", at.components()),
            Some(Reported::Rejected(_)) => "steps".to_owned(),
            Some(Reported::Unjudged(at)) => format!("unjudged {:?}", at.components()),
        }
    }

    /// [PAR-3, DIAG-4] a function is accepted only where each of its certificates holds: one whose
    /// facts are not all formed, one of a form the checker does not judge and one with no verdict
    /// stop it, and any rejection of the function is reported first. No source the front end admits
    /// reaches the three together, so only this test does.
    #[test]
    fn a_certificate_not_judged_never_accepts() {
        let unproved = || Some(Apart::Unproved("a fact".to_owned()));
        let gap = || Some(Apart::Gap("a form".to_owned()));
        let holds = || Some(Apart::Holds);
        assert_eq!(reported(&[], &[], None, None), "accepted");
        assert_eq!(reported(&[holds()], &[], None, None), "accepted");
        for verdict in [unproved(), gap(), None] {
            assert_eq!(
                reported(&[holds(), verdict.clone()], &[], None, None),
                "unjudged [1]",
                "{verdict:?}"
            );
            let alone = std::slice::from_ref(&verdict);
            assert_eq!(
                reported(alone, &[], Some((3, "goal")), None),
                "goal",
                "{verdict:?}"
            );
            assert_eq!(
                reported(alone, &[], None, Some("exit")),
                "exit",
                "{verdict:?}"
            );
            assert_eq!(
                reported(&[verdict.clone(), Some(rejects(1))], &[0, 1], None, None),
                "overlapping [1]",
                "{verdict:?}"
            );
        }
        assert_eq!(
            reported(&[gap(), unproved()], &[], None, None),
            "unjudged [0]"
        );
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
        assert_eq!(
            reported(&[Some(rejects(0)), Some(rejects(1))], &[7, 2], None, None),
            "overlapping [1]"
        );
    }

    /// [PRF-2] a named step's rejection cites PRF-2 at the step's own node, with no disposition,
    /// since a lookup derives nothing. The front end refuses a step whose name or number of values
    /// is wrong before the walk, so only this test reads the mapping.
    #[test]
    fn a_prf_2_rejection_cites_the_active_range_4_at_its_step() {
        let node = NodePath {
            components: vec![3, 1],
        };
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
