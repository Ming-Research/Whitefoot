//! Under [`crate::RuleSet::Draft`], [`decides`] selects the records whose
//! answers may decide a function. These cover subscript bounds [OP-4],
//! in the body or in a requirement or an invariant of the function [REL-6]
//! or a step of its certificates [PRF-1], operation and
//! conversion domains [OP-17], range formation [REF-4], places that may
//! overlap [EFF-5, OP-11, REF-2],
//! written call requirements and postconditions, and loop header and local
//! invariants, a local invariant's certificate included [REL-6, PRF-1,
//! PRF-2]. These answers do not decide a function with a type invariant's
//! requirement, a carried record or a range clause, even when the walk
//! answers every record (decision
//! `draft-shared-state-rules-run-beside-the-active-ones`), or one whose
//! postcondition reads a subscript, whose bound the walk does not answer. A
//! kept rejection of a subscript a relation reads is cited as REL-6 too.
//!
//! A function at one of whose positions a type is over the limit on carried
//! invariants [INV-2, REL-3] is rejected before any of this, whichever
//! records it has: the limit is a rule about types and waits on no answer.
//!
//! The front end uses the selected answers only when the walk formed its
//! fact sources, answered its records and found an exit for each
//! postcondition [REL-5]. A postcondition no exit selects rejects a function
//! the active checker accepts, one with type invariants or range clauses too:
//! that checker counts an exit whose value it does not know to hold another
//! variant. The active checker must have discharged every remaining condition
//! or source record. Where every postcondition has its exit, a certified loop
//! or an inconclusive range check also keeps the active verdict.
//!
//! The callee's own records check reads in its requirements at entry after
//! the earlier requirements [REL-3, REL-4]. The walk's draft-only goals
//! for those reads at a call do not decide the verdict. A return without
//! an admitted postcondition datum [FN-9] is judged under REL-6 when the
//! new checker decides the function. Otherwise the active rejection stands.

use std::sync::PoisonError;

use super::acceptance::separation_kind;
use super::{CheckStop, TypeContext, repairs};
use crate::NodePath;
use crate::semantic::analysis_form::DraftStop;
use crate::semantic::entailment::{ObligationFamily, separation_residual};
use crate::semantic::kernel::certificate::Outcome as Certificate;
use crate::semantic::kernel::certificate::rejection::{Disposition as CertificateDisposition, Rejection};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::sources::contracts::{is_local, length_text, reads_local};
use crate::semantic::kernel::sources::obligations::{self, RecordKind};
use crate::semantic::kernel::sources::payloads::{Disposition, Payload};
use crate::semantic::kernel::sources::{Answer, ExitAnswer, Slot, Sources, separations};
use crate::semantic::model::CheckedFunction;
use crate::semantic::obligations::{ObligationRecord, ObligationSubject, OwedIn};
use crate::semantic::{
    DerivedDisposition, RelationPlace, SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticLocation,
    SemanticRule, StaticObligationDisposition,
};

/// One goal the new checker does not prove, with the record it answers.
struct Failure<'s> {
    answer: &'s Answer,
    record: &'s ObligationRecord,
    kind: RecordKind,
    /// The rejection of the local invariant's certificate, where the walk
    /// rejected it and so answered the record with no payload of its own
    /// [PRF-1, PRF-2].
    certificate: Option<&'s Rejection>,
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
    /// The ordinal of a requirement from a parameter's type invariant [INV-2].
    TypeInvariant(usize),
    /// A record the range walk left inconclusive, a range clause, or a
    /// certified loop.
    Range,
    /// A record outside the draft verdict's selection: a carried record,
    /// even when the walk answered it.
    NotJudged(usize),
    /// A record the active checker left unanswered or did not discharge.
    Active(usize),
}

impl TypeContext<'_> {
    /// Under the draft's rules, the verdict the new checker's answers give
    /// `function`, where they decide it; `None` where the function keeps the
    /// active verdict. `discharged` and `inconclusive` are the records the
    /// range walk judged.
    pub(super) fn draft_verdict(
        &self,
        function: &CheckedFunction,
        discharged: &[usize],
        inconclusive: &[usize],
    ) -> Option<Result<(), CheckStop>> {
        if self.declarations.rule_set() != crate::RuleSet::Draft {
            return None;
        }
        // [INV-2] the limit holds at every position, whatever else keeps the
        // function's active verdict.
        if let Some(Err(DraftStop::OverLimit(over))) = self.draft_runs.get(&function.id).map(|run| &**run) {
            return Some(Err(match self.over_limit_issue(over) {
                Ok(issue) => CheckStop::source_issue(issue),
                Err(stop) => stop,
            }));
        }
        let deciding = self.deciding(function, discharged, inconclusive);
        #[cfg(test)]
        if let Err(kept) = &deciding {
            log::kept(self, function, kept);
        }
        let sources = match deciding {
            Ok(sources) => sources,
            Err(kept) => {
                if let Some(stop) = self.unadmitted_return(function) {
                    return Some(Err(stop));
                }
                let Kept::Unselected(record) = kept else {
                    return None;
                };
                return Some(
                    self.active_rejection(function, discharged, inconclusive)
                        .and_then(|()| Err(self.unselected(function, record))),
                );
            }
        };
        if !sources.unrecorded.is_empty()
            || !separations::unrecorded(function).is_empty()
            || sources.answers.len() != function.obligations.len() {
            return Some(Err(SemanticCompilerFailure::ObligationContract.into()));
        }
        let Some(failure) = first_failure(function, sources) else {
            return Some(Err(SemanticCompilerFailure::ObligationContract.into()));
        };
        #[cfg(test)]
        {
            log::decided(self, function, failure.is_none());
            self.note_contradictions(function, sources);
        }
        Some(match failure {
            None => Ok(()),
            Some(failure) => match self.draft_issue(function, &failure) {
                Ok(issue) => Err(CheckStop::source_issue(issue)),
                Err(stop) => Err(stop),
            },
        })
    }

    /// Keeps, for a test, each goal of `function` the new checker proved only
    /// because the state at its point is contradictory [STATE-1].
    #[cfg(test)]
    fn note_contradictions(&self, function: &CheckedFunction, sources: &Sources) {
        let mut found = Vec::new();
        for (record, slot) in function.obligations.iter().zip(&sources.answers) {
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
                Slot::Unanswered | Slot::Other | Slot::Certified => Vec::new(),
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
        match self.no_selected_exit(SemanticRule::Rel5, &postcondition.selector.selector) {
            Ok(issue) => CheckStop::source_issue(issue),
            Err(stop) => stop,
        }
    }

    /// The new checker's sources of `function` where they decide it, and
    /// otherwise why it keeps the active verdict.
    fn deciding(
        &self,
        function: &CheckedFunction,
        discharged: &[usize],
        inconclusive: &[usize],
    ) -> Result<&Sources, Kept> {
        let Ok(sources) = &**self.draft_runs.get(&function.id).ok_or(Kept::NoRun)? else {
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
        if let Some(ordinal) = function
            .requirements
            .iter()
            .position(|requirement| requirement.subject.is_some())
        {
            return Err(Kept::TypeInvariant(ordinal));
        }
        if !inconclusive.is_empty()
            || !function.range_facts.is_empty()
            || !function.range_facts.certified.is_empty()
        {
            return Err(Kept::Range);
        }
        let entailment = &function.entailment;
        for (index, record) in function.obligations.iter().enumerate() {
            match obligations::kind(function, record) {
                kind if decides(kind) => continue,
                kind if undrafted(kind) => {}
                _ => return Err(Kept::NotJudged(index)),
            }
            match &record.subject {
                ObligationSubject::Condition | ObligationSubject::Source { .. } => {}
                ObligationSubject::CallRequirement { .. }
                | ObligationSubject::AtomicExit { .. }
                | ObligationSubject::LoopInvariant { .. }
                | ObligationSubject::SourceProof
                | ObligationSubject::Postcondition { .. } => return Err(Kept::NotJudged(index)),
            }
            let answered = discharged.contains(&index)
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

    /// The rejection of one goal the new checker does not prove, at the
    /// construct that owes it, with its payload and repair.
    fn draft_issue(&self, function: &CheckedFunction, failure: &Failure<'_>) -> Result<SemanticIssue, CheckStop> {
        if let Some(rejection) = failure.certificate {
            return self.certificate_issue(rejection);
        }
        if failure.kind.separation() {
            return self.separation_issue(function, failure.record);
        }
        let payload = failure
            .answer
            .payload
            .as_ref()
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let location = self.declarations.node_location(&failure.record.site)?;
        let disposition = derived(payload);
        let mechanical_fix = match failure.kind {
            RecordKind::RelationBounds(RelationPlace::LoopHeaderInvariant) => {
                self.header_read_repair(function, failure.record, payload)
            }
            _ => payload.repairs.join("; or "),
        };
        let rule = match failure.kind {
            RecordKind::Bounds => SemanticRule::Op4,
            RecordKind::IntegerDomain | RecordKind::ConversionDomain => SemanticRule::Op17,
            RecordKind::RangeFormation(_) => SemanticRule::Ref4,
            RecordKind::RelationBounds(_)
            | RecordKind::CallRequirement
            | RecordKind::Postcondition
            | RecordKind::HeaderInvariant
            | RecordKind::LocalInvariant => {
                return self.undischarged_relation(function, failure, payload, location, disposition, mechanical_fix);
            }
            RecordKind::CertificateBounds
            | RecordKind::CarriedRequirement
            | RecordKind::CarriedPostcondition
            | RecordKind::Construction
            | RecordKind::AtomicExit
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
                disposition: Some(disposition),
                mechanical_fix,
            },
            request: None,
        })
    }

    /// The rejection of a judgment of places the new checker does not prove
    /// [EFF-5, OP-11, REF-2], as `record`'s pair of paths shows it.
    fn separation_issue(&self, function: &CheckedFunction, record: &ObligationRecord) -> Result<SemanticIssue, CheckStop> {
        let ObligationSubject::Source { family, .. } = record.subject else {
            return Err(SemanticCompilerFailure::ObligationContract.into());
        };
        let (ObligationFamily::CallSeparation(query)
        | ObligationFamily::ExchangeSeparation(query)
        | ObligationFamily::ReferencePreservation(query)) = family
        else {
            return Err(SemanticCompilerFailure::ObligationContract.into());
        };
        let separation = function
            .call_separations
            .get(query as usize)
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        Ok(SemanticIssue {
            rule: record.rule,
            location: self.declarations.node_location(&record.site)?,
            kind: separation_kind(function, record.rule, family, separation_residual(separation))?,
            request: None,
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
        let SemanticIssue { rule, location, kind, request } = issue;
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
            },
            kind => SemanticIssue { rule, location, kind, request },
        })
    }

    /// The rejection of a local invariant's certificate, at the smallest
    /// node of its failure, with its payload and repair [PRF-1, PRF-2].
    fn certificate_issue(&self, rejection: &Rejection) -> Result<SemanticIssue, CheckStop> {
        let (rule, node) = certificate_rule(rejection);
        Ok(SemanticIssue {
            rule,
            location: self.declarations.node_location(node)?,
            kind: SemanticIssueKind::UnprovedObligation {
                obligation: rejection.payload(),
                disposition: certificate_disposition(rejection),
                mechanical_fix: rejection
                    .repair()
                    .iter()
                    .map(|alternative| alternative.words())
                    .collect::<Vec<_>>()
                    .join("; or "),
            },
            request: None,
        })
    }

    /// [REL-6] a relation's instance or a read's bound not derived: at a
    /// subscript of the function's own requirement, that requirement; at a
    /// call, a requirement of the callee; at an exit, a postcondition of the function; at a loop
    /// header's input or at its point, an invariant, its clause being the
    /// invariant itself.
    fn undischarged_relation(
        &self,
        function: &CheckedFunction,
        failure: &Failure<'_>,
        payload: &Payload,
        location: SemanticLocation,
        disposition: DerivedDisposition,
        mechanical_fix: String,
    ) -> Result<SemanticIssue, CheckStop> {
        let (place, clause) = match &failure.record.subject {
            ObligationSubject::Source { .. } => {
                relation_of(failure.record).ok_or(SemanticCompilerFailure::ObligationContract)?
            }
            ObligationSubject::CallRequirement { requires_clause, .. } => {
                (RelationPlace::Requirement, requires_clause.clone())
            }
            ObligationSubject::Postcondition { relation_ordinal } => (
                RelationPlace::Postcondition,
                function
                    .postconditions
                    .get(*relation_ordinal as usize)
                    .ok_or(SemanticCompilerFailure::ObligationContract)?
                    .selector
                    .block
                    .clone(),
            ),
            ObligationSubject::LoopInvariant { .. } => (RelationPlace::LoopHeaderInvariant, failure.record.site.clone()),
            ObligationSubject::SourceProof => (RelationPlace::LocalInvariant, failure.record.site.clone()),
            _ => return Err(SemanticCompilerFailure::ObligationContract.into()),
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
        })
    }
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
/// body, in a requirement or an invariant of the function or in a
/// certificate's step, whose certificate answers it [PRF-1], a range
/// formation, two places that may overlap [EFF-5, OP-11, REF-2], a call's
/// written requirement, a written postcondition, a loop
/// header's invariant [STATE-5] and a local invariant with its certificate
/// [PRF-1]. A carried record of a type invariant [INV-2], which the walk
/// answers too, keeps its function's active verdict unless a postcondition
/// has no exit that selects it [REL-5].
const fn decides(kind: RecordKind) -> bool {
    match kind {
        RecordKind::Bounds
        | RecordKind::RelationBounds(
            RelationPlace::Requirement | RelationPlace::LoopHeaderInvariant | RelationPlace::LocalInvariant,
        )
        | RecordKind::CertificateBounds
        | RecordKind::IntegerDomain
        | RecordKind::ConversionDomain
        | RecordKind::RangeFormation(_)
        | RecordKind::CallRequirement
        | RecordKind::Postcondition
        | RecordKind::HeaderInvariant
        | RecordKind::LocalInvariant
        | RecordKind::CallSeparation
        | RecordKind::ExchangeSeparation
        | RecordKind::ReferencePreservation => true,
        RecordKind::RelationBounds(RelationPlace::Postcondition | RelationPlace::TypeInvariant)
        | RecordKind::CarriedRequirement
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::AtomicExit
        | RecordKind::HeldSeparation
        | RecordKind::AtomicTargets
        | RecordKind::Condition => false,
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
const fn derived(payload: &Payload) -> DerivedDisposition {
    match payload.disposition {
        Disposition::Refuted => DerivedDisposition::Refuted,
        Disposition::Unproved => DerivedDisposition::Unproved,
        Disposition::OverCeiling(Ceiling::Atoms) => DerivedDisposition::OverAtoms,
        Disposition::OverCeiling(Ceiling::Instances) => DerivedDisposition::OverInstances,
    }
}

/// The failure reported of `function`'s goals the new checker does not prove
/// [DIAG-4]: the first in the order the walk judged the body's goals in, a
/// loop header invariant's inputs and a local invariant's certificate
/// included, and else the first postcondition in source order, as the
/// active checker reports a body's obligation before its postconditions;
/// `Some(None)` where every goal is proved, and `None` where a record of
/// these kinds has no answer.
fn first_failure<'s>(function: &'s CheckedFunction, sources: &'s Sources) -> Option<Option<Failure<'s>>> {
    let mut body = Vec::new();
    let mut exits = Vec::new();
    for (record, slot) in function.obligations.iter().zip(&sources.answers) {
        let kind = obligations::kind(function, record);
        if !decides(kind) {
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
            Slot::Unanswered | Slot::Other => return None,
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
            record,
            kind,
            certificate,
        };
        if kind == RecordKind::Postcondition {
            exits.push(failure);
        } else {
            body.push(failure);
        }
    }
    // The records of one judgment share its answer: the first the active
    // checker leaves unproved too shows it best.
    let proved_before = |record: &ObligationRecord| {
        function
            .obligations
            .iter()
            .zip(&function.entailment.answers)
            .find(|(listed, _)| std::ptr::eq(*listed, record))
            .and_then(|(_, answer)| *answer)
            .is_some_and(|answer| answer.discharged(&function.entailment))
    };
    body.sort_by_key(|failure| {
        (
            failure.answer.order,
            failure.kind.separation() && proved_before(failure.record),
        )
    });
    Some(body.into_iter().next().or_else(|| exits.into_iter().next()))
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

/// The rule a certificate's rejection cites and the node it stands at. The
/// draft's PRF-2 is the active RANGE-4 renumbered, so it is cited by that id
/// until the switch.
const fn certificate_rule(rejection: &Rejection) -> (SemanticRule, &NodePath) {
    match rejection {
        Rejection::Prf1(payload) => (SemanticRule::Prf1, &payload.node),
        Rejection::Prf2(payload) => (SemanticRule::Range4, &payload.node),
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
        CertificateDisposition::OverCeiling(Ceiling::Atoms) => DerivedDisposition::OverAtoms,
        CertificateDisposition::OverCeiling(Ceiling::Instances) => DerivedDisposition::OverInstances,
        CertificateDisposition::Redundant => DerivedDisposition::Redundant,
    })
}

/// What the draft's acceptance did with each function it judged, on this
/// thread, for a test that reads which functions the new checker decides.
#[cfg(test)]
pub(crate) mod log {
    use std::cell::RefCell;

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
            Kept::NoRun | Kept::StateFailure | Kept::Unformed | Kept::Range | Kept::TypeInvariant(_) => None,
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
    use super::{certificate_disposition, certificate_rule};
    use crate::NodePath;
    use crate::semantic::SemanticRule;
    use crate::semantic::kernel::certificate::rejection::{Prf2, Rejection};

    /// [PRF-2] a named step's rejection cites the active RANGE-4 at the
    /// step's own node, with no disposition, since a lookup derives nothing. No function the new checker decides reaches it yet:
    /// a named step takes a range fact or a type invariant, and either keeps
    /// the active verdict.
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
        assert_eq!(certificate_rule(&rejection), (SemanticRule::Range4, &node));
        assert_eq!(certificate_disposition(&rejection), None);
    }
}
