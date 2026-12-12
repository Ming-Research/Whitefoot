//! [OP-4, OP-17, REF-4, REL-6] under the draft's rules
//! [`crate::RuleSet::Draft`], the new checker's answers decide the records
//! it answers: an operation's domain, a subscript's bounds, a range
//! formation, a call's requirements, and each postcondition at the exits.
//! Every other record keeps the active checker's answer. A requirement's
//! reads are defined in the callee's entry state after its earlier
//! requirements [REL-3, REL-4], which the callee's own records answer, so
//! the walk's draft-only goal that a call's requirement reads are defined
//! decides nothing.
//!
//! A function takes the new answers only where every record of its kinds is
//! answered, every fact source its walk reads is formed, and every other
//! record is one the active checker answered and discharged; a function with
//! a construct the new checker does not judge yet, a loop or local
//! invariant, a type invariant's record, a range clause, a certified loop or
//! a contract it forms no fact of, or a parameter whose type invariant it
//! requires at entry [INV-2], keeps the whole active verdict, as do one with
//! a postcondition no exit selects [REL-5] and one the active checker
//! stopped in (decision
//! `draft-shared-state-rules-run-beside-the-active-ones`). A return the
//! active rules admit no postcondition datum for [FN-9] is the new
//! checker's to judge [REL-6]; a function it does not decide is rejected
//! there as the active rules reject it.

use super::{CheckStop, TypeContext};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::sources::obligations::{self, RecordKind};
use crate::semantic::kernel::sources::payloads::{Disposition, Payload};
use crate::semantic::kernel::sources::{Answer, ExitAnswer, Slot, Sources};
use crate::semantic::model::CheckedFunction;
use crate::semantic::obligations::{ObligationRecord, ObligationSubject};
use crate::semantic::{
    DerivedDisposition, RelationPlace, SemanticCompilerFailure, SemanticIssue, SemanticIssueKind, SemanticLocation,
    SemanticRule,
};

/// One goal the new checker does not prove, with the record it answers.
struct Failure<'s> {
    answer: &'s Answer,
    record: &'s ObligationRecord,
    kind: RecordKind,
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
    /// A postcondition no exit of the body selects, which the active rules
    /// reject [REL-5].
    Unselected(u32),
    /// A requirement a parameter's type invariant gives at entry [INV-2],
    /// whose facts are the invariants' block's (#474): its ordinal.
    TypeInvariant(usize),
    /// A record the range walk left inconclusive, a range clause, or a
    /// certified loop.
    Range,
    /// A record of an invariant: a loop header or local invariant, or a
    /// type invariant's, at a construction, a call or an exit.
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
        let deciding = self.deciding(function, discharged, inconclusive);
        #[cfg(test)]
        if let Err(kept) = &deciding {
            log::kept(self, function, kept);
        }
        let Ok(sources) = deciding else {
            return self.unadmitted_return(function).map(Err);
        };
        if !sources.unrecorded.is_empty() || sources.answers.len() != function.obligations.len() {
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
                Slot::Unanswered | Slot::Other => Vec::new(),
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
        if let Some((record, _)) = sources.unanswered.first() {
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
                RecordKind::Other => {}
                _ => return Err(Kept::NotJudged(index)),
            }
            match &record.subject {
                ObligationSubject::Condition | ObligationSubject::Source { .. } => {}
                ObligationSubject::CallRequirement { .. }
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
        let payload = failure
            .answer
            .payload
            .as_ref()
            .ok_or(SemanticCompilerFailure::ObligationContract)?;
        let location = self.declarations.node_location(&failure.record.site)?;
        let disposition = derived(payload);
        let mechanical_fix = payload.repairs.join("; or ");
        let rule = match failure.kind {
            RecordKind::Bounds => SemanticRule::Op4,
            RecordKind::IntegerDomain | RecordKind::ConversionDomain => SemanticRule::Op17,
            RecordKind::RangeFormation(_) => SemanticRule::Ref4,
            RecordKind::CallRequirement | RecordKind::Postcondition => {
                return self.undischarged_relation(function, failure, payload, location, disposition, mechanical_fix);
            }
            RecordKind::CarriedRequirement
            | RecordKind::CarriedPostcondition
            | RecordKind::Construction
            | RecordKind::HeaderInvariant
            | RecordKind::LocalInvariant
            | RecordKind::Other => return Err(SemanticCompilerFailure::ObligationContract.into()),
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
        })
    }

    /// [REL-6] a contract's instance not derived: at a call, a requirement
    /// of the callee; at an exit, a postcondition of the function.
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

/// Whether the new checker's answer to a record of `kind` decides it under
/// the draft's rules: an operation's domain, a subscript's bounds, a range
/// formation, a call's written requirement and a written postcondition. A
/// record of an invariant [INV-1, INV-2, STATE-5], which the walk answers
/// too, keeps its function's whole active verdict.
const fn decides(kind: RecordKind) -> bool {
    match kind {
        RecordKind::Bounds
        | RecordKind::IntegerDomain
        | RecordKind::ConversionDomain
        | RecordKind::RangeFormation(_)
        | RecordKind::CallRequirement
        | RecordKind::Postcondition => true,
        RecordKind::CarriedRequirement
        | RecordKind::CarriedPostcondition
        | RecordKind::Construction
        | RecordKind::HeaderInvariant
        | RecordKind::LocalInvariant
        | RecordKind::Other => false,
    }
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
/// [DIAG-4]: the first in the order the walk judged the body's goals in, and
/// else the first postcondition in source order, as the active checker
/// reports a body's obligation before its postconditions; `Some(None)` where
/// every goal is proved, and `None` where a record of these kinds has no
/// answer.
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
            Slot::Inputs(_) | Slot::Unanswered | Slot::Other => return None,
        };
        let Some(answer) = failed else {
            continue;
        };
        let failure = Failure { answer, record, kind };
        if kind == RecordKind::Postcondition {
            exits.push(failure);
        } else {
            body.push(failure);
        }
    }
    body.sort_by_key(|failure| failure.answer.order);
    Some(body.into_iter().next().or_else(|| exits.into_iter().next()))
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
