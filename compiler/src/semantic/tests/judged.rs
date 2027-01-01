//! What the checker answers for each goal of one function [REL-6], for a
//! test that states which goals of a program are derived and which are not:
//! a program is checked once, and each goal comes with the condition its
//! rejection would name.

use super::with_semantics_dark;
use crate::NodePath;
use crate::semantic::SemanticOutcome;
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::sources::obligations::{OwnKind, RecordKind};
use crate::semantic::kernel::sources::{Answer, own::OwnSlot};
use crate::semantic::kernel::state::recording::Recording;

/// What owes a goal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Owed {
    Record(RecordKind),
    Own(OwnKind),
}

/// One goal as the checker answers it.
#[derive(Clone, Debug)]
pub(super) struct Goal {
    pub(super) owed: Owed,
    /// Whether every answer of the goal is proved: a postcondition has one
    /// for each exit, a loop header invariant one for each input.
    pub(super) discharged: bool,
    /// Whether an answer of the goal is that its negation is proved.
    pub(super) refuted: bool,
    /// Whether every answer is proved because the state there is
    /// contradictory [STATE-1].
    pub(super) contradictory: bool,
    /// The first condition not derived, as the rejection spells it.
    pub(super) residual: Option<String>,
    /// How many answers the goal has.
    pub(super) answers: usize,
    /// The construct that owes it, and its place among that construct's goals.
    order: (NodePath, usize),
}

impl Goal {
    fn of(owed: Owed, site: &NodePath, answers: &[&Answer]) -> Option<Self> {
        let first = answers.first()?;
        let open = answers
            .iter()
            .find(|answer| answer.outcome != Outcome::Proved);
        Some(Self {
            owed,
            discharged: open.is_none(),
            refuted: answers
                .iter()
                .any(|answer| answer.outcome == Outcome::Refuted),
            contradictory: answers
                .iter()
                .all(|answer| answer.contradictory == Some(true)),
            residual: open
                .and_then(|answer| answer.payload.as_ref())
                .map(|payload| {
                    payload
                        .first_not_derived
                        .clone()
                        .unwrap_or_else(|| payload.obligation.clone())
                }),
            answers: answers.len(),
            order: (site.clone(), first.order),
        })
    }

    /// Whether a call owes it: a requirement of the callee [REL-3].
    pub(super) fn is_requirement(&self) -> bool {
        matches!(
            self.owed,
            Owed::Record(RecordKind::CallRequirement | RecordKind::CarriedRequirement)
                | Owed::Own(
                    OwnKind::CallRequirement
                        | OwnKind::RangeRequirement
                        | OwnKind::SuppliedRequirement
                )
        )
    }

    /// Whether an operation of the body owes it: a subscript's bound, an
    /// exact operation's or conversion's domain, a range's formation or the
    /// separation of two places.
    pub(super) fn is_operation(&self) -> bool {
        matches!(
            self.owed,
            Owed::Record(
                RecordKind::Bounds
                    | RecordKind::IntegerDomain
                    | RecordKind::ConversionDomain
                    | RecordKind::RangeFormation(_)
                    | RecordKind::CallSeparation
                    | RecordKind::ExchangeSeparation
                    | RecordKind::ReferencePreservation
            ) | Owed::Own(OwnKind::IntegerDomain | OwnKind::ConversionDomain)
        )
    }

    /// Whether an exit owes it: a postcondition [REL-6].
    pub(super) fn is_postcondition(&self) -> bool {
        matches!(
            self.owed,
            Owed::Record(RecordKind::Postcondition | RecordKind::CarriedPostcondition)
                | Owed::Own(OwnKind::RangePostcondition | OwnKind::SuppliedPostcondition)
        )
    }

    /// Whether it is an invariant the function writes at a point or a loop
    /// header [REL-3].
    pub(super) fn is_invariant(&self) -> bool {
        matches!(
            self.owed,
            Owed::Record(RecordKind::HeaderInvariant | RecordKind::LocalInvariant)
                | Owed::Own(OwnKind::RangeHeaderInvariant)
        )
    }
}

/// Every goal of the function `name` of `source`, in the order the source
/// writes what owes them.
pub(super) fn goals(source: &[u8], name: &str) -> Vec<Goal> {
    let recording = Recording::judging_asked([name.to_owned()].into());
    with_semantics_dark(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "the program checks but for its goals: {outcome:?}"
        );
    });
    let (records, _) = recording.finish();
    let judged = records
        .into_iter()
        .rev()
        .find(|record| record.function == name)
        .and_then(|record| record.judged)
        .unwrap_or_else(|| panic!("the checker judges {name}"))
        .unwrap_or_else(|failure| panic!("the goals of {name} form: {failure:?}"));
    let sources = &judged.sources;
    let records = judged
        .kinds
        .iter()
        .zip(&judged.sites)
        .zip(&sources.answers)
        .filter_map(|((kind, site), slot)| Goal::of(Owed::Record(*kind), site, &slot.answers()));
    let own = sources
        .own
        .records
        .iter()
        .zip(&sources.own_answers)
        .filter_map(|(record, slot)| match slot {
            OwnSlot::Judged(own_goal) => {
                Goal::of(Owed::Own(record.kind), &record.site, &[&own_goal.answer])
            }
            _ => None,
        });
    let mut goals = records.chain(own).collect::<Vec<_>>();
    goals.sort_by(|left, right| left.order.cmp(&right.order));
    goals
}

/// The goals of one function by what owes them, each list in source order.
#[derive(Debug)]
pub(super) struct Judgment {
    pub(super) operations: Vec<Goal>,
    pub(super) requirements: Vec<Goal>,
    pub(super) postconditions: Vec<Goal>,
    pub(super) invariants: Vec<Goal>,
}

impl Judgment {
    /// Whether every goal is derived.
    pub(super) fn holds(&self) -> bool {
        [
            &self.operations,
            &self.requirements,
            &self.postconditions,
            &self.invariants,
        ]
        .into_iter()
        .flatten()
        .all(|goal| goal.discharged)
    }
}

/// The goals of the function `name` of `source`, derived or not.
pub(super) fn judgment(source: &[u8], name: &str) -> Judgment {
    let goals = goals(source, name);
    let of = |owed: fn(&Goal) -> bool| goals.iter().filter(|goal| owed(goal)).cloned().collect();
    Judgment {
        operations: of(Goal::is_operation),
        requirements: of(Goal::is_requirement),
        postconditions: of(Goal::is_postcondition),
        invariants: of(Goal::is_invariant),
    }
}

/// [`judgment`] of a function of an accepted program.
pub(super) fn accepted_judgment(source: &[u8], name: &str) -> Judgment {
    accepted(source);
    judgment(source, name)
}

/// Whether each goal the operations of `name` owe is derived.
pub(super) fn operation_flags(source: &[u8], name: &str) -> Vec<bool> {
    judgment(source, name)
        .operations
        .iter()
        .map(|goal| goal.discharged)
        .collect()
}

/// Checks `source` and requires that it is accepted.
pub(super) fn accepted(source: &[u8]) {
    super::with_semantics(source, |outcome| {
        assert!(
            matches!(outcome, SemanticOutcome::Complete(_)),
            "{outcome:?}"
        );
    });
}
