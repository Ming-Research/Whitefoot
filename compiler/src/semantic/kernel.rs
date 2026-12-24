//! The blocks of the checker the redesigned specification describes
//! (`spec/next/`), built beside the active checker, which stays the
//! acceptance path until one merge makes the new specification active.
//!
//! Under [`crate::RuleSet::Draft`] the new relation formation judges the
//! unit. The front end uses only some of the walk's answers to decide
//! functions, those with range clauses among them. For functions with type
//! invariants it uses only the answer that no exit selects a postcondition
//! [REL-5], and otherwise keeps the active verdict even when the walk answers
//! all their records.

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the walk judges certificates beside the active checker, and only the compiler's tests read their verdicts, their formation with no state and their recording")
)]
pub(crate) mod certificate;
pub(crate) mod derive;
pub(crate) mod invariant;
pub(crate) mod number;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the overlap permission is judged beside the active checker, and only compiler tests read it")
)]
pub(crate) mod permission;
pub(crate) mod property;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the redundancy judgments and the request that deletes redundant source are reached only by the compiler's tests until the new checker reports redundant rejections")
)]
pub(crate) mod redundancy;
pub(crate) mod relation;
#[cfg(test)]
mod sharing_tests;
pub(crate) mod sources;
#[cfg(test)]
pub(crate) mod stand_in;
#[cfg(test)]
pub(crate) mod trial_conditions;
pub(crate) mod state;
#[cfg(test)]
pub(crate) mod tallies;
pub(crate) mod truth;
#[cfg(test)]
pub(crate) mod wait_restoration;

/// The recordings a test started on this thread, for a worker it starts.
#[cfg(test)]
#[derive(Clone)]
pub(crate) struct Recordings {
    certificate: Option<certificate::recording::Sink>,
    permission: Option<permission::recording::Sink>,
    property: Option<property::recording::Sink>,
    relation: Option<relation::recording::Sink>,
    state: Option<state::recording::Sink>,
    tallies: Option<tallies::Sink>,
}

/// This thread's recordings.
#[cfg(test)]
pub(crate) fn recordings() -> Recordings {
    Recordings {
        certificate: certificate::recording::current(),
        permission: permission::recording::current(),
        property: property::recording::current(),
        relation: relation::recording::current(),
        state: state::recording::current(),
        tallies: tallies::current(),
    }
}

/// Records on this thread into `recordings` from now on: a worker joins the
/// recordings of the thread that started it.
#[cfg(test)]
pub(crate) fn join(recordings: Recordings) {
    certificate::recording::join(recordings.certificate);
    permission::recording::join(recordings.permission);
    property::recording::join(recordings.property);
    relation::recording::join(recordings.relation);
    state::recording::join(recordings.state);
    tallies::join(recordings.tallies);
}
