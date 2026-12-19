//! The blocks of the checker the redesigned specification describes
//! (`spec/next/`), built beside the active checker, which stays the
//! acceptance path until one merge makes the new specification active.
//!
//! Until the new checker reads them, the compiler's own tests are the only
//! consumer of much of these blocks; the relation formation also judges a
//! unit under the draft's rules [`crate::RuleSet::Draft`].
#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the new checker's blocks have no consumer outside the compiler's tests until the checker that reads them is built"
    )
)]

pub(crate) mod certificate;
pub(crate) mod derive;
pub(crate) mod invariant;
pub(crate) mod permission;
pub(crate) mod property;
pub(crate) mod redundancy;
pub(crate) mod relation;
pub(crate) mod sources;
#[cfg(test)]
pub(crate) mod stand_in;
pub(crate) mod state;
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
}
