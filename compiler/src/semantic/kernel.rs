//! The proof side of the checker: the formation of relations, the state of a
//! function's body, the one derivation, certificates, the type property
//! table and the overlap permission. Its answers alone accept or reject each
//! function (`check/draft_acceptance.rs`); what it cannot form or judge stops
//! the function as unsupported.

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "only the compiler's tests read the certificates' formation with no state and the parts of a rejection it compares; the verdict reads the rest")
)]
pub(crate) mod certificate;
pub(crate) mod derive;
pub(crate) mod invariant;
pub(crate) mod meeting;
pub(crate) mod number;
pub(crate) mod permission;
pub(crate) mod property;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the certificates' and effect-row entries' deletions serve the request that deletes redundant source, which only the compiler's tests reach")
)]
pub(crate) mod redundancy;
pub(crate) mod relation;
#[cfg(test)]
mod sharing_tests;
pub(crate) mod sources;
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
    relation::recording::join(recordings.relation);
    state::recording::join(recordings.state);
    tallies::join(recordings.tallies);
}
