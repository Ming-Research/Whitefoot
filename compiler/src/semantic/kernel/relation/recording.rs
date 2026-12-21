//! A recorder of each relation the active checker forms, beside what this
//! formation forms from the same syntax, for the compiler test that compares
//! the two over the conformance corpus.
//!
//! Recording is off unless a test starts it on its thread; the checker then
//! forms each relation a second time and changes no verdict. A worker that
//! [`crate::in_parallel`] starts records into the recording of the thread
//! that started it, so a module program's modules, checked on workers, are
//! recorded too. It is deleted with the active checker's formation when the
//! new checker becomes active.

use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use super::{Bound, FormationFailure, Formed, Read};
use crate::NodePath;

/// The place a relation is written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Site {
    Requires,
    Ensures,
    TypeInvariant,
    HeaderInvariant,
    LocalInvariant,
}

impl Site {
    pub(crate) const ALL: [Self; 5] = [
        Self::Requires,
        Self::Ensures,
        Self::TypeInvariant,
        Self::HeaderInvariant,
        Self::LocalInvariant,
    ];
}

/// What the active checker's formation did with one relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum OldOutcome {
    Formed,
    /// A source rejection citing this rule.
    Refused(&'static str),
    /// A range clause that states nothing at this concrete instance.
    Unformed,
    /// Any other stop: a compiler limit or failure, or a retry.
    Stopped,
}

/// One relation as both formations formed it.
#[derive(Clone, Debug)]
pub(crate) struct FormationRecord {
    pub(crate) site: Site,
    /// The standard library module, below `std`, and the function whose
    /// relation this is, for a function a `std` module declares.
    pub(crate) home: Option<(String, String)>,
    /// Whether the relation is a range clause.
    pub(crate) range: bool,
    /// The relation as written, an invariant's without its name and binder,
    /// as a REL-6 payload's clause spells it.
    pub(crate) spelling: String,
    /// The node the relation is formed at.
    pub(crate) node: Option<NodePath>,
    pub(crate) old: OldOutcome,
    pub(crate) new: Result<Formed<Read>, FormationFailure>,
    pub(crate) type_bound: Option<Box<Bound<Read>>>,
    /// The same relation, in the same scope, under each other site's
    /// environment.
    pub(crate) elsewhere: Vec<(Site, Result<Formed<Read>, FormationFailure>)>,
}

/// The records of one recording.
#[derive(Default)]
pub(crate) struct Records {
    all: Vec<FormationRecord>,
    /// Whether the recording only has the unit's contract table filled, and
    /// keeps and forms no record.
    contracts_only: bool,
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Records>>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Sink);

impl Recording {
    pub(crate) fn start() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Records::default())));
        join(Some(sink.clone()));
        Self(sink)
    }

    /// A recording that fills the unit's contract table for the new
    /// checker's sources and keeps no record of any formation, for a test
    /// that judges each function beside the active checker.
    pub(crate) fn contracts_only() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Records {
            contracts_only: true,
            ..Records::default()
        })));
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn finish(self) -> Vec<FormationRecord> {
        let mut records = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::take(&mut records.all)
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        join(None);
    }
}

/// The recording of this thread, for a worker it starts.
pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

/// Records on this thread into `sink` from now on: a worker joins the
/// recording of the thread that started it.
pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

/// Whether a test records on this thread.
#[cfg(test)]
pub(crate) fn active() -> bool {
    SINK.with(|sink| sink.borrow().is_some())
}

/// Never outside the compiler's own tests.
#[cfg(not(test))]
pub(crate) const fn active() -> bool {
    false
}

/// Whether a test records each relation's formation on this thread, which
/// a recording that only fills the contract table does not.
#[cfg(test)]
pub(crate) fn records() -> bool {
    SINK.with(|sink| {
        sink.borrow()
            .as_ref()
            .is_some_and(|Sink(records)| !records.lock().unwrap_or_else(PoisonError::into_inner).contracts_only)
    })
}

/// Never outside the compiler's own tests.
#[cfg(not(test))]
pub(crate) const fn records() -> bool {
    false
}

pub(crate) fn record(record: FormationRecord) {
    if let Some(Sink(records)) = current() {
        records
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .all
            .push(record);
    }
}
