//! A recorder of each relation the checker forms, for the compiler's tests.
//!
//! Recording is off unless a test starts it on its thread and changes no
//! verdict. A worker that [`crate::in_parallel`] starts records into the
//! recording of the thread that started it, so a module program's modules,
//! checked on workers, are recorded too.

use std::cell::RefCell;
use std::sync::{Arc, Mutex, PoisonError};

use super::{Bound, FormationFailure, Formed, Read, Site};
use crate::NodePath;

/// One relation as it was formed.
#[derive(Clone, Debug)]
pub(crate) struct FormationRecord {
    pub(crate) site: Site,
    /// The relation as written, an invariant's without its name and binder,
    /// as a REL-6 payload's clause spells it.
    pub(crate) spelling: String,
    /// The node the relation is formed at.
    pub(crate) node: Option<NodePath>,
    pub(crate) new: Result<Formed<Read>, FormationFailure>,
    pub(crate) type_bound: Option<Box<Bound<Read>>>,
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Vec<FormationRecord>>>);

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Recording on this thread, and on the workers it starts, from `start`
/// until `finish`.
pub(crate) struct Recording(Sink);

impl Recording {
    pub(crate) fn start() -> Self {
        let sink = Sink(Arc::new(Mutex::new(Vec::new())));
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn finish(self) -> Vec<FormationRecord> {
        let mut records = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        std::mem::take(&mut records)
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
pub(crate) fn active() -> bool {
    SINK.with(|sink| sink.borrow().is_some())
}

pub(crate) fn record(record: FormationRecord) {
    if let Some(Sink(records)) = current() {
        records.lock().unwrap_or_else(PoisonError::into_inner).push(record);
    }
}
