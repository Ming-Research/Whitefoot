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

use super::{FormationFailure, Formed, Read};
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
    /// The same relation, in the same scope, under each other site's
    /// environment.
    pub(crate) elsewhere: Vec<(Site, Result<Formed<Read>, FormationFailure>)>,
}

/// The records of one recording, and where the check under way began
/// among them.
#[derive(Default)]
pub(crate) struct Records {
    all: Vec<FormationRecord>,
    check: usize,
}

/// The records of one recording, shared by the threads that record into it.
#[derive(Clone)]
pub(crate) struct Sink(Arc<Mutex<Records>>);

impl Sink {
    /// What `read` gives of the records the check under way formed so far: a
    /// node path names a node of one check's unit only.
    #[cfg(test)]
    pub(crate) fn read<T>(&self, read: impl FnOnce(&[FormationRecord]) -> T) -> T {
        let records = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        read(records.all.get(records.check..).unwrap_or_default())
    }
}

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

    pub(crate) fn finish(self) -> Vec<FormationRecord> {
        #[cfg(test)]
        let _phase = crate::unit_phase::enter(crate::unit_phase::Phase::FinishRelations);
        let mut records = (self.0).0.lock().unwrap_or_else(PoisonError::into_inner);
        records.check = 0;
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

pub(crate) fn record(record: FormationRecord) {
    #[cfg(test)]
    let _phase = crate::unit_phase::enter(crate::unit_phase::Phase::SaveRelation);
    if let Some(Sink(records)) = current() {
        records
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .all
            .push(record);
    }
}

/// `read` over the records the check under way formed so far, where a
/// test records on this thread.
#[cfg(test)]
pub(crate) fn with_records<T>(read: impl FnOnce(&[FormationRecord]) -> T) -> Option<T> {
    Some(current()?.read(read))
}

/// Marks where one check of a unit begins: from here on, [`Sink::read`]
/// gives only the relations this check forms, so the relations of an
/// earlier check, whose node paths name another unit's nodes, are not read
/// as this check's.
#[cfg(test)]
pub(crate) fn begin_check() {
    if let Some(Sink(records)) = current() {
        let mut records = records.lock().unwrap_or_else(PoisonError::into_inner);
        records.check = records.all.len();
    }
}

/// The relation this thread's recording last formed at `site` at `node`.
pub(crate) fn formed_at(site: Site, node: &NodePath) -> Option<Formed<Read>> {
    let Sink(records) = current()?;
    let records = records.lock().unwrap_or_else(PoisonError::into_inner);
    records
        .all
        .iter()
        .rev()
        .find(|record| record.site == site && record.node.as_ref() == Some(node))
        .and_then(|record| record.new.clone().ok())
}
