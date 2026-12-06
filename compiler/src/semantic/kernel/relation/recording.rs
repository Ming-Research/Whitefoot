//! A recorder of each relation the active checker forms, beside what this
//! formation forms from the same syntax, for the compiler test that compares
//! the two over the conformance corpus.
//!
//! Recording is off unless a test starts it on its thread; the checker then
//! forms each relation a second time and changes no verdict. It is deleted
//! with the active checker's formation when the new checker becomes active.

use std::cell::RefCell;

use crate::NodePath;

use super::{FormationFailure, Formed, Read};

/// The place a relation is written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Site {
    Requires,
    Ensures,
    TypeInvariant,
    HeaderInvariant,
    LocalInvariant,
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
    /// Whether the relation is a range clause.
    pub(crate) range: bool,
    pub(crate) node: NodePath,
    pub(crate) spelling: String,
    pub(crate) old: OldOutcome,
    pub(crate) new: Result<Formed<Read>, FormationFailure>,
}

thread_local! {
    static RECORDS: RefCell<Option<Vec<FormationRecord>>> = const { RefCell::new(None) };
}

/// Recording on this thread from `start` until `finish`.
pub(crate) struct Recording(());

impl Recording {
    pub(crate) fn start() -> Self {
        RECORDS.with(|records| *records.borrow_mut() = Some(Vec::new()));
        Self(())
    }

    pub(crate) fn finish(self) -> Vec<FormationRecord> {
        RECORDS.with(|records| records.borrow_mut().take().unwrap_or_default())
    }
}

impl Drop for Recording {
    fn drop(&mut self) {
        RECORDS.with(|records| records.borrow_mut().take());
    }
}

/// Whether a test records on this thread; never outside the compiler's own
/// tests.
pub(crate) fn active() -> bool {
    cfg!(test) && RECORDS.with(|records| records.borrow().is_some())
}

pub(crate) fn record(record: FormationRecord) {
    RECORDS.with(|records| {
        if let Some(records) = records.borrow_mut().as_mut() {
            records.push(record);
        }
    });
}
