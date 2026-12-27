//! The sizes of the proof problems a test's thread formed: it starts the
//! counting with [`start`] and takes it with [`take`]; off, every hook returns
//! at once.

use std::cell::RefCell;

/// One problem formed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Counted {
    /// Whether it is over a ceiling [DER-2], and not decided.
    pub(crate) over_ceiling: bool,
    /// Its size against DER-2's atom ceiling. Where a value's own definition
    /// names more values than a problem holds atoms, the size is that of the
    /// problem without them.
    pub(crate) size: usize,
}

thread_local! {
    static PROBLEMS: RefCell<Option<Vec<Counted>>> = const { RefCell::new(None) };
}

/// Counts this thread's problems from now on.
pub(crate) fn start() {
    PROBLEMS.set(Some(Vec::new()));
}

/// The problems since [`start`], and no more counting on this thread.
pub(crate) fn take() -> Vec<Counted> {
    PROBLEMS.take().unwrap_or_default()
}

/// Counts one problem of `size` atoms.
pub(crate) fn problem(over_ceiling: bool, size: usize) {
    PROBLEMS.with_borrow_mut(|problems| {
        if let Some(problems) = problems {
            problems.push(Counted { over_ceiling, size });
        }
    });
}
