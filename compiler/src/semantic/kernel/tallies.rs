//! Work counted by compiler tests: formation must not repeat with each use
//! of a `define`, nor a walk with each place that names a shared value. The
//! derivation counts the read pairs it compares
//! (decision `checking-work-never-grows-exponentially`), and the graph of
//! places the pairs of nodes it meets and the problems it poses.

use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// One kind of work.
#[derive(Clone, Copy)]
pub(crate) enum Tally {
    /// A `define`'s expression formed.
    Define,
    /// An application of a row built in a formed relation.
    Application,
    /// A term of an affine sum of reads evaluated against a state.
    Term,
    /// Two shared values compared by what they hold.
    Comparison,
    /// A term visited by a walk below a relation's reads that evaluates none.
    Walk,
    /// The declarations indexed by the names a restatement may not take.
    NameIndex,
    /// An exact multiplication asked whether it is the product a multiplied
    /// step folds to.
    Product,
    /// A pair of reads whose subscripts the derivation compared.
    ReadPair,
    /// A pair of nodes of the graph of places met, or a comparison of two
    /// places' steps.
    PlacePair,
    /// A problem posed to the derivation on whether two places meet.
    PlaceProblem,
}

#[derive(Default)]
pub(crate) struct Tallies([AtomicU64; 10]);

impl Tallies {
    pub(crate) fn of(&self, tally: Tally) -> u64 {
        self.0[tally as usize].load(Ordering::Relaxed)
    }
}

pub(crate) type Sink = Arc<Tallies>;

thread_local! {
    static SINK: RefCell<Option<Sink>> = const { RefCell::new(None) };
}

/// Counting on this thread, and on the workers it starts, from `start` until
/// it is dropped.
pub(crate) struct Counting(Sink);

impl Counting {
    pub(crate) fn start() -> Self {
        let sink = Sink::default();
        join(Some(sink.clone()));
        Self(sink)
    }

    pub(crate) fn of(&self, tally: Tally) -> u64 {
        self.0.of(tally)
    }
}

impl Drop for Counting {
    fn drop(&mut self) {
        join(None);
    }
}

pub(crate) fn current() -> Option<Sink> {
    SINK.with(|sink| sink.borrow().clone())
}

pub(crate) fn join(sink: Option<Sink>) {
    SINK.with(|current| *current.borrow_mut() = sink);
}

pub(crate) fn add(tally: Tally) {
    add_many(tally, 1);
}

pub(crate) fn add_many(tally: Tally, count: usize) {
    SINK.with(|sink| {
        if let Some(sink) = sink.borrow().as_ref() {
            sink.0[tally as usize].fetch_add(count as u64, Ordering::Relaxed);
        }
    });
}
