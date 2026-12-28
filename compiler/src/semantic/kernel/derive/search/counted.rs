//! The decision as a test asks for it: with no limit on the nesting of its
//! trials and one on the cases tried. The checker's own decision sets neither.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::fmt::Debug;
use std::hash::{DefaultHasher, Hash, Hasher};

use super::super::literal::AtomId;
use super::Problem;

thread_local! {
    /// The pairs of reads whose subscripts this thread compared.
    pub(super) static PAIRS_COMPARED: Cell<usize> = const { Cell::new(0) };
    static TRACE_READS: Cell<bool> = const { Cell::new(false) };
}

/// The pairs of reads whose subscripts this thread compared since it last
/// asked.
pub(crate) fn take_pairs_compared() -> usize {
    PAIRS_COMPARED.take()
}

pub(super) fn trace_reads() -> bool {
    TRACE_READS.get()
}

pub(crate) fn set_read_trace(enabled: bool) {
    TRACE_READS.set(enabled);
}

pub(super) fn fingerprint(value: &impl Debug) -> u64 {
    let mut hasher = DefaultHasher::new();
    format!("{value:?}").hash(&mut hasher);
    hasher.finish()
}

/// What a test asks of a decision, and what it reads off it.
pub(super) struct Counted {
    /// The cases the trials may try.
    pub(super) most: usize,
    /// Whether they were used up, and the decision says nothing.
    pub(super) out: bool,
}

impl Default for Counted {
    fn default() -> Self {
        Self { most: usize::MAX, out: false }
    }
}

impl Problem {
    /// Whether the problem is refuted with trials nested without a limit;
    /// `None` where they try more than `most` cases.
    pub(crate) fn refuted_unlimited(&self, most: usize) -> Option<bool> {
        let mut run = self.run();
        run.counted.most = most;
        let refuted = match run.root() {
            Err(_) => true,
            Ok(mut root) => run.refuted(&mut root, u8::MAX, 0).is_err(),
        };
        (!run.counted.out).then_some(refuted)
    }

    /// The reads a search reaches from its pairs before any case is tried,
    /// and those that all the open pairs name; `None` where the given
    /// literals are contradictory.
    pub(crate) fn open_reads_and_paired(&self) -> Option<[BTreeSet<AtomId>; 2]> {
        let mut run = self.run();
        let root = run.root().ok()?;
        let named = |pairs: Vec<(AtomId, AtomId)>| pairs.into_iter().flat_map(|(left, right)| [left, right]).collect();
        Some([named(run.open_reads(&root)), named(run.open_pairs(&root, false))])
    }
}
