//! The decision as the counts of a test build ask for it (#1751): at a level
//! of their own, with a limit on the cases tried, and with the choices of near
//! joins as items too where asked. The checker's own decision sets none of
//! these.

use std::cell::Cell;
use std::collections::BTreeSet;

use super::super::literal::AtomId;
use super::Problem;

thread_local! {
    /// The pairs of reads whose subscripts this thread compared.
    pub(super) static PAIRS_COMPARED: Cell<usize> = const { Cell::new(0) };
}

/// The pairs of reads whose subscripts this thread compared since it last
/// asked.
pub(crate) fn take_pairs_compared() -> usize {
    PAIRS_COMPARED.take()
}

/// What a count asks of a decision, and what it reads off it.
pub(super) struct Counted {
    /// Whether a near join's choice is an item.
    pub(super) joins: bool,
    /// The cases the trials may try.
    pub(super) most: usize,
    /// Whether they were used up, and the decision says nothing.
    pub(super) out: bool,
    /// Whether a branch with no open item was found.
    pub(super) ended: bool,
}

impl Default for Counted {
    fn default() -> Self {
        Self {
            joins: false,
            most: usize::MAX,
            out: false,
            ended: false,
        }
    }
}

/// A decision at one level.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AtLevel {
    /// Whether the problem is refuted; `None` where the cases ran out.
    pub(crate) refuted: Option<bool>,
    /// A branch with no open item was found, so no level refutes it.
    pub(crate) ended: bool,
    /// The cases tried.
    pub(crate) trials: usize,
}

impl Problem {
    /// Decides the problem at `level`, trying at most `most` cases.
    pub(crate) fn at_level(&self, level: u8, joins: bool, most: usize) -> AtLevel {
        let mut run = self.run();
        run.counted.joins = joins;
        run.counted.most = most;
        let refuted = match run.root() {
            Err(_) => true,
            Ok(mut root) => run.refuted(&mut root, level, 0).is_err(),
        };
        AtLevel {
            refuted: (!run.counted.out).then_some(refuted),
            ended: run.counted.ended,
            trials: run.work.trials,
        }
    }

    /// The items open once the problem is settled.
    pub(crate) fn open_items(&self) -> usize {
        let mut run = self.run();
        let Ok(mut root) = run.root() else {
            return 0;
        };
        if run.settle(&mut root).is_err() {
            return 0;
        }
        run.items(&root, false).len()
    }

    pub(crate) fn has_join_choice(&self) -> bool {
        self.choices.iter().any(|choice| choice.join.is_some())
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
