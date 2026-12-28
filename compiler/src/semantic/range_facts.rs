//! What a checked function keeps of its loops' range clauses and separation
//! certificates [REL-3, PAR-3]: where each is written, for the judgments that
//! read its relation from the unit's contract table, and which certificates
//! hold.

use std::collections::BTreeMap;

use crate::NodePath;

use super::model::CheckedLoopId;

/// A counted loop's separation certificate, `apart` [PAR-3].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedApart {
    pub(crate) node: NodePath,
}

/// What one loop's header states besides the invariants whose reads have
/// obligation records.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct CheckedRangeLoop {
    /// The node of each header invariant whose reads have no obligation
    /// record: each range clause, and each one that selects a payload.
    pub(crate) invariants: Vec<NodePath>,
    pub(crate) apart: Option<CheckedApart>,
}

impl CheckedRangeLoop {
    pub(crate) fn states_something(&self) -> bool {
        !self.invariants.is_empty() || self.apart.is_some()
    }
}

/// One counted loop whose certificate holds [PAR-3]: every element write
/// one iteration makes to storage that outlives it selects an element no
/// other iteration reads or writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedCertifiedLoop {
    pub(crate) id: CheckedLoopId,
    /// The loop's `for_stmt`.
    pub(crate) node: NodePath,
    /// The certified element writes: each `set` statement or call.
    pub(crate) writes: Vec<NodePath>,
    /// The certified element reads of the written storage, by carrier.
    pub(crate) reads: Vec<NodePath>,
}

/// The loops of one function whose headers state something of the above, and
/// the certificates found to hold.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct CheckedRangeFacts {
    pub(crate) loops: BTreeMap<CheckedLoopId, CheckedRangeLoop>,
    pub(crate) certified: Vec<CheckedCertifiedLoop>,
}
