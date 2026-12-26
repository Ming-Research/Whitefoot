//! What a repair names of the facts a judgment lost [DIAG-1]: the calls whose
//! writes removed them, and the header relation a join did not keep. Both
//! checkers give their findings in these forms, and `check` words them.

use crate::NodePath;

/// [DIAG-1] one write whose kill of a measure's facts an undischarged goal
/// needed: the writing statement, and the place it wrote and the measure it
/// reached, as the source spells them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MeasureKillNote {
    pub(crate) source: NodePath,
    pub(crate) written: String,
    pub(crate) measure: String,
    /// Whether the call's row narrowed to its callee's exhibited writes would
    /// keep the facts [EFF-2], so that a repair may offer the narrowing.
    pub(crate) narrowable: bool,
}

/// [DIAG-1] a loop header's relation that a join did not keep, whose place
/// among the join's facts would discharge the goal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct LostHeaderRelationNote {
    pub(crate) name: String,
    pub(crate) relation: String,
    pub(crate) conjunct: String,
    pub(crate) incoming: NodePath,
    pub(crate) calls: Vec<MeasureKillNote>,
}
