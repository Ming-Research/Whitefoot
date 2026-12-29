//! What a repair names of the facts a judgment lost [DIAG-1]: the calls whose writes removed them,
//! and the header relation a join did not keep; and a counted loop's header relation restated at
//! one element. The checker's judgments give their findings in these forms, and `check` words them.

use super::model::BindingId;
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

/// [REL-3, REL-1] a counted loop's header relation with a fresh bound
/// variable standing for the binder wherever it occurs. Over the processed
/// prefix or over every element of the subscripted run it is the range form
/// of the per-element fact the header relation states at the binder.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CountedElementRelation {
    pub(crate) binder: BindingId,
    /// The binder's source spelling, the processed prefix's end.
    pub(crate) binder_name: String,
    /// The counted range's lower endpoint, the processed prefix's start.
    pub(crate) lower: String,
    /// The bound variable, a name no binding or declaration spells.
    pub(crate) variable: String,
    /// The requirement's fact name, distinct from the invariant's so both
    /// forms can stand together.
    pub(crate) requirement: String,
    /// Every free binding of the suggested requirement is a parameter.
    pub(crate) requirement_in_scope: bool,
    /// The relation with the bound variable for the binder.
    pub(crate) relation: String,
}
