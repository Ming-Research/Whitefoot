//! The separations the checker leaves to the derivation: which places must be
//! apart, at which site, and which judgment asks.

use super::CheckedCallSeparationPositions;
use crate::NodePath;

/// One position question the checker could not settle by syntax.
///
/// A mandatory call-effect pair [EFF-5], a write's preservation of a later
/// reference use [REF-2] or two handle places of one atomic statement
/// [SHARE-2] requires separation [OWN-7]. A window selection additionally
/// requires its captured bound to survive a call [OP-10].
/// The checker holds the actual argument spellings and the live
/// reference state, so it owns the comparison; what it cannot do is discharge
/// the index or range goal, which is the fixed [ENT-6] families' work under
/// [MSR-4]'s disposition. This record is that handover, and the diagnostic it
/// carries cites EFF-5 or OP-11 at the call, SHARE-2 at the target, or REF-2
/// at the reference use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedCallSeparation {
    /// The call, set commit or atomic statement whose proof context answers
    /// the query: after call transfer for WindowBound, before the write otherwise.
    pub(crate) site: NodePath,
    /// The rule whose separation this is, when no reference use names one.
    pub(crate) occasion: CheckedSeparationOccasion,
    /// A demanded REF-2 use; preservation is proved at `site` in its occasion
    /// context and diagnosed at this later use.
    pub(crate) reference_use: Option<CheckedReferencePreservationUse>,
    /// HOLD-1 uses the same position families, retaining its call diagnostic.
    pub(crate) held_use: Option<CheckedHeldProtectionUse>,
    pub(crate) positions: Vec<CheckedCallSeparationPositions>,
    /// Erased index expressions instantiated in this call's entry state.
    /// Their captures serve only this separation, never runtime evaluation.
    pub(crate) contract_indices: Vec<(super::super::places::CapturedValue, super::super::goal::GoalExpression)>,
    /// The window a position beside one of its parts reads `r.len` of
    /// [WIN-2]: the place both paths reach above the divergence.
    pub(crate) window: Option<super::super::places::ResolvedPlace>,
    /// The substituted paths as the diagnostic renders them, ending at the
    /// first differing range frames when their separation is the question.
    pub(crate) left_spelling: String,
    pub(crate) right_spelling: String,
    /// Whether one reference argument supplies both paths [EFF-5], so that
    /// passing only one of them is no repair [DIAG-1].
    pub(crate) one_argument: bool,
    /// Whether each path is an entry of the callee's declared row [EFF-5],
    /// supplied by a reference argument the other's is not: the accesses the
    /// call itself makes hold both. A contract's read, a key set an argument
    /// depends on and a value passed are none.
    pub(crate) declared_entries: bool,
}

/// Which judgment asks a [`CheckedCallSeparation`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedSeparationOccasion {
    /// A captured window-selection bound [OP-10], judged after this call's
    /// kills and published exit relations rather than in its entry state.
    WindowBound,
    /// Two entries of one call's substituted row [EFF-5].
    Call,
    /// Exchange's possible ancestry is refused by OP-11, rather than EFF-5.
    Exchange,
    /// Two targets of one atomic statement whose handle places overlap
    /// unless their positions differ, where one is a whole target [SHARE-2].
    /// The site is the atomic statement, judged when it begins, and the
    /// diagnostic cites the later target.
    AtomicTargets(NodePath),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedReferencePreservationUse {
    pub(crate) site: NodePath,
    pub(crate) binder: String,
    pub(crate) event: &'static str,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedHeldProtectionUse {
    pub(crate) site: NodePath,
    pub(crate) requirement: NodePath,
}
