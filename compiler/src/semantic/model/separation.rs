//! The separations the checker leaves to the derivation: which places must be
//! apart, at which site, and which judgment asks.

use super::{BindingId, CheckedCallSeparationPositions, CheckedMeasure, CheckedMode, CheckedType};
use crate::{DeclarationId, NodePath};

/// One position question the checker could not settle by syntax.
///
/// A mandatory call-effect pair [EFF-5], a write's preservation of a later reference use [REF-2] or
/// two handle places of one atomic statement [SHARE-2] requires separation [OWN-7]. A window
/// selection additionally requires its captured bound to survive a call [OP-10]. The checker holds
/// the actual argument spellings and the live reference state, so it owns the comparison; what it
/// cannot do is discharge the index or range goal, which is the derivation's work [DER-1]. This
/// record is that handover, and the diagnostic it carries cites EFF-5 or OP-11 at the call, SHARE-2
/// at the target, or REF-2 at the reference use.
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
    pub(crate) positions: Vec<CheckedCallSeparationPositions>,
    /// Erased index expressions instantiated in this call's entry state.
    /// Their captures serve only this separation, never runtime evaluation.
    pub(crate) contract_indices: Vec<(
        super::super::places::CapturedValue,
        super::super::goal::GoalExpression,
    )>,
    /// The window a position beside one of its parts reads `r.len` of
    /// [WIN-2]: the place both paths reach above the divergence.
    pub(crate) window: Option<super::super::places::ResolvedPlace>,
    /// Where a WindowBound's window is the very one the call was handed, how
    /// the call names it: the callee's promises are published over that
    /// spelling, which a range in the argument keeps apart from `window`.
    pub(crate) argument_window: Option<CheckedArgumentWindow>,
    /// The substituted paths as the diagnostic renders them, ending at the
    /// first differing range frames when their separation is the question.
    pub(crate) left_spelling: String,
    pub(crate) right_spelling: String,
    /// Whether one reference argument supplies both paths [EFF-5], so that
    /// passing only one of them is no repair [DIAG-1].
    pub(crate) one_argument: bool,
    /// The judgments of [`CheckedFunction::separations`] this pair of paths
    /// belongs to, by position: more than one where they ask the same of two
    /// references that name one place.
    pub(crate) judgments: Vec<u32>,
}

/// A window as a place below one argument of a call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedArgumentWindow {
    pub(crate) argument: u32,
    pub(crate) below: Vec<super::super::goal::GoalProjection>,
}

/// One judgment of places the structural checker leaves to a proof, in its rule's terms and with no
/// path listed: the checker answers it once, over the places its state gives each side.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedSeparation {
    /// The call or the statement whose accesses it is about.
    pub(crate) site: NodePath,
    pub(crate) judgment: CheckedSeparationJudgment,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedSeparationJudgment {
    /// One read or write of a call beside each later one that must not
    /// overlap it [EFF-5], or an exchange's two places [OP-11].
    Call {
        exchange: bool,
        left: CheckedCallAccess,
        rights: Vec<CheckedCallAccess>,
        /// What a rejection names the compared places by.
        names: EventNames,
    },
    /// The reference `holder` holds when `event` happens stays valid
    /// [REF-2].
    Preserved {
        event: CheckedReferenceEvent,
        holder: CheckedReferenceHolder,
        bound: CheckedPreservation,
        /// What the event did, as a rejection says it.
        happened: &'static str,
    },
    /// Each place a read of the callee's contract reads below a reference
    /// parameter of the function lies at or below one of `named` [EFF-5]:
    /// their positions are the same values [OWN-7].
    Named {
        read: CheckedCallAccess,
        /// The places the function's row and contract name at its own call.
        named: Vec<CheckedNamedPlace>,
        callee: String,
        repair: &'static str,
        /// What a rejection names the place no name covers by.
        names: EventNames,
    },
}

/// A place a function's row or contract names: the one `steps` below what its
/// reference parameter names, each offset a value at the function's entry;
/// `None` where a step has no form that gives it one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedNamedPlace {
    pub(crate) parameter: u32,
    pub(crate) steps: Option<Vec<CheckedCallStep>>,
}

/// What holds a reference whose validity is judged, or reads a value whose
/// storage an event may have taken.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckedReferenceHolder {
    Variable(BindingId),
    /// The call's argument at this position, which is the reference.
    Argument(u32),
    /// A map subscript of the call's argument at this position, whose key is
    /// the reference [OP-4].
    Key(u32),
    /// The offsets of the call's reference argument at this position, which
    /// hold no reference: the values they read [OWN-1, OP-12].
    Offsets(u32),
}

/// What a rendered place reads of a binding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NamedBinding {
    pub(crate) declaration: DeclarationId,
    pub(crate) ty: CheckedType,
    pub(crate) mode: CheckedMode,
}

/// The bindings the places of one judgment name, as they stood there: a
/// question may be asked where some of them have left scope.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct EventNames(pub(crate) std::collections::BTreeMap<BindingId, NamedBinding>);

/// What a call reads or writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedCallAccess {
    /// The place `steps` below the one the reference argument names: a row
    /// entry, or a read one of the callee's contract clauses makes; `None`
    /// where a step has no form the call can give a value.
    Below {
        argument: u32,
        steps: Option<Vec<CheckedCallStep>>,
    },
    /// The place a by-value argument is read or moved from, with the places
    /// its subscripts are read from.
    Value { argument: u32 },
    /// The places a borrowed argument's offsets and endpoints read.
    Offsets { argument: u32 },
    /// The bytes that the keys of the map subscripts a by-value argument is
    /// read or moved through name [OP-4, SHARE-2].
    KeyBytes { argument: u32 },
    /// Every key set the reference argument follows [SHARE-2].
    KeySets { argument: u32 },
}

/// One step below a call's reference argument.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedCallStep {
    Field(u32),
    Deref,
    Payload {
        variant: u32,
        field: u32,
    },
    Index(CheckedCallOffset),
    Page(CheckedCallOffset),
    Range {
        start: CheckedCallOffset,
        end: CheckedCallOffset,
    },
    Part(super::super::places::WindowPart),
    Measure(CheckedMeasure),
}

/// The value a subscript of a callee's row or contract has at a call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedCallOffset {
    /// The value of the argument at this position.
    Argument(u32),
    /// An expression over the call's arguments, with what each capture its
    /// subscripts name stands for.
    Computed {
        goal: super::super::goal::GoalExpression,
        captures: Vec<(
            super::super::places::CapturedValue,
            super::super::goal::GoalExpression,
        )>,
    },
}

/// What may end a reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedReferenceEvent {
    /// A write or a move a call makes.
    Call(CheckedCallAccess),
    /// The write of an assignment's target.
    Target,
}

/// What keeps a reference valid through an event.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckedPreservation {
    /// The written place does not contain what the reference names, or,
    /// where a move or a release ends equal places too, is not it.
    Prefix { include_equal: bool },
    /// What the reference selects of the written window still lies within
    /// the window's length after the call [OP-10].
    WindowBound,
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
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedReferencePreservationUse {
    pub(crate) site: NodePath,
    /// The use reads a value where it stands, which [OWN-1] refuses, and is
    /// not of a reference [REF-2].
    pub(crate) value: bool,
    pub(crate) binder: String,
    pub(crate) event: &'static str,
    pub(crate) repair: &'static str,
}
