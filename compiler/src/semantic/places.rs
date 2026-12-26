//! [REF-1] resolved places and the [OWN-7] overlap relation.
//!
//! A resolved place is a root — a local variable, a parameter, or a named
//! const [CONST-2] — and the ordered steps below it: field selections,
//! `Box.inner` selection [TYPE-9], enum payload steps, index steps, range
//! steps [REF-4], window parts [WIN-2] and measure reads [OP-15]. That is the
//! one path type in the checker; a reference variable is not storage of its
//! own, so resolving a place rooted at one replaces that root by the path the
//! reference names, recursively [REF-1].
//!
//! [OWN-7] is the single relation every consumer asks: the call-site pairwise
//! comparison [EFF-5], reference invalidation [REF-2], the [ENT-5] kills, and
//! the [PAR-1] adjacency footprints. Two places fail to overlap exactly when
//! some step of their common prefix provably selects two different storages,
//! and a pair no admitted family separates is overlapping. Nothing here may
//! grow a private second copy of that relation.
//!
//! Three of the separations [OWN-7] admits are proofs rather than syntax —
//! two index steps proved distinct by the fixed [ENT-6] families under
//! [MSR-4]'s disposition, two range steps proved disjoint by the four
//! non-strict orderings, and an index step proved outside a range step by
//! three. Those reach the entailment fragment through [`SeparationOracle`]
//! and nothing else. A path's captured index and endpoint values are immutable
//! once captured [REF-1, OWN-7], while the proof that separates two such
//! values is available only along the control-flow edges it dominates.

pub(crate) mod compare;
mod offsets;
pub(crate) mod sets;

pub(crate) use offsets::{
    CapturedPlaceId, CapturedPlaceTable, FormalOffsetId, tracked_offset_place,
};

pub(crate) use sets::{Listing, PlaceSets, Places};

use std::collections::HashMap;

use crate::DeclarationId;
use crate::syntax::NodeId;

use super::model::{
    BindingId, CheckedConstantId, CheckedExpression, CheckedFunction, CheckedLoopId,
    CheckedMatchArm, CheckedMeasure, CheckedStatement, CheckedType, IntegerType,
};
use super::storage_depth::Selected;

/// The generation in which an index expression or range endpoint was
/// evaluated [REF-1].
///
/// An ordinary formation uses its source occurrence. A loop-header value
/// carried from an arbitrary earlier iteration uses a compiler-owned header
/// identity instead, because a source occurrence may evaluate to a different
/// value on every backedge. Within one generation the captured value is
/// immutable: later assignments to the variables used to form it do not
/// retarget the path. Two steps carrying one `CaptureId` therefore hold one
/// value only when that identity denotes the same generation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum CaptureId {
    Source(u32),
    /// An erased contract position instantiated at one call boundary,
    /// identified by that call's node and a call-local position.
    ContractRead {
        call: NodeId,
        position: u32,
    },
    /// The value a loop header's description of `holder` has at one position,
    /// the function's own number for a root and the step kinds down to the
    /// step that holds the value ([`HeaderPositions`]), and one endpoint of
    /// that step [REF-1]. Alternatives of one holder share it.
    LoopHeader {
        loop_id: CheckedLoopId,
        holder: BindingId,
        position: u32,
        endpoint: u32,
    },
    ValueDetermined,
    SpellingDetermined,
    Unknown,
    /// The length word one page formation read [REF-4, OP-10], named by the
    /// source occurrence that evaluated the page's index.
    PageExtent(u32),
}

impl CaptureId {
    /// The identity of one source expression occurrence.
    pub(crate) const fn source(occurrence: u32) -> Self {
        Self::Source(occurrence)
    }

    /// One opaque value carried from an arbitrary prior iteration.
    const fn loop_carried(
        loop_id: CheckedLoopId,
        holder: BindingId,
        position: u32,
        endpoint: u32,
    ) -> Self {
        Self::LoopHeader {
            loop_id,
            holder,
            position,
            endpoint,
        }
    }
}

/// The positions one function's loop-header descriptions hold captured values
/// at, numbered in the order its structural walk first meets them [REF-1].
///
/// A position is a root and the kinds of the steps down to the one that holds
/// the value. The numbers depend on the function alone, like its bindings' and
/// loops', so they are the same in every check of it.
#[derive(Clone, Debug, Default)]
pub(crate) struct HeaderPositions {
    numbers: HashMap<(PlaceRoot, Vec<PlaceStep>), u32>,
}

impl HeaderPositions {
    fn number(
        &mut self,
        root: PlaceRoot,
        kinds: &[PlaceStep],
    ) -> Result<u32, crate::SemanticCompilerFailure> {
        let next = u32::try_from(self.numbers.len())
            .map_err(|_| crate::SemanticCompilerFailure::CounterOverflow)?;
        Ok(*self.numbers.entry((root, kinds.to_vec())).or_insert(next))
    }
}

/// The occurrence a value-determined capture carries in a goal datum.
///
/// It stands for no source node: a literal and a const denote one value at
/// every occurrence, so the identity of the place they index is their value
/// and not where it was written [REF-1, ENT-2].
const VALUE_DETERMINED_CAPTURE: CaptureId = CaptureId::ValueDetermined;

/// The nonidentity marker for a value this relation cannot name.
///
/// Unlike a source occurrence, two uses of this marker are no evidence that
/// they evaluated to the same value.
const UNKNOWN_CAPTURE: CaptureId = CaptureId::Unknown;

/// The occurrence a current-place capture carries in a goal datum.
///
/// ENT-2 compares the offset's proof path, so a projected field and a bare
/// binding each identify their current value independently of the occurrence.
/// ENT-5 includes that offset's precise support in every enclosing term; a
/// write cannot silently retarget facts about that current value.
const SPELLING_DETERMINED_CAPTURE: CaptureId = CaptureId::SpellingDetermined;

/// How the entailment fragment reads one captured value [ENT-2].
///
/// A written literal and a named or generic const are values this relation
/// decides by itself. A tracked place read at formation is a term the
/// fragment can reason about but this module cannot, and other values are opaque to
/// both; each of the latter two is decided, if at all, by the fixed [ENT-6]
/// families through [`SeparationOracle`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum CapturedTerm {
    /// A written integer literal.
    Literal(u64),
    /// The value a live `own` integer binding held at the formation.
    Binding(BindingId),
    /// A projected integer place, including its exact field or dereference path.
    Place(CapturedPlaceId),
    /// An immutable capture whose projected source has since been written.
    SupersededPlace(CapturedPlaceId),
    /// The value a binding held at the formation, once a later write of that
    /// binding has made its spelling name another value [REF-1].
    Superseded(BindingId),
    /// An in-scope const [CONST-1, CONST-2], fixed at instantiation [FN-2].
    Const(DeclarationId),
    /// A computed value: the fragment sees the goal, not a term this module
    /// can name.
    Opaque,
}

/// The immutable value one index step or range endpoint captured [REF-1].
#[derive(Clone, Copy)]
pub(crate) struct CapturedValue {
    pub(crate) capture: CaptureId,
    pub(crate) term: CapturedTerm,
    /// Diagnostic source extent only; never part of value or proof identity.
    pub(crate) source: Option<NodeId>,
}

impl std::fmt::Debug for CapturedValue {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CapturedValue")
            .field("capture", &self.capture)
            .field("term", &self.term)
            .finish()
    }
}

impl PartialEq for CapturedValue {
    fn eq(&self, other: &Self) -> bool {
        (self.capture, self.term) == (other.capture, other.term)
    }
}

impl Eq for CapturedValue {}

impl std::hash::Hash for CapturedValue {
    fn hash<Hasher: std::hash::Hasher>(&self, state: &mut Hasher) {
        std::hash::Hash::hash(&(self.capture, self.term), state);
    }
}

impl PartialOrd for CapturedValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for CapturedValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.capture, self.term).cmp(&(other.capture, other.term))
    }
}

impl CapturedValue {
    pub(crate) const fn new(capture: CaptureId, term: CapturedTerm) -> Self {
        Self {
            capture,
            term,
            source: None,
        }
    }

    pub(crate) const fn with_source(mut self, source: NodeId) -> Self {
        self.source = Some(source);
        self
    }

    /// The offset of a write at an element position this version cannot name
    /// [MSR-3].
    ///
    /// This is a nonidentity marker rather than a shared occurrence: two
    /// unknown values never prove equality. No admitted family proves one
    /// distinct from anything either, so [OWN-7] still leaves indexed places
    /// overlapping, while two unknown range frames cannot expose later steps
    /// as though both were relative to one proved-identical frame.
    pub(crate) const fn unknown() -> Self {
        Self::new(UNKNOWN_CAPTURE, CapturedTerm::Opaque)
    }

    /// The selection of entries the key set written at `set` makes each time
    /// that borrow is formed [SHARE-2].
    pub(crate) fn selection(set: NodeId) -> Result<Self, crate::SemanticCompilerFailure> {
        Ok(Self::new(
            CaptureId::source(
                u32::try_from(set.index())
                    .map_err(|_| crate::SemanticCompilerFailure::CounterOverflow)?,
            ),
            CapturedTerm::Opaque,
        ))
    }

    /// The datum standing for the length word the formation of a page with
    /// this index read [REF-4]: the page's captured initialized extent
    /// `[k * B, min((k + 1) * B, p.len))` ends at or below it, and the page
    /// keeps that extent filled while the length stays at or above it
    /// [OP-10]. Only a page index evaluated at one source occurrence names
    /// one formation; a loop-carried or contract-position index names none.
    pub(crate) const fn page_extent(self) -> Option<Self> {
        match self.capture {
            CaptureId::Source(occurrence) => Some(Self::new(
                CaptureId::PageExtent(occurrence),
                CapturedTerm::Opaque,
            )),
            _ => None,
        }
    }

    /// A current source spelling, rather than one captured formation's extent.
    pub(crate) const fn is_current_spelling(self) -> bool {
        matches!(
            self.capture,
            CaptureId::ValueDetermined | CaptureId::SpellingDetermined
        )
    }

    /// The identity this capture carries inside a goal datum [ENT-2].
    ///
    /// A goal datum is compared structurally, so a place written twice is one
    /// term only when its subscripts are one value there. A written literal
    /// and an in-scope const are value-determined: `rows[0_u64]` denotes one
    /// storage wherever it is written, exactly as [`Self::provably_same`]
    /// already decides. The occurrence that evaluated them therefore carries
    /// no identity of its own and is dropped, which is what makes
    /// `rows[0_u64].len` and the bound of `rows[0_u64][i]` one term [MSR-1].
    /// A binding read uses its declaration/spelling identity here, with writes
    /// invalidating facts supported by that binding. Captured storage identity
    /// in [`Self::provably_same`] still distinguishes its evaluations. Only an
    /// opaque offset, and a binding's offset after a later write of that
    /// binding, keep occurrence identity inside a goal datum.
    pub(crate) const fn goal_identity(self) -> Self {
        match self.term {
            CapturedTerm::Literal(_) | CapturedTerm::Const(_) => {
                Self {
                    capture: VALUE_DETERMINED_CAPTURE,
                    ..self
                }
            }
            // ENT-2 compares a current binding or projected proof path.
            // The occurrence is dropped here, not in `provably_same`:
            // term identity under-approximates aliasing while [OWN-7]'s
            // overlap relation over-approximates it, and a binding's two
            // reads may still straddle a write when the question is which
            // storage each selects.
            CapturedTerm::Binding(_) | CapturedTerm::Place(_) => Self {
                capture: SPELLING_DETERMINED_CAPTURE,
                ..self
            },
            // The binding's spelling now names a later value, and only the
            // occurrence still names the one this capture read.
            CapturedTerm::Superseded(_)
            | CapturedTerm::SupersededPlace(_)
            | CapturedTerm::Opaque => self,
        }
    }

    /// Whether the two captures hold one value on every execution.
    ///
    /// One source capture occurrence is one evaluation, but its identity is
    /// evidence only between equal term classes: a collision between a
    /// binding and a literal, or between two different bindings, proves
    /// nothing. Across two occurrences only the value-determined terms decide
    /// themselves; a binding's two reads may straddle a write to that binding,
    /// and an opaque value names no term at all.
    /// A value-determined term decides the pair by its own value, before the
    /// occurrence is consulted at all: two literals hold one value exactly
    /// when they are the same literal, whether or not one evaluation produced
    /// both, and [`Self::goal_identity`] drops the occurrence from such a
    /// capture, so the occurrence is no longer evidence there.
    pub(crate) fn provably_same(self, other: Self) -> bool {
        match (self.term, other.term) {
            (CapturedTerm::Literal(left), CapturedTerm::Literal(right)) => left == right,
            (CapturedTerm::Const(left), CapturedTerm::Const(right)) => left == right,
            (
                CapturedTerm::Binding(left) | CapturedTerm::Superseded(left),
                CapturedTerm::Binding(right) | CapturedTerm::Superseded(right),
            ) => left == right && self.capture == other.capture,
            (
                CapturedTerm::Place(left) | CapturedTerm::SupersededPlace(left),
                CapturedTerm::Place(right) | CapturedTerm::SupersededPlace(right),
            ) => left == right && self.capture == other.capture,
            (CapturedTerm::Opaque, CapturedTerm::Opaque) => {
                self.capture != UNKNOWN_CAPTURE && self.capture == other.capture
            }
            _ => false,
        }
    }

    /// The half of [OWN-7]'s index separation this module settles without a
    /// proof: two written literals of different value select two slots.
    /// Every other pair is the fixed [ENT-6] families' question.
    pub(crate) const fn literals_distinct(self, other: Self) -> bool {
        matches!(
            (self.term, other.term),
            (CapturedTerm::Literal(left), CapturedTerm::Literal(right)) if left != right
        )
    }

    /// The support one captured value contributes to every measure term of
    /// the place it occurs in [ENT-5]: the binding it read, where the
    /// binding's spelling still names that value.
    pub(crate) const fn support(self) -> Option<BindingId> {
        match self.term {
            CapturedTerm::Binding(binding) => Some(binding),
            CapturedTerm::Literal(_)
            | CapturedTerm::Const(_)
            | CapturedTerm::Superseded(_)
            | CapturedTerm::Place(_)
            | CapturedTerm::SupersededPlace(_)
            | CapturedTerm::Opaque => None,
        }
    }
}

/// One captured range step's two endpoints [REF-4], both evaluated at the
/// formation under the obligation `lo <= hi` and `hi <= x.len`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct CapturedRange {
    pub(crate) start: CapturedValue,
    pub(crate) end: CapturedValue,
    /// Whether the run is `s.all`, the elements of every segment of a
    /// `Segments` [REF-4]. An element of it lies below a segment, so it is one
    /// level deeper than an element of another range
    /// [`ResolvedPlace::storage_depth`].
    pub(crate) all: bool,
}

impl CapturedRange {
    /// The step of one formation of `s.all` [REF-4], written at `carrier` with
    /// the selector `suffix`. The formation captured its two bounds, so the
    /// step is the same step wherever that reference is used [OWN-7]. No
    /// relation names the bounds, so nothing separates the run from another
    /// formation, a range or a segment.
    pub(crate) fn every_element(
        carrier: NodeId,
        suffix: NodeId,
    ) -> Result<Self, crate::SemanticCompilerFailure> {
        let bound = |node: NodeId| {
            u32::try_from(node.index())
                .map(|node| CapturedValue::new(CaptureId::source(node), CapturedTerm::Opaque))
                .map_err(|_| crate::SemanticCompilerFailure::CounterOverflow)
        };
        Ok(Self {
            start: bound(suffix)?,
            end: bound(carrier)?,
            all: true,
        })
    }

    /// The identity this range carries inside a goal datum [ENT-2]. A range
    /// keeps its formation captures, under which its endpoint images are
    /// filed. `s.all` files none and names one run while `s` is not written,
    /// so its formation is no part of a term.
    pub(crate) const fn goal_identity(self) -> Self {
        if self.all {
            Self {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all: true,
            }
        } else {
            self
        }
    }

    /// The range's one [MSR-1] measure as a mathematical value, where both
    /// endpoints are value-determined [REF-4]: `hi - lo`.
    ///
    /// A binding or computed endpoint denotes no value this relation can
    /// name, so the length is no constant there and the caller falls back to
    /// the opaque measure term, which only under-derives [ENT-1].
    pub(crate) const fn constant_length(self) -> Option<i128> {
        let (CapturedTerm::Literal(start), CapturedTerm::Literal(end)) =
            (self.start.term, self.end.term)
        else {
            return None;
        };
        (end as i128).checked_sub(start as i128)
    }

    /// [OWN-7]'s endpoint orderings when written literals settle them.
    pub(crate) const fn literally_disjoint(self, other: Self) -> bool {
        const fn no_greater(left: CapturedValue, right: CapturedValue) -> bool {
            matches!(
                (left.term, right.term),
                (CapturedTerm::Literal(left), CapturedTerm::Literal(right)) if left <= right
            )
        }
        no_greater(self.end, other.start)
            || no_greater(other.end, self.start)
            || no_greater(self.end, self.start)
            || no_greater(other.end, other.start)
    }

    /// The half of [OWN-7]'s index-and-range separation this module settles
    /// without a proof: written literals that put the index before the start
    /// or at or after the end, or make the range empty.
    pub(crate) const fn literally_excludes(self, index: CapturedValue) -> bool {
        match (self.start.term, self.end.term, index.term) {
            (CapturedTerm::Literal(start), CapturedTerm::Literal(end), _) if end <= start => true,
            (_, CapturedTerm::Literal(end), CapturedTerm::Literal(index)) if end <= index => true,
            (CapturedTerm::Literal(start), _, CapturedTerm::Literal(index)) => index < start,
            _ => false,
        }
    }
}

/// The four window parts [WIN-2]: vocabulary for effect rows and this
/// relation only, never a place a program reads, writes, or references
/// [TYPE-10].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum WindowPart {
    /// `r.next`, the append slot at index `r.len`.
    Next,
    /// `r.last`, the last filled slot at index `r.len - 1`.
    Last,
    /// `r.filled`, every slot below `r.len`.
    Filled,
    /// `r.free`, every slot from `r.len` up.
    Free,
}

impl WindowPart {
    /// The [WIN-2] member spelling of this part, which is how an effect row
    /// and every diagnostic over one name it.
    pub(crate) const fn spelling(self) -> &'static str {
        match self {
            Self::Next => "next",
            Self::Last => "last",
            Self::Filled => "filled",
            Self::Free => "free",
        }
    }
}

/// Root of a resolved place: a function-local binding — parameters, `let`
/// bindings of every right-hand form, counted binders and match binders share
/// the dense [`BindingId`] space — or a named const [CONST-2].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum PlaceRoot {
    Binding(BindingId),
    Constant(CheckedConstantId),
}

/// One step below a resolved place's root [REF-1, OWN-7].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum PlaceStep {
    /// One current target somewhere at or below the preceding anchor.
    /// The identity permits suffix comparison only for this same target;
    /// its cover is never an equality of independently selected places.
    Descendant(DescendantTarget),
    /// One struct field selection, by source ordinal.
    Field(u32),
    /// `Box.inner` selection [TYPE-9]. Its position in the path is preserved.
    Deref,
    /// One enum payload step, available under the refinement fact that the
    /// enum currently holds this variant [REF-1, ENT-3.S15].
    Payload { variant: u32, field: u32 },
    /// One [OP-4] subscript. The offset is logical; the slot it selects is
    /// `(r.head + i) mod r.cap`, which is [WIN-1]'s business and no rule of
    /// the overlap relation mentions.
    Index(CapturedValue),
    /// The run of entries one `&t^[ks]` selects [SHARE-2], identified by the
    /// evaluation that formed it. The keys of one set are distinct, so the
    /// index steps below it name distinct entries within that one formation;
    /// another formation, or a key, may name the same entry.
    Entries(CapturedValue),
    /// One initialized page of Paged; never separated from a logical element or range.
    Page(CapturedValue),
    /// One range step [REF-4] with both endpoints captured at formation.
    Range(CapturedRange),
    /// One of [WIN-2]'s four named window parts.
    Part(WindowPart),
    /// One measure read [OP-15, MSR-1]: descriptor storage, never a slot.
    Measure(CheckedMeasure),
}

impl PlaceStep {
    /// The step with the value it captured of `source` no longer spelled by
    /// it, for the one `capture` where one is named.
    pub(crate) fn superseding(mut self, capture: Option<CaptureId>, source: CapturedTerm) -> Self {
        if let Self::Index(index) | Self::Page(index) = &mut self
            && index.term == source
            && capture.is_none_or(|capture| index.capture == capture)
        {
            index.term = match source {
                CapturedTerm::Binding(binding) => CapturedTerm::Superseded(binding),
                CapturedTerm::Place(place) => CapturedTerm::SupersededPlace(place),
                _ => source,
            };
        }
        self
    }

    /// The selector that still names its current place.
    pub(crate) fn spelled_index(self) -> Option<(CaptureId, CapturedTerm)> {
        match self {
            Self::Index(index) | Self::Page(index)
                if matches!(
                    index.term,
                    CapturedTerm::Binding(_) | CapturedTerm::Place(_)
                ) =>
            {
                Some((index.capture, index.term))
            }
            _ => None,
        }
    }

    /// The superseded selector, as its original current-place class.
    pub(crate) fn superseded_index(self) -> Option<(CaptureId, CapturedTerm)> {
        let (Self::Index(index) | Self::Page(index)) = self else {
            return None;
        };
        match index.term {
            CapturedTerm::Superseded(binding) => {
                Some((index.capture, CapturedTerm::Binding(binding)))
            }
            CapturedTerm::SupersededPlace(place) => {
                Some((index.capture, CapturedTerm::Place(place)))
            }
            _ => None,
        }
    }

    /// The values the step captured.
    pub(crate) fn captured(self) -> impl Iterator<Item = CapturedValue> {
        match self {
            Self::Index(index) | Self::Entries(index) | Self::Page(index) => [Some(index), None],
            Self::Range(range) => [Some(range.start), Some(range.end)],
            _ => [None, None],
        }
        .into_iter()
        .flatten()
    }

    /// What this step selects, as its depth counts it.
    pub(super) const fn selects(self) -> Selected {
        match self {
            Self::Range(range) if range.all => Selected::SegmentsRun,
            Self::Entries(_) | Self::Range(_) | Self::Page(_) => Selected::Run,
            _ => Selected::Place,
        }
    }

    /// This step without its captured values: its kind [REF-1].
    const fn kind(self) -> Self {
        match self {
            Self::Index(_) => Self::Index(CapturedValue::unknown()),
            Self::Entries(_) => Self::Entries(CapturedValue::unknown()),
            Self::Page(_) => Self::Page(CapturedValue::unknown()),
            Self::Range(range) => Self::Range(CapturedRange {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all: range.all,
            }),
            Self::Descendant(_)
            | Self::Field(_)
            | Self::Deref
            | Self::Payload { .. }
            | Self::Part(_)
            | Self::Measure(_) => self,
        }
    }

    /// [ENT-2] only a terminal page step can name a page-reference
    /// formation's captured extent. Below it the path selects storage, so
    /// the page selector compares by the same rule as an ordinary index.
    fn proof_identity(self, terminal: bool) -> Self {
        match self {
            Self::Index(offset) => Self::Index(offset.goal_identity()),
            Self::Page(offset) if !terminal => Self::Page(offset.goal_identity()),
            Self::Range(range) => Self::Range(range.goal_identity()),
            other => other,
        }
    }

    /// Projected selector support of a current place [ENT-5]. A bound page's
    /// captured length does not depend on later values of its selector.
    pub(crate) fn projected_offset_support(&self) -> Option<CapturedPlaceId> {
        match self {
            Self::Index(CapturedValue {
                term: CapturedTerm::Place(place),
                ..
            }) => Some(*place),
            Self::Page(offset) if offset.is_current_spelling() => match offset.term {
                CapturedTerm::Place(place) => Some(place),
                _ => None,
            },
            _ => None,
        }
    }

    /// Bare-binding selector support; projected selectors use the method above.
    pub(crate) fn measure_offset_support(&self) -> Option<BindingId> {
        match self {
            Self::Index(offset) => offset.support(),
            Self::Page(offset) if offset.is_current_spelling() => offset.support(),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct DescendantTarget {
    pub(crate) loop_id: CheckedLoopId,
    pub(crate) holder: BindingId,
    pub(crate) ty: CheckedType,
    pub(crate) range: bool,
    pub(crate) readonly: bool,
    pub(crate) frozen_content: bool,
}

/// What one step pair establishes about the two places below it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StepSeparation {
    /// The two steps provably select two different storages, so the complete
    /// places do not overlap however their later steps read.
    Separate,
    /// The two steps select one storage, so the walk continues and a later
    /// step may still separate them.
    Same,
    /// The two steps may select one storage and no later step can separate
    /// them: either the pair is unseparated under two different frames, or
    /// one step is a region containing the other.
    Overlapping,
}

/// The three [OWN-7] separations that are proofs rather than syntax,
/// [WIN-2]'s conditional answers for an index or a range beside a window
/// part, and whether [WIN-2]'s fixed answers apply at all.
///
/// [OWN-7] decides two index steps "by the fixed [ENT-6] families under
/// [MSR-4]'s disposition", two range steps by four named non-strict
/// orderings and an index beside a range by three, so the relation cannot be
/// purely syntactic. This trait is the
/// one seam through which it reaches the entailment fragment; every
/// implementation answers from the fixed families and from nothing else, and
/// answering `false` to any of its questions is always sound because a pair no
/// admitted family discharges is overlapping. [WIN-2]'s fixed answers hold
/// only between places that read one `r.len`, so whether they apply is a
/// question every implementation answers for its own consumer rather than a
/// default this trait assumes.
///
/// The caller supplies the proof evidence available at the current program
/// point. Nothing in a resolved path can move under it: the captured index
/// and endpoint values are immutable mathematical values [OWN-7, REF-1], but
/// a proof relating those values is available only on edges it dominates.
pub(crate) trait SeparationOracle {
    /// Two index steps of one base whose offsets the fixed [ENT-6] families
    /// prove distinct.
    fn indices_distinct(&self, left: CapturedValue, right: CapturedValue) -> bool;

    /// Two range steps under containing paths that are identical step for
    /// step or differ only in index steps, proved disjoint by one of the four
    /// non-strict orderings `left.end <= right.start`,
    /// `right.end <= left.start`, `left.end <= left.start`, and
    /// `right.end <= right.start`; either empty-range ordering suffices
    /// because formation already proved start no greater than end [OWN-7].
    fn ranges_disjoint(&self, left: CapturedRange, right: CapturedRange) -> bool;

    /// [WIN-2]'s liveness: whether `i < r.len` is proved in the state the two
    /// places are compared in. Only a live `r[i]` is separated from `r.next`
    /// or `r.free`: an index at or past the length may name the append slot
    /// or a free one, and past the capacity of a `Ring` it wraps onto a
    /// filled one [WIN-1]. `window` is the resolved place the two steps hang
    /// below, which is the `r` the relation `r.len` is read of.
    ///
    /// Answering `false` is always sound. A subscript formed in the compared
    /// state discharged its [OP-4] obligation there, and a reference into a
    /// window stays valid only while that bound holds [OP-10], so both are
    /// live; a fact's place is live where the event's entry state derives the
    /// bound [ENT-5], and an index an effect row takes from another argument
    /// where the call's entry state derives it [EFF-5].
    fn index_is_live(&self, window: &ResolvedPlace, index: CapturedValue) -> bool;

    /// An index step and a range step under containing paths that are
    /// identical step for step or differ only in index steps, proved disjoint
    /// by one of the three orderings `index < range.start`,
    /// `range.end <= index` and `range.end <= range.start`: the index lies
    /// before the range, at or after its end, or the range is empty [OWN-7].
    fn index_outside_range(&self, index: CapturedValue, range: CapturedRange) -> bool;

    /// [WIN-2]'s row for a range of a window beside `r.next` or `r.free`:
    /// whether `range.end <= r.len`, or `range.end <= range.start`, is proved
    /// in the state the two places are compared in. `window` is as for
    /// [`Self::index_is_live`].
    fn range_within_length(&self, window: &ResolvedPlace, range: CapturedRange) -> bool;

    /// Whether both places are interpreted against one value of `r.len`.
    ///
    /// Every [WIN-2] part is defined relative to `r.len`, and a subscript is
    /// live only below it, so each fixed answer that separates a part from an
    /// index or from another part holds only when both steps read the same
    /// length. A consumer comparing places of one program state answers
    /// `true`. [PAR-1] compares two statements' places in the state before
    /// the first, where the second's subscript is live only after the
    /// statements before it have run; when one of those writes `r.len`, an
    /// index live only after an append is not distinct from the append slot,
    /// and the answer is `false`. Answering `false` is sound: the pair then
    /// overlaps. Answering `true` is sound only for places of one state.
    fn window_length_is_shared(&self, window: &ResolvedPlace) -> bool;
}

/// One resolved place [OWN-7]: its root and the ordered steps below it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ResolvedPlace {
    pub(crate) root: PlaceRoot,
    pub(crate) path: Vec<PlaceStep>,
    /// Other state roots compared as this root by SHARE-2, pairwise.
    pub(crate) atomic_aliases: Vec<BindingId>,
}

impl ResolvedPlace {
    pub(crate) fn roots_overlap(&self, other: &Self) -> bool {
        self.root == other.root
            || match other.root {
                PlaceRoot::Binding(binding) => self.atomic_aliases.contains(&binding),
                PlaceRoot::Constant(_) => false,
            }
            || match self.root {
                PlaceRoot::Binding(binding) => other.atomic_aliases.contains(&binding),
                PlaceRoot::Constant(_) => false,
            }
    }

    /// The same root and static path shape at an arbitrary loop header.
    ///
    /// A loop-carried rebinding may evaluate every written index and range
    /// endpoint again on each backedge [REF-1]. The source occurrence is not
    /// the runtime generation: retaining it would let a prior iteration's
    /// path consume the affine image formed by the current iteration at that
    /// same source node. Give every captured value the opaque identity of its
    /// loop, holder, position and endpoint instead, where a position is the
    /// root and the step kinds down to the value's step. The root and every
    /// non-captured step remain exact, so aliases still resolve to the real
    /// storage and never become a fresh local place. A reference which is not
    /// rebound across this loop never takes this conversion and keeps its
    /// original captures.
    pub(crate) fn loop_carried(
        &self,
        loop_id: CheckedLoopId,
        holder: BindingId,
        positions: &mut HeaderPositions,
    ) -> Result<Self, crate::SemanticCompilerFailure> {
        let mut carried = self.clone();
        let mut kinds = Vec::with_capacity(carried.path.len());
        for step in &mut carried.path {
            kinds.push(step.kind());
            let mut identity = |endpoint| {
                let position = positions.number(self.root, &kinds)?;
                let capture = CaptureId::loop_carried(loop_id, holder, position, endpoint);
                Ok::<_, crate::SemanticCompilerFailure>(CapturedValue::new(
                    capture,
                    CapturedTerm::Opaque,
                ))
            };
            match step {
                PlaceStep::Index(index)
                | PlaceStep::Entries(index)
                | PlaceStep::Page(index) => *index = identity(0)?,
                PlaceStep::Range(range) => {
                    range.start = identity(0)?;
                    range.end = identity(1)?;
                }
                PlaceStep::Deref
                | PlaceStep::Descendant(_)
                | PlaceStep::Field(_)
                | PlaceStep::Payload { .. }
                | PlaceStep::Part(_)
                | PlaceStep::Measure(_) => {}
            }
        }
        Ok(carried)
    }

    /// The same path once the storage `source` spells has been written.
    ///
    /// An index this path captured from `source` still holds the value it had
    /// when the path was formed [REF-1], but the spelling now names another
    /// value, and an index term is interned by that spelling
    /// [`CapturedValue::goal_identity`]. Such an index keeps its occurrence,
    /// which still names the value it read, and loses the spelling, so no fact
    /// about the new value reaches a term over this path. A range endpoint
    /// needs no conversion: its goal identity is already its formation
    /// capture.
    pub(crate) fn supersede_term(&mut self, source: CapturedTerm) {
        for step in &mut self.path {
            *step = step.superseding(None, source);
        }
    }

    /// Current-place selectors retained by these formed reference paths.
    pub(crate) fn spelled_indices(&self) -> impl Iterator<Item = (CaptureId, CapturedTerm)> + '_ {
        self.path.iter().filter_map(|step| step.spelled_index())
    }

    /// The [ENT-2] steps shared by term and Goal formation. Resolved storage
    /// paths retain their evaluation captures for effects and overlap.
    pub(crate) fn proof_steps(&self) -> impl Iterator<Item = PlaceStep> + '_ {
        self.path
            .iter()
            .enumerate()
            .map(|(position, step)| step.proof_identity(position + 1 == self.path.len()))
    }

    /// The identity this place carries as an [ENT-2] term.
    ///
    /// A term is interned by its path, so `rows[0_u64].len` written twice is
    /// one measure term only when the two paths are equal there. A written
    /// literal and an in-scope const are value-determined, so their
    /// occurrence carries no identity of its own and
    /// [`CapturedValue::goal_identity`] drops it for an index. A range keeps
    /// its formation captures: retained affine endpoint images are keyed by
    /// that occurrence, so canonicalizing its binding endpoints would erase
    /// the key and could collide across formations. A terminal page borrow
    /// likewise keeps its formation capture; a page step inside a longer
    /// path compares as an index. Direct terminal page selections arrive
    /// canonicalized by `CheckedRangeRoot::proof_place`.
    pub(crate) fn term_identity(mut self) -> Self {
        let length = self.path.len();
        for (position, step) in self.path.iter_mut().enumerate() {
            *step = step.proof_identity(position + 1 == length);
        }
        self
    }

    /// The whole storage of one binding, with no selection below the root.
    pub(crate) const fn binding(binding: BindingId) -> Self {
        Self {
            atomic_aliases: Vec::new(),
            root: PlaceRoot::Binding(binding),
            path: Vec::new(),
        }
    }

    /// One binding's storage with field selections below it, which is the
    /// shape a bare or projected place resolves to [REF-1].
    pub(crate) fn fields(binding: BindingId, fields: Vec<u32>) -> Self {
        Self {
            atomic_aliases: Vec::new(),
            root: PlaceRoot::Binding(binding),
            path: fields.into_iter().map(PlaceStep::Field).collect(),
        }
    }

    /// One binding's storage with an already-resolved step path below it.
    pub(crate) const fn from_path(binding: BindingId, path: Vec<PlaceStep>) -> Self {
        Self {
            atomic_aliases: Vec::new(),
            root: PlaceRoot::Binding(binding),
            path,
        }
    }

    /// One further [OP-4] subscript below this place, at the value its index
    /// expression captured [REF-1].
    pub(crate) fn push_subscript(&mut self, captured: CapturedValue) {
        self.path.push(PlaceStep::Index(captured));
    }

    /// The same place with field selections appended, for a caller that holds
    /// a plain field path.
    pub(crate) fn extend_fields(&mut self, fields: &[u32]) {
        self.path
            .extend(fields.iter().copied().map(PlaceStep::Field));
    }

    /// One resolved place with an optional initial Box-content step [TYPE-9]
    /// followed by field selections.
    pub(crate) fn spelled(root: PlaceRoot, deref: bool, fields: Vec<u32>) -> Self {
        let mut path = Vec::with_capacity(usize::from(deref) + fields.len());
        if deref {
            path.push(PlaceStep::Deref);
        }
        path.extend(fields.into_iter().map(PlaceStep::Field));
        Self {
            root,
            path,
            atomic_aliases: Vec::new(),
        }
    }

    /// Whether this place's path positively selects the same storage as, or a
    /// storage containing, `other`'s.
    ///
    /// This is positive target containment, used to preserve a captured
    /// target after a write below it. Invalidation instead asks the
    /// conservative question in [`Self::may_be_prefix_of`].
    pub(crate) fn contains(&self, other: &Self) -> bool {
        self.roots_overlap(other)
            && self.path.len() <= other.path.len()
            && self
                .path
                .iter()
                .zip(&other.path)
                .all(|(left, right)| steps_provably_same(*left, *right))
    }

    /// Whether the two paths positively select one storage. `offsets_current`
    /// says that no source of an index of `self` was written since that index
    /// read it, so an index of `other`, formed at this point, that reads the
    /// same source holds the same value.
    pub(crate) fn same_storage_while(&self, other: &Self, offsets_current: bool) -> bool {
        self.roots_overlap(other)
            && self.path.len() == other.path.len()
            && self.path.iter().zip(&other.path).all(|(left, right)| {
                steps_provably_same(*left, *right)
                    || offsets_current && steps_read_one_source(*left, *right)
            })
    }

    /// [REF-2]'s own question: whether this place is a *proper* prefix of
    /// `other`, which is what invalidates a reference whose path is `other`.
    /// Writing the storage at `other` or below it is a content write and
    /// invalidates nothing.
    #[cfg(test)]
    pub(crate) fn is_proper_prefix_of(&self, other: &Self) -> bool {
        self.path.len() < other.path.len() && self.contains(other)
    }

    /// Whether this place may select the same storage as a prefix of
    /// `other`, under [OWN-7]'s one overlap relation.
    ///
    /// Unlike [`Self::contains`], this is the conservative question used by
    /// [REF-2]: two indexed positions are one candidate prefix unless the
    /// supplied oracle proves them distinct. `include_equal` distinguishes a
    /// write, which preserves a reference to its exact target, from a move or
    /// release, which removes that target's value as well as its descendants.
    pub(crate) fn may_be_prefix_of(
        &self,
        oracle: &dyn SeparationOracle,
        other: &Self,
        include_equal: bool,
    ) -> bool {
        if self.has_descendant() || other.has_descendant() {
            if !places_overlap(oracle, self, other) {
                return false;
            }
            // A write at or below a captured target cannot remove that
            // target. This is positive target identity, not cover equality.
            if other.contains(self) {
                return include_equal && self.contains(other);
            }
            return true;
        }
        let depth_admitted = if include_equal {
            self.storage_depth() <= other.storage_depth()
        } else {
            self.storage_depth() < other.storage_depth()
        };
        depth_admitted && places_overlap(oracle, self, other)
    }

    /// How far below its root this path's storage lies, in half levels
    /// [`super::storage_depth`].
    fn storage_depth(&self) -> i32 {
        Self::depth_of(&self.path)
    }

    fn depth_of(path: &[PlaceStep]) -> i32 {
        let (depth, selected) = path
            .iter()
            .fold((0, Selected::Place), |(depth, selected), step| {
                let (more, selected) = selected.then(step.selects());
                (depth + more, selected)
            });
        depth + selected.at_end()
    }

    /// Where in `other`'s path the step one below this place is, a window
    /// that `other` may lie in [OP-10]: the step taken where `other` has come
    /// as deep as this place. A run takes a step and no level, so `other` may
    /// come there later than this place does. `None` where `other` comes
    /// there earlier or not at all; below a cover, whose steps have no level,
    /// the step at this path's length.
    pub(crate) fn step_below(&self, other: &Self) -> Option<usize> {
        let cover = |path: &[PlaceStep]| {
            path.iter()
                .any(|step| matches!(step, PlaceStep::Descendant(_)))
        };
        let depth = self.storage_depth();
        for at in self.path.len()..other.path.len() {
            let above = &other.path[..at];
            if cover(&self.path) || cover(above) {
                return Some(at);
            }
            match Self::depth_of(above).cmp(&depth) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => return Some(at),
                std::cmp::Ordering::Greater => return None,
            }
        }
        None
    }

    pub(crate) fn has_descendant(&self) -> bool {
        self.path
            .iter()
            .any(|step| matches!(step, PlaceStep::Descendant(_)))
    }

    /// Whether this path names one place at every evaluation that reads it
    /// [REF-1, ENT-2]: no `R.**` cover, and every captured selector is a
    /// formation's own evaluation rather than a loop-header target identity,
    /// which stands for a different selection in each iteration, or the
    /// unknown-offset marker every such offset shares. No [ENT-2] term spells
    /// a selection of entries, whose length is a term of the reference that
    /// holds it [SHARE-2], so a path through one describes no other term.
    pub(crate) fn is_exact_path(&self) -> bool {
        let identified = |value: &CapturedValue| {
            !matches!(
                value.capture,
                CaptureId::LoopHeader { .. } | CaptureId::Unknown
            )
        };
        self.path.iter().all(|step| match step {
            PlaceStep::Descendant(_) | PlaceStep::Entries(_) => false,
            PlaceStep::Index(index) | PlaceStep::Page(index) => {
                // ENT-2 admits projected offsets as terms without extending
                // its literal/const/binding selectors for exact aliases, and
                // a computed offset is neither.
                identified(index)
                    && !matches!(
                        index.term,
                        CapturedTerm::Place(_)
                            | CapturedTerm::SupersededPlace(_)
                            | CapturedTerm::Opaque
                    )
            }
            // No relation names the bounds of `s.all` [REF-4].
            PlaceStep::Range(range) => {
                !range.all && identified(&range.start) && identified(&range.end)
            }
            PlaceStep::Field(_)
            | PlaceStep::Deref
            | PlaceStep::Payload { .. }
            | PlaceStep::Part(_)
            | PlaceStep::Measure(_) => true,
        })
    }

    /// Exchange may tolerate equality, never possible proper ancestry.
    /// Positions in one fixed slot shape are equal or disjoint even when
    /// their index values are unknown, and so are two entries of one map,
    /// whichever key sets select them [SHARE-2]. Unknown targets need actual
    /// identity.
    pub(crate) fn exchange_safe(&self, oracle: &dyn SeparationOracle, other: &Self) -> bool {
        !places_overlap(oracle, self, other)
            || (self.roots_overlap(other)
                && self.path.len() == other.path.len()
                && self.path.iter().zip(&other.path).all(|(left, right)| {
                    matches!(
                        (left, right),
                        (PlaceStep::Index(_), PlaceStep::Index(_))
                            | (PlaceStep::Entries(_), PlaceStep::Entries(_))
                    ) || steps_provably_same(*left, *right)
                }))
    }

    /// The target of the possible-location cover, when this path is one.
    pub(crate) fn cover_target(&self) -> Option<DescendantTarget> {
        self.path.iter().find_map(|step| match step {
            PlaceStep::Descendant(target) => Some(*target),
            _ => None,
        })
    }

    /// The known prefix of the possible-location cover. Relative suffixes
    /// describe the selected target, not a narrower subtree anchor.
    pub(crate) fn cover_prefix(&self) -> &[PlaceStep] {
        let end = self
            .path
            .iter()
            .position(|step| matches!(step, PlaceStep::Descendant(_)))
            .unwrap_or(self.path.len());
        &self.path[..end]
    }
}

/// Whether two steps positively select one storage on every execution.
fn steps_provably_same(left: PlaceStep, right: PlaceStep) -> bool {
    match (left, right) {
        (PlaceStep::Descendant(left), PlaceStep::Descendant(right)) => left == right,
        (PlaceStep::Field(left), PlaceStep::Field(right)) => left == right,
        (PlaceStep::Deref, PlaceStep::Deref) => true,
        (
            PlaceStep::Payload {
                variant: left_variant,
                field: left_field,
            },
            PlaceStep::Payload {
                variant: right_variant,
                field: right_field,
            },
        ) => left_variant == right_variant && left_field == right_field,
        (PlaceStep::Index(left), PlaceStep::Index(right))
        | (PlaceStep::Entries(left), PlaceStep::Entries(right))
        | (PlaceStep::Page(left), PlaceStep::Page(right)) => left.provably_same(right),
        (PlaceStep::Range(left), PlaceStep::Range(right)) => {
            left.start.provably_same(right.start) && left.end.provably_same(right.end)
        }
        (PlaceStep::Part(left), PlaceStep::Part(right)) => left == right,
        (PlaceStep::Measure(left), PlaceStep::Measure(right)) => left == right,
        _ => false,
    }
}

/// Whether two index or page steps read one binding or tracked place, neither
/// of them superseded by a write of it.
fn steps_read_one_source(left: PlaceStep, right: PlaceStep) -> bool {
    match (left, right) {
        (PlaceStep::Index(left), PlaceStep::Index(right))
        | (PlaceStep::Page(left), PlaceStep::Page(right)) => {
            matches!(left.term, CapturedTerm::Binding(_) | CapturedTerm::Place(_))
                && left.term == right.term
        }
        _ => false,
    }
}

/// [WIN-2]'s fixed answers for two window parts of one window.
///
/// `next` is the slot at index `len`, `last` the slot at index `len - 1`,
/// `filled` the slots below `len` and `free` the slots from `len` up, and
/// every cell below follows from those four definitions: `filled` and `free`
/// do not overlap, `next` is contained in `free`, `last` is contained in
/// `filled`, and the two singletons sit one index apart.
pub(crate) const fn parts_overlap(left: WindowPart, right: WindowPart) -> bool {
    use WindowPart::{Filled, Free, Last, Next};
    matches!(
        (left, right),
        (Next, Next)
            | (Last, Last)
            | (Filled, Filled)
            | (Free, Free)
            | (Next, Free)
            | (Free, Next)
            | (Last, Filled)
            | (Filled, Last)
    )
}

/// The [OWN-7] and [WIN-2] answer for one step pair.
fn separation(
    oracle: &dyn SeparationOracle,
    window: &ResolvedPlace,
    left: PlaceStep,
    right: PlaceStep,
) -> StepSeparation {
    match (left, right) {
        (PlaceStep::Descendant(left), PlaceStep::Descendant(right)) if left == right => {
            StepSeparation::Same
        }
        // Two field selections of different fields select two storages.
        (PlaceStep::Field(left), PlaceStep::Field(right)) => {
            if left == right {
                StepSeparation::Same
            } else {
                StepSeparation::Separate
            }
        }
        (PlaceStep::Deref, PlaceStep::Deref) => StepSeparation::Same,
        // Two payload steps of one variant selecting different fields of that
        // payload separate; two payload steps naming different variants of
        // one enum select the same storage and therefore overlap.
        (
            PlaceStep::Payload {
                variant: left_variant,
                field: left_field,
            },
            PlaceStep::Payload {
                variant: right_variant,
                field: right_field,
            },
        ) => {
            if left_variant != right_variant {
                StepSeparation::Overlapping
            } else if left_field == right_field {
                StepSeparation::Same
            } else {
                StepSeparation::Separate
            }
        }
        // Two index steps of one base. Unproved distinctness is not overlap:
        // both bases are the same storage, so a later step still separates
        // the two places under either answer, which is why the walk goes on.
        (PlaceStep::Page(left), PlaceStep::Page(right)) => {
            if left.provably_same(right) {
                StepSeparation::Same
            } else if left.literals_distinct(right) || oracle.indices_distinct(left, right) {
                StepSeparation::Separate
            } else {
                StepSeparation::Overlapping
            }
        }
        (PlaceStep::Index(left), PlaceStep::Index(right)) => {
            if left.literals_distinct(right) || oracle.indices_distinct(left, right) {
                StepSeparation::Separate
            } else {
                StepSeparation::Same
            }
        }
        // Two selections of entries by key sets [SHARE-2]. Positions name
        // distinct entries within one formation only: two sets may hold one
        // key at different positions.
        (PlaceStep::Entries(left), PlaceStep::Entries(right)) => {
            if left.provably_same(right) {
                StepSeparation::Same
            } else {
                StepSeparation::Overlapping
            }
        }
        // The entry under one key beside the entries under a key set, which
        // may hold that key.
        (PlaceStep::Index(_), PlaceStep::Entries(_))
        | (PlaceStep::Entries(_), PlaceStep::Index(_)) => StepSeparation::Overlapping,
        // Two range steps. Every subsequent step is relative to its
        // containing range, so an unseparated pair of different frames stops
        // the walk: unequal subscripts below two different range steps never
        // establish separation by themselves.
        (PlaceStep::Range(left), PlaceStep::Range(right)) => {
            if left.literally_disjoint(right) || oracle.ranges_disjoint(left, right) {
                StepSeparation::Separate
            } else if left.start.provably_same(right.start) && left.end.provably_same(right.end) {
                StepSeparation::Same
            } else {
                StepSeparation::Overlapping
            }
        }
        // Two parts are separated by their definitions against one `r.len`,
        // and by nothing when the two places read different lengths.
        (PlaceStep::Part(left), PlaceStep::Part(right)) => {
            if left == right {
                StepSeparation::Same
            } else if parts_overlap(left, right) || !oracle.window_length_is_shared(window) {
                StepSeparation::Overlapping
            } else {
                StepSeparation::Separate
            }
        }
        // A live `r[i]`, one whose `i < r.len` is proved where the two places
        // are compared, never overlaps `r.next` or `r.free`; any other `r[i]`
        // overlaps both, and every `r[i]` overlaps `r.last` and `r.filled`,
        // because a row's `r.last` stands for every slot its callee's
        // successive `take_back` calls reach [WIN-2]. Liveness bounds the
        // index by the length the part is defined against only when both
        // read one length.
        (PlaceStep::Index(_), PlaceStep::Part(_)) | (PlaceStep::Part(_), PlaceStep::Index(_))
            if !oracle.window_length_is_shared(window) =>
        {
            StepSeparation::Overlapping
        }
        (PlaceStep::Index(index), PlaceStep::Part(part))
        | (PlaceStep::Part(part), PlaceStep::Index(index)) => {
            let separate = match part {
                WindowPart::Next | WindowPart::Free => oracle.index_is_live(window, index),
                WindowPart::Last | WindowPart::Filled => false,
            };
            if separate {
                StepSeparation::Separate
            } else {
                StepSeparation::Overlapping
            }
        }
        (PlaceStep::Page(_), PlaceStep::Part(part))
        | (PlaceStep::Part(part), PlaceStep::Page(_)) => {
            if matches!(part, WindowPart::Next | WindowPart::Free)
                && oracle.window_length_is_shared(window)
            {
                StepSeparation::Separate
            } else {
                StepSeparation::Overlapping
            }
        }
        // An index and a range of one base: separated when the index is
        // proved before the range or at or after its end, or the range
        // empty [OWN-7]. Unproved, the index may lie inside the range.
        (PlaceStep::Index(index), PlaceStep::Range(range))
        | (PlaceStep::Range(range), PlaceStep::Index(index)) => {
            if range.literally_excludes(index) || oracle.index_outside_range(index, range) {
                StepSeparation::Separate
            } else {
                StepSeparation::Overlapping
            }
        }
        // A range of a window proved to end at or below `r.len`, or proved
        // empty, never overlaps `r.next` or `r.free`; every range overlaps
        // `r.last` and `r.filled`, as every slot does [WIN-2]. The bound is
        // by the length the part is defined against only when both places
        // read one length.
        (PlaceStep::Range(_), PlaceStep::Part(_)) | (PlaceStep::Part(_), PlaceStep::Range(_))
            if !oracle.window_length_is_shared(window) =>
        {
            StepSeparation::Overlapping
        }
        (PlaceStep::Range(range), PlaceStep::Part(part))
        | (PlaceStep::Part(part), PlaceStep::Range(range)) => {
            let separate = match part {
                WindowPart::Next | WindowPart::Free => oracle.range_within_length(window, range),
                WindowPart::Last | WindowPart::Filled => false,
            };
            if separate {
                StepSeparation::Separate
            } else {
                StepSeparation::Overlapping
            }
        }
        // Each measure is a distinct descriptor word and overlaps no slot
        // [WIN-2, MSR-2]. A write of len does not write cap or head.
        (PlaceStep::Measure(left), PlaceStep::Measure(right)) => {
            if left.support_word() == right.support_word() {
                StepSeparation::Same
            } else {
                StepSeparation::Separate
            }
        }
        (
            PlaceStep::Measure(_),
            PlaceStep::Index(_)
            | PlaceStep::Entries(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_),
        )
        | (
            PlaceStep::Index(_)
            | PlaceStep::Entries(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_),
            PlaceStep::Measure(_),
        ) => StepSeparation::Separate,
        // Everything left is a pair no admitted family discharges, so the
        // pair is overlapping [OWN-7].
        _ => StepSeparation::Overlapping,
    }
}

/// [SHARE-2, MSR-2] whether one of two paths, which meet at `depth`, ends in
/// the length of the entries a key set selects and the other reaches an entry
/// of the same map, by one key or below a selection.
///
/// That length is the set's, held by the entries reference and stored in no
/// entry, so whichever subscript reaches the entry it is another storage. The
/// step pair alone cannot tell: two selections overlap, and only the step
/// below each says whether it names an entry or the length.
fn entries_length_beside_entry(left: &[PlaceStep], right: &[PlaceStep]) -> bool {
    let length = |path: &[PlaceStep]| {
        matches!(path, [PlaceStep::Entries(_), PlaceStep::Measure(_), ..])
    };
    let entry = |path: &[PlaceStep]| {
        matches!(
            path,
            [PlaceStep::Index(_), ..] | [PlaceStep::Entries(_), PlaceStep::Index(_), ..]
        )
    };
    (length(left) && entry(right)) || (entry(left) && length(right))
}

/// [OWN-7] over two complete resolved paths that share a root.
fn paths_overlap(
    oracle: &dyn SeparationOracle,
    place: &ResolvedPlace,
    left: &[PlaceStep],
    right: &[PlaceStep],
) -> bool {
    let (left_path, right_path) = (left, right);
    for (depth, (left, right)) in left.iter().zip(right).enumerate() {
        if entries_length_beside_entry(&left_path[depth..], &right_path[depth..]) {
            return false;
        }
        // The window a [WIN-2] answer is read of is the place the two steps
        // hang below, which is the common prefix walked so far.
        let window = ResolvedPlace {
            atomic_aliases: place.atomic_aliases.clone(),
            root: place.root,
            path: place.path[..depth].to_vec(),
        };
        match separation(oracle, &window, *left, *right) {
            StepSeparation::Separate => return false,
            StepSeparation::Overlapping => return true,
            StepSeparation::Same => {}
        }
    }
    // One path is a prefix of the other, which is exactly [OWN-7]'s overlap.
    true
}

/// [OWN-7]: whether two resolved places overlap, without a memo.
///
/// Two places rooted at different local variables, parameters or consts are
/// two storages, which is the first separation [OWN-7] admits; below a common
/// root the walk asks each step pair in turn.
pub(crate) fn places_overlap(
    oracle: &dyn SeparationOracle,
    left: &ResolvedPlace,
    right: &ResolvedPlace,
) -> bool {
    left.roots_overlap(right) && paths_overlap(oracle, left, &left.path, &right.path)
}

/// [EFF-5] whether two places overlap whatever values their index and range
/// positions take.
///
/// Compare declaration steps as [EFF-5] specifies before asking about
/// separation. Equal steps continue to the next pair, so identical paths
/// and prefixes overlap even when an actual range is empty. At the first
/// differing pair, only the fixed structural overlap answers of [OWN-7]
/// and [WIN-2] establish overlap at every position; a separation that depends
/// on position values selects the pair for the call-site comparison.
pub(crate) fn overlaps_at_every_position(left: &ResolvedPlace, right: &ResolvedPlace) -> bool {
    if !left.roots_overlap(right) {
        return false;
    }
    for (depth, (left_step, right_step)) in left.path.iter().zip(&right.path).enumerate() {
        // EFF-5 compares declaration spellings before actual OWN-7 proofs:
        // an empty range cannot separate a declared path from itself.
        if steps_provably_same(*left_step, *right_step) {
            continue;
        }
        if entries_length_beside_entry(&left.path[depth..], &right.path[depth..]) {
            return false;
        }
        let window = ResolvedPlace {
            atomic_aliases: left.atomic_aliases.clone(),
            root: left.root,
            path: left.path[..depth].to_vec(),
        };
        match separation(&EveryPositionSeparable, &window, *left_step, *right_step) {
            StepSeparation::Separate => return false,
            StepSeparation::Overlapping => return true,
            StepSeparation::Same => {}
        }
    }
    true
}

/// The oracle of [`overlaps_at_every_position`]: every question a position's
/// value could answer is answered by some values as separating.
///
/// It is not a proof oracle and grants no separation to any consumer that
/// judges one program state; it asks only whether an overlap depends on
/// position values at all.
struct EveryPositionSeparable;

impl SeparationOracle for EveryPositionSeparable {
    fn indices_distinct(&self, left: CapturedValue, right: CapturedValue) -> bool {
        !left.provably_same(right)
    }

    fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
        true
    }

    /// Some values of an index lie below `r.len` [WIN-2].
    fn index_is_live(&self, _window: &ResolvedPlace, _index: CapturedValue) -> bool {
        true
    }

    fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
        true
    }

    fn range_within_length(&self, _window: &ResolvedPlace, _range: CapturedRange) -> bool {
        true
    }

    /// The two places are one call's declared paths, both read at its entry
    /// [WIN-2].
    fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
        true
    }
}

/// The exact range pair that could separate two otherwise-overlapping paths.
///
/// This follows the ordinary [OWN-7] walk with no proof oracle. A candidate
/// exists only when the first unresolved divergence is two range frames; an
/// earlier syntactic separation needs no proof, while every other unresolved
/// divergence and every prefix overlap has no answer in the bounded range
/// family. Keeping this beside [`separation`] prevents a permission planner
/// from reimplementing the path relation with subtly different prefix or
/// nested-frame rules.
pub(crate) fn range_separation_candidate(
    left: &ResolvedPlace,
    right: &ResolvedPlace,
) -> Option<(CapturedRange, CapturedRange)> {
    if !left.roots_overlap(right) {
        return None;
    }
    let oracle = UnprovedSeparations;
    for (depth, (left_step, right_step)) in left.path.iter().zip(&right.path).enumerate() {
        let window = ResolvedPlace {
            atomic_aliases: left.atomic_aliases.clone(),
            root: left.root,
            path: left.path[..depth].to_vec(),
        };
        match separation(&oracle, &window, *left_step, *right_step) {
            StepSeparation::Separate => return None,
            StepSeparation::Same => {}
            StepSeparation::Overlapping => {
                return match (*left_step, *right_step) {
                    (PlaceStep::Range(left), PlaceStep::Range(right)) => Some((left, right)),
                    _ => None,
                };
            }
        }
    }
    None
}

/// The oracle of a consumer that holds no proof state [OWN-7].
///
/// Every proof answer is `false`, which is the relation's own default: a pair
/// no admitted family discharges overlaps. The bounds by `r.len` are the
/// exception: every index or range these consumers meet beside a window part
/// was formed in the compared state under its bound, or is named by a
/// reference valid only while that bound holds. A consumer that needs the
/// proved half records the pair for the entailment fragment instead of
/// guessing here.
///
/// Every consumer compares places of one program state: an [OP-12] target
/// against its callee's row, a live reference against a write at that
/// write's entry [REF-2], the planner's candidate search, and one counted
/// body's own accesses [PAR-2], where a write of an enclosing window's
/// `r.len` has already denied permission. [WIN-2]'s fixed answers therefore
/// apply. A consumer comparing two states supplies its own oracle, as
/// [PAR-1] does, and so does [EFF-5]'s pairwise comparison, the one consumer
/// whose index may come from an effect row.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct UnprovedSeparations;

impl SeparationOracle for UnprovedSeparations {
    fn indices_distinct(&self, _left: CapturedValue, _right: CapturedValue) -> bool {
        false
    }

    fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
        false
    }

    /// Every index these consumers meet beside a window part is live in the
    /// compared state [WIN-2]. A part is named only by an effect row, so the
    /// index is the other place's: an [OP-12] target and a counted body's
    /// access are subscripts formed in that state, which discharged [OP-4]
    /// there, and a reference target is valid only while the bound it was
    /// formed under holds [OP-10, REF-2].
    fn index_is_live(&self, _window: &ResolvedPlace, _index: CapturedValue) -> bool {
        true
    }

    fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
        false
    }

    /// Every range these consumers meet beside a window part lies within the
    /// length of the compared state, as every such index is live there: a
    /// range formed in that state discharged its [REF-4] bound
    /// `hi <= r.len` there, and a range reference stays valid only while
    /// that bound holds [REF-2].
    fn range_within_length(&self, _window: &ResolvedPlace, _range: CapturedRange) -> bool {
        true
    }

    /// Every consumer of this oracle compares places of one state.
    fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
        true
    }
}

/// [EFF-5] one declared `epsuffix*` as resolved-path steps, with each
/// index and range position substituted by its own argument's value.
///
/// A signature never contains an index expression: an index position
/// names a value parameter of the same callable [EFF-1], and [EFF-5]
/// substitutes that parameter's actual at the call, evaluated once.
/// `offsets` carries the value each such parameter's argument holds. A
/// position whose argument is no value a place relation can name stays
/// the unknown offset, which no admitted family separates and which
/// therefore reaches every element of the indexed base. That is the
/// conservative direction for a kill.
pub(crate) fn substituted_steps(
    steps: &[super::model::CheckedEffectStep],
    offsets: &HashMap<crate::DeclarationId, CapturedValue>,
) -> Vec<PlaceStep> {
    use super::model::CheckedEffectStep as Step;
    let offset = |declaration: &crate::DeclarationId| {
        offsets
            .get(declaration)
            .copied()
            .unwrap_or_else(CapturedValue::unknown)
    };
    steps
        .iter()
        .map(|step| match step {
            Step::Field(field) => PlaceStep::Field(*field),
            Step::Deref => PlaceStep::Deref,
            Step::Payload { variant, field } => PlaceStep::Payload {
                variant: *variant,
                field: *field,
            },
            Step::Index(declaration) => PlaceStep::Index(offset(declaration)),
            Step::Page(declaration) => PlaceStep::Page(offset(declaration)),
            Step::Range { start, end } => PlaceStep::Range(CapturedRange {
                start: offset(start),
                end: offset(end),
                all: false,
            }),
            Step::Part(part) => PlaceStep::Part(*part),
            Step::Measure(measure) => PlaceStep::Measure(*measure),
        })
        .collect()
}

/// What one binding names when it is a reference variable [REF-1].
///
/// Origins are already resolved storage paths, including immutable incoming
/// parameter anchors. They are not edges to another reference holder's summary.
#[derive(Clone, Debug, Default)]
pub(crate) struct BindingSummary {
    pub(crate) ty: Option<CheckedType>,
    /// Diagnostic selectors need the range kind whose type is its element.
    /// No proof or acceptance judgment reads this presentation flag.
    pub(crate) range: bool,
    /// Diagnostic spelling omits an indexed atomic binder's own selector.
    pub(crate) indexed_atomic: bool,
    /// Every target established for this holder during the final structural
    /// walk. This function-wide inventory is not its target at a particular use.
    pub(crate) reference_paths: Vec<ResolvedPlace>,
    /// The key sets this holder depends on [SHARE-2], gathered as its targets
    /// are.
    pub(crate) reference_key_sets: Vec<ResolvedPlace>,
    /// References have no storage of their own. Keep their kind even when an
    /// incomplete summary supplies no target, so resolution fails closed.
    pub(crate) reference: bool,
    pub(crate) reference_unknown: bool,
}

/// How one expression names caller storage [REF-1, REF-4]: the written root
/// and steps a consumer resolves through its own place map, the steps each
/// resolved member takes below that, and the form that names them.
///
/// The entailment flow, the permission judgments and the place map read this
/// one classification instead of each matching expression shapes, and it
/// lists every expression form, so a new form is classified here before any
/// consumer can miss it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NamedPlace {
    pub(crate) root: PlaceRoot,
    pub(crate) steps: Vec<PlaceStep>,
    /// Appended to each resolved member: a range formation's own step, or a
    /// range element's index and path below its range reference.
    pub(crate) suffix: Vec<PlaceStep>,
    pub(crate) form: NamingForm,
}

/// Which written form names a [`NamedPlace`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NamingForm {
    /// A binding named whole: a reference names its referent, any other
    /// binding its own storage.
    Binding(BindingId),
    /// `r^`, a field projection or a take of `Box` content or an enum
    /// payload, reading the storage it names.
    Read,
    /// A `borrow_expr` written at the expression, a range element's included
    /// [REF-1].
    Borrow,
    /// A range formed at the expression [REF-4].
    Range,
}

impl NamedPlace {
    /// Each resolved member with the suffix below it. An unresolved written
    /// place is kept as written when `keep_unresolved` asks for it: an
    /// overlap treats that unknown target conservatively, where an empty
    /// candidate set would lose it.
    pub(crate) fn resolve(&self, places: &PlaceMap, keep_unresolved: bool) -> Vec<ResolvedPlace> {
        let mut resolved = places.resolve(self.root, &self.steps);
        if resolved.is_empty() && keep_unresolved {
            resolved.push(ResolvedPlace {
                atomic_aliases: Vec::new(),
                root: self.root,
                path: self.steps.clone(),
            });
        }
        for place in &mut resolved {
            place.path.extend(self.suffix.iter().cloned());
        }
        resolved
    }
}

/// The caller storage `expression` names, or `None` for a form that names
/// none.
pub(crate) fn named_place(expression: &CheckedExpression) -> Option<NamedPlace> {
    let named = |root, steps, suffix, form| {
        Some(NamedPlace {
            root,
            steps,
            suffix,
            form,
        })
    };
    match expression {
        CheckedExpression::Binding { binding, .. } => named(
            PlaceRoot::Binding(*binding),
            Vec::new(),
            Vec::new(),
            NamingForm::Binding(*binding),
        ),
        CheckedExpression::DerefAddressed { binding, .. }
        | CheckedExpression::BoxTake { binding, .. } => named(
            PlaceRoot::Binding(*binding),
            Vec::new(),
            Vec::new(),
            NamingForm::Read,
        ),
        CheckedExpression::Project {
            binding, fields, ..
        } => named(
            PlaceRoot::Binding(*binding),
            fields.iter().copied().map(PlaceStep::Field).collect(),
            Vec::new(),
            NamingForm::Read,
        ),
        CheckedExpression::BorrowAddressed { root, .. } => {
            named(root.root, root.place_path(), Vec::new(), NamingForm::Borrow)
        }
        // [REF-4] a segment borrow names the `Segments` place extended by
        // the segment's index, or by a range over every element.
        CheckedExpression::BorrowSegment { root, segment, .. } => {
            let (root, steps) = root.place();
            named(root, steps, vec![segment.place_step()], NamingForm::Range)
        }
        CheckedExpression::BorrowRangeIndex { place, .. } => named(
            PlaceRoot::Binding(place.root.binding),
            Vec::new(),
            place.place_path(),
            NamingForm::Borrow,
        ),
        CheckedExpression::RangeOf {
            source, captured, ..
        } => {
            let (root, steps) = source.place();
            named(
                root,
                steps,
                vec![PlaceStep::Range(*captured)],
                NamingForm::Range,
            )
        }
        CheckedExpression::Constant(_)
        | CheckedExpression::NamedConstant { .. }
        | CheckedExpression::UserCall { .. }
        | CheckedExpression::IntegerOperation { .. }
        | CheckedExpression::FloatOperation { .. }
        | CheckedExpression::NumericConversion { .. }
        | CheckedExpression::Reinterpret { .. }
        | CheckedExpression::BooleanOperation { .. }
        | CheckedExpression::ValueEquality { .. }
        | CheckedExpression::ArrayMeasure { .. }
        | CheckedExpression::ArrayIndex { .. }
        | CheckedExpression::BufferMeasure { .. }
        | CheckedExpression::RangeMeasure { .. }
        | CheckedExpression::RangeElementMeasure { .. }
        | CheckedExpression::RangeIndex { .. }
        | CheckedExpression::ContainerMeasure { .. }
        | CheckedExpression::ReadStorage { .. }
        | CheckedExpression::BufferIndex { .. }
        | CheckedExpression::BoxDeref { .. }
        | CheckedExpression::ConstructStruct { .. }
        | CheckedExpression::ConstructEnum { .. }
        | CheckedExpression::ProjectValue { .. } => None,
    }
}

/// Dense per-binding types and the structural checker's resolved origins.
#[derive(Debug, Default)]
pub(crate) struct PlaceMap {
    bindings: Vec<BindingSummary>,
}

impl PlaceMap {
    pub(crate) fn for_function(function: &CheckedFunction) -> Self {
        Self::for_function_observing(function, |_, _| {})
    }

    /// Collect a consumer's source inventory alongside the existing binding
    /// inventory. The second argument names the enclosing value initializer,
    /// whose `give` statements transfer to that binding.
    pub(crate) fn for_function_observing(
        function: &CheckedFunction,
        mut observe: impl FnMut(&CheckedStatement, Option<BindingId>),
    ) -> Self {
        let mut map = Self::default();
        for parameter in &function.parameters {
            let summary = map.summary_mut(parameter.binding);
            summary.ty = Some(parameter.ty);
            summary.range = parameter.mode.is_range();
            if parameter.mode.is_reference() {
                summary.reference = true;
                summary.reference_paths = vec![ResolvedPlace::binding(parameter.binding)];
            }
        }
        map.bindings.resize_with(
            map.bindings.len().max(function.reference_origins.len()),
            BindingSummary::default,
        );
        for (summary, paths) in map.bindings.iter_mut().zip(&function.reference_origins) {
            if !paths.is_empty() {
                summary.reference = true;
                summary.reference_paths = paths.list(Listing::HandOver);
            }
        }
        for (binding, key_sets) in function.reference_key_sets.iter().enumerate() {
            if let Some(summary) = map.bindings.get_mut(binding) {
                summary.reference_key_sets = key_sets.list(Listing::HandOver);
            }
        }
        map.collect_block_bindings(
            function.body.as_deref().unwrap_or_default(),
            None,
            &mut observe,
        );
        for summary in &mut map.bindings {
            summary.reference_unknown = summary.reference && summary.reference_paths.is_empty();
        }
        map
    }

    /// [OWN-7]: whether the two resolved places overlap.
    pub(crate) fn overlaps(
        &self,
        oracle: &dyn SeparationOracle,
        left: &ResolvedPlace,
        right: &ResolvedPlace,
    ) -> bool {
        if !left.roots_overlap(right) {
            return false;
        }
        places_overlap(oracle, left, right)
    }

    fn summary_mut(&mut self, binding: BindingId) -> &mut BindingSummary {
        let index = binding.0 as usize;
        if self.bindings.len() <= index {
            self.bindings.resize(index + 1, BindingSummary::default());
        }
        &mut self.bindings[index]
    }

    pub(crate) fn summary(&self, binding: BindingId) -> Option<&BindingSummary> {
        self.bindings.get(binding.0 as usize)
    }

    pub(crate) fn is_reference(&self, binding: BindingId) -> bool {
        self.summary(binding).is_some_and(|summary| {
            summary.reference || summary.reference_unknown || !summary.reference_paths.is_empty()
        })
    }

    /// The binding a use of a reference variable reads besides the path it
    /// names: the variable holds what its formation captured, the range
    /// endpoints and index values among them, and the `let` that forms it
    /// or a `set` that rebinds it writes it [REF-1, PAR-1].
    ///
    /// A reference parameter that is never rebound names exactly the place
    /// its own binding stands for, so it has no separate holder, and neither
    /// has an owned binding. A rebound parameter's binding is both its holder
    /// and the entry place it names, so reading it overlaps every access
    /// through the parameter, which denies more than PAR-1 asks. A reference
    /// whose inventory is unknown is read as well, failing closed.
    pub(crate) fn reference_holder(&self, binding: BindingId) -> Option<ResolvedPlace> {
        let summary = self.summary(binding)?;
        let holder = ResolvedPlace::binding(binding);
        (summary.reference && summary.reference_paths.as_slice() != std::slice::from_ref(&holder))
            .then_some(holder)
    }

    /// The key sets the reference variable `binding` depends on [SHARE-2],
    /// which every statement that names it reads [PAR-1]; none for a binding
    /// that is no reference. An incoming reference has none this function can
    /// name: its caller compares them with the call's effects [EFF-5].
    pub(crate) fn reference_key_sets(&self, binding: BindingId) -> &[ResolvedPlace] {
        self.summary(binding)
            .map_or(&[], |summary| &summary.reference_key_sets)
    }

    /// Resolves a written holder and suffix through its complete origin inventory.
    ///
    /// Stored paths are already resolved. Looking their roots up again would
    /// reinterpret an incoming parameter's entry storage through the same
    /// parameter's later rebindings. The structural walk owns reference flow;
    /// neither recursive expansion nor another origin fixed point belongs here.
    pub(crate) fn resolve(&self, root: PlaceRoot, steps: &[PlaceStep]) -> Vec<ResolvedPlace> {
        let mut resolved = match root {
            PlaceRoot::Constant(_) => vec![ResolvedPlace {
                atomic_aliases: Vec::new(),
                root,
                path: Vec::new(),
            }],
            PlaceRoot::Binding(binding) => match self.summary(binding) {
                Some(summary) if summary.reference_unknown => Vec::new(),
                Some(summary) if summary.reference || !summary.reference_paths.is_empty() => {
                    summary.reference_paths.clone()
                }
                _ => vec![ResolvedPlace::binding(binding)],
            },
        };
        for place in &mut resolved {
            place.path.extend_from_slice(steps);
        }
        resolved
    }

    /// Collects types and reference kinds only. Origin paths come from the
    /// final structural traversal, including every payload and delivery edge.
    fn collect_block_bindings(
        &mut self,
        statements: &[CheckedStatement],
        receiver: Option<BindingId>,
        observe: &mut impl FnMut(&CheckedStatement, Option<BindingId>),
    ) {
        for statement in statements {
            observe(statement, receiver);
            match statement {
                CheckedStatement::Let { binding, value, .. } => {
                    let range = match named_place(value).map(|named| named.form) {
                        Some(NamingForm::Range) => true,
                        Some(NamingForm::Binding(named)) => self.summary(named)
                            .is_some_and(|summary| summary.range),
                        _ => false,
                    };
                    let names_reference = match named_place(value).map(|named| named.form) {
                        Some(NamingForm::Borrow | NamingForm::Range) => true,
                        Some(NamingForm::Binding(named)) => self.is_reference(named),
                        Some(NamingForm::Read) | None => false,
                    };
                    let summary = self.summary_mut(*binding);
                    summary.ty = Some(value.ty());
                    summary.range = range;
                    summary.reference |= names_reference;
                }
                CheckedStatement::DestructuringLet { bindings, .. } => {
                    for (binding, ty, _) in bindings {
                        self.summary_mut(*binding).ty = Some(*ty);
                    }
                }
                CheckedStatement::PropagateLet {
                    binding, ok_type, ..
                } => {
                    self.summary_mut(*binding).ty = Some(*ok_type);
                }
                CheckedStatement::ValueMatchLet {
                    binding,
                    result_type,
                    result_mode,
                    arms,
                    ..
                } => {
                    let summary = self.summary_mut(*binding);
                    summary.ty = Some(*result_type);
                    summary.range = result_mode.is_range();
                    summary.reference |= result_mode.is_reference();
                    self.collect_arm_bindings(arms, Some(*binding), observe);
                }
                CheckedStatement::Match { arms, .. } => {
                    self.collect_arm_bindings(arms, receiver, observe);
                }
                CheckedStatement::Loop { body, .. } => {
                    self.collect_block_bindings(body, receiver, observe)
                }
                CheckedStatement::CountedRange { binder, body, .. } => {
                    self.summary_mut(*binder).ty = Some(CheckedType::Integer(IntegerType::U64));
                    self.collect_block_bindings(body, receiver, observe);
                }
                // [SHARE-2] the binding is a reference anchored at the
                // object's state, as a reference parameter is at itself.
                CheckedStatement::Atomic { targets, body, .. } => {
                    for target in targets {
                        let binding = &target.binding;
                        let state = &target.referent;

                        let summary = self.summary_mut(*binding);
                        summary.ty = Some(*state);
                        summary.reference = true;
                        summary.indexed_atomic = matches!(
                            target.kind,
                            super::model::CheckedTargetKind::MapEntry(_)
                                | super::model::CheckedTargetKind::MapSet(_)
                        );
                        if summary.reference_paths.is_empty() {
                            summary.reference_paths = vec![ResolvedPlace::binding(*binding)];
                        }
                    }
                    self.collect_block_bindings(body, receiver, observe);
                }
                _ => {}
            }
        }
    }

    fn collect_arm_bindings(
        &mut self,
        arms: &[CheckedMatchArm],
        receiver: Option<BindingId>,
        observe: &mut impl FnMut(&CheckedStatement, Option<BindingId>),
    ) {
        for arm in arms {
            for binder in &arm.binders {
                let summary = self.summary_mut(binder.binding);
                summary.ty = Some(binder.ty);
                summary.range = binder.mode.is_range();
                summary.reference |= binder.mode.is_reference();
            }
            self.collect_block_bindings(&arm.body, receiver, observe);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CaptureId, CapturedRange, CapturedTerm, CapturedValue, DescendantTarget, HeaderPositions,
        PlaceMap, PlaceRoot, PlaceStep, ResolvedPlace, SeparationOracle, UnprovedSeparations,
        WindowPart, overlaps_at_every_position, places_overlap,
    };
    use crate::semantic::model::{BindingId, CheckedLoopId, CheckedMeasure, CheckedType};
    use crate::syntax::NodeId;

    #[test]
    fn diagnostic_source_does_not_change_capture_identity() {
        use std::hash::{Hash, Hasher};

        let first = crate::syntax::NodeId::from_index(1).unwrap();
        let second = crate::syntax::NodeId::from_index(2).unwrap();
        for original in [
            CapturedValue::unknown(),
            literal(7, 3),
            binding(8, 4),
            opaque(9),
        ] {
            let left = original.with_source(first);
            let right = original.with_source(second);
            assert_eq!(original, left);
            assert_eq!(left, right);
            assert_eq!(left.cmp(&right), std::cmp::Ordering::Equal);
            assert_eq!(left.provably_same(right), original.provably_same(original));
            let hash = |value: CapturedValue| {
                let mut hasher = std::collections::hash_map::DefaultHasher::new();
                value.hash(&mut hasher);
                hasher.finish()
            };
            assert_eq!(hash(original), hash(left));
            assert_eq!(hash(left), hash(right));
            assert_eq!(format!("{original:?}"), format!("{left:?}"));
            assert_eq!(left.goal_identity(), right.goal_identity());
            assert_eq!(original.goal_identity(), left.goal_identity());
            assert_eq!(left.goal_identity().source, Some(first));
            assert_eq!(right.goal_identity().source, Some(second));
        }
    }

    fn literal(capture: u32, value: u64) -> CapturedValue {
        CapturedValue::new(CaptureId::source(capture), CapturedTerm::Literal(value))
    }

    fn opaque(capture: u32) -> CapturedValue {
        CapturedValue::new(CaptureId::source(capture), CapturedTerm::Opaque)
    }

    fn binding(capture: u32, binding: u32) -> CapturedValue {
        CapturedValue::new(
            CaptureId::source(capture),
            CapturedTerm::Binding(BindingId(binding)),
        )
    }

    fn place(binding: u32, path: &[PlaceStep]) -> ResolvedPlace {
        ResolvedPlace {
            atomic_aliases: Vec::new(),
            root: PlaceRoot::Binding(BindingId(binding)),
            path: path.to_vec(),
        }
    }

    /// [REF-4, OP-10] a page index names the length its formation read only
    /// through its own source occurrence: two formations name two lengths, and
    /// a loop-carried, value-determined or unknown index names none, so a page
    /// reference through one keeps the unconditional invalidation at a call.
    #[test]
    fn a_page_index_names_its_formation_length_only_by_source_occurrence() {
        let first = literal(4, 0)
            .page_extent()
            .expect("a source occurrence names one formation");
        let second = literal(5, 0)
            .page_extent()
            .expect("a source occurrence names one formation");
        assert_eq!(first.capture, CaptureId::PageExtent(4));
        assert_ne!(first, second);
        assert_eq!(binding(4, 1).page_extent(), Some(first));
        assert_eq!(CapturedValue::unknown().page_extent(), None);
        assert_eq!(literal(4, 0).goal_identity().page_extent(), None);
        let carried = place(7, &[PlaceStep::Page(literal(14, 0))])
            .loop_carried(
                CheckedLoopId(3),
                BindingId(9),
                &mut HeaderPositions::default(),
            )
            .expect("small carried page identity");
        let Some(PlaceStep::Page(page)) = carried.path.first() else {
            panic!("a carried page keeps its page step: {:?}", carried.path);
        };
        assert_eq!(page.page_extent(), None);
    }

    #[test]
    fn a_loop_carried_path_is_still_of_every_segment() {
        let all = PlaceStep::Range(CapturedRange {
            start: CapturedValue::unknown(),
            end: CapturedValue::unknown(),
            all: true,
        });
        let element = place(7, &[all, PlaceStep::Index(literal(11, 0))]);
        let carried = element
            .loop_carried(
                CheckedLoopId(3),
                BindingId(9),
                &mut HeaderPositions::default(),
            )
            .expect("small carried identity");
        assert_ne!(carried, element, "the header names its own values");
        assert_eq!(carried.storage_depth(), element.storage_depth());
        assert_eq!(element.path[0].kind(), all);
    }

    #[test]
    fn loop_carried_paths_keep_shape_but_not_source_capture_generation() {
        let original = place(
            7,
            &[
                PlaceStep::Field(2),
                PlaceStep::Index(literal(11, 0)),
                PlaceStep::Range(CapturedRange {
                    start: binding(12, 4),
                    end: opaque(13),
                    all: false,
                }),
            ],
        );
        let mut positions = HeaderPositions::default();
        let carried = original
            .loop_carried(CheckedLoopId(3), BindingId(9), &mut positions)
            .expect("small carried identity");
        let repeated = original
            .loop_carried(CheckedLoopId(3), BindingId(9), &mut positions)
            .expect("the same header identity is deterministic");
        let other_holder = original
            .loop_carried(CheckedLoopId(3), BindingId(10), &mut positions)
            .expect("small carried identity");

        assert_eq!(carried, repeated);
        assert_ne!(carried, other_holder);
        assert_eq!(carried.root, original.root);
        assert!(matches!(carried.path[0], PlaceStep::Field(2)));
        let PlaceStep::Index(carried_index) = carried.path[1] else {
            panic!("the index step must remain an index");
        };
        let PlaceStep::Index(original_index) = original.path[1] else {
            panic!("the source step must be an index");
        };
        assert_eq!(carried_index.term, CapturedTerm::Opaque);
        assert!(!carried_index.provably_same(original_index));
        let PlaceStep::Range(carried_range) = carried.path[2] else {
            panic!("the range step must remain a range");
        };
        assert_eq!(carried_range.start.term, CapturedTerm::Opaque);
        assert_eq!(carried_range.end.term, CapturedTerm::Opaque);
        assert_ne!(carried_range.start.capture, carried_range.end.capture);
    }

    /// [REF-1] a header identity stands for one loop, holder, root, sequence
    /// of step kinds down to the value's step, and endpoint, and for nothing
    /// else: what the formation captured and which other paths the header
    /// describes do not enter it.
    #[test]
    fn header_identities_are_keyed_by_loop_holder_root_step_kinds_and_endpoint() {
        let mut positions = HeaderPositions::default();
        let mut carry = |loop_id: u32, holder: u32, path: &ResolvedPlace| {
            path.loop_carried(CheckedLoopId(loop_id), BindingId(holder), &mut positions)
                .expect("few positions")
        };
        let index = |path: &ResolvedPlace, at: usize| match path.path[at] {
            PlaceStep::Index(index) | PlaceStep::Page(index) => index.capture,
            step => panic!("step {at} holds no index: {step:?}"),
        };
        let below = |step: PlaceStep, capture: u32, last: u32| {
            place(
                7,
                &[step, PlaceStep::Index(literal(capture, 1)), PlaceStep::Field(last)],
            )
        };
        let first = carry(3, 9, &below(PlaceStep::Field(2), 11, 0));
        // Another candidate of the same root: another capture and another
        // field below it.
        let second = carry(3, 9, &below(PlaceStep::Field(2), 12, 1));
        assert_eq!(index(&first, 1), index(&second, 1));
        assert_eq!(carry(3, 9, &first), first);

        let mut other_root = below(PlaceStep::Field(2), 11, 0);
        other_root.root = PlaceRoot::Binding(BindingId(8));
        let page = place(7, &[PlaceStep::Field(2), PlaceStep::Page(literal(11, 1))]);
        let deeper = place(
            7,
            &[
                PlaceStep::Field(2),
                PlaceStep::Index(literal(11, 1)),
                PlaceStep::Index(literal(12, 1)),
            ],
        );
        for (other, at) in [
            (carry(4, 9, &first), 1),
            (carry(3, 10, &first), 1),
            (carry(3, 9, &other_root), 1),
            (carry(3, 9, &below(PlaceStep::Field(3), 11, 0)), 1),
            (carry(3, 9, &below(PlaceStep::Deref, 11, 0)), 1),
            (carry(3, 9, &page), 1),
            (carry(3, 9, &deeper), 2),
        ] {
            assert_ne!(index(&first, 1), index(&other, at), "{other:?}");
        }

        let range = place(
            7,
            &[PlaceStep::Range(CapturedRange {
                start: literal(12, 0),
                end: literal(13, 0),
                all: false,
            })],
        );
        let PlaceStep::Range(range) = carry(3, 9, &range).path[0] else {
            panic!("a carried range keeps its range step");
        };
        assert_ne!(range.start.capture, range.end.capture);
    }

    /// [ENT-2] a path is exact only where each evaluation reading it names
    /// one place: a formation's own captures qualify, while a loop-header
    /// target identity, the shared unknown-offset marker and an `R.**` cover
    /// each stand for more than one place.
    #[test]
    fn an_exact_path_has_no_cover_and_only_formation_captures() {
        let formed = place(
            7,
            &[
                PlaceStep::Payload {
                    variant: 1,
                    field: 0,
                },
                PlaceStep::Deref,
                PlaceStep::Index(binding(11, 4)),
                PlaceStep::Range(CapturedRange {
                    start: literal(12, 0),
                    end: opaque(13),
                    all: false,
                }),
            ],
        );
        assert!(formed.is_exact_path());
        let mut superseded = formed.clone();
        superseded.supersede_term(CapturedTerm::Binding(BindingId(4)));
        assert!(superseded.is_exact_path());

        let carried = formed
            .loop_carried(
                CheckedLoopId(3),
                BindingId(9),
                &mut HeaderPositions::default(),
            )
            .expect("small carried identity");
        assert!(!carried.is_exact_path());
        assert!(!place(7, &[PlaceStep::Index(CapturedValue::unknown())]).is_exact_path());
        let unknown_end = place(
            7,
            &[PlaceStep::Range(CapturedRange {
                start: literal(12, 0),
                end: CapturedValue::unknown(),
                all: false,
            })],
        );
        assert!(!unknown_end.is_exact_path());
        let page = place(7, &[PlaceStep::Page(literal(14, 0))]);
        assert!(page.is_exact_path());
        assert!(!place(7, &[PlaceStep::Page(CapturedValue::unknown())]).is_exact_path());
        assert!(
            !page
                .loop_carried(
                    CheckedLoopId(3),
                    BindingId(9),
                    &mut HeaderPositions::default(),
                )
                .expect("small carried page identity")
                .is_exact_path()
        );
        let cover = place(
            7,
            &[PlaceStep::Descendant(DescendantTarget {
                loop_id: CheckedLoopId(3),
                holder: BindingId(9),
                ty: CheckedType::Unit,
                range: false,
                readonly: false,
                frozen_content: false,
            })],
        );
        assert!(!cover.is_exact_path());
    }

    /// Payload construction is covered through checked source by
    /// tests::references::nested_reference_payload_origins_keep_all_roots_and_suffixes.
    /// Missing or explicitly incomplete origins still fail closed here.
    #[test]
    fn unresolved_reference_summary_does_not_publish_a_partial_origin_set() {
        let mut map = PlaceMap::default();
        let binding = BindingId(0);
        map.summary_mut(binding).reference = true;
        assert!(map.resolve(PlaceRoot::Binding(binding), &[]).is_empty());

        let summary = map.summary_mut(binding);
        summary.reference_paths = vec![place(9, &[PlaceStep::Field(2)])];
        summary.reference_unknown = true;
        assert!(map.resolve(PlaceRoot::Binding(binding), &[]).is_empty());
    }

    /// An oracle that discharges exactly the separations a test names, so a
    /// test can distinguish "the relation asked the fragment" from "the
    /// relation decided it by syntax".
    struct Proves {
        indices: bool,
        ranges: bool,
        live: bool,
        index_outside: bool,
        range_within: bool,
        /// Whether the two places read one `r.len`, which is a question of
        /// state rather than proof: `true` for places of one state.
        one_length: bool,
    }

    impl SeparationOracle for Proves {
        fn indices_distinct(&self, _left: CapturedValue, _right: CapturedValue) -> bool {
            self.indices
        }

        fn ranges_disjoint(&self, _left: CapturedRange, _right: CapturedRange) -> bool {
            self.ranges
        }

        fn index_is_live(&self, _window: &ResolvedPlace, _index: CapturedValue) -> bool {
            self.live
        }

        fn index_outside_range(&self, _index: CapturedValue, _range: CapturedRange) -> bool {
            self.index_outside
        }

        fn range_within_length(&self, _window: &ResolvedPlace, _range: CapturedRange) -> bool {
            self.range_within
        }

        fn window_length_is_shared(&self, _window: &ResolvedPlace) -> bool {
            self.one_length
        }
    }

    /// The oracle a consumer with no ProofContext in hand would supply
    /// [OWN-8] for two places of one state: every proof answer `false`, which
    /// denies each separation the fixed families might have discharged, so
    /// the relation degrades to "overlapping" and never to "disjoint".
    const DENIED: Proves = Proves {
        indices: false,
        ranges: false,
        live: false,
        index_outside: false,
        range_within: false,
        one_length: true,
    };
    /// [OWN-7] two places fail to overlap when some step of their common
    /// prefix provably selects two different storages, and one place that is
    /// a prefix of the other overlaps it.
    #[test]
    fn different_roots_and_different_fields_separate() {
        let map = PlaceMap::default();
        let denied = DENIED;
        assert!(!map.overlaps(&denied, &place(0, &[]), &place(1, &[])));
        assert!(!map.overlaps(
            &denied,
            &place(0, &[PlaceStep::Field(0)]),
            &place(0, &[PlaceStep::Field(1)]),
        ));
        assert!(map.overlaps(&denied, &place(0, &[]), &place(0, &[PlaceStep::Field(1)])));
        assert!(map.overlaps(
            &denied,
            &place(0, &[PlaceStep::Field(1)]),
            &place(0, &[PlaceStep::Field(1), PlaceStep::Deref]),
        ));
    }

    /// [OWN-7] two payload steps of one variant selecting different fields of
    /// that payload separate; two payload steps naming different variants of
    /// one enum select the same storage and therefore overlap.
    #[test]
    fn payload_steps_separate_only_within_one_variant() {
        let map = PlaceMap::default();
        let denied = DENIED;
        let one = place(
            0,
            &[PlaceStep::Payload {
                variant: 0,
                field: 0,
            }],
        );
        let two = place(
            0,
            &[PlaceStep::Payload {
                variant: 0,
                field: 1,
            }],
        );
        let other = place(
            0,
            &[PlaceStep::Payload {
                variant: 1,
                field: 0,
            }],
        );
        assert!(!map.overlaps(&denied, &one, &two));
        assert!(map.overlaps(&denied, &one, &other));
    }

    /// [OWN-7] two index steps separate when two written literals differ, and
    /// otherwise only when the fixed [ENT-6] families discharge it.
    #[test]
    fn index_steps_reach_the_entailment_families() {
        let denied = DENIED;
        let proving = Proves {
            indices: true,
            ranges: false,
            live: false,
            index_outside: false,
            range_within: false,
            one_length: true,
        };
        let left = place(0, &[PlaceStep::Index(literal(0, 3))]);
        let right = place(0, &[PlaceStep::Index(literal(1, 4))]);
        assert!(!PlaceMap::default().overlaps(&denied, &left, &right));

        let left = place(0, &[PlaceStep::Index(opaque(0))]);
        let right = place(0, &[PlaceStep::Index(opaque(1))]);
        assert!(PlaceMap::default().overlaps(&denied, &left, &right));
        assert!(!PlaceMap::default().overlaps(&proving, &left, &right));
    }

    /// [OWN-7] an unproved index pair does not stop the walk: both steps
    /// select one base, so a later field selection still separates the two
    /// complete places whichever way the index question would have gone.
    #[test]
    fn a_field_below_an_unproved_index_still_separates() {
        let map = PlaceMap::default();
        let left = place(0, &[PlaceStep::Index(opaque(0)), PlaceStep::Field(0)]);
        let right = place(0, &[PlaceStep::Index(opaque(1)), PlaceStep::Field(1)]);
        assert!(!map.overlaps(&DENIED, &left, &right));
    }

    /// [OWN-7] every subsequent step is relative to its containing range, so
    /// unequal subscripts below two different range steps never establish
    /// separation by themselves, while a proved separation of the containing
    /// ranges separates all their descendants.
    #[test]
    fn steps_below_two_unseparated_ranges_never_separate() {
        let frame = |capture: u32| {
            PlaceStep::Range(CapturedRange {
                start: opaque(capture),
                end: opaque(capture + 100),
                all: false,
            })
        };
        let left = place(0, &[frame(0), PlaceStep::Index(literal(1, 0))]);
        let right = place(0, &[frame(1), PlaceStep::Index(literal(2, 7))]);
        assert!(PlaceMap::default().overlaps(&DENIED, &left, &right));

        let proving = Proves {
            indices: false,
            ranges: true,
            live: false,
            index_outside: false,
            range_within: false,
            one_length: true,
        };
        assert!(!PlaceMap::default().overlaps(&proving, &left, &right));
    }

    /// Two unresolved range frames can start at different offsets even when
    /// their endpoint representation uses the same unknown capture. Relative
    /// indices below them therefore cannot establish separation.
    #[test]
    fn relative_indices_do_not_separate_unresolved_range_frames() {
        let frame = PlaceStep::Range(CapturedRange {
            start: CapturedValue::unknown(),
            end: CapturedValue::unknown(),
            all: false,
        });
        let left = place(0, &[frame, PlaceStep::Index(literal(0, 0))]);
        let right = place(0, &[frame, PlaceStep::Index(literal(1, 1))]);

        assert!(PlaceMap::default().overlaps(&DENIED, &left, &right));
    }

    /// Goal canonicalization gives binding-valued endpoints one capture id,
    /// but different binding terms are still different unresolved frames.
    /// Their relative indices cannot be used as absolute separation evidence.
    #[test]
    fn canonical_capture_ids_do_not_merge_distinct_binding_range_frames() {
        let left_frame = PlaceStep::Range(CapturedRange {
            start: binding(0, 1).goal_identity(),
            end: binding(1, 2).goal_identity(),
            all: false,
        });
        let right_frame = PlaceStep::Range(CapturedRange {
            start: binding(2, 3).goal_identity(),
            end: binding(3, 4).goal_identity(),
            all: false,
        });
        let left = place(0, &[left_frame, PlaceStep::Index(literal(4, 0))]);
        let right = place(0, &[right_frame, PlaceStep::Index(literal(5, 1))]);

        assert!(PlaceMap::default().overlaps(&DENIED, &left, &right));
    }

    /// [WIN-2] a live `r[i]` never overlaps `r.next` or `r.free`; every
    /// `r[i]` overlaps `r.last` and `r.filled`, because a row's `r.last`
    /// stands for every slot its callee's successive `take_back` calls reach;
    /// an `r[i]` not proved live overlaps every part, because its index may
    /// be the length itself.
    #[test]
    fn window_part_answers_are_the_fixed_table() {
        let map = PlaceMap::default();
        let denied = DENIED;
        let live = Proves {
            live: true,
            ..DENIED
        };
        let index = place(0, &[PlaceStep::Index(opaque(0))]);
        let part = |part| place(0, &[PlaceStep::Part(part)]);

        assert!(!map.overlaps(&live, &index, &part(WindowPart::Next)));
        assert!(!map.overlaps(&live, &index, &part(WindowPart::Free)));
        assert!(map.overlaps(&live, &index, &part(WindowPart::Filled)));
        assert!(map.overlaps(&live, &index, &part(WindowPart::Last)));
        for window_part in [
            WindowPart::Next,
            WindowPart::Free,
            WindowPart::Filled,
            WindowPart::Last,
        ] {
            assert!(map.overlaps(&denied, &index, &part(window_part)));
            assert!(map.overlaps(&denied, &part(window_part), &index));
        }

        assert!(!map.overlaps(&denied, &part(WindowPart::Filled), &part(WindowPart::Free)));
        assert!(!map.overlaps(&denied, &part(WindowPart::Next), &part(WindowPart::Last)));
        assert!(map.overlaps(&denied, &part(WindowPart::Next), &part(WindowPart::Free)));
        assert!(map.overlaps(&denied, &part(WindowPart::Last), &part(WindowPart::Filled)));
    }

    #[test]
    fn literal_range_endpoints_separate_adjacent_and_empty_ranges() {
        let map = PlaceMap::default();
        let range = |start, end| {
            place(
                0,
                &[PlaceStep::Range(CapturedRange {
                    start: literal(1, start),
                    end: literal(2, end),
                    all: false,
                })],
            )
        };
        assert!(!map.overlaps(&DENIED, &range(0, 1), &range(1, 3)));
        assert!(!map.overlaps(&DENIED, &range(1, 3), &range(0, 1)));
        assert!(!map.overlaps(&DENIED, &range(2, 2), &range(2, 2)));
        assert!(!map.overlaps(&DENIED, &range(0, 3), &range(2, 2)));
        assert!(!map.overlaps(&DENIED, &range(2, 2), &range(0, 3)));
        assert!(map.overlaps(&DENIED, &range(0, 2), &range(1, 3)));
        assert!(map.overlaps(&DENIED, &range(0, 3), &range(0, 3)));
    }

    /// [OWN-7] an index beside a range of one base is separated only when
    /// the fixed family proves the index outside the range, or written
    /// literals put it there. [WIN-2] a range proved within `r.len` is
    /// separated from `r.next` and `r.free`, never from `r.last` or
    /// `r.filled`, and from none of them when the two places read different
    /// lengths.
    #[test]
    fn an_index_or_a_part_beside_a_range_is_separated_by_its_bounds() {
        let map = PlaceMap::default();
        let range = |start, end| PlaceStep::Range(CapturedRange {
            start,
            end,
            all: false,
        });
        let index = place(0, &[PlaceStep::Index(opaque(0))]);
        let span = place(0, &[range(opaque(1), opaque(2))]);
        assert!(map.overlaps(&DENIED, &index, &span));
        assert!(map.overlaps(&DENIED, &span, &index));
        let outside = Proves {
            index_outside: true,
            ..DENIED
        };
        assert!(!map.overlaps(&outside, &index, &span));
        assert!(!map.overlaps(&outside, &span, &index));
        let below_index = place(0, &[PlaceStep::Index(opaque(0)), PlaceStep::Field(1)]);
        assert!(!map.overlaps(&outside, &below_index, &span));

        // Written literals decide without a proof: an index at or after the
        // end, one before the start, and an empty range separate; an index
        // inside does not.
        let written = |start, end| place(0, &[range(literal(1, start), literal(2, end))]);
        let slot = |at| place(0, &[PlaceStep::Index(literal(0, at))]);
        assert!(!map.overlaps(&DENIED, &slot(3), &written(0, 2)));
        assert!(!map.overlaps(&DENIED, &slot(2), &written(0, 2)));
        assert!(!map.overlaps(&DENIED, &slot(0), &written(1, 4)));
        assert!(!map.overlaps(&DENIED, &slot(2), &written(2, 2)));
        assert!(map.overlaps(&DENIED, &slot(1), &written(0, 2)));

        let part = |part| place(0, &[PlaceStep::Part(part)]);
        let within = Proves {
            range_within: true,
            ..DENIED
        };
        let two_lengths = Proves {
            range_within: true,
            one_length: false,
            ..DENIED
        };
        for window_part in [
            WindowPart::Next,
            WindowPart::Free,
            WindowPart::Filled,
            WindowPart::Last,
        ] {
            assert!(map.overlaps(&DENIED, &span, &part(window_part)));
            assert!(map.overlaps(&DENIED, &part(window_part), &span));
            assert!(map.overlaps(&two_lengths, &span, &part(window_part)));
        }
        assert!(!map.overlaps(&within, &span, &part(WindowPart::Next)));
        assert!(!map.overlaps(&within, &part(WindowPart::Free), &span));
        assert!(map.overlaps(&within, &span, &part(WindowPart::Last)));
        assert!(map.overlaps(&within, &span, &part(WindowPart::Filled)));
    }

    /// [EFF-5] a range beside an index or beside `r.next` or `r.free`
    /// overlaps or not by its positions' values, so the pair is compared;
    /// beside `r.last` or `r.filled` it overlaps at every position, as a slot
    /// does, so it is not.
    #[test]
    fn a_range_overlaps_at_every_position_only_beside_last_or_filled() {
        let span = place(
            0,
            &[PlaceStep::Range(CapturedRange {
                start: opaque(1),
                end: opaque(2),
                all: false,
            })],
        );
        let index = place(0, &[PlaceStep::Index(opaque(0))]);
        let part = |part| place(0, &[PlaceStep::Part(part)]);
        assert!(!super::overlaps_at_every_position(&span, &index));
        assert!(!super::overlaps_at_every_position(&index, &span));
        for window_part in [WindowPart::Next, WindowPart::Free] {
            assert!(!super::overlaps_at_every_position(
                &span,
                &part(window_part)
            ));
            assert!(!super::overlaps_at_every_position(
                &part(window_part),
                &span
            ));
        }
        for window_part in [WindowPart::Last, WindowPart::Filled] {
            assert!(super::overlaps_at_every_position(&span, &part(window_part)));
            assert!(super::overlaps_at_every_position(&part(window_part), &span));
            assert!(super::overlaps_at_every_position(
                &index,
                &part(window_part)
            ));
        }
        assert!(super::overlaps_at_every_position(&span, &span));
        let mut below_span = span.clone();
        below_span.path.push(PlaceStep::Field(1));
        assert!(super::overlaps_at_every_position(&span, &below_span));
        assert!(super::overlaps_at_every_position(&below_span, &span));
        let other_span = place(
            0,
            &[PlaceStep::Range(CapturedRange {
                start: opaque(3),
                end: opaque(4),
                all: false,
            })],
        );
        assert!(!super::overlaps_at_every_position(&span, &other_span));
        assert!(!super::overlaps_at_every_position(&other_span, &span));
        let empty_span = place(
            0,
            &[PlaceStep::Range(CapturedRange {
                start: literal(5, 2),
                end: literal(6, 2),
                all: false,
            })],
        );
        assert!(super::overlaps_at_every_position(&empty_span, &empty_span));
    }

    /// Every [WIN-2] part is defined against `r.len`, and a live index is live
    /// below it, so none of the fixed answers separates two places that read
    /// different lengths [PAR-1]: an index live only after an append is the
    /// append slot. Two different indices are unaffected.
    #[test]
    fn window_parts_do_not_separate_places_of_two_lengths() {
        let map = PlaceMap::default();
        let two_lengths = Proves {
            indices: false,
            ranges: false,
            live: true,
            index_outside: false,
            range_within: false,
            one_length: false,
        };
        let index = place(0, &[PlaceStep::Index(opaque(0))]);
        let part = |part| place(0, &[PlaceStep::Part(part)]);

        for window_part in [
            WindowPart::Next,
            WindowPart::Free,
            WindowPart::Filled,
            WindowPart::Last,
        ] {
            assert!(map.overlaps(&two_lengths, &index, &part(window_part)));
            assert!(map.overlaps(&two_lengths, &part(window_part), &index));
        }
        assert!(map.overlaps(
            &two_lengths,
            &part(WindowPart::Filled),
            &part(WindowPart::Free)
        ));
        assert!(map.overlaps(
            &two_lengths,
            &part(WindowPart::Next),
            &part(WindowPart::Last)
        ));
        assert!(!map.overlaps(
            &two_lengths,
            &place(0, &[PlaceStep::Index(literal(0, 3))]),
            &place(0, &[PlaceStep::Index(literal(1, 4))]),
        ));
    }

    /// [SHARE-2] the entries map 0 has under one key set, and `below` them.
    fn entries(selection: u32, below: &[PlaceStep]) -> ResolvedPlace {
        let mut path = vec![PlaceStep::Entries(opaque(selection))];
        path.extend_from_slice(below);
        place(0, &path)
    }

    /// [OWN-7, SHARE-2] the keys of one set are distinct, so positions
    /// separate below one formation; another set, or one key, may name the
    /// same entry at any position.
    #[test]
    fn positions_separate_entries_below_one_selection_only() {
        let map = PlaceMap::default();
        let overlap = |left: &ResolvedPlace, right: &ResolvedPlace| {
            let answer = map.overlaps(&DENIED, left, right);
            assert_eq!(answer, map.overlaps(&DENIED, right, left));
            assert_eq!(answer, overlaps_at_every_position(left, right));
            answer
        };
        let first = entries(1, &[PlaceStep::Index(literal(2, 0))]);
        let second = entries(1, &[PlaceStep::Index(literal(3, 1))]);
        let other = entries(4, &[PlaceStep::Index(literal(3, 1))]);
        let keyed = place(0, &[PlaceStep::Index(CapturedValue::unknown())]);
        assert!(!map.overlaps(&DENIED, &first, &second));
        assert!(overlap(&first, &other));
        assert!(overlap(&first, &keyed));
        assert!(overlap(&entries(1, &[]), &entries(4, &[])));
    }

    /// [MSR-2, SHARE-2] the length of a selection is its set's and lies in no
    /// entry, whichever subscript reaches the entry; a write of the whole map
    /// or of the selection itself still reaches it.
    #[test]
    fn a_selection_length_is_separate_from_every_entry() {
        let map = PlaceMap::default();
        let length = entries(1, &[PlaceStep::Measure(CheckedMeasure::Length)]);
        let payload = PlaceStep::Payload {
            variant: 1,
            field: 0,
        };
        let at = PlaceStep::Index(literal(2, 0));
        for entry in [
            entries(1, &[at]),
            entries(4, &[at]),
            entries(4, &[at, payload]),
            place(0, &[PlaceStep::Index(CapturedValue::unknown())]),
            place(0, &[PlaceStep::Index(CapturedValue::unknown()), payload]),
        ] {
            assert!(!map.overlaps(&DENIED, &length, &entry), "{entry:?}");
            assert!(!map.overlaps(&DENIED, &entry, &length), "{entry:?}");
        }
        assert!(map.overlaps(&DENIED, &length, &length));
        assert!(map.overlaps(&DENIED, &length, &entries(1, &[])));
        assert!(map.overlaps(&DENIED, &length, &entries(4, &[])));
        assert!(map.overlaps(&DENIED, &length, &place(0, &[])));
    }

    /// [REF-1, SHARE-2] a reference carried around a loop holds an earlier
    /// iteration's selection, not the one its source occurrence forms now.
    #[test]
    fn a_loop_carried_selection_is_no_current_selection() {
        let at = PlaceStep::Index(literal(2, 0));
        let next = PlaceStep::Index(literal(3, 1));
        let carried = entries(1, &[at])
            .loop_carried(
                CheckedLoopId(3),
                BindingId(9),
                &mut HeaderPositions::default(),
            )
            .expect("small carried identity");
        assert!(matches!(carried.path[0], PlaceStep::Entries(_)));
        assert!(PlaceMap::default().overlaps(&DENIED, &carried, &entries(1, &[next])));
    }

    /// [OP-11, OWN-7] two entries selected by key sets are equal or
    /// disjoint, whichever sets select them; an entry under one key beside
    /// one below a selection has a path of another length.
    #[test]
    fn entries_of_two_selections_may_be_exchanged() {
        let first = entries(1, &[PlaceStep::Index(literal(2, 0))]);
        let other = entries(4, &[PlaceStep::Index(literal(3, 1))]);
        let keyed = place(0, &[PlaceStep::Index(CapturedValue::unknown())]);
        assert!(first.exchange_safe(&DENIED, &other));
        assert!(!first.exchange_safe(&DENIED, &keyed));
    }

    /// [WIN-2] the measure `r.len` is a descriptor word an effect row may
    /// write, and it overlaps no slot.
    #[test]
    fn a_measure_overlaps_no_slot() {
        let map = PlaceMap::default();
        let denied = DENIED;
        let length = place(0, &[PlaceStep::Measure(CheckedMeasure::Length)]);
        assert!(!map.overlaps(&denied, &length, &place(0, &[PlaceStep::Index(opaque(0))])));
        assert!(!map.overlaps(
            &denied,
            &length,
            &place(0, &[PlaceStep::Part(WindowPart::Filled)]),
        ));
        assert!(map.overlaps(&denied, &length, &length));
        assert!(!map.overlaps(
            &denied,
            &length,
            &place(0, &[PlaceStep::Measure(CheckedMeasure::Capacity)]),
        ));
        assert!(!map.overlaps(
            &denied,
            &length,
            &place(0, &[PlaceStep::Measure(CheckedMeasure::Head)]),
        ));
        assert!(map.overlaps(&denied, &length, &place(0, &[])));
    }

    /// [REF-2] writing the storage at a reference's path or below it is a
    /// content write; only a proper prefix invalidates it.
    #[test]
    fn only_a_proper_prefix_invalidates() {
        let reference = place(0, &[PlaceStep::Field(0), PlaceStep::Deref]);
        assert!(place(0, &[PlaceStep::Field(0)]).is_proper_prefix_of(&reference));
        assert!(!reference.is_proper_prefix_of(&reference));
        assert!(
            !place(
                0,
                &[PlaceStep::Field(0), PlaceStep::Deref, PlaceStep::Field(2)]
            )
            .is_proper_prefix_of(&reference)
        );
        assert!(!place(0, &[PlaceStep::Field(1)]).is_proper_prefix_of(&reference));
    }

    /// [REF-2, REF-4] a range frame descends no level of its own: `x[0..2][1]`
    /// selects `x[1]`, so it is a proper prefix of `x[1][0]` although both
    /// paths have two steps, and it is `x[1]`'s own level, not its prefix. A
    /// run a path ends at lies between its base and the base's elements.
    #[test]
    fn a_range_frame_descends_no_level_of_its_own() {
        let frame = PlaceStep::Range(CapturedRange {
            start: literal(0, 0),
            end: literal(1, 2),
            all: false,
        });
        let through_frame = place(0, &[frame, PlaceStep::Index(literal(2, 1))]);
        let element = place(0, &[PlaceStep::Index(literal(3, 1))]);
        let below = place(
            0,
            &[
                PlaceStep::Index(literal(4, 1)),
                PlaceStep::Index(literal(5, 0)),
            ],
        );
        assert!(through_frame.may_be_prefix_of(&DENIED, &below, false));
        assert!(!through_frame.may_be_prefix_of(&DENIED, &element, false));
        assert!(through_frame.may_be_prefix_of(&DENIED, &element, true));

        let run = place(0, &[frame]);
        assert!(run.may_be_prefix_of(&DENIED, &element, false));
        assert!(!element.may_be_prefix_of(&DENIED, &run, true));
    }

    /// [REF-2, REF-4] an element lies as deep taken of `s.all`, or of a range
    /// of it, as `s[i][j]` does, and each run between a base and its elements.
    #[test]
    fn an_element_lies_as_deep_through_all_as_through_its_segment() {
        let range = |all| {
            PlaceStep::Range(CapturedRange {
                start: CapturedValue::unknown(),
                end: CapturedValue::unknown(),
                all,
            })
        };
        let (all, part, at) = (range(true), range(false), PlaceStep::Index(literal(0, 0)));
        let field = PlaceStep::Field(0);
        for (path, depth) in [
            (vec![all], 1),
            (vec![all, part], 1),
            (vec![all, at], 4),
            (vec![all, part, at], 4),
            (vec![all, at, field], 6),
            (vec![all, at, part, at], 6),
            (vec![at], 2),
            (vec![at, part], 3),
            (vec![at, at], 4),
            (vec![at, part, at], 4),
            (vec![field, all, at], 6),
        ] {
            assert_eq!(place(0, &path).storage_depth(), depth, "{path:?}");
        }
        for (one, other) in [([all, at], [at, at]), ([at, at], [all, at])] {
            let element = place(0, &one);
            let same = place(0, &other);
            let below = place(0, &[&other[..], &[field]].concat());
            assert!(element.may_be_prefix_of(&DENIED, &below, false));
            assert!(!element.may_be_prefix_of(&DENIED, &same, false));
            assert!(element.may_be_prefix_of(&DENIED, &same, true));
            assert!(!below.may_be_prefix_of(&DENIED, &element, true));
        }
    }

    /// [REF-4, OWN-7] one formation of `s.all` is one step wherever its
    /// reference is used, so the steps below it still tell two places apart.
    /// Another formation, a range and a segment stay unseparated from it, and
    /// a term spells the run without its formation.
    #[test]
    fn one_formation_of_all_is_one_step() {
        let node = |index| NodeId::from_index(index).expect("a small node");
        let formed = |carrier, suffix| {
            PlaceStep::Range(
                CapturedRange::every_element(node(carrier), node(suffix)).expect("small nodes"),
            )
        };
        let (one, other) = (formed(1, 2), formed(3, 4));
        let at = |step, index| place(0, &[step, PlaceStep::Index(literal(9, index))]);
        let window = at(one, 0);
        let part = |step| place(0, &[&window.path[..], &[step]].concat());
        let last = part(PlaceStep::Part(WindowPart::Last));
        let length = part(PlaceStep::Measure(CheckedMeasure::Length));
        assert!(!places_overlap(&DENIED, &last, &length));
        assert!(places_overlap(&DENIED, &last, &window));
        assert!(!places_overlap(&DENIED, &at(one, 0), &at(one, 1)));
        assert!(places_overlap(&DENIED, &at(one, 0), &at(other, 1)));
        assert!(places_overlap(
            &DENIED,
            &at(one, 0),
            &at(PlaceStep::Index(literal(8, 0)), 1),
        ));
        assert_eq!(at(one, 0).term_identity(), at(other, 0).term_identity());
        assert!(!window.is_exact_path());
    }

    /// [REF-1, ENT-2] after its binding is written, an index a path captured
    /// keeps the evaluation it read and loses the binding's spelling: its goal
    /// identity is its own occurrence, it is still the same value as that
    /// occurrence, and it no longer depends on the binding. An index of
    /// another binding keeps its spelling.
    #[test]
    fn a_written_binding_supersedes_the_index_a_path_captured_from_it() {
        let mut path = place(
            0,
            &[
                PlaceStep::Index(binding(0, 1)),
                PlaceStep::Index(binding(1, 2)),
            ],
        );
        assert_eq!(
            path.spelled_indices().collect::<Vec<_>>(),
            [
                (CaptureId::source(0), CapturedTerm::Binding(BindingId(1))),
                (CaptureId::source(1), CapturedTerm::Binding(BindingId(2)))
            ]
        );
        path.supersede_term(CapturedTerm::Binding(BindingId(1)));
        let PlaceStep::Index(superseded) = path.path[0] else {
            unreachable!("the first step is an index");
        };
        let PlaceStep::Index(kept) = path.path[1] else {
            unreachable!("the second step is an index");
        };
        assert_eq!(superseded.term, CapturedTerm::Superseded(BindingId(1)));
        assert_eq!(superseded.goal_identity(), superseded);
        assert!(superseded.provably_same(binding(0, 1)));
        assert_eq!(superseded.support(), None);
        assert_eq!(kept, binding(1, 2));
        assert_ne!(kept.goal_identity(), kept);
        assert_eq!(
            path.spelled_indices().collect::<Vec<_>>(),
            [(CaptureId::source(1), CapturedTerm::Binding(BindingId(2)))]
        );
    }
    /// [ENT-2] only the final page suffix keeps formation identity; every
    /// enclosing page compares as an index, including above another borrow.
    #[test]
    fn page_proof_identity_distinguishes_terminal_borrows_from_descendants() {
        use crate::semantic::goal::{GoalDatum, GoalExpression, GoalProjection};
        use crate::semantic::model::IntegerType;

        let first = place(0, &[PlaceStep::Page(literal(0, 0))]);
        let second = place(0, &[PlaceStep::Page(literal(1, 0))]);
        assert_ne!(
            first.clone().term_identity(),
            second.clone().term_identity()
        );
        assert_eq!(first.clone().term_identity(), first);

        // Call substitution appends the callee's projections after forming
        // the actual's referent image, so it must apply the same rule then.
        let ty = CheckedType::Integer(IntegerType::U64);
        let goal = |offset| {
            GoalExpression::Datum(GoalDatum::Place {
                root: BindingId(0),
                projections: vec![GoalProjection::Page(offset)],
                ty,
                admission: Default::default(),
            })
        };
        assert_ne!(goal(literal(0, 0)), goal(literal(1, 0)));
        let project = |image: GoalExpression| {
            image
                .with_projection(GoalProjection::Subscript(literal(2, 0).goal_identity()), ty)
                .expect("a datum accepts a projection")
        };
        assert_eq!(project(goal(literal(0, 0))), project(goal(literal(1, 0))));

        let below = |page: &ResolvedPlace, last| {
            let mut path = page.clone();
            path.path
                .extend([PlaceStep::Index(literal(2, 0)), PlaceStep::Deref, last]);
            path
        };
        let direct = below(&first, PlaceStep::Field(0));
        let borrowed = below(&second, PlaceStep::Field(0));
        assert_eq!(
            direct.clone().term_identity(),
            borrowed.clone().term_identity()
        );
        assert_eq!(
            direct.proof_steps().collect::<Vec<_>>(),
            borrowed.term_identity().path
        );
        assert_eq!(
            direct.path[0], first.path[0],
            "resolved captures are unchanged"
        );

        let nested = below(&first, PlaceStep::Page(literal(3, 0)));
        let same_nested = below(&second, PlaceStep::Page(literal(3, 0)));
        let fresh_nested = below(&second, PlaceStep::Page(literal(4, 0)));
        assert_eq!(nested.clone().term_identity(), same_nested.term_identity());
        assert_ne!(nested.term_identity(), fresh_nested.term_identity());

        // A superseded binding and an opaque offset still name only their
        // own evaluations, even in a nonterminal page step.
        for offset in [
            CapturedValue::new(CaptureId::source(5), CapturedTerm::Superseded(BindingId(1))),
            opaque(6),
        ] {
            let path = place(
                0,
                &[PlaceStep::Page(offset), PlaceStep::Index(literal(7, 0))],
            );
            assert_eq!(path.term_identity().path[0], PlaceStep::Page(offset));
        }
    }

    #[test]
    fn pages_separate_by_page_offset_and_overlap_logical_views() {
        let map = PlaceMap::default();
        let oracle = UnprovedSeparations;
        let first = place(0, &[PlaceStep::Page(literal(0, 0))]);
        let second = place(0, &[PlaceStep::Page(literal(1, 1))]);
        assert!(!map.overlaps(&oracle, &first, &second));
        assert!(map.overlaps(
            &oracle,
            &first,
            &place(0, &[PlaceStep::Index(literal(2, 9999))])
        ));
        assert!(map.overlaps(
            &oracle,
            &first,
            &place(
                0,
                &[PlaceStep::Range(CapturedRange {
                    start: opaque(3),
                    end: opaque(4),
                    all: false,
                })]
            )
        ));
        assert!(!map.overlaps(
            &oracle,
            &first,
            &place(0, &[PlaceStep::Part(WindowPart::Next)])
        ));
        assert!(map.overlaps(
            &oracle,
            &first,
            &place(0, &[PlaceStep::Part(WindowPart::Filled)])
        ));
        assert_eq!(first.storage_depth(), 1);
        let child = place(
            0,
            &[
                PlaceStep::Page(literal(0, 0)),
                PlaceStep::Index(literal(1, 0)),
            ],
        );
        assert_eq!(child.storage_depth(), 2);
    }
    #[test]
    fn unrelated_page_frames_do_not_separate_by_descendant_offsets() {
        let map = PlaceMap::default();
        let left = place(
            0,
            &[PlaceStep::Page(opaque(0)), PlaceStep::Index(literal(2, 0))],
        );
        let right = place(
            0,
            &[PlaceStep::Page(opaque(1)), PlaceStep::Index(literal(3, 1))],
        );
        assert!(map.overlaps(&UnprovedSeparations, &left, &right));
        let same = place(
            0,
            &[PlaceStep::Page(opaque(0)), PlaceStep::Index(literal(3, 1))],
        );
        assert!(!map.overlaps(&UnprovedSeparations, &left, &same));
    }
}
