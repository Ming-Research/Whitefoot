//! One written subscript of a storage place [OP-4] and the path step it is.
use super::super::places::{CapturedValue, PlaceStep};
use super::{
    CheckedExpression, CheckedPlaceStep, CheckedRangeElementPlace, CheckedRangeRoot,
    CheckedRangeSource, CheckedSegmentSource, CheckedTargetDomainObligation, CheckedType,
    WindowShape,
};
use crate::NodePath;

/// One subscript occurring inside a storage place [MSR-1, OP-4].
///
/// The offset is a logical one and its obligation is against the base's `len`
/// [WIN-1]; the storage it selects is slot `(r.head + i) mod r.cap`, which the
/// lowering computes and no rule of the overlap relation mentions. Forming a
/// reference through a ring's subscript reads the element it names for that
/// `head` [REF-1] ([`CheckedExpression::formation_reads_place`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedPlaceSubscript {
    /// The base this subscript indexes. Its measure-table row is what the
    /// [OP-4] obligation `i < r.len` is stated against [MSR-1, WIN-1].
    pub(crate) base_type: CheckedType,
    /// The [TYPE-9] element type the subscript selects.
    pub(crate) element_type: CheckedType,
    pub(crate) offset: CheckedExpression,
    pub(crate) obligation: NodePath,
    pub(crate) target_domain: CheckedTargetDomainObligation,
    /// [REF-1] the immutable value this index expression produced when the
    /// place was formed, which is what [OWN-7] and [STATE-3] read. Where the
    /// offset is a key set it identifies this formation's selection instead
    /// [SHARE-2].
    pub(crate) captured: CapturedValue,
}

impl CheckedPlaceSubscript {
    /// Whether the offset is a key set, which selects the map's entries under
    /// its keys rather than one element [SHARE-2].
    pub(crate) const fn selects_entries(&self) -> bool {
        matches!(self.element_type, CheckedType::Entries { .. })
    }

    /// The [REF-1] path step this subscript is.
    pub(crate) const fn place_step(&self) -> PlaceStep {
        if self.selects_entries() {
            PlaceStep::Entries(self.captured)
        } else {
            PlaceStep::Index(self.captured)
        }
    }
}

/// Whether a written subscript of `path` has a base whose `head` decides the
/// slot the subscript selects [WIN-1, TYPE-12].
fn selects_by_head(path: &[CheckedPlaceStep]) -> bool {
    path.iter().any(|step| match step {
        CheckedPlaceStep::Subscript(subscript) => matches!(
            subscript.base_type,
            CheckedType::Window {
                shape: WindowShape::Ring,
                ..
            }
        ),
        CheckedPlaceStep::Field(_)
        | CheckedPlaceStep::Payload { .. }
        | CheckedPlaceStep::Measure(_)
        | CheckedPlaceStep::BoxReferent(_) => false,
    })
}

impl CheckedRangeRoot {
    /// A range reference found its run where it was formed, a range step's
    /// own formation included; a segment or a page is found here.
    fn selects_by_head(&self) -> bool {
        match self.formation.as_deref() {
            Some(CheckedExpression::BorrowSegment { root, .. }) => root.selects_by_head(),
            Some(formation @ CheckedExpression::RangeOf { .. }) => {
                formation.formation_reads_place()
            }
            _ => false,
        }
    }
}

impl CheckedRangeElementPlace {
    fn selects_by_head(&self) -> bool {
        self.root.selects_by_head() || selects_by_head(&self.path)
    }
}

impl CheckedSegmentSource {
    fn selects_by_head(&self) -> bool {
        match self {
            Self::Storage(root) => selects_by_head(&root.path),
            Self::Element(place) => place.selects_by_head(),
        }
    }
}

impl CheckedExpression {
    /// Whether this expression forms a reference and the formation reads the place the reference
    /// names, because a subscript written in that place has a base with a `head` [REF-1]. The
    /// effect row [EFF-2] and the checker's accesses [PAR-1] both ask this.
    pub(crate) fn formation_reads_place(&self) -> bool {
        match self {
            Self::BorrowAddressed { root, .. } => selects_by_head(&root.path),
            Self::BorrowRangeIndex { place, .. } => place.selects_by_head(),
            Self::BorrowSegment {
                root,
                forms_reference,
                ..
            } => *forms_reference && root.selects_by_head(),
            Self::RangeOf { source, .. } => match source {
                CheckedRangeSource::Storage(root) => selects_by_head(&root.path),
                CheckedRangeSource::Range(root) => root.selects_by_head(),
                CheckedRangeSource::Element(place) => place.selects_by_head(),
            },
            _ => false,
        }
    }
}
