//! One written subscript of a storage place [OP-4] and the path step it is.
use super::super::places::{CapturedValue, PlaceStep};
use super::{CheckedExpression, CheckedTargetDomainObligation, CheckedType};
use crate::NodePath;

/// One subscript occurring inside a storage place [MSR-1, OP-4].
///
/// The offset is a logical one and its obligation is against the base's `len`
/// [WIN-1]; the storage it selects is slot `(r.head + i) mod r.cap`, which the
/// lowering computes and no rule of the overlap relation mentions.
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
    /// place was formed, which is what [OWN-7] and [ENT-5] read. Where the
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
