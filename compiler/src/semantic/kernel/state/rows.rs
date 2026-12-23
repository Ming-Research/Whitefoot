//! The prelude storage rows [OP-10, OP-11, OP-13]: the callees whose Result
//! value cell says more of the values a call leaves than its declared row
//! does, and the one place a callee is known as one by its name.

use super::values::{Step, ValueId};
use crate::semantic::model::CheckedMeasure;

/// One prelude storage row of the draft operation table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum StorageRow {
    /// `swap`: each place takes the other's old value [OP-11].
    Exchange,
    PlaceBack,
    TakeBack,
    PlaceFront,
    TakeFront,
    InsertAt,
    RemoveAt,
    Append,
    SplitOff,
    Clear,
    Grow,
    GrowPaged,
}

impl StorageRow {
    /// The row a callee named `name` is, where it is the prelude's own
    /// declaration of that name; `is_prelude` is asked only for the name of
    /// a row.
    pub(crate) fn of<Failure>(
        name: &str,
        is_prelude: impl FnOnce() -> Result<bool, Failure>,
    ) -> Result<Option<Self>, Failure> {
        let row = match name {
            "swap" => Self::Exchange,
            "place_back" => Self::PlaceBack,
            "take_back" => Self::TakeBack,
            "place_front" => Self::PlaceFront,
            "take_front" => Self::TakeFront,
            "insert_at" => Self::InsertAt,
            "remove_at" => Self::RemoveAt,
            "append" => Self::Append,
            "split_off" => Self::SplitOff,
            "clear" => Self::Clear,
            "grow" => Self::Grow,
            "grow_paged" => Self::GrowPaged,
            _ => return Ok(None),
        };
        Ok(is_prelude()?.then_some(row))
    }

    /// The places the row changes at every subscript [STATE-3], as paths
    /// below the place its declared row writes, a slot as the subscript
    /// `slot`; `None` where those are the places the declared row writes. A
    /// growth gives its cell's length and elements unchanged, and a row at
    /// the front its ring's capacity [OP-17]. A row that keeps only the
    /// slots below its index has none: which those are is the call's.
    pub(super) fn changes(self, slot: ValueId) -> Option<Vec<Vec<Step>>> {
        match self {
            Self::Grow | Self::GrowPaged => Some(vec![vec![
                Step::Deref,
                Step::Measure(CheckedMeasure::Capacity),
            ]]),
            Self::PlaceFront | Self::TakeFront => Some(vec![
                vec![Step::Measure(CheckedMeasure::Length)],
                vec![Step::Measure(CheckedMeasure::Head)],
                vec![Step::Index(slot)],
            ]),
            _ => None,
        }
    }

    /// Whether the row relocates its cell's storage and keeps every value
    /// [OP-10, OP-13]: the active checker's mark on a call's write events.
    /// The new checker reads [`Self::changes`] instead.
    pub(crate) const fn relocates(self) -> bool {
        matches!(self, Self::Grow | Self::GrowPaged)
    }
}
