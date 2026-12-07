//! The prelude storage rows [OP-10, OP-11, OP-13]: the callees whose Result
//! value cell says more of the values a call leaves than its declared row
//! does, and the one place a callee is known as one by its name.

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

    /// Whether the row relocates its cell's storage and keeps every value
    /// [OP-10, OP-13].
    pub(crate) const fn relocates(self) -> bool {
        matches!(self, Self::Grow | Self::GrowPaged)
    }
}
