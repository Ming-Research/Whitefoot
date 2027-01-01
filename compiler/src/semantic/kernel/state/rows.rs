//! The prelude storage rows [OP-10, OP-11, OP-13]: the callees whose Result value cell says more of
//! the values a call leaves than its declared row does; the callees of whose result the
//! specification says more than its contract; and the one place a callee is known as either by its
//! name.

use super::values::{Step, ValueId};
use crate::semantic::model::CheckedMeasure;

/// One prelude storage row of the specification operation table.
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

/// What a row's Result cells build a measure from, by argument position.
#[derive(Clone, Copy, Debug)]
pub(super) enum Term {
    /// The length the window of this argument had before the call.
    Length(usize),
    /// A scalar argument.
    Argument(usize),
}

/// The value a row's Result cells give a measure of a window it writes: the
/// sum of `terms` and `constant` [OP-17].
#[derive(Clone, Copy, Debug)]
pub(super) struct MeasureAfter {
    /// The argument that names the window, or the cell that holds it.
    pub(super) window: usize,
    /// The window's place below what the argument names.
    pub(super) below: &'static [Step],
    pub(super) measure: CheckedMeasure,
    pub(super) terms: &'static [(Term, i8)],
    pub(super) constant: i8,
}

/// The elements a row moves from one window to the end of another.
#[derive(Clone, Copy, Debug)]
pub(super) struct Moves {
    pub(super) to: usize,
    pub(super) from: usize,
    /// The argument that is the index of the first one; 0 where there is
    /// none.
    pub(super) first: Option<usize>,
}

const fn length(window: usize, terms: &'static [(Term, i8)], constant: i8) -> MeasureAfter {
    MeasureAfter {
        window,
        below: &[],
        measure: CheckedMeasure::Length,
        terms,
        constant,
    }
}

impl StorageRow {
    /// The measures the row's Result cells give a value other than the one
    /// before the call, the one statement of them. A ring's head, which is no
    /// sum, is [`super::State::turned_head`].
    pub(super) const fn measures(self) -> &'static [MeasureAfter] {
        const ONE_MORE: &[MeasureAfter] = &[length(0, &[(Term::Length(0), 1)], 1)];
        const ONE_LESS: &[MeasureAfter] = &[length(0, &[(Term::Length(0), 1)], -1)];
        const APPENDED: &[MeasureAfter] = &[
            length(0, &[(Term::Length(0), 1), (Term::Length(1), 1)], 0),
            length(1, &[], 0),
        ];
        const SPLIT: &[MeasureAfter] = &[
            length(0, &[(Term::Argument(1), 1)], 0),
            length(
                2,
                &[
                    (Term::Length(2), 1),
                    (Term::Length(0), 1),
                    (Term::Argument(1), -1),
                ],
                0,
            ),
        ];
        const CLEARED: &[MeasureAfter] = &[length(0, &[], 0)];
        const GROWN: &[MeasureAfter] = &[MeasureAfter {
            window: 0,
            below: &[Step::Deref],
            measure: CheckedMeasure::Capacity,
            terms: &[(Term::Argument(1), 1)],
            constant: 0,
        }];
        match self {
            Self::Exchange => &[],
            Self::PlaceBack | Self::PlaceFront | Self::InsertAt => ONE_MORE,
            Self::TakeBack | Self::TakeFront | Self::RemoveAt => ONE_LESS,
            Self::Append => APPENDED,
            Self::SplitOff => SPLIT,
            Self::Clear => CLEARED,
            Self::Grow | Self::GrowPaged => GROWN,
        }
    }

    /// The elements the row moves from one window to another.
    pub(super) const fn moves(self) -> Option<Moves> {
        match self {
            Self::Append => Some(Moves {
                to: 0,
                from: 1,
                first: None,
            }),
            Self::SplitOff => Some(Moves {
                to: 2,
                from: 0,
                first: Some(1),
            }),
            _ => None,
        }
    }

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
}

/// What the specification says of the result of a prelude callee beyond its declared contract: what
/// a construction given a value or elements holds [OP-13, STATE-3], and that the state a close
/// hands back carries its type's invariants [STATE-2].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum GivenResult {
    /// A box or a frozen object: its content is the first argument.
    Content,
    /// A window made from an array or an array made from a window: the element
    /// at each index is the first argument's there.
    Elements,
    /// The element at every index is the argument of this position. Its
    /// storage is a box's content where `boxed`, and an element of segments
    /// takes two subscripts.
    Filled {
        argument: usize,
        boxed: bool,
        segments: bool,
    },
    /// The `Some` a close of a shared object returns holds the object's state.
    ClosedState,
}

impl GivenResult {
    /// What the callee named `name` gives, where it is the prelude's own
    /// declaration of that name; `is_prelude` is asked only for such a name.
    pub(crate) fn of<Failure>(
        name: &str,
        is_prelude: impl FnOnce() -> Result<bool, Failure>,
    ) -> Result<Option<Self>, Failure> {
        let given = match name {
            "box_new" | "frozen_new" => Self::Content,
            "slots_from_array" | "slots_into_array" => Self::Elements,
            "array_filled" => Self::Filled {
                argument: 0,
                boxed: false,
                segments: false,
            },
            "box_array_filled" => Self::Filled {
                argument: 1,
                boxed: true,
                segments: false,
            },
            "box_segments_filled" => Self::Filled {
                argument: 1,
                boxed: true,
                segments: true,
            },
            "shared_close" => Self::ClosedState,
            _ => return Ok(None),
        };
        Ok(is_prelude()?.then_some(given))
    }

    /// The position of the argument the result holds, where it holds one.
    pub(super) const fn argument(self) -> Option<usize> {
        match self {
            Self::Content | Self::Elements => Some(0),
            Self::Filled { argument, .. } => Some(argument),
            Self::ClosedState => None,
        }
    }

    /// The path below that argument where `path`, its slices' elements named
    /// by their slots, leads below the result; `None` where it reads what is
    /// the result's own, such as a measure.
    pub(super) fn below(self, path: &[Step]) -> Option<&[Step]> {
        match (self, path) {
            (Self::Content, [Step::Deref, rest @ ..]) => Some(rest),
            (Self::Elements, [Step::Index(_), ..]) => Some(path),
            (
                Self::Filled {
                    boxed, segments, ..
                },
                _,
            ) => {
                let path = match path {
                    [Step::Deref, rest @ ..] if boxed => rest,
                    _ if boxed => return None,
                    _ => path,
                };
                match path {
                    [Step::Index(_) | Step::All, Step::Index(_), rest @ ..] if segments => {
                        Some(rest)
                    }
                    [Step::Index(_), rest @ ..] if !segments => Some(rest),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
