//! [MOD-8, PAR-1, PAR-4] the bytes of the records the specification's permission judgment keeps: a
//! function's permissions, and how a callee's body accumulates the referent of a parameter, each
//! with every answer about another body it was formed from.
//!
//! A record holds no id of the check that wrote it: a node is named by its
//! item's own key and its path below the item, a function by its symbol and a
//! type by its stable spelling, and the check that reads it gives each its own
//! id. What has no such name, or one that several things share, is in no
//! record.

use std::collections::{BTreeMap, HashMap};

use super::{ItemSpellings, ReceiptNodePath, SpellingTable, receipt_path, unit_path};
use crate::NodePath;
use crate::semantic::kernel::derive::instances::Ceiling;
use crate::semantic::kernel::permission::accumulate::{
    Asked, KeptAnswer, Summary, identity_row_spelled,
};
use crate::semantic::kernel::permission::{
    AccessSite, Accumulation, Apart, Cell, Disposition, Exclusion, LoopPermission, Marked,
    Overlapping, PairPermission, Permissions, Resting, Verdict,
};
use crate::semantic::kernel::state::accesses::AccessKind;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::model::{
    CheckedConst, CheckedElement, CheckedMeasure, CheckedType, CheckedValue, FloatType,
    IntegerType, NominalId,
};
use crate::semantic::overlap::added::{CopiedEnd, CopiedWord};
use crate::semantic::overlap::storage::{
    CallStorageConflict, CallStoragePair, ConflictEnd, End, EndKind, PairSide,
};
use crate::semantic::overlap::{AddedConflict, AddedPair, AddedRead, KeptStep, SharedWrite};

/// The permissions of one function, with the answers they were judged with.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::semantic::check) struct KeptPermissions {
    pub(in crate::semantic::check) permissions: Permissions,
    pub(in crate::semantic::check) asked: Asked,
}

/// What names each thing a record may hold in this check.
pub(super) struct RecordNames<'c> {
    pub(super) items: &'c ItemSpellings,
    /// Each function's symbol and each nominal type's stable spelling, by id.
    pub(super) functions: SpellingTable,
    pub(super) nominals: SpellingTable,
    pub(super) elements: &'c [CheckedType],
}

/// The spelling of the thing numbered `id` in `table`, which no other has.
fn spelling_of(table: &SpellingTable, id: u32) -> Option<String> {
    let spelling = table.spelling(id)?;
    (table.ordinal(&spelling)? == id).then_some(spelling)
}

/// The bytes of `value`, or `None` where something in it has no stable name.
pub(super) fn encoded(value: &impl Recorded, names: &RecordNames<'_>) -> Option<Vec<u8>> {
    let mut to = Writer {
        bytes: Vec::new(),
        items: HashMap::new(),
        names,
    };
    value.put(&mut to)?;
    Some(to.bytes)
}

/// The value `bytes` holds, all of them, by this check's ids.
pub(super) fn decoded<T: Recorded>(bytes: &[u8], names: &RecordNames<'_>) -> Option<T> {
    let mut from = Reader {
        bytes,
        items: Vec::new(),
        names,
    };
    let value = T::take(&mut from)?;
    from.bytes.is_empty().then_some(value)
}

pub(super) struct Writer<'n> {
    bytes: Vec<u8>,
    /// The number of each item named so far: its spelling is written where
    /// it is first named.
    items: HashMap<String, u32>,
    names: &'n RecordNames<'n>,
}

pub(super) struct Reader<'b, 'n> {
    bytes: &'b [u8],
    items: Vec<String>,
    names: &'n RecordNames<'n>,
}

impl<'b> Reader<'b, '_> {
    fn bytes(&mut self, count: usize) -> Option<&'b [u8]> {
        let (taken, rest) = self.bytes.split_at_checked(count)?;
        self.bytes = rest;
        Some(taken)
    }
}

/// A value a record can hold.
pub(super) trait Recorded: Sized {
    fn put(&self, to: &mut Writer<'_>) -> Option<()>;
    fn take(from: &mut Reader<'_, '_>) -> Option<Self>;
}

impl Recorded for u8 {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        to.bytes.push(*self);
        Some(())
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        from.bytes(1)?.first().copied()
    }
}

impl Recorded for bool {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        u8::from(*self).put(to)
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        match u8::take(from)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

impl Recorded for u32 {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        to.bytes.extend_from_slice(&self.to_le_bytes());
        Some(())
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(Self::from_le_bytes(from.bytes(4)?.try_into().ok()?))
    }
}

impl Recorded for u64 {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        to.bytes.extend_from_slice(&self.to_le_bytes());
        Some(())
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(Self::from_le_bytes(from.bytes(8)?.try_into().ok()?))
    }
}

impl Recorded for usize {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        u64::try_from(*self).ok()?.put(to)
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Self::try_from(u64::take(from)?).ok()
    }
}

impl Recorded for String {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        self.len().put(to)?;
        to.bytes.extend_from_slice(self.as_bytes());
        Some(())
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        let length = usize::take(from)?;
        std::str::from_utf8(from.bytes(length)?)
            .ok()
            .map(str::to_owned)
    }
}

impl<T: Recorded> Recorded for Vec<T> {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        self.len().put(to)?;
        self.iter().try_for_each(|item| item.put(to))
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        (0..usize::take(from)?).map(|_| T::take(from)).collect()
    }
}

impl<T: Recorded> Recorded for Option<T> {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        self.is_some().put(to)?;
        self.iter().try_for_each(|item| item.put(to))
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(if bool::take(from)? {
            Some(T::take(from)?)
        } else {
            None
        })
    }
}

impl Recorded for NodePath {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        let ReceiptNodePath { item, components } = receipt_path(self, to.names.items)?;
        let next = u32::try_from(to.items.len()).ok()?;
        let number = *to.items.entry(item.clone()).or_insert(next);
        number.put(to)?;
        if number == next {
            item.put(to)?;
        }
        components.put(to)
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        let number = usize::try_from(u32::take(from)?).ok()?;
        if number == from.items.len() {
            let item = String::take(from)?;
            from.items.push(item);
        }
        let item = from.items.get(number)?.clone();
        let components = Vec::take(from)?;
        unit_path(&ReceiptNodePath { item, components }, from.names.items)
    }
}

/// A struct whose every field is recorded, in the order written here.
macro_rules! recorded_struct {
    ($type:ident { $($field:ident),* $(,)? }) => {
        impl Recorded for $type {
            fn put(&self, to: &mut Writer<'_>) -> Option<()> {
                let Self { $($field),* } = self;
                $($field.put(to)?;)*
                Some(())
            }
            fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
                Some(Self { $($field: Recorded::take(from)?),* })
            }
        }
    };
}

/// An enum whose every variant is recorded, by the number written here.
macro_rules! recorded_enum {
    ($type:ident { $($number:literal => $variant:ident $(($item:ident))? $({ $($field:ident),* })?),* $(,)? }) => {
        impl Recorded for $type {
            fn put(&self, to: &mut Writer<'_>) -> Option<()> {
                match self {
                    $(Self::$variant $(($item))? $({ $($field),* })? => {
                        <u8 as Recorded>::put(&$number, to)?;
                        $($item.put(to)?;)?
                        $($($field.put(to)?;)*)?
                    })*
                }
                Some(())
            }
            fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
                Some(match u8::take(from)? {
                    $($number => Self::$variant $(({
                        let $item = Recorded::take(from)?;
                        $item
                    }))? $({ $($field: Recorded::take(from)?),* })?,)*
                    _ => return None,
                })
            }
        }
    };
}

recorded_struct!(KeptPermissions { permissions, asked });
recorded_struct!(KeptAnswer { summary, asked });
recorded_struct!(Summary { by, reads_measure });
recorded_struct!(Permissions {
    pairs,
    loops,
    runs,
    storage,
    unplaced,
    added
});
recorded_struct!(AddedPair {
    first,
    second,
    conflict
});
recorded_struct!(AddedConflict { read, write });
recorded_enum!(AddedRead {
    0 => Loop { inner, update },
    1 => Formation(node),
    2 => Call { call, argument, run },
    3 => Copy { call, argument, exact, word },
});
recorded_struct!(CopiedWord { steps, end });
recorded_enum!(CopiedEnd {
    0 => Measure(measure),
    1 => Pointer,
    2 => Below,
});
recorded_enum!(CheckedMeasure {
    0 => Length,
    1 => Capacity,
    2 => Head,
    3 => Pages,
    4 => Bytes,
});
recorded_enum!(KeptStep {
    0 => Field(field),
    1 => Payload { variant, field },
    2 => Deref,
    3 => Element,
});
recorded_struct!(PairPermission {
    first,
    second,
    verdict
});
recorded_struct!(LoopPermission {
    node,
    verdict,
    cells,
    shared,
    outlives,
    entered,
    added,
    apart
});
recorded_struct!(Overlapping {
    first,
    second,
    disposition
});
recorded_struct!(AccessSite { node, kind });
recorded_struct!(Cell { node, accumulation });
recorded_struct!(SharedWrite { node, argument });
recorded_struct!(CallStoragePair {
    first,
    second,
    first_name,
    second_name,
    conflict,
    ledger
});
recorded_struct!(CallStorageConflict {
    releasing,
    released,
    borrowed
});
recorded_struct!(ConflictEnd {
    known,
    source,
    owner,
    end
});
recorded_struct!(End { node, kind });
recorded_enum!(Verdict { 0 => Granted, 1 => NotGranted(overlapping), 2 => Excluded(exclusion), 3 => Rests(resting) });
recorded_enum!(Exclusion { 0 => MayWait, 1 => OneWordCell, 2 => SharedHandle, 3 => Leaves });
recorded_enum!(Disposition { 0 => Refuted, 1 => Open, 2 => OverCeiling(ceiling) });
recorded_enum!(Ceiling { 0 => Atoms, 1 => Instances });
recorded_enum!(AccessKind { 0 => Read, 1 => Write, 2 => Consume });
recorded_enum!(PairSide { 0 => First, 1 => Second });
recorded_enum!(EndKind {
    0 => Argument(position),
    1 => Formation,
    2 => OwnerSlot(loaded),
    3 => EnteredMap,
    4 => MovedOwner,
    5 => Displaced,
    6 => Unknown,
});
recorded_enum!(IntegerType { 0 => I8, 1 => I16, 2 => I32, 3 => I64, 4 => U8, 5 => U16, 6 => U32, 7 => U64 });
recorded_enum!(FloatType { 0 => F32, 1 => F64 });

impl Recorded for Resting {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        match self {
            Self::Obligation { at, what } => {
                0_u8.put(to)?;
                at.put(to)?;
                what.clone().into_owned().put(to)
            }
            Self::Paths { at, first, second } => {
                1_u8.put(to)?;
                at.put(to)?;
                first.put(to)?;
                second.put(to)
            }
            Self::Separation { of, overlapping } => {
                2_u8.put(to)?;
                of.put(to)?;
                overlapping.put(to)
            }
            Self::Unjudged(why) => {
                3_u8.put(to)?;
                why.clone().into_owned().put(to)
            }
            // Its reason may name ids of this check.
            Self::Failed(_) => None,
        }
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(match u8::take(from)? {
            0 => Self::Obligation {
                at: Recorded::take(from)?,
                what: String::take(from)?.into(),
            },
            1 => Self::Paths {
                at: Recorded::take(from)?,
                first: Recorded::take(from)?,
                second: Recorded::take(from)?,
            },
            2 => Self::Separation {
                of: Recorded::take(from)?,
                overlapping: Recorded::take(from)?,
            },
            3 => Self::Unjudged(String::take(from)?.into()),
            _ => return None,
        })
    }
}

impl Recorded for Apart {
    /// Every certificate of an accepted function holds.
    fn put(&self, _: &mut Writer<'_>) -> Option<()> {
        (*self == Self::Holds).then_some(())
    }
    fn take(_: &mut Reader<'_, '_>) -> Option<Self> {
        Some(Self::Holds)
    }
}

impl Recorded for Accumulation {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        match self {
            Self::Row(row) => {
                0_u8.put(to)?;
                (*row).to_owned().put(to)
            }
            Self::Mark(Marked::Constant(value)) => {
                1_u8.put(to)?;
                value.put(to)
            }
            // The number its function's state gives the value, which only
            // tells one mark of that function from another.
            Self::Mark(Marked::Value(value)) => {
                2_u8.put(to)?;
                value.0.put(to)
            }
        }
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(match u8::take(from)? {
            0 => Self::Row(identity_row_spelled(&String::take(from)?)?),
            1 => Self::Mark(Marked::Constant(Recorded::take(from)?)),
            2 => Self::Mark(Marked::Value(ValueId(Recorded::take(from)?))),
            _ => return None,
        })
    }
}

impl Recorded for Asked {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        self.len().put(to)?;
        self.iter().try_for_each(|((callee, position), answer)| {
            spelling_of(&to.names.functions, *callee)?.put(to)?;
            position.put(to)?;
            answer.put(to)
        })
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        let mut asked = BTreeMap::new();
        for _ in 0..usize::take(from)? {
            let callee = String::take(from)?;
            let question = (
                from.names.functions.ordinal(&callee)?,
                Recorded::take(from)?,
            );
            if asked.insert(question, Recorded::take(from)?).is_some() {
                return None;
            }
        }
        Some(asked)
    }
}

/// A type a constant can have.
impl Recorded for CheckedType {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        match self {
            Self::Unit => 0_u8.put(to),
            Self::Bool => 1_u8.put(to),
            Self::Integer(ty) => {
                2_u8.put(to)?;
                ty.put(to)
            }
            Self::Float(ty) => {
                3_u8.put(to)?;
                ty.put(to)
            }
            Self::Nominal(id) => {
                4_u8.put(to)?;
                spelling_of(&to.names.nominals, id.0)?.put(to)
            }
            Self::Array { element, length } => {
                5_u8.put(to)?;
                to.names.elements.get(element.index())?.put(to)?;
                length.value()?.put(to)
            }
            Self::Generic(_)
            | Self::GenericInt(_)
            | Self::GenericFloat(_)
            | Self::Buffer { .. }
            | Self::Window { .. }
            | Self::Segments { .. }
            | Self::KeySet
            | Self::Entries { .. } => None,
        }
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(match u8::take(from)? {
            0 => Self::Unit,
            1 => Self::Bool,
            2 => Self::Integer(Recorded::take(from)?),
            3 => Self::Float(Recorded::take(from)?),
            4 => Self::Nominal(NominalId(
                from.names.nominals.ordinal(&String::take(from)?)?,
            )),
            5 => {
                let element = Self::take(from)?;
                let index = from
                    .names
                    .elements
                    .iter()
                    .position(|known| *known == element)?;
                Self::Array {
                    element: CheckedElement(u32::try_from(index).ok()?),
                    length: CheckedConst::Value(Recorded::take(from)?),
                }
            }
            _ => return None,
        })
    }
}

impl Recorded for CheckedValue {
    fn put(&self, to: &mut Writer<'_>) -> Option<()> {
        match self {
            Self::Unit => 0_u8.put(to),
            Self::Bool(value) => {
                1_u8.put(to)?;
                value.put(to)
            }
            Self::Integer { ty, bits } => {
                2_u8.put(to)?;
                ty.put(to)?;
                bits.put(to)
            }
            Self::Float { ty, bits } => {
                3_u8.put(to)?;
                ty.put(to)?;
                bits.put(to)
            }
            Self::Array { ty, elements } => {
                4_u8.put(to)?;
                ty.put(to)?;
                elements.put(to)
            }
            Self::Struct { ty, fields } => {
                5_u8.put(to)?;
                ty.put(to)?;
                fields.put(to)
            }
            Self::Enum {
                ty,
                variant,
                fields,
            } => {
                6_u8.put(to)?;
                ty.put(to)?;
                variant.put(to)?;
                fields.put(to)
            }
            // A value of a type parameter: no concrete function has one.
            Self::ConstGeneric { .. } | Self::NumericIdentity { .. } => None,
        }
    }
    fn take(from: &mut Reader<'_, '_>) -> Option<Self> {
        Some(match u8::take(from)? {
            0 => Self::Unit,
            1 => Self::Bool(Recorded::take(from)?),
            2 => Self::Integer {
                ty: Recorded::take(from)?,
                bits: Recorded::take(from)?,
            },
            3 => Self::Float {
                ty: Recorded::take(from)?,
                bits: Recorded::take(from)?,
            },
            4 => Self::Array {
                ty: Recorded::take(from)?,
                elements: Recorded::take(from)?,
            },
            5 => Self::Struct {
                ty: Recorded::take(from)?,
                fields: Recorded::take(from)?,
            },
            6 => Self::Enum {
                ty: Recorded::take(from)?,
                variant: Recorded::take(from)?,
                fields: Recorded::take(from)?,
            },
            _ => return None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(spellings: &[&str]) -> SpellingTable {
        SpellingTable::new(
            spellings
                .iter()
                .map(|name| Some((*name).to_owned()))
                .collect(),
        )
    }

    fn items(items: [&str; 2]) -> ItemSpellings {
        ItemSpellings {
            key: table(&items),
            node: table(&items),
        }
    }

    /// A check's names: its items, two functions, and nominal types in the
    /// order given.
    fn names<'c>(
        items: &'c ItemSpellings,
        nominals: &[&str],
        elements: &'c [CheckedType],
    ) -> RecordNames<'c> {
        RecordNames {
            items,
            functions: table(&["main", "mark"]),
            nominals: table(nominals),
            elements,
        }
    }

    fn at(item: u32, rest: &[u32]) -> NodePath {
        let mut components = vec![item];
        components.extend_from_slice(rest);
        NodePath { components }
    }

    fn nominal(id: u32) -> CheckedType {
        CheckedType::Nominal(NominalId(id))
    }

    /// A struct constant that holds an array of the struct `id`'s.
    fn mark(id: u32, bits: u64) -> CheckedValue {
        CheckedValue::Struct {
            ty: nominal(id),
            fields: vec![
                CheckedValue::Integer {
                    ty: IntegerType::U64,
                    bits,
                },
                CheckedValue::Array {
                    ty: CheckedType::Array {
                        element: CheckedElement(id),
                        length: CheckedConst::Value(1),
                    },
                    elements: vec![CheckedValue::Enum {
                        ty: nominal(id),
                        variant: 1,
                        fields: vec![CheckedValue::Bool(true)],
                    }],
                },
            ],
        }
    }

    fn kept(item: u32, id: u32, bits: u64) -> KeptPermissions {
        let by = Accumulation::Mark(Marked::Constant(mark(id, bits)));
        let site = |rest: &[u32]| AccessSite {
            node: at(item, rest),
            kind: AccessKind::Consume,
        };
        let overlapping = Overlapping {
            first: site(&[1]),
            second: site(&[2, 3]),
            disposition: Disposition::OverCeiling(Ceiling::Instances),
        };
        let end = |kind| ConflictEnd {
            known: true,
            source: at(item, &[4]),
            owner: false,
            end: End {
                node: at(item, &[5]),
                kind,
            },
        };
        let pair = |verdict| PairPermission {
            first: at(item, &[1]),
            second: at(1 - item, &[2]),
            verdict,
        };
        KeptPermissions {
            permissions: Permissions {
                pairs: vec![
                    pair(Verdict::Granted),
                    pair(Verdict::NotGranted(overlapping.clone())),
                    pair(Verdict::Excluded(Exclusion::Leaves)),
                    pair(Verdict::Rests(Resting::Obligation {
                        at: at(item, &[7]),
                        what: "a separation".into(),
                    })),
                    pair(Verdict::Rests(Resting::Paths {
                        at: at(item, &[7]),
                        first: "a".to_owned(),
                        second: "b".to_owned(),
                    })),
                    pair(Verdict::Rests(Resting::Separation {
                        of: at(item, &[7]),
                        overlapping: Some(overlapping),
                    })),
                    pair(Verdict::Rests(Resting::Unjudged(
                        "no walk reached it".into(),
                    ))),
                ],
                loops: vec![LoopPermission {
                    node: at(item, &[8]),
                    verdict: Verdict::Granted,
                    cells: vec![
                        Cell {
                            node: at(item, &[9]),
                            accumulation: by.clone(),
                        },
                        Cell {
                            node: at(item, &[9]),
                            accumulation: Accumulation::Row("+wrap"),
                        },
                        Cell {
                            node: at(item, &[9]),
                            accumulation: Accumulation::Mark(Marked::Value(ValueId(6))),
                        },
                    ],
                    shared: vec![SharedWrite {
                        node: at(item, &[9]),
                        argument: Some(2),
                    }],
                    outlives: true,
                    entered: vec![at(item, &[9])],
                    added: vec![
                        AddedConflict {
                            read: AddedRead::Loop {
                                inner: at(item, &[8, 1]),
                                update: SharedWrite {
                                    node: at(item, &[9]),
                                    argument: None,
                                },
                            },
                            write: Some(at(item, &[10])),
                        },
                        AddedConflict {
                            read: AddedRead::Formation(at(item, &[11])),
                            write: None,
                        },
                        AddedConflict {
                            read: AddedRead::Copy {
                                call: at(item, &[12]),
                                argument: 0,
                                exact: 1,
                                word: CopiedWord {
                                    steps: vec![KeptStep::Element, KeptStep::Field(1)],
                                    end: CopiedEnd::Measure(CheckedMeasure::Length),
                                },
                            },
                            write: Some(at(item, &[10])),
                        },
                    ],
                    apart: Some(Apart::Holds),
                }],
                runs: vec![vec![at(item, &[1]), at(item, &[2])]],
                storage: vec![CallStoragePair {
                    first: at(item, &[1]),
                    second: at(item, &[2]),
                    first_name: "one".to_owned(),
                    second_name: "two".to_owned(),
                    conflict: Some(CallStorageConflict {
                        releasing: PairSide::Second,
                        released: end(EndKind::Argument(3)),
                        borrowed: end(EndKind::OwnerSlot(1)),
                    }),
                    ledger: String::new(),
                }],
                unplaced: 4,
                added: vec![AddedPair {
                    first: at(item, &[1]),
                    second: at(1 - item, &[2]),
                    conflict: AddedConflict {
                        read: AddedRead::Call {
                            call: at(item, &[1]),
                            argument: 1,
                            run: vec![
                                KeptStep::Field(3),
                                KeptStep::Payload {
                                    variant: 1,
                                    field: 0,
                                },
                                KeptStep::Deref,
                                KeptStep::Element,
                            ],
                        },
                        write: Some(at(1 - item, &[2])),
                    },
                }],
            },
            asked: BTreeMap::from([
                (
                    (1, 0),
                    Some(Summary {
                        by,
                        reads_measure: true,
                    }),
                ),
                ((0, 2), None),
            ]),
        }
    }

    /// [MOD-8] A record read by a check that numbers items and types in
    /// another order names the same items and types there, and two marks that
    /// differ stay different.
    #[test]
    fn a_record_is_rebound_to_the_ids_of_the_check_that_reads_it() {
        let elements = [nominal(0), nominal(1)];
        let (before, after) = (items(["a", "b"]), items(["b", "a"]));
        let written = names(&before, &["Shade", "Other"], &elements);
        let read = names(&after, &["Unrelated", "Shade"], &elements);
        let bytes = encoded(&kept(0, 0, 5), &written).expect("every part has a name");
        assert_eq!(decoded(&bytes, &written), Some(kept(0, 0, 5)));
        assert_eq!(decoded(&bytes, &read), Some(kept(1, 1, 5)));
        assert_ne!(decoded(&bytes, &read), Some(kept(1, 1, 6)));
        // A record cut short, or with more after it, holds nothing.
        assert_eq!(
            decoded::<KeptPermissions>(&bytes[..bytes.len() - 1], &written),
            None
        );
        assert_eq!(
            decoded::<KeptPermissions>(&[bytes.as_slice(), &[0]].concat(), &written),
            None
        );
    }

    /// What several things share a name of, or what has none, is not recorded.
    #[test]
    fn what_has_no_name_of_its_own_is_in_no_record() {
        let elements = [nominal(0), nominal(1)];
        let items = items(["a", "b"]);
        let shared = names(&items, &["Shade", "Shade"], &elements);
        assert_eq!(encoded(&mark(0, 5), &shared), None);
        let written = names(&items, &["Shade", "Other"], &elements);
        assert_eq!(encoded(&nominal(2), &written), None);
        assert_eq!(
            encoded(
                &Verdict::Rests(Resting::Failed("block 3".to_owned())),
                &written
            ),
            None
        );
        let gone = names(&items, &["Other", "Last"], &elements);
        let bytes = encoded(&mark(0, 5), &written).expect("every part has a name");
        assert_eq!(decoded::<CheckedValue>(&bytes, &gone), None);
    }

    /// The rows an accumulation can have are the ones a record reads back.
    #[test]
    fn every_identity_row_is_read_back() {
        for row in [
            "+wrap", "*wrap", "+sat", "imin", "imax", "iand", "ior", "ixor", "band", "bor", "bxor",
        ] {
            assert_eq!(identity_row_spelled(row), Some(row));
        }
        assert_eq!(identity_row_spelled("+"), None);
    }
}
