//! Runtime value uses shared by capture selection, CFG transfer, storage and emission.

use super::{IrDrop, IrDropSubject, IrInstruction, IrOperation, IrTerminator, IrValueId};

fn copied(value: &IrValueId) -> IrValueId {
    *value
}

impl IrDrop {
    fn operand_mut(&mut self) -> &mut IrValueId {
        match &mut self.subject {
            IrDropSubject::Value(value) | IrDropSubject::Place(value) => value,
        }
    }
}

// The read and rewrite views share one exhaustive operand classification.
// Rewriting definitions, block targets and non-executable metadata belongs to
// the CFG transfer, not to this inventory of runtime uses.
macro_rules! instruction_operands {
    ($instruction:expr, $iter:ident, $value:path, $drop:ident, $operation:ident) => {
        match $instruction {
            IrInstruction::Define { operation, .. } => operation.$operation(),
            IrInstruction::StoreSlice {
                slice,
                index,
                value,
            } => {
                vec![$value(slice), $value(index), $value(value)]
            }
            IrInstruction::IndexedMark {
                address, private, ..
            } => vec![$value(address), $value(private)],
            IrInstruction::Store { address, value, .. } => {
                vec![$value(address), $value(value)]
            }
            IrInstruction::Drops(drops) => drops.$iter().map(|drop| drop.$drop()).collect(),
            IrInstruction::Analysis(instruction) => instruction.$operation(),
        }
    };
}

impl IrInstruction {
    pub(crate) fn operands(&self) -> Vec<IrValueId> {
        instruction_operands!(self, iter, copied, operand, operands)
    }

    pub(crate) fn remap_operands(&mut self, mut remap: impl FnMut(IrValueId) -> IrValueId) {
        let operands: Vec<&mut IrValueId> = instruction_operands!(
            self,
            iter_mut,
            std::convert::identity,
            operand_mut,
            operands_mut
        );
        for value in operands {
            *value = remap(*value);
        }
    }
}

macro_rules! terminator_operands {
    ($terminator:expr, $iter:ident, $value:path, $drop:ident) => {
        match $terminator {
            IrTerminator::Unreachable => Vec::new(),
            IrTerminator::Jump {
                arguments, drops, ..
            } => arguments
                .$iter()
                .map($value)
                .chain(drops.$iter().map(|drop| drop.$drop()))
                .collect(),
            IrTerminator::Match { scrutinee, .. }
            | IrTerminator::IntegerMatch { scrutinee, .. } => vec![$value(scrutinee)],
            IrTerminator::Return { value, drops } => std::iter::once($value(value))
                .chain(drops.$iter().map(|drop| drop.$drop()))
                .collect(),
        }
    };
}

impl IrTerminator {
    pub(crate) fn operands(&self) -> Vec<IrValueId> {
        terminator_operands!(self, iter, copied, operand)
    }

    pub(crate) fn remap_operands(&mut self, mut remap: impl FnMut(IrValueId) -> IrValueId) {
        let operands: Vec<&mut IrValueId> =
            terminator_operands!(self, iter_mut, std::convert::identity, operand_mut);
        for value in operands {
            *value = remap(*value);
        }
    }
}

macro_rules! operation_operands {
    ($operation:expr, $iter:ident, $value:path) => {
        match $operation {
            IrOperation::Constant(_)
            | IrOperation::UnusedReference
            | IrOperation::ConstantAddress { .. }
            | IrOperation::Window
            | IrOperation::ContextJoin { .. }
            | IrOperation::SnapshotAtomicBegin
            | IrOperation::SnapshotAtomicEnd
            | IrOperation::StatementOpen { .. }
            | IrOperation::StatementBegin { .. }
            | IrOperation::StatementEnd { .. }
            | IrOperation::SharedNew { .. }
            | IrOperation::DecisionCellNew { .. }
            | IrOperation::TableEntrySlot { .. }
            | IrOperation::TableUnlockEntry { .. }
            | IrOperation::TableHoldRead { .. }
            | IrOperation::AtomicGroupTake { .. }
            | IrOperation::AtomicGroupAcquire { .. }
            | IrOperation::AtomicGroupRelease { .. }
            | IrOperation::TableHoldWhole { .. }
            | IrOperation::TableHoldTake { .. }
            | IrOperation::TableHoldRelease { .. }
            | IrOperation::WatchBegin { .. }
            | IrOperation::WatchPark { .. } => Vec::new(),
            IrOperation::Call { arguments, .. }
            | IrOperation::ContextStart { arguments, .. }
            | IrOperation::ContextStartBound { arguments, .. }
            | IrOperation::Integer { arguments, .. }
            | IrOperation::Float { arguments, .. }
            | IrOperation::Boolean { arguments, .. } => arguments.$iter().map($value).collect(),
            IrOperation::ValueEquality { arguments, .. } => arguments.$iter().map($value).collect(),
            IrOperation::NumericConversion { value, .. }
            | IrOperation::Reinterpret { value, .. }
            | IrOperation::ArrayFill { value, .. }
            | IrOperation::FullArrayConversion { value }
            | IrOperation::BoxNew { value, .. }
            | IrOperation::BoxDeref { value, .. }
            | IrOperation::RuntimeBoxPayload { owner: value, .. }
            | IrOperation::RuntimeBoxOwner { payload: value, .. }
            | IrOperation::AddressOf { value, .. }
            | IrOperation::ContextAwait { start: value, .. }
            | IrOperation::SharedState { object: value, .. }
            | IrOperation::SharedRetain { object: value, .. }
            | IrOperation::SharedCountOut { object: value }
            | IrOperation::SharedFree { object: value }
            | IrOperation::DecisionCell { object: value, .. }
            | IrOperation::SharedAcquire { object: value }
            | IrOperation::SharedTake { object: value }
            | IrOperation::SharedUnlock { object: value, .. }
            | IrOperation::ConcurrentHashMapNew {
                capacity: value, ..
            }
            | IrOperation::MapNew {
                capacity: value, ..
            }
            | IrOperation::MapSettle { table: value }
            | IrOperation::MapTakeContents { table: value }
            | IrOperation::MapClear { table: value }
            | IrOperation::AtomicGroupTarget { object: value, .. }
            | IrOperation::ConcurrentHashMapCount { table: value }
            | IrOperation::ConcurrentHashMapClear { table: value }
            | IrOperation::TableHoldBegin { table: value, .. }
            | IrOperation::TableHoldKey { key: value, .. }
            | IrOperation::TableHoldKeys { set: value, .. }
            | IrOperation::TableHoldSlot {
                position: value, ..
            }
            | IrOperation::KeySetNew { capacity: value }
            | IrOperation::KeySetBytes { set: value }
            | IrOperation::EntriesOfHold { set: value, .. }
            | IrOperation::EntriesCount { entries: value }
            | IrOperation::EntriesSet { entries: value }
            | IrOperation::WatchTable { table: value, .. } => vec![$value(value)],
            // A wake test reads its state, field addresses and captured
            // operands where the watch registers.
            IrOperation::SharedWatch { object, test, .. }
            | IrOperation::WatchObject { object, test, .. } => std::iter::once($value(object))
                .chain(test.$iter().flat_map(|test| test.values.$iter().map($value)))
                .collect(),
            IrOperation::ConcurrentHashMapSwap { first, second } => {
                vec![$value(first), $value(second)]
            }
            IrOperation::TableHeldEntries {
                table, set: key, ..
            }
            | IrOperation::MapOwnEntries {
                table, set: key, ..
            }
            | IrOperation::MapOwnEntry { table, key, .. }
            | IrOperation::TableHeldEntry { table, key, .. }
            | IrOperation::TableLockEntry { table, key, .. } => vec![$value(table), $value(key)],
            IrOperation::EntriesSlot { entries, offset } => {
                vec![$value(entries), $value(offset)]
            }
            IrOperation::KeySetInsert { set, key } => vec![$value(set), $value(key)],
            IrOperation::ConcurrentHashMapScan {
                table,
                cursor,
                count,
                set,
            } => vec![$value(table), $value(cursor), $value(count), $value(set)],
            IrOperation::ConcurrentHashMapScanWithin {
                table,
                cursor,
                count,
                limit,
                set,
            } => vec![
                $value(table),
                $value(cursor),
                $value(count),
                $value(limit),
                $value(set),
            ],
            IrOperation::KeySetReadKey { set, index, out } => {
                vec![$value(set), $value(index), $value(out)]
            }
            IrOperation::ArrayIndex { root, offset, .. } => vec![$value(root), $value(offset)],
            IrOperation::BufferFill { length, value, .. } => vec![$value(length), $value(value)],
            IrOperation::SegmentsFill { lengths, value, .. } => {
                vec![$value(lengths), $value(value)]
            }
            IrOperation::SegmentsMeasure { segments } | IrOperation::SegmentsAll { segments } => {
                vec![$value(segments)]
            }
            IrOperation::PagedPageLen { .. } => vec![],
            IrOperation::PagedPage { paged, index } => vec![$value(paged), $value(index)],
            IrOperation::SegmentSlice { segments, index } => vec![$value(segments), $value(index)],
            IrOperation::SliceFromBuffer { buffer } => vec![$value(buffer)],
            IrOperation::ContainerMeasure { container, .. } => vec![$value(container)],
            IrOperation::RunIndex { run, offset, .. } => vec![$value(run), $value(offset)],
            IrOperation::RunBoundary { run, value, .. } => std::iter::once($value(run))
                .chain(value.$iter().map($value))
                .collect(),
            IrOperation::RunTaken { run, .. }
            | IrOperation::RunClear { run }
            | IrOperation::SliceFromRun { run, .. } => {
                vec![$value(run)]
            }
            IrOperation::RunShift { run, index, .. } => vec![$value(run), $value(index)],
            IrOperation::RunInsert { run, index, value } => {
                vec![$value(run), $value(index), $value(value)]
            }
            IrOperation::RunTransfer {
                destination,
                source,
                index,
            } => {
                vec![$value(destination), $value(source), $value(index)]
            }
            IrOperation::WindowBlockNew { capacity, .. } => vec![$value(capacity)],
            IrOperation::WindowGrow { cell, capacity, .. } => vec![$value(cell), $value(capacity)],
            IrOperation::CellFree { value, .. } => vec![$value(value)],
            IrOperation::SliceRange { slice, start, end }
            | IrOperation::IndexedRange {
                slice, start, end, ..
            } => {
                vec![$value(slice), $value(start), $value(end)]
            }
            IrOperation::BufferProbeSkip {
                buffer,
                index,
                limit,
                needles,
            } => [$value(buffer), $value(index), $value(limit)]
                .into_iter()
                .chain(needles.$iter().map($value))
                .collect(),
            IrOperation::IndexedAddress {
                slice,
                offset,
                private,
                ..
            } => vec![$value(slice), $value(offset), $value(private)],
            IrOperation::IndexedBlocks { address } => vec![$value(address)],
            IrOperation::IndexedBlock { blocks } => vec![$value(blocks)],
            IrOperation::IndexedReference { original, roots } => std::iter::once($value(original))
                .chain(
                    roots
                        .$iter()
                        .map(|crate::ir::IrIndexedRootReference { block, .. }| $value(block)),
                )
                .collect(),
            IrOperation::SliceMeasure { slice } => vec![$value(slice)],
            IrOperation::SliceIndex { slice, offset, .. }
            | IrOperation::SliceAddress { slice, offset, .. } => {
                vec![$value(slice), $value(offset)]
            }
            IrOperation::ConstructStruct { fields, .. }
            | IrOperation::ConstructEnum { fields, .. } => fields.$iter().map($value).collect(),
            IrOperation::ProjectStruct { aggregate, .. }
            | IrOperation::ProjectVariant { aggregate, .. } => {
                vec![$value(aggregate)]
            }
            IrOperation::InsertStruct {
                aggregate, value, ..
            } => vec![$value(aggregate), $value(value)],
            IrOperation::Load { address, .. } => vec![$value(address)],
            IrOperation::ProjectAddress {
                address,
                projection,
            } => match projection {
                super::IrPlaceStep::Field { .. }
                | super::IrPlaceStep::Measure { .. }
                | super::IrPlaceStep::BoxReferent { .. }
                | super::IrPlaceStep::EnumVariant { .. } => vec![$value(address)],
                super::IrPlaceStep::RunElement { offset, .. }
                | super::IrPlaceStep::ArrayElement { offset, .. }
                | super::IrPlaceStep::BufferElement { offset, .. } => {
                    vec![$value(address), $value(offset)]
                }
            },
            IrOperation::LoopSplit {
                seed,
                lower,
                upper,
                captures,
                ..
            } => [$value(seed), $value(lower), $value(upper)]
                .into_iter()
                .chain(captures.$iter().map($value))
                .collect(),
        }
    };
}

impl IrOperation {
    /// Every runtime value read, including allocation inputs and loop captures.
    /// New operations must specify their uses before any consumer compiles.
    pub(crate) fn operands(&self) -> Vec<IrValueId> {
        operation_operands!(self, iter, copied)
    }

    pub(crate) fn operands_mut(&mut self) -> Vec<&mut IrValueId> {
        operation_operands!(self, iter_mut, std::convert::identity)
    }
}
