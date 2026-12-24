//! Shared objects, keyed tables and key sets [SHARE-1], and the locks of
//! atomic statements [SHARE-2, SHARE-3].
//!
//! A handle is one pointer to the object, whose runtime header in the
//! completion bridge precedes its state at [`SHARED_STATE_OFFSET`]. A table
//! is one pointer to the runtime's index, a key set its count and a pointer
//! to the runtime's store. A statement takes the object's own lock for
//! writing and locks the entries of its tables through records the frame
//! keeps (compiler/waiting-contexts/state-locks), reserved once in the entry
//! block. Each take may suspend its frame exactly as a join does, holding
//! what the statement already took, and asks again when the frame resumes. A guard that reads false watches what it read,
//! which suspends, and the lowering takes the units again when the frame
//! resumes.
//!
//! [`SHARED_STATE_OFFSET`]: crate::backend::SHARED_STATE_OFFSET

use std::collections::BTreeMap;
use std::fmt::Write;

use super::frames::{HANDLE, labels};
use super::*;
use crate::{IrRecord, IrRecordKind, IrShared, IrWakeTest};

/// The frame storage of one record, by its kind.
fn record_storage(kind: IrRecordKind) -> String {
    match kind {
        IrRecordKind::AtomicGroup { count } => format!("[{count} x {{ ptr, ptr, i32, i32 }}]"),
        IrRecordKind::TableEntry => format!("[{} x i8]", crate::backend::TABLE_ENTRY_SIZE),
        IrRecordKind::TableHold => format!("[{} x i8]", crate::backend::TABLE_HOLD_SIZE),
        IrRecordKind::Watch => format!("[{} x i8]", crate::backend::WATCH_SIZE),
        IrRecordKind::Cleared => "ptr".to_owned(),
    }
}

/// The name of a record's storage.
fn record_name(record: IrRecord) -> String {
    format!("%wf.record.{}", record.index())
}

/// The frame word in which a lock of one entry keeps its slot's address.
fn record_slot_name(record: IrRecord) -> String {
    format!("%wf.record.{}.slot", record.index())
}

/// The frame word that keeps a suspended statement's prepared snapshot jobs.
const SNAPSHOT_PENDING: &str = "%wf.snapshot.pending";

/// The scratch place the runtime writes an entries selection's hold and
/// first position to before they are part of a value.
fn selection_scratch_name(result: IrValueId) -> String {
    format!("%wf.selection.v{}", result.ordinal())
}

/// The scratch place a new key set is written to before it is a value.
fn key_set_scratch_name(result: IrValueId) -> String {
    format!("%wf.keyset.v{}", result.ordinal())
}

/// The entry-block lines that reserve every record a function's statements
/// keep, the scratch place of each new key set and each entries selection to
/// write, the storage of each wake test, and the word a suspended statement
/// keeps its snapshot jobs in, once per call.
pub(super) fn record_prelude(program: &IrProgram, function: &IrFunction) -> String {
    let mut records = BTreeMap::new();
    let mut scratch = Vec::new();
    let mut selections = Vec::new();
    let mut tests = Vec::new();
    for instruction in function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
    {
        let IrInstruction::Define {
            result, operation, ..
        } = instruction
        else {
            continue;
        };
        if let IrOperation::SharedWatch { test: Some(test), .. }
        | IrOperation::WatchObject { test: Some(test), .. } = operation
        {
            tests.push((*result, test));
        }
        let record = match operation {
            IrOperation::TableLockEntry { record, .. }
            | IrOperation::TableEntrySlot { record, .. }
            | IrOperation::TableUnlockEntry { record, .. }
            | IrOperation::TableHoldBegin { record, .. }
            | IrOperation::TableHoldKey { record, .. }
            | IrOperation::TableHoldKeys { record, .. }
            | IrOperation::AtomicGroupTarget { record, .. }
            | IrOperation::AtomicGroupTake { record }
            | IrOperation::AtomicGroupAcquire { record }
            | IrOperation::AtomicGroupRelease { record, .. }
            | IrOperation::TableHoldRead { record }
            | IrOperation::TableHoldWhole { record }
            | IrOperation::TableHoldTake { record, .. }
            | IrOperation::TableHoldSlot { record, .. }
            | IrOperation::TableHoldRelease { record, .. }
            | IrOperation::EntriesOfHold { hold: record, .. }
            | IrOperation::WatchBegin { record }
            | IrOperation::WatchObject { record, .. }
            | IrOperation::WatchTable { record, .. }
            | IrOperation::WatchPark { record, .. }
            | IrOperation::StatementOpen { record }
            | IrOperation::StatementBegin { record }
            | IrOperation::StatementEnd { record } => *record,
            IrOperation::KeySetNew { .. } => {
                scratch.push(*result);
                continue;
            }
            IrOperation::TableHeldEntries { write: true, .. } => {
                selections.push(*result);
                continue;
            }
            _ => continue,
        };
        records.insert(record.index(), record);
    }
    let mut prelude = String::new();
    if snapshot::required(program) && takes_a_target(function) {
        prelude.push_str(&format!(
            "  {SNAPSHOT_PENDING} = alloca ptr, align 8\n  store ptr null, ptr {SNAPSHOT_PENDING}, align 8\n"
        ));
    }
    for block in function.blocks() {
        for instruction in block.instructions() {
            if let IrInstruction::Define {
                result,
                operation: IrOperation::ConcurrentHashMapScanWithin { .. },
                ..
            } = instruction
            {
                prelude.push_str(&format!(
                    "  %scan.needs.{} = alloca i32, align 4\n",
                    result.index()
                ));
            }
        }
    }
    for record in records.values() {
        prelude.push_str(&format!(
            "  {} = alloca {}, align 8\n",
            record_name(*record),
            record_storage(record.kind())
        ));
        if record.kind() == IrRecordKind::TableEntry {
            prelude.push_str(&format!(
                "  {} = alloca ptr, align 8\n",
                record_slot_name(*record)
            ));
        }
    }
    for result in scratch {
        prelude.push_str(&format!(
            "  {} = alloca {{ i64, ptr }}, align 8\n",
            key_set_scratch_name(result)
        ));
    }
    for result in selections {
        prelude.push_str(&format!(
            "  {} = alloca {{ ptr, i64 }}, align 8\n",
            selection_scratch_name(result)
        ));
    }
    for (result, test) in tests {
        prelude.push_str(&super::wake::wake_test_storage(
            result,
            test.callback.is_some(),
        ));
        if test.callback.is_some() {
            prelude.push_str(&format!(
                "  {}.captures = alloca [{} x i64], align 8\n",
                super::wake::wake_test_name(result),
                test.values.len().saturating_sub(1).max(1),
            ));
        }
    }
    prelude
}

/// Whether a statement of `function` takes a target, which may suspend it.
fn takes_a_target(function: &IrFunction) -> bool {
    function
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .any(|instruction| {
            matches!(
                instruction,
                IrInstruction::Define {
                    operation: IrOperation::SharedAcquire { .. }
                        | IrOperation::SharedTake { .. }
                        | IrOperation::AtomicGroupTake { .. }
                        | IrOperation::AtomicGroupAcquire { .. }
                        | IrOperation::TableLockEntry { .. }
                        | IrOperation::TableHoldTake { .. },
                    ..
                }
            )
        })
}

/// The answer of a call that may park the running frame.
#[derive(Clone, Copy)]
enum Parked<'a> {
    /// A word, nonzero once the frame is parked.
    Word,
    /// An address, null once the frame is parked, stored in the frame word
    /// `slot` otherwise.
    Null { slot: &'a str },
}

impl FunctionEmitter<'_, '_> {
    pub(super) fn emit_snapshot_atomic(
        &mut self,
        result: IrValueId,
        begin: bool,
    ) -> Result<(), BackendFailure> {
        if snapshot::required(self.program) {
            self.emit_unit_call(result, if begin {
                "wf_snapshot_atomic_begin"
            } else {
                "wf_snapshot_atomic_end"
            }, "")
        } else {
            self.emit_constant(result, IrType::Unit, IrConstant::Unit)
        }
    }

    pub(super) fn emit_atomic_group_target(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        index: u32,
        object: IrValueId,
        hold: Option<IrRecord>,
        wrote: bool,
    ) -> Result<(), BackendFailure> {
        let IrRecordKind::AtomicGroup { count } = record.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        if index >= count {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        let storage = record_storage(record.kind());
        writeln!(self.output,"  %{bare}.object = getelementptr {storage}, ptr {}, i64 0, i32 {index}, i32 0\n  store ptr {}, ptr %{bare}.object, align 8\n  %{bare}.hold = getelementptr {storage}, ptr {}, i64 0, i32 {index}, i32 1\n  store ptr {}, ptr %{bare}.hold, align 8",record_name(record),self.value_name(object),record_name(record),hold.map(record_name).unwrap_or_else(||"null".to_owned())).map_err(|_|BackendFailure::TextEmission)?;
        // Whether the group's release gives the object or map up as written.
        writeln!(
            self.output,
            "  %{bare}.wrote = getelementptr {storage}, ptr {}, i64 0, i32 {index}, i32 2\n  store i32 {}, ptr %{bare}.wrote, align 8",
            record_name(record),
            u32::from(wrote)
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        // How far the group's take has come with this target.
        writeln!(
            self.output,
            "  %{bare}.step = getelementptr {storage}, ptr {}, i64 0, i32 {index}, i32 3\n  store i32 0, ptr %{bare}.step, align 4",
            record_name(record),
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }
    pub(super) fn emit_atomic_group_release(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        nominal: Option<IrNominalId>,
    ) -> Result<(), BackendFailure> {
        let IrRecordKind::AtomicGroup { count } = record.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = if let Some(nominal) = nominal {
            self.entry_tag_width(nominal)?.div_ceil(8)
        } else {
            // An object-only group has no table entry tag to inspect.
            0
        };
        let arguments = format!(
            "ptr {}, i64 {count}, i64 0, i32 {tag_bytes}, i64 0",
            record_name(record)
        );
        self.emit_unit_call(result, "wf__atomic_group_release", &arguments)
    }
    /// The state type of a shared-object nominal.
    fn shared_state(&self, nominal: IrNominalId) -> Result<IrType, BackendFailure> {
        match self.nominal(nominal)?.kind() {
            IrNominalKind::Shared {
                state,
                shape: IrShared::Object,
            } => Ok(*state),
            _ => Err(BackendFailure::InvalidIr),
        }
    }

    /// A table nominal's entry type, the `Option<V>` its nodes keep a slot
    /// of.
    fn table_entry(&self, nominal: IrNominalId) -> Result<IrType, BackendFailure> {
        match self.nominal(nominal)?.kind() {
            IrNominalKind::Shared {
                shape: IrShared::Map { entry },
                ..
            } => Ok(*entry),
            _ => Err(BackendFailure::InvalidIr),
        }
    }

    /// Whether a value is a table.
    fn names_table(&self, value: IrValueId) -> Result<bool, BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(value) else {
            return Ok(false);
        };
        Ok(matches!(
            self.nominal(nominal)?.kind(),
            IrNominalKind::Shared {
                shape: IrShared::Map { .. },
                ..
            }
        ))
    }

    /// A table's entry type, refused unless the runtime reads whether an
    /// entry holds `Some` as it does: from a count-sized tag at offset zero,
    /// which differs from `None`'s, 0, the tag of a slot the runtime filled
    /// with zeros.
    fn checked_entry(&self, nominal: IrNominalId) -> Result<IrType, BackendFailure> {
        let entry = self.table_entry(nominal)?;
        let IrType::Nominal(option) = entry else {
            return Err(BackendFailure::InvalidIr);
        };
        let option = self.nominal(option)?;
        let IrNominalKind::Enum { variants } = option.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let none = variants
            .iter()
            .find(|variant| variant.fields().is_empty())
            .ok_or(BackendFailure::InvalidIr)?;
        if none.tag() != 0 || option.is_tag_only_enum() {
            return Err(BackendFailure::InvalidIr);
        }
        Ok(entry)
    }

    /// The runtime receives the same physical tag width as emitted storage.
    fn entry_tag_width(&self, nominal: IrNominalId) -> Result<u8, BackendFailure> {
        let IrType::Nominal(entry) = self.checked_entry(nominal)? else {
            return Err(BackendFailure::InvalidIr);
        };
        enum_tag_width(self.nominal(entry)?)
    }

    /// The bytes and the length of the range `key` names, as two named
    /// values prefixed by `bare`.
    fn key_parts(&mut self, bare: &str, key: IrValueId) -> Result<(), BackendFailure> {
        let key_type = self.output.type_name(
            self.program,
            self.value_type(key).ok_or(BackendFailure::InvalidIr)?,
        )?;
        let key_name = self.value_name(key);
        writeln!(
            self.output,
            "  %{bare}.key = extractvalue {key_type} {key_name}, 0\n  %{bare}.length = extractvalue {key_type} {key_name}, 1",
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    fn bare(&self, result: IrValueId) -> String {
        self.value_name(result).trim_start_matches('%').to_owned()
    }

    /// One call that answers nothing, then the unit value the operation
    /// defines.
    pub(super) fn emit_unit_call(
        &mut self,
        result: IrValueId,
        entry: &'static str,
        arguments: &str,
    ) -> Result<(), BackendFailure> {
        self.names(&[entry]);
        writeln!(self.output, "  call void @{entry}({arguments})")
            .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }

    /// [SHARE-1] a new table whose nodes keep a slot of its entry type, of
    /// that type's size and alignment.
    pub(super) fn emit_keyed_table_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        capacity: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let IrType::Nominal(map) = self.shared_state(nominal)? else {
            return Err(BackendFailure::InvalidIr);
        };
        let entry = self.checked_entry(map)?;
        let entry_type = self.output.type_name(self.program, entry)?;
        self.names(&["wf__shared_map_new"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__shared_map_new(i64 ptrtoint (ptr getelementptr ({entry_type}, ptr null, i64 1) to i64), i64 ptrtoint (ptr getelementptr ({{ i8, {entry_type} }}, ptr null, i64 0, i32 1) to i64), i64 {})",
            self.value_name(result),
            self.value_name(capacity)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// How many entries of the table hold `Some`; under the statement's
    /// whole hold the runtime reads its entries' count-sized tags at offset
    /// zero, whose `None` is 0, so the count sees the statement's own writes.
    pub(super) fn emit_keyed_table_count(
        &mut self,
        result: IrValueId,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(table) else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        self.names(&["wf__keyed_table_count"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__keyed_table_count(ptr {}, i64 0, i32 {tag_bytes}, i64 0)",
            self.value_name(result),
            self.value_name(table)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Exchanges two tables' entries, each keeping its identity; the
    /// runtime first settles the entries of a hold of either taken whole,
    /// reading each entry's tag as a hold's release does.
    pub(super) fn emit_keyed_table_swap(
        &mut self,
        result: IrValueId,
        first: IrValueId,
        second: IrValueId,
    ) -> Result<(), BackendFailure> {
        let (Some(IrType::Nominal(nominal)), true) = (
            self.value_type(first),
            self.value_type(first) == self.value_type(second),
        ) else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        let arguments = format!(
            "ptr {}, ptr {}, i64 0, i32 {tag_bytes}, i64 0",
            self.value_name(first),
            self.value_name(second)
        );
        self.emit_unit_call(result, "wf__keyed_table_swap", &arguments)
    }

    /// One step of a scan: the runtime reads each entry's count-sized tag at
    /// offset 0 whose `None` is 0, so the step sees the statement's own
    /// writes, as a count does.
    pub(super) fn emit_keyed_table_scan(
        &mut self,
        result: IrValueId,
        table: IrValueId,
        cursor: IrValueId,
        count: IrValueId,
        set: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(table) else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        if self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet)) {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__keyed_table_scan"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__keyed_table_scan(ptr {}, i64 {}, i64 {}, ptr {}, i64 0, i32 {tag_bytes}, i64 0)",
            self.value_name(result),
            self.value_name(table),
            self.value_name(cursor),
            self.value_name(count),
            self.value_name(set),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Construct either ScanStep variant through the ordinary enum storage
    /// path, including any handler words selected by match dispatch.
    pub(super) fn emit_keyed_table_scan_within(
        &mut self,
        result: IrValueId,
        operands: [IrValueId; 5],
    ) -> Result<(), BackendFailure> {
        let [table, cursor, count, limit, set] = operands;
        let Some(IrType::Nominal(map_nominal)) = self.value_type(table) else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = self.entry_tag_width(map_nominal)?.div_ceil(8);
        let Some(IrType::Nominal(nominal)) = self.value_type(result) else {
            return Err(BackendFailure::InvalidIr);
        };
        let IrNominalKind::Enum { variants } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        if variants.len() != 2
            || variants.iter().enumerate().any(|(tag, variant)| {
                variant.tag() != tag as u32
                    || variant.fields().len() != 1
                    || variant.fields()[0].ty() != (IrType::Integer { width: 64, signed: false })
            })
            || self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let payload = self.next_temporary()?;
        let tag = self.next_temporary()?;
        let is_next = self.next_temporary()?;
        self.names(&["wf__keyed_table_scan_within"]);
        writeln!(
            self.output,
            "  %{payload} = call i64 @wf__keyed_table_scan_within(ptr {}, i64 {}, i64 {}, i64 {}, ptr {}, ptr %scan.needs.{}, i64 0, i32 {tag_bytes}, i64 0)\n  %{tag} = load i32, ptr %scan.needs.{}\n  %{is_next} = icmp eq i32 %{tag}, 0",
            self.value_name(table),
            self.value_name(cursor),
            self.value_name(count),
            self.value_name(limit),
            self.value_name(set),
            result.index(),
            result.index(),
        )?;
        let next = format!("scan.next.{}", result.index());
        let needs = format!("scan.needs.block.{}", result.index());
        let done = format!("scan.done.{}", result.index());
        writeln!(self.output, "  br i1 %{is_next}, label %{next}, label %{needs}")?;
        self.output.open_block(next);
        self.construct_scalar_enum_at(result, 0, &format!("%{payload}"))?;
        writeln!(self.output, "  br label %{done}")?;
        self.output.open_block(needs);
        self.construct_scalar_enum_at(result, 1, &format!("%{payload}"))?;
        writeln!(self.output, "  br label %{done}")?;
        self.output.open_block(done);
        Ok(())
    }

    /// [SHARE-1] a new map as an ordinary value: a table whose nodes keep a
    /// slot of its entry type, of that type's size and alignment, told where
    /// an entry's count-sized tag lies and that `None`'s is 0.
    pub(super) fn emit_map_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        capacity: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let entry = self.checked_entry(nominal)?;
        let entry_type = self.output.type_name(self.program, entry)?;
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        self.names(&["wf__map_new"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__map_new(i64 ptrtoint (ptr getelementptr ({entry_type}, ptr null, i64 1) to i64), i64 ptrtoint (ptr getelementptr ({{ i8, {entry_type} }}, ptr null, i64 0, i32 1) to i64), i64 {}, i64 0, i32 {tag_bytes}, i64 0)",
            self.value_name(result),
            self.value_name(capacity)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// The address of one entry of a map no other context reaches, made
    /// holding `None` when absent.
    pub(super) fn emit_map_own_entry(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        table: IrValueId,
        key: IrValueId,
        access: crate::ir::IrOwnAccess,
    ) -> Result<(), BackendFailure> {
        if self.value_type(table) != Some(IrType::Nominal(nominal)) {
            return Err(BackendFailure::InvalidIr);
        }
        self.checked_entry(nominal)?;
        let bare = self.bare(result);
        self.key_parts(&bare, key)?;
        self.names(&["wf__map_own_entry"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__map_own_entry(ptr {}, ptr %{bare}.key, i64 %{bare}.length, i32 {})",
            self.value_name(result),
            self.value_name(table),
            access.bits()
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// The entries a key set names in a map no other context reaches, each
    /// made first; the reference keeps the map and the set, and each access
    /// looks its key up.
    pub(super) fn emit_map_own_entries(
        &mut self,
        result: IrValueId,
        ty: IrType,
        table: IrValueId,
        set: IrValueId,
        access: crate::ir::IrOwnAccess,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? {
            return Err(BackendFailure::InvalidIr);
        }
        let table = self.value_name(table);
        self.names(&["wf__map_own_entries"]);
        writeln!(
            self.output,
            "  call void @wf__map_own_entries(ptr {table}, ptr {}, i32 {})",
            self.value_name(set),
            access.bits()
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        let first = crate::backend::TABLE_READ_FIRST.to_string();
        self.emit_entries_reference(result, ty, &table, &first, set)
    }

    /// A new map with the entries `table` held, which holds none after.
    pub(super) fn emit_map_take_contents(
        &mut self,
        result: IrValueId,
        ty: IrType,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? || self.value_type(table) != Some(ty) {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__map_take_contents"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__map_take_contents(ptr {})",
            self.value_name(result),
            self.value_name(table)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Removes the `None` entries exclusive writes left in a map.
    pub(super) fn emit_map_settle(
        &mut self,
        result: IrValueId,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = format!("ptr {}", self.value_name(table));
        self.emit_unit_call(result, "wf__map_settle", &arguments)
    }

    /// Empties a map, whose drop helper releases the entries at once or once
    /// the running statement has given up what it holds.
    pub(super) fn emit_map_clear(
        &mut self,
        result: IrValueId,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(table) else {
            return Err(BackendFailure::InvalidIr);
        };
        self.checked_entry(nominal)?;
        let release = super::cleanup::drop_helper_symbol(self.nominal(nominal)?);
        self.names(&[release.as_str()]);
        let arguments = format!("ptr {}, ptr @{release}", self.value_name(table));
        self.emit_unit_call(result, "wf__map_clear", &arguments)
    }

    /// One step of a statement's list of the maps it clears: emptied, given
    /// to the runtime, or ended with the release of what it lists.
    pub(super) fn emit_statement_clears(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        call: Option<&'static str>,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::Cleared {
            return Err(BackendFailure::InvalidIr);
        }
        match call {
            Some(call) => {
                let arguments = format!("ptr {}", record_name(record));
                self.emit_unit_call(result, call, &arguments)
            }
            None => {
                writeln!(self.output, "  store ptr null, ptr {}", record_name(record))
                    .map_err(|_| BackendFailure::TextEmission)?;
                self.emit_constant(result, IrType::Unit, IrConstant::Unit)
            }
        }
    }

    /// Empties a table: the runtime settles the statement's own entries,
    /// reading each tag as a hold's release does, and hands the old entries
    /// to the table's drop helper once the hold is given up.
    pub(super) fn emit_keyed_table_clear(
        &mut self,
        result: IrValueId,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(table) else {
            return Err(BackendFailure::InvalidIr);
        };
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        let release = super::cleanup::drop_helper_symbol(self.nominal(nominal)?);
        self.names(&[release.as_str()]);
        let arguments = format!(
            "ptr {}, i64 0, i32 {tag_bytes}, i64 0, ptr @{release}",
            self.value_name(table)
        );
        self.emit_unit_call(result, "wf__keyed_table_clear", &arguments)
    }

    pub(super) fn emit_table_held_entry(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        table: IrValueId,
        key: IrValueId,
        write: bool,
    ) -> Result<(), BackendFailure> {
        let IrType::Nominal(option) = self.checked_entry(nominal)? else {
            return Err(BackendFailure::InvalidIr);
        };
        let symbol = format!(".wf_table_none.{}", self.nominal(option)?.link_name());
        let bare = self.bare(result);
        self.key_parts(&bare, key)?;
        self.names(&["wf__table_held_entry"]);
        self.output.symbol(symbol.clone());
        writeln!(self.output, "  %{bare}.slot = call ptr @wf__table_held_entry(ptr {}, ptr %{bare}.key, i64 %{bare}.length, i32 {})\n  %{bare}.missing = icmp eq ptr %{bare}.slot, null\n  {} = select i1 %{bare}.missing, ptr @{symbol}, ptr %{bare}.slot", self.value_name(table), u32::from(write), self.value_name(result)).map_err(|_| BackendFailure::TextEmission)
    }

    /// The entries a key set names in a map held whole: to write, the
    /// runtime puts each at a position of the map's hold; to read, the
    /// reference keeps the table and the set, and each access looks its key
    /// up.
    pub(super) fn emit_table_held_entries(
        &mut self,
        result: IrValueId,
        ty: IrType,
        table: IrValueId,
        set: IrValueId,
        write: bool,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? {
            return Err(BackendFailure::InvalidIr);
        }
        let table = self.value_name(table);
        if !write {
            let first = crate::backend::TABLE_READ_FIRST.to_string();
            return self.emit_entries_reference(result, ty, &table, &first, set);
        }
        let bare = self.bare(result);
        let scratch = selection_scratch_name(result);
        self.names(&["wf__table_held_entries"]);
        writeln!(
            self.output,
            "  call void @wf__table_held_entries(ptr {table}, ptr {set}, ptr {scratch})\n  %{bare}.hold = load ptr, ptr {scratch}\n  %{bare}.at = getelementptr inbounds {{ ptr, i64 }}, ptr {scratch}, i32 0, i32 1\n  %{bare}.position = load i64, ptr %{bare}.at",
            set = self.value_name(set),
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_entries_reference(
            result,
            ty,
            &format!("%{bare}.hold"),
            &format!("%{bare}.position"),
            set,
        )
    }

    /// The entries a statement's header takes, whose hold is given the keys
    /// of `set` alone.
    pub(super) fn emit_entries_of_hold(
        &mut self,
        result: IrValueId,
        ty: IrType,
        hold: IrRecord,
        set: IrValueId,
    ) -> Result<(), BackendFailure> {
        if hold.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        self.emit_entries_reference(result, ty, &record_name(hold), "0", set)
    }

    /// The reference of the entries `set` names, held at `base` from
    /// position `first` on, with the set's count as it is now.
    fn emit_entries_reference(
        &mut self,
        result: IrValueId,
        ty: IrType,
        base: &str,
        first: &str,
        set: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !matches!(ty, IrType::EntriesReference { .. })
            || self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        let reference = self.output.type_name(self.program, ty)?;
        writeln!(
            self.output,
            "  %{bare}.count = load i64, ptr {set}\n  %{bare}.held = insertvalue {reference} poison, ptr {base}, 0\n  %{bare}.placed = insertvalue {reference} %{bare}.held, i64 {first}, 1\n  %{bare}.counted = insertvalue {reference} %{bare}.placed, i64 %{bare}.count, 2\n  {result} = insertvalue {reference} %{bare}.counted, ptr {set}, 3",
            set = self.value_name(set),
            result = self.value_name(result),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// [OP-4] the address of entry `offset` of `entries`.
    pub(super) fn emit_entries_slot(
        &mut self,
        result: IrValueId,
        ty: IrType,
        entries: IrValueId,
        offset: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(reference @ IrType::EntriesReference { element }) = self.value_type(entries)
        else {
            return Err(BackendFailure::InvalidIr);
        };
        if self
            .program
            .element(element)
            .and_then(IrAddressed::of)
            .map(IrType::Address)
            != Some(ty)
            || self.value_type(offset)
                != Some(IrType::Integer {
                    width: 64,
                    signed: false,
                })
        {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        let reference = self.output.type_name(self.program, reference)?;
        let entries = self.value_name(entries);
        self.names(&["wf__table_entries_slot"]);
        writeln!(
            self.output,
            "  %{bare}.base = extractvalue {reference} {entries}, 0\n  %{bare}.first = extractvalue {reference} {entries}, 1\n  %{bare}.set = extractvalue {reference} {entries}, 3\n  {result} = call ptr @wf__table_entries_slot(ptr %{bare}.base, i64 %{bare}.first, ptr %{bare}.set, i64 {offset})",
            result = self.value_name(result),
            offset = self.value_name(offset),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// One word of `entries` as a value of type `expected`: their count, or
    /// the address of their key set.
    pub(super) fn emit_entries_word(
        &mut self,
        result: IrValueId,
        ty: IrType,
        entries: IrValueId,
        expected: IrType,
        word: u32,
    ) -> Result<(), BackendFailure> {
        let Some(reference @ IrType::EntriesReference { .. }) = self.value_type(entries) else {
            return Err(BackendFailure::InvalidIr);
        };
        if ty != expected {
            return Err(BackendFailure::InvalidIr);
        }
        let reference = self.output.type_name(self.program, reference)?;
        writeln!(
            self.output,
            "  {} = extractvalue {reference} {}, {word}",
            self.value_name(result),
            self.value_name(entries),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Locks one key's entry, keeping the lock in its record and the slot's
    /// address in the record's word. The record's first word is zero before
    /// the first call, and later calls continue the take it describes.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_table_lock_entry(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        table: IrValueId,
        key: IrValueId,
        read: bool,
        inserts: bool,
        stable_absence: bool,
        first: bool,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? || record.kind() != IrRecordKind::TableEntry {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        self.key_parts(&bare, key)?;
        let flags = u32::from(read) * crate::backend::TABLE_READS
            + u32::from(stable_absence && (read || !inserts)) * crate::backend::TABLE_STAYS_ABSENT
            + u32::from(!read && !inserts) * crate::backend::TABLE_PRESENT_ONLY
            + u32::from(first) * crate::backend::TABLE_FIRST;
        let record_place = record_name(record);
        writeln!(self.output, "  store i32 0, ptr {record_place}, align 8")
            .map_err(|_| BackendFailure::TextEmission)?;
        let arguments = format!(
            "ptr {}, ptr %{bare}.key, i64 %{bare}.length, i32 {flags}, ptr {record_place}, ptr {HANDLE}",
            self.value_name(table),
        );
        let slot = record_slot_name(record);
        let answer = Parked::Null { slot: &slot };
        self.emit_parking_call(result, "wf__table_lock_entry", &arguments, "entry", true, answer)
    }

    /// The address of the entry a lock of one key holds.
    pub(super) fn emit_table_entry_slot(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        record: IrRecord,
    ) -> Result<(), BackendFailure> {
        self.checked_entry(nominal)?;
        if record.kind() != IrRecordKind::TableEntry {
            return Err(BackendFailure::InvalidIr);
        }
        writeln!(
            self.output,
            "  {} = load ptr, ptr {}",
            self.value_name(result),
            record_slot_name(record)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Ends a lock of one key, telling the runtime whether the entry holds
    /// `Some`.
    pub(super) fn emit_table_unlock_entry(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        record: IrRecord,
        wrote: bool,
    ) -> Result<(), BackendFailure> {
        let tag_ty = format!("i{}", self.entry_tag_width(nominal)?);
        if record.kind() != IrRecordKind::TableEntry {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        let entry = if wrote {
            "wf__table_unlock_entry"
        } else {
            "wf__table_unlock_entry_unwritten"
        };
        self.names(&[entry]);
        writeln!(
            self.output,
            "  %{bare}.slot = load ptr, ptr {word}\n  %{bare}.tag = load {tag_ty}, ptr %{bare}.slot\n  %{bare}.some = icmp ne {tag_ty} %{bare}.tag, 0\n  %{bare}.present = zext i1 %{bare}.some to i32\n  call void @{entry}(ptr {record}, i32 %{bare}.present)",
            word = record_slot_name(record),
            record = record_name(record),
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }

    pub(super) fn emit_table_hold_begin(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        table: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !self.names_table(table)? || record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = format!(
            "ptr {}, ptr {}",
            record_name(record),
            self.value_name(table)
        );
        self.emit_unit_call(result, "wf__table_hold_begin", &arguments)
    }

    /// Adds one key to a hold and defines its position.
    pub(super) fn emit_table_hold_key(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        key: IrValueId,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        self.key_parts(&bare, key)?;
        self.names(&["wf__table_hold_key"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__table_hold_key(ptr {}, ptr %{bare}.key, i64 %{bare}.length)",
            self.value_name(result),
            record_name(record),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Adds every key of a set to a hold and defines the first one's
    /// position.
    pub(super) fn emit_table_hold_keys(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        set: IrValueId,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::TableHold
            || self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet))
        {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__table_hold_keys"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__table_hold_keys(ptr {}, ptr {})",
            self.value_name(result),
            record_name(record),
            self.value_name(set),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// A call of a hold's own entry that takes only the record.
    pub(super) fn emit_table_hold_call(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        entry: &'static str,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = format!("ptr {}", record_name(record));
        self.emit_unit_call(result, entry, &arguments)
    }

    /// Takes a hold, `first` when the statement holds nothing yet.
    pub(super) fn emit_table_hold_take(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        first: bool,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        let flags = u32::from(first) * crate::backend::TABLE_FIRST;
        let arguments = format!("ptr {}, i32 {flags}, ptr {HANDLE}", record_name(record));
        self.emit_parking_call(result, "wf__table_hold_take", &arguments, "hold", true, Parked::Word)
    }

    /// The address of the entry added at a position of a taken hold.
    pub(super) fn emit_table_hold_slot(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        record: IrRecord,
        position: IrValueId,
    ) -> Result<(), BackendFailure> {
        self.checked_entry(nominal)?;
        if record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__table_hold_slot"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__table_hold_slot(ptr {}, i64 {})",
            self.value_name(result),
            record_name(record),
            self.value_name(position),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Gives up a hold, waking the map's guards when `wrote`: the runtime
    /// reads each entry's count-sized tag at offset 0 whose `None` is 0, to
    /// keep or remove it.
    pub(super) fn emit_table_hold_release(
        &mut self,
        result: IrValueId,
        nominal: IrNominalId,
        record: IrRecord,
        wrote: bool,
    ) -> Result<(), BackendFailure> {
        let tag_bytes = self.entry_tag_width(nominal)?.div_ceil(8);
        if record.kind() != IrRecordKind::TableHold {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = format!("ptr {}, i64 0, i32 {tag_bytes}, i64 0", record_name(record));
        let entry = if wrote {
            "wf__table_hold_release_written"
        } else {
            "wf__table_hold_release"
        };
        self.emit_unit_call(result, entry, &arguments)
    }

    /// [SHARE-1] an empty key set: the runtime writes it to the scratch
    /// place, which is then read as the value.
    pub(super) fn emit_key_set_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        capacity: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::KeySet {
            return Err(BackendFailure::InvalidIr);
        }
        let scratch = key_set_scratch_name(result);
        self.names(&["wf__key_set_new"]);
        writeln!(
            self.output,
            "  call void @wf__key_set_new(ptr {scratch}, i64 {})\n  {} = load {{ i64, ptr }}, ptr {scratch}",
            self.value_name(capacity),
            self.value_name(result),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Inserts a key, defining the index of its first insertion.
    pub(super) fn emit_key_set_insert(
        &mut self,
        result: IrValueId,
        set: IrValueId,
        key: IrValueId,
    ) -> Result<(), BackendFailure> {
        if self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet)) {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        self.key_parts(&bare, key)?;
        self.names(&["wf__key_set_insert"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__key_set_insert(ptr {}, ptr %{bare}.key, i64 %{bare}.length)",
            self.value_name(result),
            self.value_name(set),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Reads the set's retained heap bytes without changing its storage.
    pub(super) fn emit_key_set_bytes(
        &mut self,
        result: IrValueId,
        set: IrValueId,
    ) -> Result<(), BackendFailure> {
        if self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet)) {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__key_set_bytes"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__key_set_bytes(ptr {})",
            self.value_name(result),
            self.value_name(set),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Copies a key's first bytes into a range, defining the key's length.
    pub(super) fn emit_key_set_read_key(
        &mut self,
        result: IrValueId,
        set: IrValueId,
        index: IrValueId,
        out: IrValueId,
    ) -> Result<(), BackendFailure> {
        if self.value_type(set) != Some(IrType::Address(IrAddressed::KeySet)) {
            return Err(BackendFailure::InvalidIr);
        }
        let bare = self.bare(result);
        self.key_parts(&bare, out)?;
        self.names(&["wf__key_set_read_key"]);
        writeln!(
            self.output,
            "  {} = call i64 @wf__key_set_read_key(ptr {}, i64 {}, ptr %{bare}.key, i64 %{bare}.length)",
            self.value_name(result),
            self.value_name(set),
            self.value_name(index),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// Begins a watch, or watches one object or table in it.
    pub(super) fn emit_watch_call(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        watched: Option<IrValueId>,
        entry: &'static str,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::Watch {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = match watched {
            Some(value) => format!(
                "ptr {}, ptr {}",
                record_name(record),
                self.value_name(value)
            ),
            None => format!("ptr {}", record_name(record)),
        };
        self.emit_unit_call(result, entry, &arguments)
    }

    /// With every unit given up: the runtime answers 0 when a watched unit
    /// was written since the watch began, and 1 when it has parked the
    /// frame, which then suspends until a write wakes it; the lowering takes
    /// the units again either way.
    pub(super) fn emit_watch_park(
        &mut self,
        result: IrValueId,
        record: IrRecord,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::Watch {
            return Err(BackendFailure::InvalidIr);
        }
        let prefix = labels("park", result);
        let site = self.wait_site_operand(result);
        self.names(&["wf__watch_park", "llvm.coro.save"]);
        writeln!(
            self.output,
            "  br label %{prefix}.try\n\
             {prefix}.try:\n  \
             %{prefix}.saved = call token @llvm.coro.save(ptr null)\n  \
             %{prefix}.parked = call i32 @wf__watch_park(ptr {}, ptr {HANDLE}, ptr {site})\n  \
             %{prefix}.suspends = icmp ne i32 %{prefix}.parked, 0\n  \
             br i1 %{prefix}.suspends, label %{prefix}.suspend, label %{prefix}.done\n\
             {prefix}.suspend:",
            record_name(record)
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_suspension(
            &format!("%{prefix}.saved"),
            &prefix,
            &format!("{prefix}.done"),
        )?;
        self.output.open_block(format!("{prefix}.done"));
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }

    /// A new object sized for its state, holding one handle.
    pub(super) fn emit_shared_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let state = self.shared_state(nominal)?;
        let state_type = self.output.type_name(self.program, state)?;
        self.names(&["wf__shared_new"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__shared_new(i64 ptrtoint (ptr getelementptr ({state_type}, ptr null, i64 1) to i64))",
            self.value_name(result)
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// The address of the object's state, behind its header.
    pub(super) fn emit_shared_state(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        object: IrValueId,
    ) -> Result<(), BackendFailure> {
        let state = self.shared_state(nominal)?;
        if self.value_type(object) != Some(IrType::Nominal(nominal))
            || IrAddressed::of(state).map(IrType::Address) != Some(ty)
        {
            return Err(BackendFailure::InvalidIr);
        }
        writeln!(
            self.output,
            "  {} = getelementptr inbounds i8, ptr {}, i64 {}",
            self.value_name(result),
            self.value_name(object),
            crate::backend::SHARED_STATE_OFFSET
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// One further handle: the same pointer, counted once more.
    pub(super) fn emit_shared_retain(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        object: IrValueId,
    ) -> Result<(), BackendFailure> {
        let Some(IrType::Nominal(source)) = self.value_type(object) else {
            return Err(BackendFailure::InvalidIr);
        };
        let frozen = matches!(
            self.nominal(nominal)?.kind(),
            IrNominalKind::Box {
                release: crate::IrReleaseClass::Frozen,
                ..
            }
        );
        if ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let retain = if frozen {
            if source != nominal {
                return Err(BackendFailure::InvalidIr);
            }
            "wf__frozen_share"
        } else {
            if self.shared_state(source)? != self.shared_state(nominal)? {
                return Err(BackendFailure::InvalidIr);
            }
            "wf__shared_share"
        };
        self.names(&[retain]);
        writeln!(
            self.output,
            "  call void @{retain}(ptr {object})\n  {} = getelementptr i8, ptr {object}, i64 0",
            self.value_name(result),
            object = self.value_name(object),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    pub(super) fn emit_decision_cell_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Nominal(nominal) || self.nominal(nominal)?.name != "DecisionCell" {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__decision_cell_new"]);
        writeln!(
            self.output,
            "  {} = call ptr @wf__decision_cell_new()",
            self.value_name(result),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    pub(super) fn emit_decision_cell(
        &mut self,
        result: IrValueId,
        ty: IrType,
        object: IrValueId,
        winner: Option<u32>,
    ) -> Result<(), BackendFailure> {
        if !matches!(ty, IrType::Nominal(id) if self.nominal(id)?.name == "DecisionState")
            || !matches!(self.value_type(object), Some(IrType::Nominal(id)) if self.nominal(id)?.name == "DecisionCell")
        {
            return Err(BackendFailure::InvalidIr);
        }
        let IrType::Nominal(state) = ty else {
            return Err(BackendFailure::InvalidIr);
        };
        // The runtime answers the state's ordinal as an i32; the enum's own tag
        // may be narrower (target::enum_tag_width), so the answer is truncated.
        let tag = super::enum_tag_type(self.nominal(state)?)?;
        let entry = match winner {
            None => "wf__decision_cell_read",
            Some(1) => "wf__claim_written",
            Some(2) => "wf__claim_killed",
            _ => return Err(BackendFailure::InvalidIr),
        };
        self.names(&[entry]);
        let result = self.value_name(result);
        let object = self.value_name(object);
        if tag == "i32" {
            writeln!(self.output, "  {result} = call i32 @{entry}(ptr {object})")
        } else {
            writeln!(
                self.output,
                "  {result}.answer = call i32 @{entry}(ptr {object})\n  {result} = trunc i32 {result}.answer to {tag}"
            )
        }
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// An acquire or a watch: the runtime answers 0 when this context holds
    /// the object at once and 1 when it has parked the frame, which then
    /// suspends until the runtime makes the context ready. A resumed acquire
    /// asks again, since an unlock usually wakes a parked statement to try
    /// rather than handing it the object, and the runtime answers 0 at once
    /// when it did hand it over; a resumed watch continues, and the lowering
    /// acquires again after it.
    pub(super) fn emit_shared_wait(
        &mut self,
        result: IrValueId,
        object: IrValueId,
        entry: &'static str,
        prefix: &str,
        extra: &str,
    ) -> Result<(), BackendFailure> {
        if !matches!(self.value_type(object), Some(IrType::Nominal(nominal))
            if matches!(self.nominal(nominal)?.kind(), IrNominalKind::Shared { shape: IrShared::Object, .. }))
        {
            return Err(BackendFailure::InvalidIr);
        }
        let retries = entry == "wf__shared_acquire";
        let arguments = format!("ptr {}, i32 1, ptr {HANDLE}{extra}", self.value_name(object));
        self.emit_parking_call(result, entry, &arguments, prefix, retries, Parked::Word)
    }

    /// Takes a type group: the runtime answers as an acquire does, 1 when it
    /// has parked the frame, holding the targets it has already taken, and
    /// the resumed frame asks again. `entry` says whether the statement held
    /// anything before the group.
    pub(super) fn emit_atomic_group_take(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        entry: &'static str,
    ) -> Result<(), BackendFailure> {
        let IrRecordKind::AtomicGroup { count } = record.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        let arguments = format!("ptr {}, i64 {count}, ptr {HANDLE}", record_name(record));
        self.emit_parking_call(result, entry, &arguments, "group", true, Parked::Word)
    }

    /// A call of `entry` that says by `answer` whether it has parked the
    /// frame, which then suspends; the resumed frame calls again when
    /// `retries`, and otherwise continues.
    fn emit_parking_call(
        &mut self,
        result: IrValueId,
        entry: &'static str,
        arguments: &str,
        prefix: &str,
        retries: bool,
        answer: Parked<'_>,
    ) -> Result<(), BackendFailure> {
        let prefix = labels(prefix, result);
        self.names(&[entry, "llvm.coro.save"]);
        let snapshot = snapshot::required(self.program);
        let before = if snapshot && retries {
            // The statement may hold targets already, so its prepared jobs
            // move with it to the executor that resumes it.
            self.names(&["wf_snapshot_atomic_resume"]);
            format!("  call void @wf_snapshot_atomic_resume(ptr {SNAPSHOT_PENDING})\n")
        } else {
            String::new()
        };
        let after = if snapshot && !retries {
            // The native watch has released its single object before it
            // returns either answer. Activation therefore occurs outside
            // every hold and before a parked frame can move executors.
            self.names(&["wf_snapshot_atomic_end"]);
            "  call void @wf_snapshot_atomic_end()\n"
        } else {
            ""
        };
        let (kind, parks) = match answer {
            Parked::Word => ("i32", "icmp ne i32 %PREFIX.parked, 0"),
            Parked::Null { .. } => ("ptr", "icmp eq ptr %PREFIX.parked, null"),
        };
        let parks = parks.replace("PREFIX", &prefix);
        writeln!(
            self.output,
            "  br label %{prefix}.try\n\
             {prefix}.try:\n{before}  \
             %{prefix}.saved = call token @llvm.coro.save(ptr null)\n  \
             %{prefix}.parked = call {kind} @{entry}({arguments})\n  \
             {after}%{prefix}.suspends = {parks}\n  \
             br i1 %{prefix}.suspends, label %{prefix}.suspend, label %{prefix}.done\n\
             {prefix}.suspend:"
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        if snapshot && retries {
            // Restore this executor's mask before suspension; the retry arms
            // whichever executor resumes.
            self.names(&["wf_snapshot_atomic_pause"]);
            writeln!(self.output, "  call void @wf_snapshot_atomic_pause(ptr {SNAPSHOT_PENDING})")?;
        }
        let resumed = if retries {
            format!("{prefix}.try")
        } else {
            format!("{prefix}.done")
        };
        self.emit_suspension(&format!("%{prefix}.saved"), &prefix, &resumed)?;
        self.output.open_block(format!("{prefix}.done"));
        if let Parked::Null { slot } = answer {
            writeln!(self.output, "  store ptr %{prefix}.parked, ptr {slot}, align 8")
                .map_err(|_| BackendFailure::TextEmission)?;
        }
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }

    /// [SHARE-1] `shared_close`'s count: the runtime counts one handle out
    /// with an acquire-release decrement and says whether it was the last.
    pub(super) fn emit_shared_count_out(
        &mut self,
        result: IrValueId,
        ty: IrType,
        object: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Bool || !self.is_object_handle(object)? {
            return Err(BackendFailure::InvalidIr);
        }
        let prefix = labels("close", result);
        self.names(&["wf__shared_release"]);
        writeln!(
            self.output,
            "  %{prefix}.count = call i32 @wf__shared_release(ptr {})\n  {} = icmp ne i32 %{prefix}.count, 0",
            self.value_name(object),
            self.value_name(result),
        )
        .map_err(|_| BackendFailure::TextEmission)
    }

    /// [SHARE-1] returns an object whose last handle was counted out, its
    /// state already moved out, to the runtime.
    pub(super) fn emit_shared_free(
        &mut self,
        result: IrValueId,
        object: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !self.is_object_handle(object)? {
            return Err(BackendFailure::InvalidIr);
        }
        self.names(&["wf__shared_free"]);
        writeln!(
            self.output,
            "  call void @wf__shared_free(ptr {})",
            self.value_name(object)
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }

    /// Whether `object` is a handle to a shared object, not to a table.
    fn is_object_handle(&self, object: IrValueId) -> Result<bool, BackendFailure> {
        let Some(IrType::Nominal(nominal)) = self.value_type(object) else {
            return Ok(false);
        };
        Ok(matches!(
            self.nominal(nominal)?.kind(),
            IrNominalKind::Shared {
                shape: IrShared::Object,
                ..
            }
        ))
    }

    /// Takes the object for a statement that already holds a map's entries
    /// or an earlier object, which it keeps while it is suspended.
    pub(super) fn emit_shared_take(
        &mut self,
        result: IrValueId,
        object: IrValueId,
    ) -> Result<(), BackendFailure> {
        if !self.is_object_handle(object)? {
            return Err(BackendFailure::InvalidIr);
        }
        let arguments = format!("ptr {}, i32 1, ptr {HANDLE}", self.value_name(object));
        self.emit_parking_call(result, "wf__shared_take", &arguments, "take", true, Parked::Word)
    }

    /// A guard's watch of its one object, registering the guard's wake test
    /// when it has one ([`super::wake`]); the runtime evaluates it on the
    /// state each later write leaves.
    pub(super) fn emit_shared_watch(
        &mut self,
        result: IrValueId,
        object: IrValueId,
        test: Option<&IrWakeTest>,
    ) -> Result<(), BackendFailure> {
        let test = self.emit_wake_test(result, test)?;
        let site = self.wait_site_operand(result);
        self.emit_shared_wait(
            result,
            object,
            "wf__shared_watch",
            "watch",
            &format!(", {test}, ptr {site}"),
        )
    }

    /// Watches one object in a guard's watch of several units, with the
    /// guard's wake test for that object when it has one.
    pub(super) fn emit_watch_object(
        &mut self,
        result: IrValueId,
        record: IrRecord,
        object: IrValueId,
        test: Option<&IrWakeTest>,
    ) -> Result<(), BackendFailure> {
        if record.kind() != IrRecordKind::Watch {
            return Err(BackendFailure::InvalidIr);
        }
        let test = self.emit_wake_test(result, test)?;
        let arguments = format!(
            "ptr {}, ptr {}, {test}",
            record_name(record),
            self.value_name(object)
        );
        self.emit_unit_call(result, "wf__watch_object", &arguments)
    }

    /// Gives up this context's hold on the object; a statement that wrote no
    /// part of its state releases it unwritten, which wakes no watch
    /// [SHARE-3].
    pub(super) fn emit_shared_unlock(
        &mut self,
        result: IrValueId,
        object: IrValueId,
        wrote: bool,
    ) -> Result<(), BackendFailure> {
        let entry = if wrote {
            "wf__shared_unlock"
        } else {
            "wf__shared_unlock_unwritten"
        };
        self.names(&[entry]);
        writeln!(
            self.output,
            "  call void @{entry}(ptr {}, i32 1)",
            self.value_name(object)
        )
        .map_err(|_| BackendFailure::TextEmission)?;
        self.emit_constant(result, IrType::Unit, IrConstant::Unit)
    }
}
