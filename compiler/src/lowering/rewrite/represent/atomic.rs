//! Atomic statements in the run phase [SHARE-2, SHARE-3]: each target's
//! hold made the object and its state, a map target's table and entries, and
//! each placeholder the expansion left turned into its runtime operation.

use super::{
    Capture, CaptureSource, ChunkSignature, Deferred, HelperKind, Output, PendingHelper, Representation, RewriteFailure, lowered,
    represent,
};
use crate::lowering::builder::field_maps;
use crate::lowering::rewrite::expand::{HeldEntries, Layout};
use crate::{
    IrAddressed, IrAtomicStep, IrAtomicUnit, IrConstant, IrDrop, IrDropSubject, IrInstruction, IrNominalId,
    IrNominalKind, IrOperation, IrRecord, IrRootId, IrShared, IrStep, IrTableTake, IrType,
    IrValueId, IrWakeTest,
};

const U64: IrType = IrType::Integer {
    width: 64,
    signed: false,
};

/// A map target's table as its statement takes it.
#[derive(Clone)]
pub(super) struct Table {
    /// The map's nominal.
    map: IrNominalId,
    /// The table, read from the target's state.
    table: IrValueId,
    take: IrTableTake,
}

/// A map target's state address, kept from its hold for its table step,
/// with the content its hold gave the binding and the instructions that
/// evaluate its key, which are put back after the table is read.
pub(super) struct MapState {
    state: IrValueId,
    content: IrValueId,
    key: Deferred,
}

impl Representation<'_, '_> {
    /// [SHARE-2] the hold of one target: the object its handle names,
    /// retained when the statement counts a handle, and the address of its
    /// state, which is the binding's content for an object or a whole map.
    /// A map entry's binding takes its content from each entry step, and a
    /// key set's from its table step.
    pub(super) fn hold(
        &mut self,
        out: &mut Output,
        root: IrRootId,
        handle: IrValueId,
        key: Option<IrValueId>,
        new_content: IrValueId,
        kept_by_place: bool,
    ) -> Result<(), RewriteFailure> {
        let IrType::Address(IrAddressed::Nominal(nominal)) = self.value_type(handle)? else {
            return Err(RewriteFailure::unsupported("a target handle that is not an address"));
        };
        // A map target's key or key set, evaluated where its table is read.
        let taken = self.take_values(out, key.into_iter().collect());
        let mut object = self.define(
            out,
            IrType::Nominal(nominal),
            IrOperation::Load {
                address: handle,
                referent: IrAddressed::Nominal(nominal),
            },
        )?;
        if !kept_by_place {
            object = self.define(out, IrType::Nominal(nominal), IrOperation::SharedRetain { nominal, object })?;
        }
        self.objects.insert(root, (object, nominal));
        let map_state = match self.context.nominals.get(nominal.index()).map(|handle| &handle.kind) {
            Some(IrNominalKind::Shared {
                state: state @ IrType::Nominal(map),
                ..
            }) if !self.context.map_values && self.map_entry(*map).is_some() => Some(*state),
            _ => None,
        };
        let Some(state_type) = map_state else {
            if taken.iter().any(|(_, group)| !group.is_empty()) {
                return Err(RewriteFailure::malformed());
            }
            let checked = self.function.analysis.roots[root.index()].ty;
            let state_type = lowered(IrType::Checked(checked), &self.function.analysis.types, self.context)?;
            let referent = IrAddressed::of(state_type).ok_or(RewriteFailure::malformed())?;
            if self.context.map_values {
                self.states.insert(root, (new_content, referent));
            }
            return self.define_as(
                out,
                new_content,
                IrType::Address(referent),
                IrOperation::SharedState { nominal, object },
            );
        };
        let referent = IrAddressed::of(state_type).ok_or(RewriteFailure::malformed())?;
        let state = if key.is_none() {
            self.define_as(
                out,
                new_content,
                IrType::Address(referent),
                IrOperation::SharedState { nominal, object },
            )?;
            new_content
        } else {
            self.define(out, IrType::Address(referent), IrOperation::SharedState { nominal, object })?
        };
        self.map_states.insert(
            root,
            MapState {
                state,
                content: new_content,
                key: taken,
            },
        );
        Ok(())
    }

    /// The entry type of the map `nominal`.
    pub(super) fn map_entry(&self, nominal: IrNominalId) -> Option<IrType> {
        match self.context.nominals.get(nominal.index()).map(|map| &map.kind) {
            Some(IrNominalKind::Shared {
                shape: IrShared::Map { entry },
                ..
            }) => Some(*entry),
            _ => None,
        }
    }

    fn table(&self, unit: IrAtomicUnit) -> Option<&Table> {
        self.tables.get(&unit)
    }

    /// [SHARE-3] the table of the map `map` of the state `root` holds, by
    /// its place among the state's maps at paths of struct fields, and its
    /// nominal. A statement reads the table before it holds the map: the map
    /// keeps its address while the object lives.
    fn state_table(
        &mut self,
        out: &mut Output,
        root: IrRootId,
        map: u32,
    ) -> Result<(IrNominalId, IrValueId), RewriteFailure> {
        let (mut address, mut referent) = *self.states.get(&root).ok_or(RewriteFailure::malformed())?;
        let path = field_maps(self.context.nominals, referent.ty())
            .into_iter()
            .nth(map as usize)
            .ok_or(RewriteFailure::malformed())?;
        for field in path {
            let (projection, next) = self.projection(referent, IrStep::Field(field))?;
            address = self.define(
                out,
                IrType::Address(next),
                IrOperation::ProjectAddress { address, projection },
            )?;
            referent = next;
        }
        let IrAddressed::Nominal(nominal) = referent else {
            return Err(RewriteFailure::malformed());
        };
        let table = self.define(out, IrType::Nominal(nominal), IrOperation::Load { address, referent })?;
        Ok((nominal, table))
    }

    /// The address of the entry the lock `unit` covers, and what it holds.
    pub(super) fn held_entry(
        &mut self,
        out: &mut Output,
        unit: IrAtomicUnit,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let table = self.table(unit).ok_or(RewriteFailure::malformed())?;
        let nominal = table.map;
        let IrTableTake::Entry { record, .. } = table.take else {
            return Err(RewriteFailure::malformed());
        };
        let entry = self
            .map_entry(nominal)
            .and_then(IrAddressed::of)
            .ok_or(RewriteFailure::malformed())?;
        let address = self.define(
            out,
            IrType::Address(entry),
            IrOperation::TableEntrySlot { nominal, record },
        )?;
        Ok((address, entry))
    }

    /// [SHARE-2] the hold of a map's entries a statement prepares before it
    /// takes the map: the table, the key or key set, and whether it takes
    /// the whole map or only reads.
    fn prepare_hold(&mut self, out: &mut Output, table: &Table) -> Result<(), RewriteFailure> {
        let IrTableTake::Hold {
            record,
            whole,
            key,
            set,
            read,
        } = &table.take
        else {
            return Ok(());
        };
        let record = *record;
        self.define(
            out,
            IrType::Unit,
            IrOperation::TableHoldBegin {
                record,
                table: table.table,
            },
        )?;
        if let Some(key) = key {
            let key = self.resolve(*key);
            self.define(out, U64, IrOperation::TableHoldKey { record, key })?;
        }
        if let Some(set) = set {
            let set = self.resolve(*set);
            self.define(out, U64, IrOperation::TableHoldKeys { record, set })?;
        }
        if *whole {
            self.define(out, IrType::Unit, IrOperation::TableHoldWhole { record })?;
        }
        if *read {
            self.define(out, IrType::Unit, IrOperation::TableHoldRead { record })?;
        }
        Ok(())
    }

    /// The record a map target's take keeps.
    fn take_record(take: &IrTableTake) -> IrRecord {
        match take {
            IrTableTake::Entry { record, .. } | IrTableTake::Hold { record, .. } => *record,
        }
    }

    /// One step of an atomic statement, in the run phase.
    pub(super) fn atomic_step(&mut self, out: &mut Output, step: IrAtomicStep) -> Result<(), RewriteFailure> {
        // Where maps are ordinary values, what a statement only reads is
        // told of each borrow ([`Layout::read_borrows`]).
        if let IrAtomicStep::Take { group, .. } = &step
            && !self.context.map_values
        {
            self.read_targets
                .extend(group.targets.iter().filter(|(_, wrote)| !wrote).map(|(unit, _)| unit.root));
        }
        const WORD: IrAddressed = IrAddressed::Integer {
            width: 64,
            signed: false,
        };
        let word = WORD.ty();
        match step {
            IrAtomicStep::Begin => {
                self.define(out, IrType::Unit, IrOperation::SnapshotAtomicBegin)?;
            }
            IrAtomicStep::End => {
                self.define(out, IrType::Unit, IrOperation::SnapshotAtomicEnd)?;
            }
            IrAtomicStep::Flag { result } => {
                let zero = self.define(
                    out,
                    word,
                    IrOperation::Constant(IrConstant::Integer { ty: word, bits: 0 }),
                )?;
                self.define_as(
                    out,
                    result,
                    IrType::Address(WORD),
                    IrOperation::AddressOf {
                        value: zero,
                        referent: WORD,
                    },
                )?;
            }
            IrAtomicStep::Untaken { result, flag } => {
                let taken = self.define(
                    out,
                    word,
                    IrOperation::Load {
                        address: flag,
                        referent: WORD,
                    },
                )?;
                let zero = self.define(
                    out,
                    word,
                    IrOperation::Constant(IrConstant::Integer { ty: word, bits: 0 }),
                )?;
                self.define_as(
                    out,
                    result,
                    IrType::Bool,
                    IrOperation::Integer {
                        operation: crate::IrIntegerOperation::Equal,
                        operand_type: word,
                        arguments: vec![taken, zero],
                    },
                )?;
            }
            IrAtomicStep::Mark { flag, taken } => {
                let value = self.define(
                    out,
                    word,
                    IrOperation::Constant(IrConstant::Integer {
                        ty: word,
                        bits: u64::from(taken),
                    }),
                )?;
                out.push(IrInstruction::Store {
                    address: flag,
                    value,
                    referent: WORD,
                });
            }
            // [SHARE-2] a group of several objects is taken through its
            // record: each target entered, then the whole group taken.
            IrAtomicStep::Take {
                group:
                    crate::IrAtomicGroup {
                        targets,
                        record: Some(record),
                    },
                first,
            } => {
                for (index, (unit, wrote)) in targets.iter().enumerate() {
                    let (object, _) = self.object(unit.root)?;
                    // A map member enters the group through its hold.
                    let hold = match self.table(*unit).cloned() {
                        Some(table) => {
                            self.prepare_hold(out, &table)?;
                            match table.take {
                                IrTableTake::Hold { record, .. } => Some(record),
                                IrTableTake::Entry { .. } => return Err(RewriteFailure::malformed()),
                            }
                        }
                        None => None,
                    };
                    self.define(
                        out,
                        IrType::Unit,
                        IrOperation::AtomicGroupTarget {
                            record,
                            index: u32::try_from(index).map_err(|_| RewriteFailure::malformed())?,
                            object,
                            hold,
                            wrote: *wrote,
                        },
                    )?;
                }
                let operation = if first {
                    IrOperation::AtomicGroupAcquire { record }
                } else {
                    IrOperation::AtomicGroupTake { record }
                };
                self.define(out, IrType::Unit, operation)?;
            }
            IrAtomicStep::Take { group, first } => {
                let [(unit, _)] = group.targets.as_slice() else {
                    return Err(RewriteFailure::malformed());
                };
                if let Some(table) = self.table(*unit).cloned() {
                    match table.take {
                        IrTableTake::Entry {
                            record,
                            key,
                            read,
                            inserts,
                            stable_absence,
                        } => {
                            let key = self.resolve(key);
                            self.define(
                                out,
                                IrType::Unit,
                                IrOperation::TableLockEntry {
                                    record,
                                    table: table.table,
                                    key,
                                    read,
                                    inserts,
                                    stable_absence,
                                },
                            )?;
                        }
                        IrTableTake::Hold { record, .. } => {
                            self.prepare_hold(out, &table)?;
                            self.define(out, IrType::Unit, IrOperation::TableHoldTake { record })?;
                        }
                    }
                    return Ok(());
                }
                let (object, _) = self.object(unit.root)?;
                let operation = if first {
                    IrOperation::SharedAcquire { object }
                } else {
                    IrOperation::SharedTake { object }
                };
                self.define(out, IrType::Unit, operation)?;
            }
            IrAtomicStep::Release {
                group: crate::IrAtomicGroup {
                    record: Some(record),
                    targets,
                },
                ..
            } => {
                // A group of maps gives up its holds through the first's
                // nominal.
                let nominal = targets
                    .first()
                    .and_then(|(unit, _)| self.table(*unit))
                    .map(|table| table.map);
                self.define(out, IrType::Unit, IrOperation::AtomicGroupRelease { record, nominal })?;
            }
            IrAtomicStep::Release { group, watched } => {
                let [(unit, wrote)] = group.targets.as_slice() else {
                    return Err(RewriteFailure::malformed());
                };
                if let Some(table) = self.table(*unit) {
                    let nominal = table.map;
                    let operation = match table.take {
                        IrTableTake::Entry { record, read, .. } => IrOperation::TableUnlockEntry { nominal, record, read },
                        // The active rules' holds record the entries they
                        // write; an exclusive write records none.
                        IrTableTake::Hold { record, .. } => IrOperation::TableHoldRelease {
                            nominal,
                            record,
                            wrote: self.context.map_values && *wrote && !watched,
                        },
                    };
                    self.define(out, IrType::Unit, operation)?;
                    return Ok(());
                }
                let (object, _) = self.object(unit.root)?;
                self.define(
                    out,
                    IrType::Unit,
                    IrOperation::SharedUnlock {
                        object,
                        wrote: *wrote && !watched,
                    },
                )?;
            }
            IrAtomicStep::Watch {
                target,
                test,
                site,
                record,
            } => {
                // A map is watched whole, with no test of its own.
                if let Some(table) = self.table(target) {
                    let table = table.table;
                    let record = record.ok_or(RewriteFailure::malformed())?;
                    self.define(out, IrType::Unit, IrOperation::WatchTable { record, table })?;
                    return Ok(());
                }
                let (object, _) = self.object(target.root)?;
                let (test, callback) = match test {
                    Some(test) => {
                        let (test, callback) = self.wake_callback(test)?;
                        (Some(test), callback)
                    }
                    None => (None, None),
                };
                let operation = match record {
                    None => IrOperation::SharedWatch { object, test, site },
                    Some(record) => IrOperation::WatchObject { record, object, test },
                };
                let result = self.define(out, IrType::Unit, operation)?;
                if let Some(kind) = callback {
                    let node = out.node.ok_or(RewriteFailure::malformed())?;
                    let site = self.node(node)?.clone();
                    self.helpers.push(PendingHelper {
                        site,
                        result,
                        kind,
                    });
                }
            }
            IrAtomicStep::WatchBegin { record } => {
                self.define(out, IrType::Unit, IrOperation::WatchBegin { record })?;
            }
            IrAtomicStep::WatchPark { record, site } => {
                self.define(out, IrType::Unit, IrOperation::WatchPark { record, site })?;
            }
            IrAtomicStep::Drops { targets } => {
                let drops = targets
                    .iter()
                    .map(|root| {
                        self.object(*root).map(|(object, nominal)| IrDrop {
                            subject: IrDropSubject::Value(object),
                            ty: IrType::Nominal(nominal),
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                out.push(IrInstruction::Drops(drops));
            }
            // A map target's table, read from its state, and a key set
            // target's entries, its binding's content: the statement reads
            // its key set when it begins, and its hold takes the set's keys
            // alone.
            IrAtomicStep::Table {
                unit: unit @ IrAtomicUnit { root, map: Some(map) },
                take,
            } => {
                let (map, table) = self.state_table(out, root, map)?;
                self.tables.insert(unit, Table { map, table, take });
            }
            IrAtomicStep::Table { unit, take } => {
                let root = unit.root;
                let mut map_state = self.map_states.remove(&root).ok_or(RewriteFailure::malformed())?;
                let IrType::Address(referent @ IrAddressed::Nominal(map)) = self.value_type(map_state.state)? else {
                    return Err(RewriteFailure::malformed());
                };
                let table = self.define(
                    out,
                    IrType::Nominal(map),
                    IrOperation::Load {
                        address: map_state.state,
                        referent,
                    },
                )?;
                let key = match &take {
                    IrTableTake::Entry { key, .. } | IrTableTake::Hold { key: Some(key), .. } => Some(*key),
                    IrTableTake::Hold { set, .. } => *set,
                };
                if let Some(key) = key {
                    Self::put_offset(out, &mut map_state.key, key);
                }
                if !Self::all_put(&map_state.key) {
                    return Err(RewriteFailure::malformed());
                }
                if let IrTableTake::Hold {
                    record,
                    set: Some(set),
                    ..
                } = &take
                {
                    let checked = self.function.analysis.roots[root.index()].ty;
                    let IrType::Entries { element } =
                        lowered(IrType::Checked(checked), &self.function.analysis.types, self.context)?
                    else {
                        return Err(RewriteFailure::malformed());
                    };
                    self.define_as(
                        out,
                        map_state.content,
                        IrType::EntriesReference { element },
                        IrOperation::EntriesOfHold {
                            hold: *record,
                            set: self.resolve(*set),
                            element,
                        },
                    )?;
                }
                self.tables.insert(unit, Table { map, table, take });
            }
            // [SHARE-2] the entry a map entry target names, as the
            // statement reaches it: through its lock, or through its hold's
            // only key.
            IrAtomicStep::Entry { root, result } => {
                let table = self
                    .table(IrAtomicUnit { root, map: None })
                    .cloned()
                    .ok_or(RewriteFailure::malformed())?;
                let entry = self.map_entry(table.map).ok_or(RewriteFailure::malformed())?;
                let referent = IrAddressed::of(entry).ok_or(RewriteFailure::malformed())?;
                let nominal = table.map;
                let record = Self::take_record(&table.take);
                let operation = match table.take {
                    IrTableTake::Entry { .. } => IrOperation::TableEntrySlot { nominal, record },
                    IrTableTake::Hold { key: Some(_), .. } => {
                        let position = self.define(
                            out,
                            U64,
                            IrOperation::Constant(IrConstant::Integer { ty: U64, bits: 0 }),
                        )?;
                        IrOperation::TableHoldSlot {
                            nominal,
                            record,
                            position,
                        }
                    }
                    IrTableTake::Hold { .. } => return Err(RewriteFailure::malformed()),
                };
                self.define_as(out, result, IrType::Address(referent), operation)?;
            }
        }
        Ok(())
    }
}

/// References to the entries a key set names in a map [SHARE-2].
impl Representation<'_, '_> {
    /// What a place below the reference `value` starts from: the address it
    /// is and what that holds, or the entries it names [SHARE-2].
    pub(super) fn reference_base(&self, value: IrValueId) -> Result<Option<(IrValueId, IrAddressed)>, RewriteFailure> {
        Ok(match self.value_type(value)? {
            IrType::Address(referent) => Some((value, referent)),
            IrType::EntriesReference { element } => Some((value, IrAddressed::Entries { element })),
            _ => None,
        })
    }

    /// The element of the entries a borrow of held entries names.
    pub(super) fn entries_element(&self, held: HeldEntries) -> Result<crate::IrElement, RewriteFailure> {
        match lowered(held.ty, &self.function.analysis.types, self.context)? {
            IrType::Entries { element } => Ok(element),
            _ => Err(RewriteFailure::unsupported("the entries of a key set a map holds")),
        }
    }

    /// What one of the entries of element `element` holds.
    pub(super) fn entry_referent(&self, element: crate::IrElement) -> Result<IrAddressed, RewriteFailure> {
        self.context
            .elements
            .get(element.index())
            .copied()
            .and_then(IrAddressed::of)
            .ok_or(RewriteFailure::malformed())
    }

    /// The reference a borrow of the entries `set` names gives, in the map
    /// `map` whose state is at `address` and whose statement holds it whole.
    pub(super) fn hold_entries(
        &mut self,
        out: &mut Output,
        map: IrNominalId,
        address: IrValueId,
        set: IrValueId,
        held: HeldEntries,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let element = self.entries_element(held)?;
        let table = self.define(
            out,
            IrType::Nominal(map),
            IrOperation::Load {
                address,
                referent: IrAddressed::Nominal(map),
            },
        )?;
        let operation = if self.context.map_values && held.write {
            IrOperation::MapOwnEntries {
                table,
                set,
                element,
                access: self.own,
            }
        } else {
            IrOperation::TableHeldEntries {
                table,
                set,
                write: held.write,
                element,
            }
        };
        let entries = self.define(out, IrType::EntriesReference { element }, operation)?;
        Ok((entries, IrAddressed::Entries { element }))
    }

    /// Where `step` leads from the entries the reference `entries` names, of
    /// element `element`: to one of them [OP-4], or, for their length, to
    /// the key set they follow, whose own length it is.
    pub(super) fn below_entries(
        &mut self,
        out: &mut Output,
        entries: IrValueId,
        element: crate::IrElement,
        step: IrStep,
    ) -> Result<(IrValueId, IrAddressed), RewriteFailure> {
        let (referent, operation) = match step {
            IrStep::Index { offset, .. } => (
                self.entry_referent(element)?,
                IrOperation::EntriesSlot { entries, offset },
            ),
            IrStep::Measure(_) => (IrAddressed::KeySet, IrOperation::EntriesSet { entries }),
            _ => return Err(RewriteFailure::malformed()),
        };
        Ok((self.define(out, IrType::Address(referent), operation)?, referent))
    }
}

impl Representation<'_, '_> {
    /// `test`, and the callback it names, if any, represented, which the
    /// completing step files among the function's helpers in statement
    /// order and has the test name by its ordinal.
    fn wake_callback(&mut self, mut test: IrWakeTest) -> Result<(IrWakeTest, Option<HelperKind>), RewriteFailure> {
        let Some(number) = test.callback else {
            return Ok((test, None));
        };
        let callback = self
            .callbacks
            .get_mut(number as usize)
            .and_then(Option::take)
            .ok_or(RewriteFailure::malformed())?;
        let (state, locals) = test.values.split_first().ok_or(RewriteFailure::malformed())?;
        if locals.len() != callback.captures.len() {
            return Err(RewriteFailure::malformed());
        }
        let mut captures = vec![Capture {
            root: callback.target,
            source: CaptureSource::Direct(*state),
            ty: self.value_type(*state)?,
            readonly: false,
        }];
        for ((root, ty), value) in callback.captures.iter().zip(locals) {
            captures.push(Capture {
                root: *root,
                source: CaptureSource::Direct(*value),
                ty: *ty,
                readonly: false,
            });
        }
        let signature = ChunkSignature {
            result: IrType::Bool,
            captures,
            by_value: true,
            families: Vec::new(),
        };
        // A callback has no overlap of its own, so the helpers its body
        // needs are filed with none.
        let mut function = callback.function;
        let (splits, helpers) = represent(
            &mut function,
            &mut Layout::default(),
            self.checked,
            self.storages,
            self.context,
            self.index,
            self.symbol,
            Some(&signature),
        )?;
        if !splits.is_empty() {
            return Err(RewriteFailure::malformed());
        }
        test.callback = None;
        Ok((
            test,
            Some(HelperKind::Callback {
                function: Box::new(function),
                helpers,
            }),
        ))
    }
}
