//! Atomic statements in the run phase [SHARE-2, SHARE-3]: each target's
//! hold made the object and its state, a map target's table and entries, and
//! each placeholder the expansion left turned into the runtime operation
//! today's lowering emits for it.

use super::{
    Capture, CaptureSource, ChunkSignature, Deferred, HelperKind, PendingHelper, Representation, RewriteFailure, lowered,
    represent,
};
use crate::lowering::rewrite::expand::Layout;
use crate::{
    IrAddressed, IrAtomicStep, IrConstant, IrDrop, IrDropSubject, IrInstruction, IrNominalId,
    IrNominalKind, IrOperation, IrRecord, IrRootId, IrShared, IrTableTake, IrType, IrValueId,
    IrWakeTest,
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
    /// The entries record a key-set target's binding names.
    entries: Option<IrValueId>,
}

/// A map target's state address, kept from its hold for its table step,
/// with the content its hold gave the binding and the instructions that
/// evaluate its key, which today's lowering evaluates after the table.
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
        out: &mut Vec<IrInstruction>,
        root: IrRootId,
        handle: IrValueId,
        key: Option<IrValueId>,
        new_content: IrValueId,
        kept_by_place: bool,
    ) -> Result<(), RewriteFailure> {
        let IrType::Address(IrAddressed::Nominal(nominal)) = self.value_type(handle)? else {
            return Err(RewriteFailure::Unsupported("a target handle that is not an address"));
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
            }) if self.map_entry(*map).is_some() => Some(*state),
            _ => None,
        };
        let Some(state_type) = map_state else {
            if taken.iter().any(|(_, group)| !group.is_empty()) {
                return Err(RewriteFailure::malformed());
            }
            let checked = self.function.analysis.roots[root.index()].ty;
            let state_type = lowered(IrType::Checked(checked), &self.function.analysis.types, self.context)?;
            let referent = IrAddressed::of(state_type).ok_or(RewriteFailure::malformed())?;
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

    fn table(&self, root: IrRootId) -> Option<&Table> {
        self.tables.get(&root)
    }

    /// [SHARE-2] the hold of a map's entries a statement prepares before it
    /// takes the map: the table, the key or key set, and whether it takes
    /// the whole map or only reads.
    fn prepare_hold(&mut self, out: &mut Vec<IrInstruction>, table: &Table) -> Result<(), RewriteFailure> {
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
        if let Some((set, _)) = set {
            let set = self.resolve(*set);
            let entries = table.entries.ok_or(RewriteFailure::malformed())?;
            let position = self.define(out, U64, IrOperation::TableHoldKeys { record, set })?;
            self.define(
                out,
                IrType::Unit,
                IrOperation::EntriesFill {
                    entries,
                    hold: record,
                    position,
                    set,
                },
            )?;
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
    pub(super) fn atomic_step(&mut self, out: &mut Vec<IrInstruction>, step: IrAtomicStep) -> Result<(), RewriteFailure> {
        if let IrAtomicStep::Take { group, .. } = &step {
            self.read_targets
                .extend(group.targets.iter().filter(|(_, wrote)| !wrote).map(|(root, _)| *root));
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
                for (index, (root, wrote)) in targets.iter().enumerate() {
                    let (object, _) = self.object(*root)?;
                    // A map member enters the group through its hold.
                    let hold = match self.table(*root).cloned() {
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
                let [(root, _)] = group.targets.as_slice() else {
                    return Err(RewriteFailure::malformed());
                };
                if let Some(table) = self.table(*root).cloned() {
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
                let (object, _) = self.object(*root)?;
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
                    .and_then(|(root, _)| self.table(*root))
                    .map(|table| table.map);
                self.define(out, IrType::Unit, IrOperation::AtomicGroupRelease { record, nominal })?;
            }
            IrAtomicStep::Release { group, watched } => {
                let [(root, wrote)] = group.targets.as_slice() else {
                    return Err(RewriteFailure::malformed());
                };
                if let Some(table) = self.table(*root) {
                    let nominal = table.map;
                    let operation = match table.take {
                        IrTableTake::Entry { record, read, .. } => IrOperation::TableUnlockEntry { nominal, record, read },
                        IrTableTake::Hold { record, .. } => IrOperation::TableHoldRelease { nominal, record },
                    };
                    self.define(out, IrType::Unit, operation)?;
                    return Ok(());
                }
                let (object, _) = self.object(*root)?;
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
                let (object, _) = self.object(target)?;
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
                    let node = self.at_node.ok_or(RewriteFailure::malformed())?;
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
            // A map target's table, read from its state, and a key set's
            // entries record, its binding's content.
            IrAtomicStep::Table { root, take } => {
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
                    IrTableTake::Hold { set, .. } => set.map(|(set, _)| set),
                };
                if let Some(key) = key {
                    Self::put_offset(out, &mut map_state.key, key);
                }
                if !Self::all_put(&map_state.key) {
                    return Err(RewriteFailure::malformed());
                }
                let entries = match &take {
                    IrTableTake::Hold {
                        set: Some((_, record)),
                        ..
                    } => {
                        let checked = self.function.analysis.roots[root.index()].ty;
                        let IrType::Entries { element } =
                            lowered(IrType::Checked(checked), &self.function.analysis.types, self.context)?
                        else {
                            return Err(RewriteFailure::malformed());
                        };
                        self.define_as(
                            out,
                            map_state.content,
                            IrType::Address(IrAddressed::Entries { element }),
                            IrOperation::EntriesRecord {
                                record: *record,
                                element,
                            },
                        )?;
                        Some(map_state.content)
                    }
                    _ => None,
                };
                self.tables.insert(
                    root,
                    Table {
                        map,
                        table,
                        take,
                        entries,
                    },
                );
            }
            // [SHARE-2] the entry a map entry target names, as the
            // statement reaches it: through its lock, or through its hold's
            // only key.
            IrAtomicStep::Entry { root, result } => {
                let table = self.table(root).cloned().ok_or(RewriteFailure::malformed())?;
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

impl Representation<'_, '_> {
    /// `test`, and the callback it names, if any, represented, which the
    /// completing step files among the function's helpers as today's
    /// lowering files it and has the test name by its ordinal.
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
        // Today's lowering builds a callback with no overlap of its own, so
        // the helpers its body needs are filed with none.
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
