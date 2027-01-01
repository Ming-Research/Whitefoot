//! Maps as ordinary values, as the specification's rules form them [TYPE-12]: what an exclusive
//! write of an entry tells the runtime of the references into its map, and the writes and moves of
//! values that hold maps at paths of struct fields, which leave each map where other statements
//! find it.

use super::{Output, Representation, RewriteFailure, State};
use crate::lowering::builder::field_maps;
use crate::lowering::rewrite::storage::Storage;
use crate::{
    IrAddressed, IrAnalysisInstruction, IrAtomicStep, IrDrop, IrDropSubject, IrFunction,
    IrInstruction, IrNominalKind, IrOperation, IrOwnAccess, IrPlace, IrPlaceStep, IrRecord,
    IrRecordKind, IrRegionId, IrRegionKind, IrStep, IrTableTake, IrTerminator, IrType, IrValueId,
};

/// The access that lets the runtime remove nothing.
pub(super) const UNKNOWN_ACCESS: IrOwnAccess = IrOwnAccess {
    keep: true,
    passed: false,
    unkept: false,
};

/// The first record number none of `function`'s statements uses.
pub(super) fn first_free_record(function: &IrFunction) -> u32 {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|instruction| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Atomic(step)) => match step {
                IrAtomicStep::Table {
                    take: IrTableTake::Entry { record, .. } | IrTableTake::Hold { record, .. },
                    ..
                }
                | IrAtomicStep::WatchBegin { record } => Some(record.index),
                IrAtomicStep::Take { group, .. } => group.record.map(|record| record.index),
                _ => None,
            },
            _ => None,
        })
        .max()
        .map_or(0, |last| last + 1)
}

impl Representation<'_, '_> {
    /// What an exclusive write of an entry in `statement` tells the runtime,
    /// where a named reference takes the entry's address when `keep`: the
    /// addresses the statement gave its calls before may still be in use,
    /// and a named reference may be valid where the checker says so.
    pub(super) fn own_access(
        &self,
        statement: IrRegionId,
        keep: bool,
    ) -> Result<IrOwnAccess, RewriteFailure> {
        let named = match self.function.analysis.regions[statement.index()].node {
            Some(node) => {
                let path = self.node(node)?;
                self.checked.entry_reference_statements.contains(path)
            }
            None => true,
        };
        Ok(IrOwnAccess {
            keep,
            passed: !self.passing.contains(&statement),
            unkept: !named,
        })
    }

    /// Whether the last step of `place` is a subscript, as an entry's is.
    pub(super) fn selects_entry(place: &IrPlace) -> bool {
        matches!(place.steps.last(), Some(IrStep::Index { .. }))
    }

    /// Whether `result`, borrowed in `block` by the match `region`, is what
    /// the match selects an arm by.
    pub(super) fn matches_borrow(
        &self,
        block: usize,
        region: IrRegionId,
        result: IrValueId,
    ) -> bool {
        matches!(
            self.function.analysis.regions[region.index()].kind,
            IrRegionKind::Branch | IrRegionKind::Initializer(_)
        ) && matches!(
            &self.function.blocks[block].terminator,
            IrTerminator::Match { scrutinee, .. } if *scrutinee == result
        )
    }

    /// Whether a value of type `ty` at `place` holds a map another context
    /// may reach there: the place is a reference's referent or a path of
    /// struct fields below one, and so may be part of a shared object's
    /// state, and `ty` holds a map at such a path. The caller of a function
    /// decides what its reference names, so every such place is taken for
    /// one.
    pub(super) fn keeps_maps(&self, place: &IrPlace, ty: IrType) -> Result<bool, RewriteFailure> {
        let fields = match place.steps.as_slice() {
            [IrStep::Referent, fields @ ..] => fields,
            fields if self.storage(place.base)? == Storage::Memory => fields,
            _ => return Ok(false),
        };
        Ok(fields.iter().all(|step| matches!(step, IrStep::Field(_)))
            && !field_maps(self.context.nominals, ty).is_empty())
    }

    /// Whether `result`, read from `place`, moves maps out of a place that
    /// keeps them.
    pub(super) fn reads_out_maps(
        &self,
        result: IrValueId,
        place: &IrPlace,
    ) -> Result<bool, RewriteFailure> {
        self.keeps_maps(place, self.value_type(result)?)
    }

    /// Defines `result` as the value at `place`, which keeps its maps: each
    /// map's entries move into a new map of the value's, and every other
    /// part moves as it is stored.
    pub(super) fn take_keeping_maps(
        &mut self,
        out: &mut Output,
        result: IrValueId,
        place: &IrPlace,
        state: &State,
    ) -> Result<(), RewriteFailure> {
        let (address, referent) = self.place_address(out, place, state)?;
        let maps = field_maps(self.context.nominals, referent.ty());
        let mut value = self.define(out, referent.ty(), IrOperation::Load { address, referent })?;
        let count = maps.len();
        for (index, path) in maps.into_iter().enumerate() {
            let last = index + 1 == count;
            let (ty, table) = self.map_at(out, value, &path)?;
            let operation = IrOperation::MapTakeContents { table };
            if path.is_empty() {
                return self.define_as(out, result, ty, operation);
            }
            let taken = self.define(out, ty, operation)?;
            value = self.replace_fields(out, value, &path, taken, last.then_some(result))?;
        }
        Ok(())
    }

    /// Stores `value` at `address`, which holds `referent` and keeps its
    /// maps: the entries of each are exchanged with those of the value's
    /// map there, and every other part is stored, the maps' addresses not
    /// even as they are, since statements that hold no lock of the place read
    /// them. Gives the releases owed
    /// after the write: the value's maps, which then hold what the place's
    /// maps held, and, when `releases`, each other part displaced.
    pub(super) fn store_keeping_maps(
        &mut self,
        out: &mut Output,
        address: IrValueId,
        referent: IrAddressed,
        value: IrValueId,
        releases: bool,
    ) -> Result<Vec<IrDrop>, RewriteFailure> {
        if self.value_type(value)? != referent.ty() {
            return Err(RewriteFailure::malformed());
        }
        let maps = field_maps(self.context.nominals, referent.ty());
        let previous = self.define(out, referent.ty(), IrOperation::Load { address, referent })?;
        let mut displaced = previous;
        let mut drops = Vec::with_capacity(maps.len());
        let whole = maps == [Vec::new()];
        for path in &maps {
            let (_, stays) = self.map_at(out, previous, path)?;
            let (ty, given) = self.map_at(out, value, path)?;
            self.define(
                out,
                IrType::Unit,
                IrOperation::ConcurrentHashMapSwap {
                    first: stays,
                    second: given,
                },
            )?;
            if whole {
                displaced = given;
            } else {
                displaced = self.replace_fields(out, displaced, path, given, None)?;
            }
            drops.push(IrDrop {
                subject: IrDropSubject::Value(given),
                ty,
            });
        }
        self.store_beside_maps(out, address, referent, value)?;
        if releases {
            return self.displaced_drops(out, displaced);
        }
        Ok(drops)
    }

    /// Stores at `address`, which holds `referent`, each part of `value` that
    /// is not a map at a path of struct fields and holds none.
    fn store_beside_maps(
        &mut self,
        out: &mut Output,
        address: IrValueId,
        referent: IrAddressed,
        value: IrValueId,
    ) -> Result<(), RewriteFailure> {
        let context = self.context;
        let maps = field_maps(context.nominals, referent.ty());
        if maps.is_empty() {
            out.push(IrInstruction::Store {
                address,
                value,
                referent,
            });
            return Ok(());
        }
        if maps == [Vec::new()] {
            return Ok(());
        }
        let IrAddressed::Nominal(nominal) = referent else {
            return Err(RewriteFailure::malformed());
        };
        let IrNominalKind::Struct { fields } = &context.nominals[nominal.index()].kind else {
            return Err(RewriteFailure::malformed());
        };
        for (field, record) in (0_u32..).zip(fields) {
            if field_maps(context.nominals, record.ty) == [Vec::new()] {
                continue;
            }
            let held = IrAddressed::of(record.ty).ok_or(RewriteFailure::malformed())?;
            let part = self.define(
                out,
                IrType::Address(held),
                IrOperation::ProjectAddress {
                    address,
                    projection: IrPlaceStep::Field { nominal, field },
                },
            )?;
            let (ty, projection) = self.field_projection(value, field, false)?;
            let stored = self.define(out, ty, projection)?;
            self.store_beside_maps(out, part, held, stored)?;
        }
        Ok(())
    }

    /// One step of the atomic statement `statement` in a program that clears
    /// maps: the values its clears take are released once it has given up
    /// everything it holds, after its last unit is unlocked and before a
    /// false guard's wait.
    pub(super) fn clearing_step(
        &mut self,
        out: &mut Output,
        statement: IrRegionId,
        step: IrAtomicStep,
    ) -> Result<(), RewriteFailure> {
        let record = match self.cleared.get(&statement) {
            Some(record) => *record,
            None => {
                let record = IrRecord {
                    index: self.records,
                    kind: IrRecordKind::Cleared,
                };
                self.records = self
                    .records
                    .checked_add(1)
                    .ok_or(RewriteFailure::malformed())?;
                self.cleared.insert(statement, record);
                record
            }
        };
        let (before, after) = match &step {
            IrAtomicStep::Begin => (None, Some(IrOperation::StatementOpen { record })),
            IrAtomicStep::Take { first: true, .. } => {
                (None, Some(IrOperation::StatementBegin { record }))
            }
            IrAtomicStep::Watch { record: None, .. } => {
                (Some(IrOperation::StatementEnd { record }), None)
            }
            IrAtomicStep::End => (None, Some(IrOperation::StatementEnd { record })),
            _ => (None, None),
        };
        if let Some(operation) = before {
            self.define(out, IrType::Unit, operation)?;
        }
        self.atomic_step(out, step)?;
        if let Some(operation) = after {
            self.define(out, IrType::Unit, operation)?;
        }
        Ok(())
    }

    /// The map at the struct field path `path` of `value`, and its type.
    fn map_at(
        &mut self,
        out: &mut Output,
        value: IrValueId,
        path: &[u32],
    ) -> Result<(IrType, IrValueId), RewriteFailure> {
        let mut map = value;
        for field in path {
            let (ty, projection) = self.field_projection(map, *field, false)?;
            map = self.define(out, ty, projection)?;
        }
        Ok((self.value_type(map)?, map))
    }
}
