//! [SHARE-1, SHARE-3] the maps a value holds at paths of struct fields, itself
//! included. Under the draft's rules each such map of a shared object's state
//! has a lock of its own, and a statement that holds another part of the
//! state reads the map's address without that lock, so the map stays where it
//! is while it is reachable: a write of a value over one exchanges the
//! entries and keeps the address. A map below an element, a `Box`, an enum's
//! payload or another map's entry has no lock of its own and moves as its
//! address does.

use super::*;

/// The struct field paths of the maps `ty` holds, in declaration order; the
/// empty path where `ty` is a map.
pub(in crate::lowering) fn field_maps(nominals: &[IrNominal], ty: IrType) -> Vec<Vec<u32>> {
    fn walk(nominals: &[IrNominal], ty: IrType, path: &mut Vec<u32>, found: &mut Vec<Vec<u32>>) {
        let IrType::Nominal(nominal) = ty else {
            return;
        };
        match nominals.get(nominal.index()).map(|nominal| &nominal.kind) {
            Some(IrNominalKind::Shared {
                shape: IrShared::Map { .. },
                ..
            }) => found.push(path.clone()),
            Some(IrNominalKind::Struct { fields }) => {
                for (field, record) in (0_u32..).zip(fields) {
                    path.push(field);
                    walk(nominals, record.ty, path, found);
                    path.pop();
                }
            }
            _ => {}
        }
    }
    let mut found = Vec::new();
    walk(nominals, ty, &mut Vec::new(), &mut found);
    found
}

impl IrBuilder<'_> {
    /// Each part of the storage at `address`, which holds `referent`, that is
    /// a map at a path of struct fields, or a largest part with no such map:
    /// its address, what it holds and whether it is a map.
    fn map_parts(
        &mut self,
        address: IrValueId,
        referent: IrAddressed,
        parts: &mut Vec<(IrValueId, IrAddressed, bool)>,
    ) -> Result<(), LoweringFailure> {
        let maps = field_maps(self.nominals, referent.ty());
        if maps.is_empty() || maps == [Vec::new()] {
            parts.push((address, referent, !maps.is_empty()));
            return Ok(());
        }
        let IrAddressed::Nominal(nominal) = referent else {
            return Err(LoweringFailure::InvalidCheckedProgram);
        };
        let IrNominalKind::Struct { fields } = &self.nominals[nominal.index()].kind else {
            return Err(LoweringFailure::InvalidCheckedProgram);
        };
        let types = fields.iter().map(|field| field.ty).collect::<Vec<_>>();
        for (field, ty) in (0_u32..).zip(types) {
            let held = IrAddressed::of(ty).ok_or(LoweringFailure::InvalidCheckedProgram)?;
            let part = self.define(
                IrType::Address(held),
                IrOperation::ProjectAddress {
                    address,
                    projection: IrPlaceStep::Field { nominal, field },
                },
            )?;
            self.map_parts(part, held, parts)?;
        }
        Ok(())
    }

    /// [OP-11] exchanges the values stored at `first` and `second`, which may
    /// be one place: the entries of each map at a path of struct fields, and
    /// every other part as it is stored.
    pub(super) fn exchange(
        &mut self,
        first: IrValueId,
        second: IrValueId,
        referent: IrAddressed,
    ) -> Result<(), LoweringFailure> {
        let (mut firsts, mut seconds) = (Vec::new(), Vec::new());
        self.map_parts(first, referent, &mut firsts)?;
        self.map_parts(second, referent, &mut seconds)?;
        for ((first, referent, map), (second, _, _)) in firsts.into_iter().zip(seconds) {
            let mut load = |address| {
                self.define(
                    referent.ty(),
                    IrOperation::Load { address, referent },
                )
            };
            let held_first = load(first)?;
            let held_second = load(second)?;
            if map {
                self.define(
                    IrType::Unit,
                    IrOperation::ConcurrentHashMapSwap {
                        first: held_first,
                        second: held_second,
                    },
                )?;
            } else {
                self.store_addressed(first, held_second, referent)?;
                self.store_addressed(second, held_first, referent)?;
            }
        }
        Ok(())
    }

    /// Settles each map at a path of struct fields of the state at `address`,
    /// which statements may lock from now on.
    pub(super) fn settle_field_maps(
        &mut self,
        address: IrValueId,
        referent: IrAddressed,
    ) -> Result<(), LoweringFailure> {
        if field_maps(self.nominals, referent.ty()).is_empty() {
            return Ok(());
        }
        let mut parts = Vec::new();
        self.map_parts(address, referent, &mut parts)?;
        for (address, referent, map) in parts {
            if map {
                let table = self.define(
                    referent.ty(),
                    IrOperation::Load { address, referent },
                )?;
                self.define(IrType::Unit, IrOperation::MapSettle { table })?;
            }
        }
        Ok(())
    }
}
