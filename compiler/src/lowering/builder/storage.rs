//! Loads and stores through a stable storage address.

use super::*;

impl IrBuilder<'_> {
    pub(super) fn load_storage_value(
        &mut self,
        storage: IrValueId,
    ) -> Result<IrValueId, LoweringFailure> {
        let IrType::Address(referent) = self.value_type(storage)? else {
            return Ok(storage);
        };
        self.define(
            referent.ty(),
            IrOperation::Load {
                address: storage,
                referent,
            },
        )
    }

    pub(super) fn store_addressed(
        &mut self,
        address: IrValueId,
        value: IrValueId,
        referent: IrAddressed,
    ) -> Result<(), LoweringFailure> {
        if self.value_type(address)? != IrType::Address(referent)
            || self.value_type(value)? != referent.ty()
        {
            return Err(LoweringFailure::InvalidCheckedProgram);
        }
        self.current_block_mut()?
            .instructions
            .push(IrInstruction::Store {
                address,
                value,
                referent,
            });
        Ok(())
    }
}
