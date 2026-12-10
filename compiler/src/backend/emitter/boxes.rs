use std::fmt::Write;

use super::*;

impl<'program, 'state> FunctionEmitter<'program, 'state> {
    pub(super) fn emit_box_new(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        value: IrValueId,
    ) -> Result<(), BackendFailure> {
        if ty != IrType::Nominal(nominal) {
            return Err(BackendFailure::InvalidIr);
        }
        let IrNominalKind::Box { referent, release } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        if self.value_type(value) != Some(*referent) {
            return Err(BackendFailure::InvalidIr);
        }
        let allocator = if *release == crate::IrReleaseClass::Frozen {
            "wf__frozen_new"
        } else {
            "wf__heap_take"
        };
        let referent_type = self.output.type_name(self.program, *referent)?;
        let nonnull = self.next_temporary()?;
        let oom = format!("box.new.oom.v{}", result.ordinal());
        // The shared label helper keeps this block split visible to
        // `block_exit_label`, so a phi in a successor names the right
        // predecessor.
        let ready = box_new_ready_label(result);
        {
            let emission_argument_0 = self.value_name(result);
            let emission_argument_1 = self.value_name(result);

            {
                self.output.symbol(allocator);
                write!(
                    self.output,
                    "  {emission_argument_0} = call ptr @{allocator}(i64 ptrtoint (ptr getelementptr ({referent_type}, ptr null, i64 1) to i64))\n  %{nonnull} = icmp ne ptr {emission_argument_1}, null\n  br i1 %{nonnull}, label %{ready}, label %{oom}\n"
                )
            }?;
            self.output.open_block(oom.to_string());
            {
                self.output.symbol("wf_resource_abort");
                write!(
                    self.output,
                    "  call void @wf_resource_abort()\n  unreachable\n"
                )
            }?;
            self.output.open_block(ready.to_string());
        };
        let destination = self.value_name(result);
        self.store_value_at(value, &destination)
    }

    pub(super) fn emit_box_deref(
        &mut self,
        result: IrValueId,
        ty: IrType,
        nominal: IrNominalId,
        value: IrValueId,
    ) -> Result<(), BackendFailure> {
        let IrNominalKind::Box { referent, .. } = self.nominal(nominal)?.kind() else {
            return Err(BackendFailure::InvalidIr);
        };
        if ty != *referent || self.value_type(value) != Some(IrType::Nominal(nominal)) {
            return Err(BackendFailure::InvalidIr);
        }
        if self.is_memory_only(ty)? {
            return self.copy_into_result(result, ty, &self.value_name(value));
        }
        {
            let emitted_type_1 = self.output.type_name(self.program, ty)?;
            writeln!(
                self.output,
                "  {} = load {}, ptr {}{}",
                self.value_name(result),
                emitted_type_1,
                self.value_name(value),
                storage_alias::source_read(self.program, ty)
            )
        }
        .map_err(|_| BackendFailure::TextEmission)
    }
}
