use super::floating::canonical_nan_bits;
use super::*;

impl FunctionEmitter<'_, '_> {
    pub(super) fn emit_reinterpret(
        &mut self,
        result: IrValueId,
        result_type: IrType,
        source_type: IrType,
        destination_type: IrType,
        value: IrValueId,
    ) -> Result<(), BackendFailure> {
        if result_type != destination_type
            || source_type == destination_type
            || self.value_type(value) != Some(source_type)
        {
            return Err(BackendFailure::InvalidIr);
        }
        match (source_type, destination_type) {
            (
                IrType::Integer {
                    width: source_width,
                    signed: source_signed,
                },
                IrType::Integer {
                    width: destination_width,
                    signed: destination_signed,
                },
            ) if source_width == destination_width && source_signed != destination_signed => {
                return writeln!(
                    self.output,
                    "  {} = or i{source_width} {}, 0",
                    self.value_name(result),
                    self.value_name(value)
                )
                .map_err(|_| BackendFailure::TextEmission);
            }
            (
                IrType::Integer {
                    width: source_width,
                    ..
                },
                IrType::Float {
                    width: destination_width,
                },
            )
            | (
                IrType::Float {
                    width: source_width,
                },
                IrType::Integer {
                    width: destination_width,
                    ..
                },
            ) if source_width == destination_width && matches!(source_width, 32 | 64) => {}
            _ => return Err(BackendFailure::InvalidIr),
        }
        let source_ty = self.output.type_name(self.program, source_type)?;
        let destination_ty = self.output.type_name(self.program, destination_type)?;
        let result = self.value_name(result);
        let value = self.value_name(value);
        let IrType::Float { width } = source_type else {
            return writeln!(
                self.output,
                "  {result} = bitcast {source_ty} {value} to {destination_ty}"
            )
            .map_err(|_| BackendFailure::TextEmission);
        };
        // [OP-17] A float type has one NaN, whatever bits the arithmetic that
        // made it left, so its encoding is chosen here, where bits are read.
        // The select is on the integer: a float select or a canonicalizing
        // float operation could be simplified back to the operand.
        let bits = self.next_temporary()?;
        let nan = self.next_temporary()?;
        let nan_bits = canonical_nan_bits(width)?;
        writeln!(
            self.output,
            "  %{bits} = bitcast {source_ty} {value} to {destination_ty}\n  %{nan} = fcmp uno {source_ty} {value}, {value}\n  {result} = select i1 %{nan}, {destination_ty} {nan_bits}, {destination_ty} %{bits}"
        )
        .map_err(|_| BackendFailure::TextEmission)
    }
}
