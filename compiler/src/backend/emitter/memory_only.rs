//! Which values the backend never holds as one LLVM first-class value.
//!
//! Such a memory-only value always lives in a slot: its parts are read and
//! written through addresses, a whole value moves through bounded transfers or
//! memmove, calls pass its address and return it through a destination, and
//! its release helper takes its address. It is cleared by memset when it is
//! larger than the bound below, and otherwise, which only a value holding a
//! union can be, by one zero-initializer store. Two kinds of value are
//! memory-only: one that holds a union-laid-out enum inline
//! (`union_enums`), which LLVM has no type to carry, and a stored aggregate
//! larger than the bound small values move under, because clang expands a
//! first-class load, store or zero initializer element by element, so its
//! time grows with an array's length.

use super::*;
use crate::target::{TRANSFER_MAX_BYTES, TargetStorageType, validate_static_storage};

/// Whether a value of `ty` is memory-only on `target`.
pub(super) fn is_memory_only(
    target: TargetLayout,
    program: &IrProgram,
    ty: IrType,
) -> Result<bool, BackendFailure> {
    let holds_union = crate::target::holds_union_inline(program.nominals(), program.elements(), ty)
        .map_err(|_| BackendFailure::InvalidIr)?;
    Ok(holds_union
        || (is_stored_aggregate(program, ty)?
            && static_size(target, program, ty)? > TRANSFER_MAX_BYTES))
}

fn static_size(
    target: TargetLayout,
    program: &IrProgram,
    ty: IrType,
) -> Result<u64, BackendFailure> {
    Ok(
        validate_static_storage(target, program, &TargetStorageType::source(ty))
            .map_err(BackendFailure::TargetLayout)?
            .size(),
    )
}

/// The type name for an instruction that carries a `ty` as one value: a load,
/// store, `extractvalue` or `insertvalue`. A memory-only type has none, so an
/// emission path that does not handle it by address stops here.
pub(super) fn first_class_type_name(
    target: TargetLayout,
    program: &IrProgram,
    output: &mut FunctionBody,
    ty: IrType,
) -> Result<String, BackendFailure> {
    if is_memory_only(target, program, ty)? {
        return Err(BackendFailure::InvalidIr);
    }
    output.type_name(program, ty)
}

impl FunctionEmitter<'_, '_> {
    pub(super) fn is_memory_only(&self, ty: IrType) -> Result<bool, BackendFailure> {
        is_memory_only(self.target, self.program, ty)
    }

    /// Whether a value is memory-only; such a value always has a slot.
    pub(super) fn value_is_memory_only(&self, value: IrValueId) -> Result<bool, BackendFailure> {
        let ty = self.value_type(value).ok_or(BackendFailure::InvalidIr)?;
        self.is_memory_only(ty)
    }

    pub(super) fn first_class_type_name(&mut self, ty: IrType) -> Result<String, BackendFailure> {
        first_class_type_name(self.target, self.program, &mut self.output, ty)
    }

    /// Clears `ty` at `destination`, without a first-class value where it is
    /// larger than one may be.
    pub(super) fn zero_value_at(
        &mut self,
        ty: IrType,
        destination: &str,
    ) -> Result<(), BackendFailure> {
        let llvm = self.output.type_name(self.program, ty)?;
        if static_size(self.target, self.program, ty)? <= TRANSFER_MAX_BYTES {
            return writeln!(
                self.output,
                "  store {llvm} zeroinitializer, ptr {destination}"
            )
            .map_err(|_| BackendFailure::TextEmission);
        }
        let bytes = format!("ptrtoint (ptr getelementptr ({llvm}, ptr null, i32 1) to i64)");
        self.zero_memory(destination, &bytes)
    }

    /// Clears `bytes` bytes at `destination`, `bytes` an `i64` operand.
    pub(super) fn zero_memory(
        &mut self,
        destination: &str,
        bytes: &str,
    ) -> Result<(), BackendFailure> {
        self.intrinsics.insert(IntrinsicDeclaration::MemorySet);
        self.output.symbol("llvm.memset.p0.i64");
        writeln!(
            self.output,
            "  call void @llvm.memset.p0.i64(ptr {destination}, i8 0, i64 {bytes}, i1 false)"
        )
        .map_err(|_| BackendFailure::TextEmission)
    }
}
