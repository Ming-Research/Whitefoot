//! Read-only globals: the shared map's zeroed none entries and each
//! program constant rendered as rodata [CONST-2 candidate].
//!
//! A constant that holds an enum value is written part by part at the offsets
//! target layout gives each: a union-laid-out enum has no first-class LLVM
//! type its initializer could be a value of (`union_enums`), and a product
//! enum's inactive payloads have no value. Its global is a packed struct of
//! those parts and the zero bytes between them, with the type's alignment.

use super::*;
use crate::target::{representation_fields, representation_layout, representation_variant};

pub(super) fn emit_global_constants(
    output: &mut Module,
    program: &IrProgram,
    target: TargetLayout,
) -> Result<(), BackendFailure> {
    let mut none_types = BTreeSet::new();
    for nominal in program.nominals() {
        if let IrNominalKind::Shared {
            shape: IrShared::Map {
                entry: IrType::Nominal(option),
            },
            ..
        } = nominal.kind()
            && none_types.insert(option.index())
        {
            let option = program.nominal(*option).ok_or(BackendFailure::InvalidIr)?;
            let mut references = References::default();
            let ty = llvm_type_with_references(
                program,
                IrType::Nominal(option.id()),
                &mut references.types,
            )?;
            output.global(
                format!(".wf_table_none.{}", option.link_name()),
                "unnamed_addr constant",
                ty,
                "zeroinitializer".to_owned(),
                None,
                references,
            );
        }
    }
    places::emit_measure_constants(output, program);
    for constant in program.constants() {
        output.text(format!("; const {}\n", constant.name()));
        let mut references = References::default();
        let (ty, value, align) = if holds_enum(constant.value()) {
            let mut parts = Parts::default();
            parts.value(program, target, constant.value(), constant.ty(), 0)?;
            parts.packed(
                representation_layout(target, program, constant.ty())
                    .map_err(BackendFailure::TargetLayout)?,
            )?
        } else {
            let ty = llvm_type_with_references(program, constant.ty(), &mut references.types)?;
            let value =
                global_constant_value(program, constant.value(), constant.ty(), &mut references)?;
            (ty, value, None)
        };
        output.global(
            format!(".wf_const.{}", constant.link_name()),
            "unnamed_addr constant",
            ty,
            value,
            align,
            references,
        );
    }
    if !program.constants().is_empty() {
        output.text("\n");
    }
    Ok(())
}

/// Whether `value` is or holds an enum value.
fn holds_enum(value: &IrGlobalValue) -> bool {
    match value {
        IrGlobalValue::Scalar(_) => false,
        IrGlobalValue::Array(values) | IrGlobalValue::Struct(values) => {
            values.iter().any(holds_enum)
        }
        IrGlobalValue::Enum { .. } => true,
    }
}

/// The scalars of one constant, each written `type value` with its offset and
/// size, in offset order.
#[derive(Default)]
struct Parts {
    scalars: Vec<(u64, u64, String, String)>,
}

impl Parts {
    /// Adds the parts of `value`, of type `ty`, at `offset`.
    fn value(
        &mut self,
        program: &IrProgram,
        target: TargetLayout,
        value: &IrGlobalValue,
        ty: IrType,
        offset: u64,
    ) -> Result<(), BackendFailure> {
        let at = |below: u64| {
            offset
                .checked_add(below)
                .ok_or(BackendFailure::CounterOverflow)
        };
        let parts = match (value, ty) {
            (IrGlobalValue::Scalar(scalar), _) => {
                let layout = representation_layout(target, program, ty)
                    .map_err(BackendFailure::TargetLayout)?;
                self.scalars.push((
                    offset,
                    layout.size(),
                    llvm_type(program, ty)?,
                    constant_operand(*scalar, ty)?,
                ));
                return Ok(());
            }
            (IrGlobalValue::Array(elements), IrType::Array { element, length }) => {
                if u64::try_from(elements.len()).map_err(|_| BackendFailure::CounterOverflow)?
                    != length
                {
                    return Err(BackendFailure::InvalidIr);
                }
                let element = program.element(element).ok_or(BackendFailure::InvalidIr)?;
                let layout = representation_layout(target, program, element)
                    .map_err(BackendFailure::TargetLayout)?;
                let stride = layout
                    .size()
                    .checked_next_multiple_of(layout.align())
                    .ok_or(BackendFailure::CounterOverflow)?;
                for (index, value) in (0_u64..).zip(elements) {
                    let below = index
                        .checked_mul(stride)
                        .ok_or(BackendFailure::CounterOverflow)?;
                    self.value(program, target, value, element, at(below)?)?;
                }
                return Ok(());
            }
            (IrGlobalValue::Struct(fields), IrType::Nominal(id)) => {
                let nominal = program.nominal(id).ok_or(BackendFailure::InvalidIr)?;
                let IrNominalKind::Struct { fields: declared } = nominal.kind() else {
                    return Err(BackendFailure::InvalidIr);
                };
                let types = declared.iter().map(|field| field.ty()).collect::<Vec<_>>();
                (fields, representation_fields(target, program, &types))
            }
            (IrGlobalValue::Enum { tag, fields }, IrType::Nominal(id)) => {
                let nominal = program.nominal(id).ok_or(BackendFailure::InvalidIr)?;
                let bytes = u64::from(enum_tag_width(nominal)?.div_ceil(8));
                self.scalars
                    .push((offset, bytes, enum_tag_type(nominal)?, tag.to_string()));
                (fields, representation_variant(target, program, id, *tag))
            }
            _ => return Err(BackendFailure::InvalidIr),
        };
        let (values, declared) = (parts.0, parts.1.map_err(BackendFailure::TargetLayout)?);
        if values.len() != declared.len() {
            return Err(BackendFailure::InvalidIr);
        }
        for (value, (ty, below)) in values.iter().zip(declared) {
            self.value(program, target, value, ty, at(below)?)?;
        }
        Ok(())
    }

    /// The packed type and value of these parts over the whole of `layout`,
    /// with its alignment.
    fn packed(
        self,
        layout: TargetAggregateLayout,
    ) -> Result<(String, String, Option<u64>), BackendFailure> {
        let (mut types, mut values, mut end) = (Vec::new(), Vec::new(), 0_u64);
        let whole = (layout.size(), 0, String::new(), String::new());
        for (offset, size, ty, value) in self.scalars.into_iter().chain(std::iter::once(whole)) {
            let padding = offset.checked_sub(end).ok_or(BackendFailure::InvalidIr)?;
            if padding != 0 {
                types.push(format!("[{padding} x i8]"));
                values.push(format!("[{padding} x i8] zeroinitializer"));
            }
            if size != 0 {
                values.push(format!("{ty} {value}"));
                types.push(ty);
            }
            end = offset
                .checked_add(size)
                .ok_or(BackendFailure::CounterOverflow)?;
        }
        Ok((
            format!("<{{ {} }}>", types.join(", ")),
            format!("<{{ {} }}>", values.join(", ")),
            Some(layout.align()),
        ))
    }
}

/// Renders one rodata constant value of one exact type: a scalar operand, a
/// complete array, or a complete struct aggregate with each field rendered
/// recursively [CONST-2 candidate].
fn global_constant_value(
    program: &IrProgram,
    value: &IrGlobalValue,
    ty: IrType,
    references: &mut References,
) -> Result<String, BackendFailure> {
    match (value, ty) {
        (IrGlobalValue::Scalar(value), ty) => constant_operand(*value, ty),
        (IrGlobalValue::Array(elements), IrType::Array { element, length }) => {
            if u64::try_from(elements.len()).map_err(|_| BackendFailure::CounterOverflow)? != length
            {
                return Err(BackendFailure::InvalidIr);
            }
            if elements.is_empty() {
                return Ok("zeroinitializer".to_owned());
            }
            let mut text = String::from("[");
            let element_type = program.element(element).ok_or(BackendFailure::InvalidIr)?;
            let llvm_element_type =
                llvm_type_with_references(program, element_type, &mut references.types)?;
            for (index, value) in elements.iter().enumerate() {
                if index != 0 {
                    text.push_str(", ");
                }
                write!(
                    text,
                    "{llvm_element_type} {}",
                    global_constant_value(program, value, element_type, references)?
                )
                .map_err(|_| BackendFailure::TextEmission)?;
            }
            text.push(']');
            Ok(text)
        }
        (IrGlobalValue::Struct(fields), IrType::Nominal(id)) => {
            let nominal = program.nominal(id).ok_or(BackendFailure::InvalidIr)?;
            let IrNominalKind::Struct { fields: declared } = nominal.kind() else {
                return Err(BackendFailure::InvalidIr);
            };
            if fields.len() != declared.len() {
                return Err(BackendFailure::InvalidIr);
            }
            if fields.is_empty() {
                return Ok("zeroinitializer".to_owned());
            }
            let mut text = String::from("{ ");
            for (index, (value, field)) in fields.iter().zip(declared).enumerate() {
                if index != 0 {
                    text.push_str(", ");
                }
                write!(
                    text,
                    "{} {}",
                    llvm_type_with_references(program, field.ty(), &mut references.types)?,
                    global_constant_value(program, value, field.ty(), references)?
                )
                .map_err(|_| BackendFailure::TextEmission)?;
            }
            text.push_str(" }");
            Ok(text)
        }
        _ => Err(BackendFailure::InvalidIr),
    }
}
