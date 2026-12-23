//! [TYPE-9, SHARE-1] the maps this lowering builds: a shared object's whole
//! state and a reference's referent. The draft's rules
//! ([`crate::RuleSet::Draft`]) also form a map as an ordinary value, a field
//! of a struct, an element or a value a function takes or returns, whose
//! lock units within one object this lowering does not build; a program with
//! such a map stops here as an unsupported capability, which no source
//! verdict depends on. The judgment reads only the program's types.

use crate::semantic::{
    CheckedMode, CheckedNominalKind, CheckedProgramData, CheckedShared, CheckedType, FunctionId,
};

use super::LoweringFailure;
use crate::NominalId;

/// The first map among `nominals` and `functions` placed where this lowering
/// builds none, named by its shape.
pub(super) fn refuse_map_values(
    data: &CheckedProgramData,
    nominals: &[NominalId],
    functions: impl Iterator<Item = FunctionId>,
) -> Result<(), LoweringFailure> {
    for nominal in nominals {
        let kind = &data
            .nominals
            .get(nominal.0 as usize)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?
            .kind;
        let shape = match kind {
            CheckedNominalKind::Struct { fields } => fields
                .iter()
                .any(|field| holds_map(data, field.ty))
                .then_some("a map in a field of a struct"),
            CheckedNominalKind::Enum { variants } => variants
                .iter()
                .flat_map(|variant| &variant.fields)
                .any(|field| holds_map(data, field.ty))
                .then_some("a map in the payload of an enum variant"),
            CheckedNominalKind::Box { content, .. } => {
                holds_map(data, content.read()).then_some("a map in a Box or a Frozen value")
            }
            CheckedNominalKind::Shared {
                state,
                shape: CheckedShared::Object,
            } => (!is_map(data, *state) && holds_map(data, *state))
                .then_some("a map in the elements of a shared object's state"),
            CheckedNominalKind::Shared {
                state,
                shape: CheckedShared::Map { .. },
            } => holds_map(data, *state).then_some("a map among a map's values"),
            CheckedNominalKind::Opaque => None,
        };
        if let Some(shape) = shape {
            return Err(LoweringFailure::MapValue(shape));
        }
    }
    for function in functions {
        let function = data
            .functions
            .get(function.0 as usize)
            .ok_or(LoweringFailure::InvalidCheckedProgram)?;
        let taken = function
            .parameters
            .iter()
            .any(|parameter| parameter.mode == CheckedMode::Own && holds_map(data, parameter.ty));
        let returned = function.result_mode == CheckedMode::Own && holds_map(data, function.result);
        if taken || returned {
            return Err(LoweringFailure::MapValue(
                "a map a function takes or returns by value",
            ));
        }
    }
    Ok(())
}

/// Whether `ty` is a map, or holds one among the elements of its storage;
/// a nominal's fields are judged as that nominal's own.
fn holds_map(data: &CheckedProgramData, ty: CheckedType) -> bool {
    match ty {
        CheckedType::Array { element, .. }
        | CheckedType::Buffer { element }
        | CheckedType::Window { element, .. }
        | CheckedType::Segments { element }
        | CheckedType::Entries { element } => data
            .elements
            .get(element.0 as usize)
            .is_some_and(|element| holds_map(data, *element)),
        _ => is_map(data, ty),
    }
}

fn is_map(data: &CheckedProgramData, ty: CheckedType) -> bool {
    let CheckedType::Nominal(nominal) = ty else {
        return false;
    };
    data.nominals
        .get(nominal.0 as usize)
        .is_some_and(|nominal| {
            matches!(
                nominal.kind,
                CheckedNominalKind::Shared {
                    shape: CheckedShared::Map { .. },
                    ..
                }
            )
        })
}
