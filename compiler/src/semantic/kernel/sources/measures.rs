//! Measure reads [MSR-1], reference formations [REF-4] and named-constant
//! reads [CONST-2]: a measure read is the constant its cell fixes; a formed
//! range's length is its upper endpoint less its lower, once both its
//! formation records are proved, and an entries view's is its key set's; a
//! read of a named constant lies between the least and greatest integer the
//! constant holds at the read's path.

use super::Walk;
use super::super::derive::Outcome;
use super::obligations::RecordKind;
use super::operations::{relation, sum};
use crate::ir::{IrPlaceId, IrRootKey, IrStep, IrValueId};
use crate::semantic::CheckedPlaceRoot;
use crate::semantic::entailment::integer_value;
use crate::semantic::kernel::relation::Written;
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure, fixed_measure_const};
use crate::semantic::model::{CheckedConst, CheckedConstant, CheckedMeasure, CheckedType, CheckedValue, IntegerType};

fn holds(left: &[(ValueId, i128)], written: Written, right: &[(ValueId, i128)], constant: i128) -> Option<Fact> {
    relation(&sum(left, 0), written, &sum(right, constant)).map(Fact::Relation)
}

/// The facts of the read at `point` of `place` into `result`.
pub(crate) fn read(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    result: IrValueId,
    place: IrPlaceId,
) -> Result<(), StateFailure> {
    let form = state.form();
    let Some(ir_place) = form.analysis.places.get(place.index()) else {
        return Ok(());
    };
    let value = state.class(result)?;
    let mut facts = Vec::new();
    if let Some(root) = form.analysis.roots.get(ir_place.base.index())
        && let IrRootKey::Storage(CheckedPlaceRoot::Constant(constant)) = root.key
        && let Some(constant) = walk.context.constants.get(constant.0 as usize)
    {
        facts.extend(constant_facts(constant, &ir_place.steps, value));
    }
    if let Some((IrStep::Measure(measure), prefix)) = ir_place.steps.split_last() {
        facts.extend(measure_facts(state, point, place, prefix.len(), *measure, value)?);
    }
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    Walk::publish(state, after, facts);
    Ok(())
}

/// [CONST-2] a read of a named constant at `steps` lies between the least
/// and greatest integer the constant holds there: each subscript selects
/// any element, and each field step the field it names, a field named as a
/// measure word included [TYPE-5].
fn constant_facts(constant: &CheckedConstant, steps: &[IrStep], value: ValueId) -> Vec<Fact> {
    let mut held = vec![&constant.value];
    for step in steps {
        held = match step {
            IrStep::Index { .. } => held
                .into_iter()
                .flat_map(|value| match value {
                    CheckedValue::Array { elements, .. } => elements.iter().collect(),
                    _ => Vec::new(),
                })
                .collect(),
            IrStep::Field(ordinal) => held
                .into_iter()
                .filter_map(|value| match value {
                    CheckedValue::Struct { fields, .. } => fields.get(*ordinal as usize),
                    _ => None,
                })
                .collect(),
            _ => return Vec::new(),
        };
    }
    let integers = held
        .into_iter()
        .map(|value| match value {
            CheckedValue::Integer { ty, bits } => Some(integer_value(*ty, *bits)),
            _ => None,
        })
        .collect::<Option<Vec<_>>>();
    let Some(integers) = integers else {
        return Vec::new();
    };
    let (Some(least), Some(greatest)) = (integers.iter().min(), integers.iter().max()) else {
        return Vec::new();
    };
    if least == greatest {
        return holds(&[(value, 1)], Written::Equal, &[], *least).into_iter().collect();
    }
    [
        relation(&sum(&[], *least), Written::LessEqual, &sum(&[(value, 1)], 0)).map(Fact::Relation),
        holds(&[(value, 1)], Written::LessEqual, &[], *greatest),
    ]
    .into_iter()
    .flatten()
    .collect()
}

/// [MSR-1] a measure read of the place's first `keep` steps: the constant
/// its cell fixes. A window's length at most its capacity holds of every
/// read of a length, and the derivation gives it where it reads one.
fn measure_facts(
    state: &mut State<'_>,
    point: Point,
    place: IrPlaceId,
    keep: usize,
    measure: CheckedMeasure,
    value: ValueId,
) -> Result<Vec<Fact>, StateFailure> {
    let Some((root, path)) = state.place_path(point, place, keep)? else {
        return Ok(Vec::new());
    };
    let Some(ty) = state.path_type(root, &path)? else {
        return Ok(Vec::new());
    };
    let fact = match fixed_measure_const(ty, measure) {
        Some(CheckedConst::Value(constant)) => holds(&[(value, 1)], Written::Equal, &[], i128::from(constant)),
        // [MSR-6] at the symbolic instance the const generic the type names
        // is one symbolic constant.
        Some(CheckedConst::Parameter(declaration)) => {
            let fixed = state.const_generic(declaration, IntegerType::U64)?;
            holds(&[(value, 1)], Written::Equal, &[(fixed, 1)], 0)
        }
        Some(CheckedConst::Derived(_)) | None => None,
    };
    Ok(fact.into_iter().collect())
}

/// The length of a reference formed at `point` into `result`, a value of the
/// reference [REF-4]: a range's is `hi - lo`, once both its formation
/// records are proved; an entries view's over a key set is the set's
/// [SHARE-2].
pub(crate) fn borrow(
    walk: &mut Walk<'_>,
    state: &mut State<'_>,
    point: Point,
    result: IrValueId,
    place: IrPlaceId,
) -> Result<(), StateFailure> {
    let form = state.form();
    let Some(ir_place) = form.analysis.places.get(place.index()) else {
        return Ok(());
    };
    let after = Point {
        block: point.block,
        index: point.index + 1,
    };
    let facts = match ir_place.steps.last() {
        Some(IrStep::Range { start, end }) => {
            let proved = [0, 1].iter().all(|conjunct| {
                let outcomes = walk.guarded(point, RecordKind::RangeFormation(*conjunct));
                !outcomes.is_empty() && outcomes.iter().all(|outcome| *outcome == Outcome::Proved)
            });
            if !proved {
                return Ok(());
            }
            let Some(length) = state.reference_measure(result, CheckedMeasure::Length)? else {
                return Ok(());
            };
            let (start, end) = (state.class(*start)?, state.class(*end)?);
            holds(&[(length, 1)], Written::Equal, &[(end, 1), (start, -1)], 0)
                .into_iter()
                .collect()
        }
        Some(IrStep::Index { offset, .. })
            if form.values.get(offset.index()).cloned().and_then(|ty| state.checked(ty)) == Some(CheckedType::KeySet) =>
        {
            let Some(length) = state.reference_measure(result, CheckedMeasure::Length)? else {
                return Ok(());
            };
            let Some(keys) = state.key_set_length(point, *offset)? else {
                return Ok(());
            };
            holds(&[(length, 1)], Written::Equal, &[(keys, 1)], 0)
                .into_iter()
                .collect()
        }
        _ => return Ok(()),
    };
    Walk::publish(state, after, facts);
    Ok(())
}
