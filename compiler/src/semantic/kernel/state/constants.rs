//! The program's named constants in the state: the one version each holds at
//! every point [STATE-3], and what its declaration gives of a read of it
//! [STATE-2].

use super::types::Named;
use super::values::{Node, Step, ValueId};
use super::{State, StateFailure, truth_tag};
use crate::DeclarationId;
use crate::semantic::constant_conversion::integer_value;
use crate::semantic::model::{
    CheckedConstant, CheckedConstantId, CheckedNominalKind, CheckedType, CheckedValue,
};

/// One step the source writes below a named constant's name.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ConstantStep<'f> {
    Field(&'f str),
    Index(ValueId),
}

impl<'f> State<'f> {
    fn declared(&self, constant: CheckedConstantId) -> Result<&'f CheckedConstant, StateFailure> {
        let constants = self.types.constants;
        constants
            .get(constant.0 as usize)
            .filter(|declared| declared.id == constant)
            .or_else(|| constants.iter().find(|declared| declared.id == constant))
            .ok_or_else(|| StateFailure(format!("no named constant {}", constant.0)))
    }

    /// The version `constant` holds at every point, one value wherever the
    /// function's body or a relation reads it.
    pub(crate) fn named_constant(
        &mut self,
        constant: CheckedConstantId,
    ) -> Result<ValueId, StateFailure> {
        let ty = self.declared(constant)?.ty;
        let value = self.values.intern(Node::NamedConst(constant));
        self.values.note_type(value, ty)?;
        Ok(value)
    }

    /// The version of the constant item `declaration` declares.
    pub(crate) fn declared_constant(
        &mut self,
        declaration: DeclarationId,
    ) -> Result<ValueId, StateFailure> {
        let constant = self
            .types
            .constants
            .iter()
            .find(|constant| constant.declaration == declaration)
            .ok_or_else(|| {
                StateFailure(format!("no named constant is declared at {declaration:?}"))
            })?;
        self.named_constant(constant.id)
    }

    /// The values its declaration gives at the positions `value` may select,
    /// where `value` is a read of a named constant: a constant subscript
    /// selects its one element and any other subscript every element.
    /// A read of a variant's number selects the values that hold the variant.
    pub(crate) fn declared_values(&self, value: ValueId) -> Option<Vec<&'f CheckedValue>> {
        let (constant, path) = match self.values.node(value) {
            Node::NamedConst(constant) => (*constant, [].as_slice()),
            Node::Sub { value, path } => match self.values.node(*value) {
                Node::NamedConst(constant) => (*constant, path.as_slice()),
                _ => return None,
            },
            _ => return None,
        };
        let path = match path.split_last() {
            Some((Step::Tag, prefix)) => prefix,
            _ => path,
        };
        let mut held = vec![&self.declared(constant).ok()?.value];
        for step in path {
            let mut below = Vec::new();
            for value in held {
                match (step, value) {
                    (Step::Index(index), CheckedValue::Array { elements, .. }) => {
                        match self.known_integer(*index) {
                            Some(index) => below.extend(
                                usize::try_from(index)
                                    .ok()
                                    .and_then(|index| elements.get(index)),
                            ),
                            None => below.extend(elements),
                        }
                    }
                    (Step::Field(field), CheckedValue::Struct { fields, .. }) => {
                        below.extend(fields.get(*field as usize))
                    }
                    // A value that holds another variant has no such payload.
                    (
                        Step::Payload { variant, field },
                        CheckedValue::Enum {
                            variant: held,
                            fields,
                            ..
                        },
                    ) if variant == held => {
                        below.extend(fields.get(*field as usize));
                    }
                    _ => {}
                }
            }
            held = below;
        }
        Some(held)
    }

    /// How the source writes the read of a named constant `value` is: the
    /// constant's name, then each field and subscript below it; `None` for
    /// any other value.
    pub(crate) fn constant_read(&self, value: ValueId) -> Option<(&'f str, Vec<ConstantStep<'f>>)> {
        let (constant, path) = match self.values.node(value) {
            Node::NamedConst(constant) => (*constant, [].as_slice()),
            Node::Sub { value, path } => match self.values.node(*value) {
                Node::NamedConst(constant) => (*constant, path.as_slice()),
                _ => return None,
            },
            _ => return None,
        };
        let declared = self.declared(constant).ok()?;
        let mut at = Named::Value(declared.ty);
        let mut steps = Vec::with_capacity(path.len());
        for step in path {
            steps.push(match (at, step) {
                (_, Step::Index(index)) => ConstantStep::Index(*index),
                (Named::Value(CheckedType::Nominal(nominal)), Step::Field(field)) => {
                    match &self.types.nominals.get(nominal.0 as usize)?.kind {
                        CheckedNominalKind::Struct { fields } => {
                            ConstantStep::Field(&fields.get(*field as usize)?.name)
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            });
            at = self
                .types
                .step(at, step, |value| self.values.named(value))
                .ok()?;
        }
        Some((&declared.name, steps))
    }

    /// Whether `value` is the number of the variant another value holds, and
    /// not a constant.
    pub(crate) fn is_tag(&self, value: ValueId) -> bool {
        matches!(self.values.named(value), Some(Named::Tag(_)))
            && self.known_integer(value).is_none()
    }

    /// [STATE-2] the least and greatest integer the declaration gives where
    /// `value` reads a named constant, and the number of the variant it gives
    /// where `value` is a variant's number and every position the read may
    /// select holds that variant; `None` for any other value.
    pub(crate) fn declared_bounds(&mut self, value: ValueId) -> Option<(i128, i128)> {
        if let Some(bounds) = self.declared_bounds.get(&value) {
            return *bounds;
        }
        let held = self.declared_values(value)?;
        let tag = matches!(self.values.named(value), Some(Named::Tag(_)));
        let integers = held
            .iter()
            .map(|held| match held {
                CheckedValue::Integer { ty, bits } if !tag => Some(integer_value(*ty, *bits)),
                CheckedValue::Bool(truth) if tag => Some(i128::from(truth_tag(*truth))),
                CheckedValue::Enum { variant, .. } if tag => Some(i128::from(*variant)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>();
        let bounds = integers
            .and_then(|integers| Some((*integers.iter().min()?, *integers.iter().max()?)))
            .filter(|(least, greatest)| !tag || least == greatest);
        self.declared_bounds.insert(value, bounds);
        bounds
    }

    /// The integer `value` is where a literal, a type's const argument or a
    /// named constant's declaration gives it.
    pub(crate) fn known_integer(&self, value: ValueId) -> Option<i128> {
        match (self.values.node(value), self.constant_value(value)) {
            (Node::Constant(constant), _) => Some(*constant),
            (Node::Identity { one, .. }, _) => Some(i128::from(*one)),
            (_, Some(CheckedValue::Integer { ty, bits })) => Some(integer_value(ty, bits)),
            _ => match self.declared_values(value)?.as_slice() {
                [CheckedValue::Integer { ty, bits }] => Some(integer_value(*ty, *bits)),
                _ => None,
            },
        }
    }

    /// The integer constant `value` is where it reads a named constant that
    /// holds one integer at every position the read may select.
    pub(super) fn declared_integer(
        &mut self,
        value: ValueId,
    ) -> Result<Option<ValueId>, StateFailure> {
        let Some(CheckedType::Integer(ty)) = self.type_of(value) else {
            return Ok(None);
        };
        let Some(&[CheckedValue::Integer { bits, .. }]) = self.declared_values(value).as_deref()
        else {
            return Ok(None);
        };
        self.constant(ty, integer_value(ty, *bits))
    }

    /// The float `value` is where it reads a named constant that holds one
    /// float at every position the read may select.
    pub(super) fn declared_float(&self, value: ValueId) -> Option<CheckedValue> {
        if !matches!(self.type_of(value), Some(CheckedType::Float(_))) {
            return None;
        }
        match self.declared_values(value)?.as_slice() {
            [float @ CheckedValue::Float { .. }] => Some((*float).clone()),
            _ => None,
        }
    }
}
