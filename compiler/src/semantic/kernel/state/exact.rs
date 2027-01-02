//! The one value the exact ways to compute an integer come to.
//!
//! An exact `+`, `-`, `*` or conversion of the program is a value of its own,
//! which its result fact ties to the integer it gives [OP-17], so two places
//! at `i + 1` and at `1 + i` have two subscripts. A judgment that asks no
//! fact, only whether two positions hold the same value, compares the values
//! formed here.

use std::collections::HashMap;

use super::super::number::Num;
use super::values::{Node, Path, Step, ValueId};
use super::{State, StateFailure};
use crate::IrOperation;
use crate::ir::{IrConversionMode, IrIntegerOperation};
use crate::semantic::model::CheckedType;

/// What each value read so far comes to.
pub(crate) type ExactForms = HashMap<ValueId, ValueId>;

/// How an operation row gives an exact integer.
enum Exact {
    Sum(i128),
    Product,
    Same,
}

impl State<'_> {
    /// The value `value` is with every exact `+`, `-`, `*` and integer
    /// conversion in it read as the integer it gives [OP-17]: a sum is one
    /// value for its terms, however the program orders and groups them, and a
    /// value whose inputs all come to one value is that value. Where two
    /// values come to one they are equal in every state; two that come to
    /// different ones may be equal by a fact.
    pub(crate) fn exact_form(
        &mut self,
        value: ValueId,
        forms: &mut ExactForms,
    ) -> Result<ValueId, StateFailure> {
        // A value is formed after the values it is made of. One may be made of
        // as many as the body has statements, so they are not recursed into.
        let mut pending = vec![value];
        while let Some(&next) = pending.last() {
            if forms.contains_key(&next) {
                pending.pop();
                continue;
            }
            let form = if let Some(integer) = self.declared_integer(next)? {
                integer
            } else {
                let before = pending.len();
                pending.extend(
                    self.exact_parts(next)
                        .into_iter()
                        .filter(|part| !forms.contains_key(part)),
                );
                if pending.len() > before {
                    continue;
                }
                self.exact_of_parts(next, forms)?
            };
            // One integer is one value, whatever the type it is written at.
            let form = match self.integer(form) {
                Some(integer) => self.sum(&[], &integer)?,
                None => form,
            };
            forms.insert(next, form);
            pending.pop();
        }
        Ok(forms[&value])
    }

    /// The values [`Self::exact_form`] of `value` is formed from.
    fn exact_parts(&self, value: ValueId) -> Vec<ValueId> {
        let along = |path: &[Step]| path.iter().flat_map(Step::values).collect::<Vec<_>>();
        match self.values.node(value) {
            Node::Operation { operands, .. } => operands.clone(),
            Node::Sum { terms, .. } => terms.iter().map(|(term, _)| *term).collect(),
            Node::Product(factors) => factors.clone(),
            Node::Entry { path, .. } => along(path),
            Node::Sub { value, path } => {
                let mut parts = along(path);
                parts.push(*value);
                parts
            }
            Node::Select { arms, .. } => arms.clone(),
            Node::Cond {
                then, otherwise, ..
            } => vec![*then, *otherwise],
            Node::ReadBack { written, .. } => vec![*written],
            _ => Vec::new(),
        }
    }

    /// The form of `value`, its parts having theirs in `forms`.
    fn exact_of_parts(
        &mut self,
        value: ValueId,
        forms: &ExactForms,
    ) -> Result<ValueId, StateFailure> {
        let along = |path: &[Step]| -> Path {
            path.iter()
                .map(|step| step.with(&|value| forms[&value]))
                .collect()
        };
        let one_of = |arms: &[ValueId]| {
            let first = forms[arms.first()?];
            arms.iter().all(|arm| forms[arm] == first).then_some(first)
        };
        let node = match self.values.node(value).clone() {
            Node::Operation { row, operands } => {
                let operands = operands
                    .iter()
                    .map(|operand| forms[operand])
                    .collect::<Vec<_>>();
                match (self.exact_row(row), operands.as_slice()) {
                    (Some(Exact::Sum(sign)), [left, right]) => {
                        return self
                            .sum(&[(*left, Num::ONE), (*right, Num::from(sign))], &Num::ZERO);
                    }
                    (Some(Exact::Product), [left, right]) => return self.product(*left, *right),
                    (Some(Exact::Same), [operand]) => return Ok(*operand),
                    _ => Node::Operation { row, operands },
                }
            }
            Node::Sum { terms, constant } => {
                let terms = terms
                    .into_iter()
                    .map(|(term, coefficient)| (forms[&term], coefficient))
                    .collect::<Vec<_>>();
                return self.sum(&terms, &constant);
            }
            Node::Product(factors) => {
                return self.product_of(factors.iter().map(|factor| forms[factor]).collect());
            }
            Node::DerivedConst(_) => return self.const_computed(value),
            Node::Entry { root, path } => Node::Entry {
                root,
                path: along(&path),
            },
            Node::Sub { value, path } => Node::Sub {
                value: forms[&value],
                path: along(&path),
            },
            Node::Select { arms, .. } => return Ok(one_of(&arms).unwrap_or(value)),
            Node::Cond {
                then, otherwise, ..
            } => return Ok(one_of(&[then, otherwise]).unwrap_or(value)),
            Node::ReadBack { written, .. } => return Ok(forms[&written]),
            _ => return Ok(value),
        };
        let named = self.values.named(value);
        let form = self.values.intern(node);
        if let Some(named) = named {
            self.values.note_named(form, named)?;
        }
        Ok(form)
    }

    /// How the operation row numbered `row` gives an exact integer; `None` for
    /// a row that gives another value.
    fn exact_row(&self, row: u32) -> Option<Exact> {
        match self.operation_row(row)? {
            IrOperation::Integer { operation, .. } => match operation {
                IrIntegerOperation::AddExact => Some(Exact::Sum(1)),
                IrIntegerOperation::SubtractExact => Some(Exact::Sum(-1)),
                IrIntegerOperation::MultiplyExact => Some(Exact::Product),
                _ => None,
            },
            IrOperation::NumericConversion {
                mode: IrConversionMode::Exact,
                source_type,
                destination_type,
                ..
            } => [source_type, destination_type]
                .iter()
                .all(|ty| matches!(self.checked(**ty), Some(CheckedType::Integer(_))))
                .then_some(Exact::Same),
            _ => None,
        }
    }
}
