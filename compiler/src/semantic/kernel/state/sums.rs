//! Exact sums of integer values, and the slots of the base a slice's
//! elements are.
//!
//! `s[lo..hi][i]` names `s`'s element at `lo + i` [REF-4], so a read through
//! a slice and a read of its base are one value where they name one element.
//! A written path keeps its range step [OWN-7]: two paths through one slice
//! are compared below it, and only a read beside a written element of the
//! base is compared by its slot there.

use std::borrow::Cow;
use std::collections::BTreeMap;

use super::super::number::Num;
use super::values::{Node, Path, Step, ValueId, Values};
use super::{State, StateFailure};
use crate::IrOperation;
use crate::ir::IrConstant;
use crate::semantic::model::{CheckedType, IntegerType};

impl State<'_> {
    /// The integer `value` is where it is an integer constant
    /// ([`integer_constant`]).
    pub(crate) fn integer(&self, value: ValueId) -> Option<Num> {
        integer_constant(&self.values, value)
    }

    /// The value `constant + sum coefficient * value`: one value for one sum
    /// over the same values, a value alone being itself and a constant the
    /// program's.
    pub(crate) fn sum(
        &mut self,
        terms: &[(ValueId, Num)],
        constant: &Num,
    ) -> Result<ValueId, StateFailure> {
        let mut merged: BTreeMap<ValueId, Num> = BTreeMap::new();
        let mut total = constant.clone();
        let mut add = |value: ValueId, coefficient: &Num| {
            let held = merged.entry(value).or_default();
            *held = held.plus(coefficient);
        };
        for (value, coefficient) in terms {
            if let Some(integer) = self.integer(*value) {
                total = total.plus(&integer.times(coefficient));
            } else if let Node::Sum { terms, constant } = self.values.node(*value) {
                total = total.plus(&constant.times(coefficient));
                for (value, inner) in terms {
                    add(*value, &inner.times(coefficient));
                }
            } else {
                add(*value, coefficient);
            }
        }
        merged.retain(|_, coefficient| !coefficient.is_zero());
        let terms = merged.into_iter().collect::<Vec<_>>();
        match (terms.as_slice(), total.small()) {
            ([], Some(constant)) => return self.subscript_constant(constant),
            ([(value, coefficient)], Some(0)) if *coefficient == Num::ONE => return Ok(*value),
            _ => {}
        }
        let ty = terms
            .first()
            .and_then(|(value, _)| self.values.ty(*value))
            .unwrap_or(CheckedType::Integer(IntegerType::U64));
        let sum = self.values.intern(Node::Sum {
            terms,
            constant: total,
        });
        self.values.note_type(sum, ty)?;
        Ok(sum)
    }

    /// What `value` is in iteration `copy` of a problem over two iterations;
    /// the value itself where `copy` is 0 or it is a constant.
    pub(crate) fn in_iteration(
        &mut self,
        copy: u8,
        value: ValueId,
    ) -> Result<ValueId, StateFailure> {
        if copy == 0 || self.integer(value).is_some() {
            return Ok(value);
        }
        match self.values.node(value).clone() {
            Node::InIteration { .. } => Ok(value),
            Node::Sum { terms, constant } => {
                let mut copied = Vec::with_capacity(terms.len());
                for (value, coefficient) in terms {
                    copied.push((self.in_iteration(copy, value)?, coefficient));
                }
                self.sum(&copied, &constant)
            }
            Node::Product(factors) => {
                let mut copied = Vec::with_capacity(factors.len());
                for factor in factors {
                    copied.push(self.in_iteration(copy, factor)?);
                }
                self.product_of(copied)
            }
            _ => {
                let named = self.values.named(value);
                let copied = self.values.intern(Node::InIteration { copy, value });
                if let Some(named) = named {
                    self.values.note_named(copied, named)?;
                }
                Ok(copied)
            }
        }
    }

    /// The arbitrary integer numbered `position`.
    pub(crate) fn binder(&mut self, position: u32) -> Result<ValueId, StateFailure> {
        let binder = self.values.intern(Node::Binder(position));
        self.values
            .note_type(binder, CheckedType::Integer(IntegerType::U64))?;
        Ok(binder)
    }

    /// `path` with each element of a slice named by its slot in the slice's
    /// base [REF-4]: a range step before a subscript, or several, and the
    /// subscript are one subscript, the sum of the starts and the index. A
    /// range step before anything else stays.
    pub(crate) fn element_path(&mut self, path: &[Step]) -> Result<Path, StateFailure> {
        self.element_below(path, 0)
    }

    /// The names of the place `path` reads, each naming the same storage
    /// [REF-4]: its elements below every one of their range steps, below
    /// fewer of them, and at last by their slots in the base. A read is apart
    /// from a written place where one of them is.
    pub(super) fn read_forms(&mut self, path: &[Step]) -> Result<Vec<Path>, StateFailure> {
        let ranges = path
            .split(|step| !matches!(step, Step::Range { .. }))
            .map(<[Step]>::len)
            .max()
            .unwrap_or(0);
        (0..=ranges)
            .rev()
            .map(|kept| self.element_below(path, kept))
            .collect()
    }

    /// `path` with each element of a slice named below the first `kept` of
    /// the range steps before its subscript.
    fn element_below(&mut self, path: &[Step], kept: usize) -> Result<Path, StateFailure> {
        let mut out = Vec::with_capacity(path.len());
        for step in path {
            let Step::Index(index) = *step else {
                out.push(*step);
                continue;
            };
            let starts = out
                .iter()
                .rev()
                .take_while(|step| matches!(step, Step::Range { .. }))
                .count();
            let ranges = out.split_off(out.len() - starts.saturating_sub(kept));
            out.push(self.slot(&ranges, index)?);
        }
        Ok(out)
    }

    /// `path`, a read's, as it is compared with `written` [OWN-7]: where the
    /// written path has a subscript or a window part at a range step of the
    /// read's, the read element is named by its slot in the base; everywhere
    /// else the read keeps its steps.
    pub(super) fn read_beside<'p>(
        &mut self,
        path: &'p [Step],
        written: &[Step],
    ) -> Result<Cow<'p, [Step]>, StateFailure> {
        if !path.iter().any(|step| matches!(step, Step::Range { .. })) {
            return Ok(Cow::Borrowed(path));
        }
        let mut out = Vec::with_capacity(path.len());
        let mut rest = path;
        while let Some((step, after)) = rest.split_first() {
            let ranges = rest
                .iter()
                .take_while(|step| matches!(step, Step::Range { .. }))
                .count();
            if ranges > 0
                && matches!(
                    written.get(out.len()),
                    Some(Step::Index(_) | Step::Part { .. })
                )
                && let Some(Step::Index(index)) = rest.get(ranges)
            {
                out.push(self.slot(&rest[..ranges], *index)?);
                rest = &rest[ranges + 1..];
            } else {
                out.push(*step);
                rest = after;
            }
        }
        Ok(Cow::Owned(out))
    }

    /// The subscript of the element at `index` below the range steps
    /// `ranges`.
    fn slot(&mut self, ranges: &[Step], index: ValueId) -> Result<Step, StateFailure> {
        if ranges.is_empty() {
            return Ok(Step::Index(index));
        }
        let mut terms = vec![(index, Num::ONE)];
        for step in ranges {
            if let Step::Range { start, .. } = step {
                terms.push((*start, Num::ONE));
            }
        }
        Ok(Step::Index(self.sum(&terms, &Num::ZERO)?))
    }
}

/// The integer `value` is where it is an integer constant: an integer
/// literal's value at its type, a type parameter's 0 or 1, or a storage row's
/// constant.
pub(super) fn integer_constant(values: &Values, value: ValueId) -> Option<Num> {
    match values.node(value) {
        Node::Constant(constant) => Some(Num::from(*constant)),
        Node::Identity { one, .. } => Some(Num::from(i128::from(*one))),
        Node::Sum { terms, constant } if terms.is_empty() => Some(constant.clone()),
        // The row's type is the checked type the value is read at.
        Node::Operation { row, operands } if operands.is_empty() => {
            match (values.row_at(*row), values.ty(value)) {
                (
                    Some(IrOperation::Constant(IrConstant::Integer { bits, .. })),
                    Some(CheckedType::Integer(ty)),
                ) => Some(constant_value(ty, *bits)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The integer an integer constant's bits denote at its type: the low
/// `width` bits, read as two's complement where the type is signed.
fn constant_value(ty: IntegerType, bits: u64) -> Num {
    let width = u32::from(ty.width());
    let masked = if width >= 64 {
        i128::from(bits)
    } else {
        i128::from(bits & ((1_u64 << width) - 1))
    };
    Num::from(if ty.signed() && masked >> (width - 1) & 1 == 1 {
        masked - (1_i128 << width)
    } else {
        masked
    })
}
