//! The domain of an operation row at one of its applications [OP-17]: the
//! one place the new checker judges a row's domain cell at a point, keyed by
//! the row. This block gives the exact `*` row's cell; the other rows' cells
//! come with the fact sources that apply them.
//!
//! The exact `*` cell is a relation where an operand is a constant: the
//! product of the constant and the other operand lies in the operand type's
//! range, judged by the one derivation. Otherwise it holds where the four
//! corner products of the operands' intervals at the point [OP-18] lie in
//! that range; an interval unbounded on a side, or no interval because the
//! state is contradictory, derives no domain.

use super::super::relation::{Relation, Sum, Written, compare};
use super::super::state::values::ValueId;
use super::super::state::{Point, State, StateFailure};
use super::number::Num;
use super::problem::{integer_constant, integer_range};
use super::{Outcome, interval, judge};
use crate::ir::{IrIntegerOperation, IrOperation};
use crate::semantic::model::CheckedType;

/// What the domain cell of a row gives at an application.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Domain {
    Derived,
    NotDerived,
    /// A row whose cell this block does not judge yet.
    NoCell,
}

/// The domain of `operation` applied to `operands` at `point` [OP-17].
pub(crate) fn row_domain(
    state: &mut State<'_>,
    point: Point,
    operation: &IrOperation,
    operands: &[ValueId],
) -> Result<Domain, StateFailure> {
    match operation {
        IrOperation::Integer {
            operation: IrIntegerOperation::MultiplyExact,
            ..
        } => multiply_exact(state, point, operands),
        _ => Ok(Domain::NoCell),
    }
}

/// The exact `*` cell [OP-17, OP-18].
fn multiply_exact(state: &mut State<'_>, point: Point, operands: &[ValueId]) -> Result<Domain, StateFailure> {
    let [left, right] = operands else {
        return Ok(Domain::NotDerived);
    };
    let Some(CheckedType::Integer(ty)) = state.type_of(*left) else {
        return Ok(Domain::NotDerived);
    };
    let (low, high) = integer_range(ty);
    let constant = integer_constant(state, *left)
        .map(|constant| (constant, *right))
        .or_else(|| integer_constant(state, *right).map(|constant| (constant, *left)));
    if let Some((constant, other)) = constant {
        // A relation: low <= c * x <= high.
        let product = Sum::<ValueId>::term(other).scaled(&constant.exact());
        let within = Relation::And(vec![
            bound(&product, Written::GreaterEqual, &low)?,
            bound(&product, Written::LessEqual, &high)?,
        ]);
        return Ok(if judge(state, point, &within)?.outcome == Outcome::Proved {
            Domain::Derived
        } else {
            Domain::NotDerived
        });
    }
    let (Some((Some(left_low), Some(left_high))), Some((Some(right_low), Some(right_high)))) =
        (interval(state, point, *left)?, interval(state, point, *right)?)
    else {
        return Ok(Domain::NotDerived);
    };
    let corners = [
        left_low.times(&right_low),
        left_low.times(&right_high),
        left_high.times(&right_low),
        left_high.times(&right_high),
    ];
    Ok(if corners.iter().all(|corner| *corner >= low && *corner <= high) {
        Domain::Derived
    } else {
        Domain::NotDerived
    })
}

fn bound(sum: &Sum<ValueId>, written: Written, limit: &Num) -> Result<Relation<ValueId>, StateFailure> {
    compare(sum, written, &Sum::constant(limit.exact()))
        .map_err(|_| StateFailure("a domain bound leaves i128".to_owned()))
}
