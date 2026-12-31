//! [OP-17] the operation table's integer and conversion rows as data: each
//! row's family and mode, the domain atom a partial row owes, and the result
//! facts one application publishes, computed from the intervals of its
//! operands read in the state before the step [OP-18]. Every hull, interval
//! and condition is computed in i128, and a fact any of whose computations
//! does not fit is not published. A value the table names, such as the value
//! of `*` at `(r, b)`, is the state's application of that row to those
//! operands, the one value the program's own application gives.

use super::super::number::Num;
use super::super::relation::{
    Atom, DomainAtom, Linear, Relation, SelectedRow, Sum, Written, compare,
};
use super::super::state::facts::{Fact, FamilySum};
use super::super::state::values::ValueId;
use super::super::state::{State, StateFailure, SumOf, integer_range};
use crate::ir::{IrConversionMode, IrIntegerOperation, IrOperation, IrType, IrValueId};
use crate::semantic::check::named_float_operation;
use crate::semantic::constant_conversion::constant_domain;
use crate::semantic::model::{
    CheckedNumericType, CheckedType, CheckedValue, FloatType, IntegerType,
};

/// What an integer row computes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Family {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    Absolute,
    Negate,
    ShiftLeft,
    ShiftRight,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    Rotate,
    PopulationCount,
    LeadingZeros,
    TrailingZeros,
    ByteSwap,
    MultiplyHigh,
    Minimum,
    Maximum,
    Compare(Written),
}

/// How an integer row treats a result outside its type [OP-3].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Mode {
    /// Partial: defined where its Domain holds.
    Exact,
    Wrap,
    /// The domain query of the exact row.
    Defined,
    Checked,
    Saturating,
    /// A total row of one mode.
    Total,
}

/// Every integer row of the IR, once.
pub(crate) const INTEGER_OPERATIONS: [IrIntegerOperation; 54] = {
    use IrIntegerOperation as Op;
    [
        Op::AddWrap,
        Op::SubtractWrap,
        Op::MultiplyWrap,
        Op::AddExact,
        Op::SubtractExact,
        Op::MultiplyExact,
        Op::AddDefined,
        Op::SubtractDefined,
        Op::MultiplyDefined,
        Op::AddChecked,
        Op::SubtractChecked,
        Op::MultiplyChecked,
        Op::DivideChecked,
        Op::RemainderChecked,
        Op::DivideExact,
        Op::RemainderExact,
        Op::DivideDefined,
        Op::RemainderDefined,
        Op::AbsoluteWrap,
        Op::AbsoluteExact,
        Op::AbsoluteDefined,
        Op::AbsoluteChecked,
        Op::NegateWrap,
        Op::NegateExact,
        Op::NegateDefined,
        Op::NegateChecked,
        Op::BitAnd,
        Op::BitOr,
        Op::BitXor,
        Op::BitNot,
        Op::ShiftLeftWrap,
        Op::ShiftRightWrap,
        Op::ShiftLeftExact,
        Op::ShiftRightExact,
        Op::ShiftLeftDefined,
        Op::ShiftRightDefined,
        Op::RotateLeft,
        Op::RotateRight,
        Op::PopulationCount,
        Op::LeadingZeros,
        Op::TrailingZeros,
        Op::ByteSwap,
        Op::MultiplyHigh,
        Op::AddSaturating,
        Op::SubtractSaturating,
        Op::MultiplySaturating,
        Op::Minimum,
        Op::Maximum,
        Op::Equal,
        Op::NotEqual,
        Op::Less,
        Op::LessEqual,
        Op::Greater,
        Op::GreaterEqual,
    ]
};

/// The family and mode of an integer row.
pub(crate) const fn integer_row(operation: IrIntegerOperation) -> (Family, Mode) {
    use IrIntegerOperation as Op;
    match operation {
        Op::AddWrap => (Family::Add, Mode::Wrap),
        Op::SubtractWrap => (Family::Subtract, Mode::Wrap),
        Op::MultiplyWrap => (Family::Multiply, Mode::Wrap),
        Op::AddExact => (Family::Add, Mode::Exact),
        Op::SubtractExact => (Family::Subtract, Mode::Exact),
        Op::MultiplyExact => (Family::Multiply, Mode::Exact),
        Op::AddDefined => (Family::Add, Mode::Defined),
        Op::SubtractDefined => (Family::Subtract, Mode::Defined),
        Op::MultiplyDefined => (Family::Multiply, Mode::Defined),
        Op::AddChecked => (Family::Add, Mode::Checked),
        Op::SubtractChecked => (Family::Subtract, Mode::Checked),
        Op::MultiplyChecked => (Family::Multiply, Mode::Checked),
        Op::DivideChecked => (Family::Divide, Mode::Checked),
        Op::RemainderChecked => (Family::Remainder, Mode::Checked),
        Op::DivideExact => (Family::Divide, Mode::Exact),
        Op::RemainderExact => (Family::Remainder, Mode::Exact),
        Op::DivideDefined => (Family::Divide, Mode::Defined),
        Op::RemainderDefined => (Family::Remainder, Mode::Defined),
        Op::AbsoluteWrap => (Family::Absolute, Mode::Wrap),
        Op::AbsoluteExact => (Family::Absolute, Mode::Exact),
        Op::AbsoluteDefined => (Family::Absolute, Mode::Defined),
        Op::AbsoluteChecked => (Family::Absolute, Mode::Checked),
        Op::NegateWrap => (Family::Negate, Mode::Wrap),
        Op::NegateExact => (Family::Negate, Mode::Exact),
        Op::NegateDefined => (Family::Negate, Mode::Defined),
        Op::NegateChecked => (Family::Negate, Mode::Checked),
        Op::BitAnd => (Family::BitAnd, Mode::Total),
        Op::BitOr => (Family::BitOr, Mode::Total),
        Op::BitXor => (Family::BitXor, Mode::Total),
        Op::BitNot => (Family::BitNot, Mode::Total),
        Op::ShiftLeftWrap => (Family::ShiftLeft, Mode::Wrap),
        Op::ShiftRightWrap => (Family::ShiftRight, Mode::Wrap),
        Op::ShiftLeftExact => (Family::ShiftLeft, Mode::Exact),
        Op::ShiftRightExact => (Family::ShiftRight, Mode::Exact),
        Op::ShiftLeftDefined => (Family::ShiftLeft, Mode::Defined),
        Op::ShiftRightDefined => (Family::ShiftRight, Mode::Defined),
        Op::RotateLeft | Op::RotateRight => (Family::Rotate, Mode::Total),
        Op::PopulationCount => (Family::PopulationCount, Mode::Total),
        Op::LeadingZeros => (Family::LeadingZeros, Mode::Total),
        Op::TrailingZeros => (Family::TrailingZeros, Mode::Total),
        Op::ByteSwap => (Family::ByteSwap, Mode::Total),
        Op::MultiplyHigh => (Family::MultiplyHigh, Mode::Total),
        Op::AddSaturating => (Family::Add, Mode::Saturating),
        Op::SubtractSaturating => (Family::Subtract, Mode::Saturating),
        Op::MultiplySaturating => (Family::Multiply, Mode::Saturating),
        Op::Minimum => (Family::Minimum, Mode::Total),
        Op::Maximum => (Family::Maximum, Mode::Total),
        Op::Equal => (Family::Compare(Written::Equal), Mode::Total),
        Op::NotEqual => (Family::Compare(Written::NotEqual), Mode::Total),
        Op::Less => (Family::Compare(Written::Less), Mode::Total),
        Op::LessEqual => (Family::Compare(Written::LessEqual), Mode::Total),
        Op::Greater => (Family::Compare(Written::Greater), Mode::Total),
        Op::GreaterEqual => (Family::Compare(Written::GreaterEqual), Mode::Total),
    }
}

/// The row's spelling in the operation table [OP-7].
pub(crate) const fn spelling(operation: IrIntegerOperation) -> &'static str {
    use IrIntegerOperation as Op;
    match operation {
        Op::AddWrap => "+wrap",
        Op::SubtractWrap => "-wrap",
        Op::MultiplyWrap => "*wrap",
        Op::AddExact => "+",
        Op::SubtractExact => "-",
        Op::MultiplyExact => "*",
        Op::AddDefined => "+defined",
        Op::SubtractDefined => "-defined",
        Op::MultiplyDefined => "*defined",
        Op::AddChecked => "+checked",
        Op::SubtractChecked => "-checked",
        Op::MultiplyChecked => "*checked",
        Op::DivideExact => "/",
        Op::RemainderExact => "%",
        Op::DivideDefined => "/defined",
        Op::RemainderDefined => "%defined",
        Op::DivideChecked => "/checked",
        Op::RemainderChecked => "%checked",
        Op::AbsoluteWrap => "iabs.wrap",
        Op::AbsoluteExact => "iabs",
        Op::AbsoluteDefined => "iabs.defined",
        Op::AbsoluteChecked => "iabs.checked",
        Op::NegateWrap => "ineg.wrap",
        Op::NegateExact => "ineg",
        Op::NegateDefined => "ineg.defined",
        Op::NegateChecked => "ineg.checked",
        Op::BitAnd => "iand",
        Op::BitOr => "ior",
        Op::BitXor => "ixor",
        Op::BitNot => "inot",
        Op::ShiftLeftWrap => "ishl.wrap",
        Op::ShiftRightWrap => "ishr.wrap",
        Op::ShiftLeftExact => "ishl",
        Op::ShiftRightExact => "ishr",
        Op::ShiftLeftDefined => "ishl.defined",
        Op::ShiftRightDefined => "ishr.defined",
        Op::RotateLeft => "irotl",
        Op::RotateRight => "irotr",
        Op::PopulationCount => "ipopcount",
        Op::LeadingZeros => "iclz",
        Op::TrailingZeros => "ictz",
        Op::ByteSwap => "ibswap",
        Op::MultiplyHigh => "imulhi",
        Op::AddSaturating => "+sat",
        Op::SubtractSaturating => "-sat",
        Op::MultiplySaturating => "*sat",
        Op::Minimum => "imin",
        Op::Maximum => "imax",
        Op::Equal => "==",
        Op::NotEqual => "!=",
        Op::Less => "<",
        Op::LessEqual => "<=",
        Op::Greater => ">",
        Op::GreaterEqual => ">=",
    }
}

/// The row of `family` in `mode`, where the table has one.
pub(crate) fn with_mode(family: Family, mode: Mode) -> Option<IrIntegerOperation> {
    INTEGER_OPERATIONS
        .iter()
        .copied()
        .find(|operation| integer_row(*operation) == (family, mode))
}

/// A domain atom [REL-1]: the domain predicate `family` at `types` over the
/// values `operands`, with a polarity.
pub(crate) fn domain_atom(
    family: &'static str,
    types: Vec<CheckedType>,
    operands: &[ValueId],
    positive: bool,
) -> Relation<ValueId> {
    Relation::Atom(Atom::Domain(DomainAtom {
        row: SelectedRow { family, types },
        operands: operands
            .iter()
            .map(|operand| Linear::term(*operand))
            .collect(),
        positive,
    }))
}

/// How the Domain cell of the row a domain atom names derives its positive
/// atom over the atom's operands [OP-17], beside a positive fact with the
/// same components.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum DomainCell<K> {
    /// The cell's relation over the operands.
    Relation(Relation<K>),
    /// `m <= a * b <= M`, neither operand constant: derived where the four
    /// products of the endpoints of their intervals [OP-18] lie in the
    /// range, or, where one is a constant expression over const generics,
    /// where the relation over their product is.
    Products { a: K, b: K, range: (i128, i128) },
    /// A cell this table states no relation for, such as a float operand's.
    None,
}

/// The Domain cell of the row `atom`'s predicate queries [OP-17], over the
/// atom's operands.
pub(crate) fn domain_cell<K: Ord + Clone>(atom: &DomainAtom<K>) -> DomainCell<K> {
    let operands = atom.operands.iter().map(Linear::sum).collect::<Vec<_>>();
    match (atom.row.family, atom.row.types.as_slice()) {
        ("cvt.defined", [source, destination]) => conversion_cell(*source, *destination, &operands),
        (family, [CheckedType::Integer(ty)]) => INTEGER_OPERATIONS
            .iter()
            .copied()
            .find(|operation| {
                spelling(*operation) == family && integer_row(*operation).1 == Mode::Defined
            })
            .map_or(DomainCell::None, |operation| {
                integer_cell(integer_row(operation).0, *ty, atom, &operands)
            }),
        _ => DomainCell::None,
    }
}

/// Whether the row's Domain cell holds exactly where the row is defined at
/// constant operands, so that it may stand in the atom's place: a conversion
/// to a float, or one of a type parameter's, has a cell that only suffices.
pub(crate) fn cell_decides<K>(atom: &DomainAtom<K>) -> bool {
    atom.row.family != "cvt.defined"
        || matches!(
            atom.row.types.as_slice(),
            [CheckedType::Integer(_), CheckedType::Integer(_)]
        )
}

/// `low <= sum <= high`.
pub(crate) fn within_range<K: Ord + Clone>(sum: &Sum<K>, (low, high): (i128, i128)) -> Relation<K> {
    Relation::And(vec![
        relation(&number(low), Written::LessEqual, sum),
        relation(sum, Written::LessEqual, &number(high)),
    ])
}

fn integer_cell<K: Ord + Clone>(
    family: Family,
    ty: IntegerType,
    atom: &DomainAtom<K>,
    operands: &[Sum<K>],
) -> DomainCell<K> {
    let range = integer_range(ty);
    let compared =
        |left: &Sum<K>, written: Written, right: i128| relation(left, written, &number(right));
    match (family, operands) {
        (Family::Add, [a, b]) => {
            let mut total = a.clone();
            total.add_scaled(b, &Num::from(1));
            DomainCell::Relation(within_range(&total, range))
        }
        (Family::Subtract, [a, b]) => {
            let mut total = a.clone();
            total.add_scaled(b, &Num::from(-1));
            DomainCell::Relation(within_range(&total, range))
        }
        (Family::Multiply, [a, b]) => match (a.as_constant(), b.as_constant()) {
            (Some(c), _) => DomainCell::Relation(within_range(&b.scaled(c), range)),
            (_, Some(c)) => DomainCell::Relation(within_range(&a.scaled(c), range)),
            _ => match (
                atom.operands[0].terms.as_slice(),
                atom.operands[1].terms.as_slice(),
            ) {
                ([(a, Num::Small(1))], [(b, Num::Small(1))])
                    if atom
                        .operands
                        .iter()
                        .all(|operand| operand.constant.is_zero()) =>
                {
                    DomainCell::Products {
                        a: a.clone(),
                        b: b.clone(),
                        range,
                    }
                }
                _ => DomainCell::None,
            },
        },
        (Family::Divide | Family::Remainder, [a, b]) => {
            let nonzero = compared(b, Written::NotEqual, 0);
            if ty.signed() {
                DomainCell::Relation(Relation::And(vec![
                    nonzero,
                    Relation::Or(vec![
                        compared(a, Written::NotEqual, range.0),
                        compared(b, Written::NotEqual, -1),
                    ]),
                ]))
            } else {
                DomainCell::Relation(nonzero)
            }
        }
        (Family::Negate | Family::Absolute, [a]) => {
            DomainCell::Relation(compared(a, Written::NotEqual, range.0))
        }
        (Family::ShiftLeft | Family::ShiftRight, [_, b]) => {
            DomainCell::Relation(compared(b, Written::LessEqual, i128::from(ty.width()) - 1))
        }
        _ => DomainCell::None,
    }
}

fn conversion_cell<K: Ord + Clone>(
    source: CheckedType,
    destination: CheckedType,
    operands: &[Sum<K>],
) -> DomainCell<K> {
    let ([a], Some(source), Some(destination)) = (
        operands,
        CheckedNumericType::from_type(source),
        CheckedNumericType::from_type(destination),
    ) else {
        return DomainCell::None;
    };
    if source.converts_totally_to(destination) {
        return DomainCell::Relation(Relation::True);
    }
    // Each pair of types the endpoints admit whose Domain is not always
    // owes its cell; distinct parameters vary independently.
    let mut cells = Vec::new();
    for from in source.concrete_domain() {
        for to in destination.concrete_domain() {
            if from.converts_totally_to(*to) {
                continue;
            }
            let range = match (from, to) {
                (CheckedNumericType::Integer(_), CheckedNumericType::Integer(to)) => {
                    integer_range(*to)
                }
                (CheckedNumericType::Integer(_), CheckedNumericType::Float(FloatType::F32)) => {
                    (-(1 << 24), 1 << 24)
                }
                (CheckedNumericType::Integer(_), CheckedNumericType::Float(FloatType::F64)) => {
                    (-(1 << 53), 1 << 53)
                }
                _ => return DomainCell::None,
            };
            let cell = within_range(a, range);
            if !cells.contains(&cell) {
                cells.push(cell);
            }
        }
    }
    DomainCell::Relation(conjunction(cells))
}

/// The positive domain atom an occurrence of an exact integer row owes at
/// its operands [OP-17]: its domain query, at its type, over them.
pub(crate) fn integer_domain(
    operation: IrIntegerOperation,
    ty: CheckedType,
    operands: &[ValueId],
) -> Option<Relation<ValueId>> {
    let (family, mode) = integer_row(operation);
    if mode != Mode::Exact {
        return None;
    }
    let query = with_mode(family, Mode::Defined)?;
    Some(domain_atom(spelling(query), vec![ty], operands, true))
}

/// The positive domain atom of `cvt` from `source` to `destination` at
/// `operand` [OP-17].
pub(crate) fn conversion_domain(
    source: CheckedType,
    destination: CheckedType,
    operand: ValueId,
) -> Relation<ValueId> {
    domain_atom("cvt.defined", vec![source, destination], &[operand], true)
}

/// What the operand `position` of an application of `row` is the value of:
/// the integer it is for the product of two integers, and otherwise a value of
/// its integer type, where it has one: a shift's and a rotation's amount is a
/// `u32`, and every other operand is of the first type the row names [OP-7].
pub(crate) fn operand_of(row: &SelectedRow, position: usize) -> SumOf {
    if row.is_product() {
        SumOf::Subscript
    } else {
        SumOf::Operand(operand_type(row, position))
    }
}

fn operand_type(row: &SelectedRow, position: usize) -> Option<IntegerType> {
    if position == 1
        && ["ishl", "ishr", "irotl", "irotr"]
            .iter()
            .any(|amount| row.family.starts_with(amount))
    {
        return Some(IntegerType::U32);
    }
    match row.types.first() {
        Some(CheckedType::Integer(ty)) => Some(*ty),
        _ => None,
    }
}

/// The value of the row `row` selects applied to `operands`: an integer or
/// float row, a conversion or a reinterpretation, whose operands and result
/// are values of the state; `None` for any other row or one the phase has no
/// type for.
pub(crate) fn application(
    state: &mut State<'_>,
    row: &SelectedRow,
    operands: Vec<ValueId>,
) -> Result<Option<ValueId>, StateFailure> {
    if row.is_product() {
        let [left, right] = operands.as_slice() else {
            return Ok(None);
        };
        return state.product(*left, *right).map(Some);
    }
    if let Some(operation) = INTEGER_OPERATIONS
        .iter()
        .copied()
        .find(|operation| spelling(*operation) == row.family)
    {
        let [ty] = row.types.as_slice() else {
            return Ok(None);
        };
        let Some(operand_type) = state.ir_type(*ty) else {
            return Ok(None);
        };
        let arguments = vec![IrValueId(0); operands.len()];
        let value = state.apply_row(
            &IrOperation::Integer {
                operation,
                operand_type,
                arguments,
            },
            operands,
        )?;
        let result = match integer_row(operation) {
            (Family::Compare(_), _) | (_, Mode::Defined) => Some(CheckedType::Bool),
            (Family::PopulationCount | Family::LeadingZeros | Family::TrailingZeros, _) => {
                Some(CheckedType::Integer(IntegerType::U32))
            }
            (_, Mode::Checked) => None,
            _ => Some(*ty),
        };
        if let Some(result) = result {
            state.note_type(value, result)?;
        }
        return Ok(Some(value));
    }
    if let Some(operation) = named_float_operation(row.family) {
        let [ty] = row.types.as_slice() else {
            return Ok(None);
        };
        let Some(operand_type) = state.ir_type(*ty) else {
            return Ok(None);
        };
        let arguments = vec![IrValueId(0); operands.len()];
        let value = state.apply_row(
            &IrOperation::Float {
                operation: operation.into(),
                operand_type,
                arguments,
            },
            operands,
        )?;
        state.note_type(value, operation.result_type(*ty))?;
        return Ok(Some(value));
    }
    let mode = match row.family {
        "cvt" => Some(IrConversionMode::Exact),
        "cvt.wrap" => Some(IrConversionMode::Wrap),
        "cvt.nearest" => Some(IrConversionMode::Nearest),
        "cvt.defined" => Some(IrConversionMode::Defined),
        "reinterpret" => None,
        _ => return Ok(None),
    };
    let ([source, destination], [operand]) = (row.types.as_slice(), operands.as_slice()) else {
        return Ok(None);
    };
    let (Some(source_type), Some(destination_type)) =
        (state.ir_type(*source), state.ir_type(*destination))
    else {
        return Ok(None);
    };
    let applied = match mode {
        Some(mode) => IrOperation::NumericConversion {
            mode,
            source_type,
            destination_type,
            value: IrValueId(0),
        },
        None => IrOperation::Reinterpret {
            source_type,
            destination_type,
            value: IrValueId(0),
        },
    };
    let value = state.apply_row(&applied, vec![*operand])?;
    let result = if mode == Some(IrConversionMode::Defined) {
        CheckedType::Bool
    } else {
        *destination
    };
    state.note_type(value, result)?;
    Ok(Some(value))
}

/// One application of an integer row: its operands and result, and the
/// operands' intervals read in the state before the step [OP-18].
#[derive(Clone, Copy, Debug)]
pub(crate) struct IntegerStep<'a> {
    pub(crate) operation: IrIntegerOperation,
    pub(crate) ty: IntegerType,
    pub(crate) operand_type: IrType,
    pub(crate) operands: &'a [ValueId],
    pub(crate) result: ValueId,
    pub(crate) intervals: &'a [Option<(i128, i128)>],
}

impl IntegerStep<'_> {
    fn interval(&self, position: usize) -> Option<(i128, i128)> {
        self.intervals.get(position).copied().flatten()
    }

    /// The value of the row `operation` of this step's type at `operands`.
    fn apply(
        &self,
        state: &mut State<'_>,
        operation: IrIntegerOperation,
        operands: Vec<ValueId>,
    ) -> Result<ValueId, StateFailure> {
        let arguments = vec![IrValueId(0); operands.len()];
        let value = state.apply_row(
            &IrOperation::Integer {
                operation,
                operand_type: self.operand_type,
                arguments,
            },
            operands,
        )?;
        state.note_type(value, CheckedType::Integer(self.ty))?;
        Ok(value)
    }
}

fn term(value: ValueId) -> Sum<ValueId> {
    Sum::term(value)
}

fn number<K: Ord + Clone>(value: i128) -> Sum<K> {
    Sum::constant(Num::from(value))
}

/// `terms + constant`.
pub(crate) fn sum(terms: &[(ValueId, i128)], constant: i128) -> Sum<ValueId> {
    let mut sum = number(constant);
    for (value, coefficient) in terms {
        sum.add_term(*value, &Num::from(*coefficient));
    }
    sum
}

/// `left written right`.
pub(crate) fn relation<K: Ord + Clone>(
    left: &Sum<K>,
    written: Written,
    right: &Sum<K>,
) -> Relation<K> {
    compare(left, written, right)
}

fn nonnegative(value: ValueId) -> Relation<ValueId> {
    relation(&term(value), Written::GreaterEqual, &number(0))
}

fn at_least(value: ValueId, least: i128) -> Relation<ValueId> {
    relation(&term(value), Written::GreaterEqual, &number(least))
}

fn ordered(left: ValueId, right: ValueId) -> Relation<ValueId> {
    relation(&term(left), Written::LessEqual, &term(right))
}

/// The conjunction of `parts`.
pub(crate) fn conjunction<K>(mut parts: Vec<Relation<K>>) -> Relation<K> {
    if parts.len() == 1 {
        parts.pop().unwrap_or(Relation::True)
    } else {
        Relation::And(parts)
    }
}

/// The facts one step publishes.
#[derive(Default)]
pub(crate) struct Out {
    pub(crate) facts: Vec<Fact>,
    /// The hull of the result the row published last.
    hulled: Option<(i128, i128)>,
}

impl Out {
    fn push(&mut self, relation: Relation<ValueId>) {
        if relation != Relation::True {
            self.facts.push(Fact::Relation(relation));
        }
    }

    fn holds(&mut self, left: &Sum<ValueId>, written: Written, right: &Sum<ValueId>) {
        self.push(relation(left, written, right));
    }

    /// `lo <= r` and `r <= hi`, each end clamped to `range`, which holds
    /// every value the row gives: a saturating row's corner hull is clamped
    /// at both ends [OP-17], and for any other row clamping keeps what the
    /// hull says of a result inside `range`.
    fn hull(&mut self, result: ValueId, hull: Option<(i128, i128)>, range: (i128, i128)) {
        if let Some((lo, hi)) = hull {
            let (lo, hi) = (lo.clamp(range.0, range.1), hi.clamp(range.0, range.1));
            self.hulled = Some((lo, hi));
            self.holds(&number(lo), Written::LessEqual, &term(result));
            self.holds(&term(result), Written::LessEqual, &number(hi));
        }
    }

    /// The conclusions, where every guard holds: a fact after "when G:".
    fn when(&mut self, guards: Vec<Relation<ValueId>>, conclusions: Vec<Relation<ValueId>>) {
        self.facts.push(Fact::When {
            guard: Box::new(Fact::Relation(conjunction(guards))),
            fact: Box::new(Fact::Relation(conjunction(conclusions))),
        });
    }
}

/// The interval's one value, where it has one.
pub(crate) fn one(interval: Option<(i128, i128)>) -> Option<i128> {
    interval.filter(|(lo, hi)| lo == hi).map(|(lo, _)| lo)
}

/// The least and greatest of `values`, where each fits.
fn hull_of(values: impl IntoIterator<Item = Option<i128>>) -> Option<(i128, i128)> {
    let mut hull: Option<(i128, i128)> = None;
    for value in values {
        let value = value?;
        hull = Some(match hull {
            None => (value, value),
            Some((lo, hi)) => (lo.min(value), hi.max(value)),
        });
    }
    hull
}

fn product_hull((a0, a1): (i128, i128), (b0, b1): (i128, i128)) -> Option<(i128, i128)> {
    hull_of([
        a0.checked_mul(b0),
        a0.checked_mul(b1),
        a1.checked_mul(b0),
        a1.checked_mul(b1),
    ])
}

/// The corner hull of the truncating quotient, the divisor split into its
/// negative part and its part from one [OP-17].
fn quotient_hull((a0, a1): (i128, i128), (b0, b1): (i128, i128)) -> Option<(i128, i128)> {
    let mut parts = Vec::new();
    if b0 <= -1 {
        parts.push((b0, b1.min(-1)));
    }
    if b1 >= 1 {
        parts.push((b0.max(1), b1));
    }
    if parts.is_empty() {
        return None;
    }
    hull_of(parts.into_iter().flat_map(|(lo, hi)| {
        [
            a0.checked_div(lo),
            a0.checked_div(hi),
            a1.checked_div(lo),
            a1.checked_div(hi),
        ]
    }))
}

/// The corner hull of `abs(a)`, `a` split into its negative and its
/// nonnegative part.
fn absolute_hull((a0, a1): (i128, i128)) -> Option<(i128, i128)> {
    let mut values = Vec::new();
    if a0 <= -1 {
        values.push(a0.checked_abs());
        values.push(a1.min(-1).checked_abs());
    }
    if a1 >= 0 {
        values.push(Some(a0.max(0)));
        values.push(Some(a1));
    }
    hull_of(values)
}

/// A shift's amounts `s`: `[b0, b1]` when `b1 <= K - 1`, and `[0, K - 1]`
/// otherwise.
fn shift((b0, b1): (i128, i128), width: i128) -> (u32, u32) {
    let (s0, s1) = if b1 < width {
        (b0.max(0), b1)
    } else {
        (0, width - 1)
    };
    (
        u32::try_from(s0).unwrap_or(0),
        u32::try_from(s1).unwrap_or(0),
    )
}

/// `a * 2^s`.
fn scaled(a: i128, s: u32) -> Option<i128> {
    a.checked_mul(1_i128.checked_shl(s).filter(|power| *power > 0)?)
}

/// The corner hull of `a * 2^s` where `a0 >= 0` and it lies in `range`.
fn left_shift_hull(
    interval: Option<(i128, i128)>,
    amounts: Option<(i128, i128)>,
    width: i128,
    range: (i128, i128),
) -> Option<(i128, i128)> {
    let ((a0, a1), b) = interval.zip(amounts)?;
    if a0 < 0 {
        return None;
    }
    let (s0, s1) = shift(b, width);
    let hull = hull_of([
        scaled(a0, s0),
        scaled(a0, s1),
        scaled(a1, s0),
        scaled(a1, s1),
    ])?;
    (hull.0 >= range.0 && hull.1 <= range.1).then_some(hull)
}

/// The corner hull of `floor(a / 2^s)`.
fn right_shift_hull(
    interval: Option<(i128, i128)>,
    amounts: Option<(i128, i128)>,
    width: i128,
) -> Option<(i128, i128)> {
    let ((a0, a1), b) = interval.zip(amounts)?;
    let (s0, s1) = shift(b, width);
    hull_of([a0 >> s0, a0 >> s1, a1 >> s0, a1 >> s1].map(Some))
}

/// The number of binary digits of `x >= 0`.
fn bitlen(x: i128) -> i128 {
    if x <= 0 {
        0
    } else {
        128 - i128::from(x.leading_zeros())
    }
}

/// `min(a1 + b1, 2^bitlen(max(a1, b1)) - 1)`.
fn bit_ceiling(a1: i128, b1: i128) -> Option<i128> {
    let digits = u32::try_from(bitlen(a1.max(b1))).ok()?;
    let ceiling = 1_i128.checked_shl(digits).filter(|power| *power > 0)? - 1;
    Some(a1.checked_add(b1)?.min(ceiling))
}

/// Whether `hull` lies in `range`.
fn within(hull: Option<(i128, i128)>, range: (i128, i128)) -> Option<(i128, i128)> {
    hull.filter(|(lo, hi)| *lo >= range.0 && *hi <= range.1)
}

/// The result facts one application of an integer row publishes [OP-17],
/// its domain, if any, being proved.
pub(crate) fn integer_facts(
    state: &mut State<'_>,
    step: &IntegerStep<'_>,
) -> Result<Vec<Fact>, StateFailure> {
    let mut out = Out::default();
    let (family, mode) = integer_row(step.operation);
    let (Some(&a), b) = (step.operands.first(), step.operands.get(1).copied()) else {
        return Ok(out.facts);
    };
    let r = step.result;
    let (ia, ib) = (step.interval(0), step.interval(1));
    let range = integer_range(step.ty);
    let width = i128::from(step.ty.width());
    match (family, mode, b) {
        (Family::Add, Mode::Exact, Some(b)) => {
            out.holds(&term(r), Written::Equal, &sum(&[(a, 1), (b, 1)], 0))
        }
        (Family::Subtract, Mode::Exact, Some(b)) => {
            out.holds(&term(r), Written::Equal, &sum(&[(a, 1), (b, -1)], 0));
        }
        (Family::Multiply, Mode::Exact, Some(b)) => {
            out.hull(
                r,
                ia.zip(ib).and_then(|(ia, ib)| product_hull(ia, ib)),
                range,
            );
            if let Some(c) = one(ia) {
                out.holds(&term(r), Written::Equal, &sum(&[(b, c)], 0));
            } else if let Some(c) = one(ib) {
                out.holds(&term(r), Written::Equal, &sum(&[(a, c)], 0));
            }
            if state.is_symbolic_constant(a) || state.is_symbolic_constant(b) {
                let product = state.product(a, b)?;
                out.holds(&term(r), Written::Equal, &term(product));
            }
        }
        (Family::Divide, Mode::Exact, Some(b)) => quotient_facts(state, step, &mut out, a, b)?,
        (Family::Remainder, Mode::Exact, Some(b)) => remainder_facts(state, step, &mut out, a, b)?,
        (Family::Negate, Mode::Exact, _) => {
            out.holds(&term(r), Written::Equal, &sum(&[(a, -1)], 0))
        }
        (Family::Absolute, Mode::Exact, _) => {
            out.hull(r, ia.and_then(absolute_hull), range);
            out.push(ordered(a, r));
        }
        (Family::ShiftLeft, Mode::Exact | Mode::Wrap, Some(_)) => {
            out.hull(r, left_shift_hull(ia, ib, width, range), range);
        }
        (Family::ShiftRight, Mode::Exact, Some(b)) => {
            right_shift_facts(state, step, &mut out, a, b)?
        }
        (Family::ShiftRight, Mode::Wrap, Some(_)) => {
            out.hull(r, right_shift_hull(ia, ib, width), range);
            out.when(vec![nonnegative(a)], vec![ordered(r, a)]);
        }
        (Family::Add, Mode::Wrap, Some(b)) => {
            let hull = ia
                .zip(ib)
                .and_then(|((a0, a1), (b0, b1))| Some((a0.checked_add(b0)?, a1.checked_add(b1)?)));
            if let (Some(hull), Some(((a0, a1), (b0, b1)))) = (within(hull, range), ia.zip(ib)) {
                out.hull(r, Some(hull), range);
                out.holds(&number(b0), Written::LessEqual, &sum(&[(r, 1), (a, -1)], 0));
                out.holds(&sum(&[(r, 1), (a, -1)], 0), Written::LessEqual, &number(b1));
                out.holds(&number(a0), Written::LessEqual, &sum(&[(r, 1), (b, -1)], 0));
                out.holds(&sum(&[(r, 1), (b, -1)], 0), Written::LessEqual, &number(a1));
            }
        }
        (Family::Subtract, Mode::Wrap, Some(_)) => {
            let hull = ia
                .zip(ib)
                .and_then(|((a0, a1), (b0, b1))| Some((a0.checked_sub(b1)?, a1.checked_sub(b0)?)));
            if let (Some(hull), Some((_, (b0, b1)))) = (within(hull, range), ia.zip(ib))
                && let (Some(low), Some(high)) = (b1.checked_neg(), b0.checked_neg())
            {
                out.hull(r, Some(hull), range);
                out.holds(
                    &number(low),
                    Written::LessEqual,
                    &sum(&[(r, 1), (a, -1)], 0),
                );
                out.holds(
                    &sum(&[(r, 1), (a, -1)], 0),
                    Written::LessEqual,
                    &number(high),
                );
            }
        }
        (Family::Multiply, Mode::Wrap, Some(_)) => {
            out.hull(
                r,
                within(ia.zip(ib).and_then(|(ia, ib)| product_hull(ia, ib)), range),
                range,
            );
        }
        (Family::Negate, Mode::Wrap, _) => {
            if let Some((a0, a1)) = ia.filter(|(a0, _)| *a0 > range.0) {
                out.hull(r, Some((-a1, -a0)), range);
            }
        }
        (Family::Absolute, Mode::Wrap, _) => {
            if let Some(interval) = ia.filter(|(a0, _)| *a0 > range.0) {
                out.hull(r, absolute_hull(interval), range);
                out.push(ordered(a, r));
            }
        }
        (Family::Add, Mode::Saturating, Some(b)) => {
            let hull = ia
                .zip(ib)
                .and_then(|((a0, a1), (b0, b1))| Some((a0.checked_add(b0)?, a1.checked_add(b1)?)));
            out.hull(r, hull, range);
            out.when(
                vec![nonnegative(a), nonnegative(b)],
                vec![ordered(a, r), ordered(b, r)],
            );
        }
        (Family::Subtract, Mode::Saturating, Some(b)) => {
            let hull = ia
                .zip(ib)
                .and_then(|((a0, a1), (b0, b1))| Some((a0.checked_sub(b1)?, a1.checked_sub(b0)?)));
            out.hull(r, hull, range);
            out.when(vec![nonnegative(a), nonnegative(b)], vec![ordered(r, a)]);
        }
        (Family::Multiply, Mode::Saturating, Some(b)) => {
            out.hull(
                r,
                ia.zip(ib).and_then(|(ia, ib)| product_hull(ia, ib)),
                range,
            );
            out.when(vec![nonnegative(a), at_least(b, 1)], vec![ordered(a, r)]);
            out.when(vec![nonnegative(b), at_least(a, 1)], vec![ordered(b, r)]);
        }
        (Family::Minimum, _, Some(b)) => {
            out.hull(
                r,
                ia.zip(ib)
                    .map(|((a0, a1), (b0, b1))| (a0.min(b0), a1.min(b1))),
                range,
            );
            out.push(ordered(r, a));
            out.push(ordered(r, b));
        }
        (Family::Maximum, _, Some(b)) => {
            out.hull(
                r,
                ia.zip(ib)
                    .map(|((a0, a1), (b0, b1))| (a0.max(b0), a1.max(b1))),
                range,
            );
            out.push(ordered(a, r));
            out.push(ordered(b, r));
        }
        (Family::MultiplyHigh, _, Some(b)) => {
            let shift = u32::try_from(width).unwrap_or(64);
            let hull = ia.zip(ib).and_then(|((a0, a1), (b0, b1))| {
                hull_of(
                    [
                        a0.checked_mul(b0),
                        a0.checked_mul(b1),
                        a1.checked_mul(b0),
                        a1.checked_mul(b1),
                    ]
                    .map(|product| product.map(|product| product >> shift)),
                )
            });
            out.hull(r, hull, range);
            out.when(
                vec![nonnegative(a), nonnegative(b)],
                vec![ordered(r, a), ordered(r, b)],
            );
        }
        (Family::BitAnd, _, Some(b)) => {
            let nonnegative_intervals = [ia, ib]
                .into_iter()
                .flatten()
                .filter(|(x0, _)| *x0 >= 0)
                .collect::<Vec<_>>();
            if !nonnegative_intervals.is_empty() {
                out.holds(&number(0), Written::LessEqual, &term(r));
                for (_, x1) in nonnegative_intervals {
                    out.holds(&term(r), Written::LessEqual, &number(x1));
                }
            }
            out.when(
                vec![nonnegative(a)],
                vec![
                    relation(&number(0), Written::LessEqual, &term(r)),
                    ordered(r, a),
                ],
            );
            out.when(
                vec![nonnegative(b)],
                vec![
                    relation(&number(0), Written::LessEqual, &term(r)),
                    ordered(r, b),
                ],
            );
        }
        (Family::BitOr, _, Some(b)) => {
            if let Some(((a0, a1), (b0, b1))) =
                ia.zip(ib).filter(|((a0, _), (b0, _))| *a0 >= 0 && *b0 >= 0)
                && let Some(ceiling) = bit_ceiling(a1, b1)
            {
                out.hull(r, Some((a0.max(b0), ceiling)), range);
            }
            out.when(
                vec![nonnegative(a), nonnegative(b)],
                vec![ordered(a, r), ordered(b, r)],
            );
        }
        (Family::BitXor, _, Some(_)) => {
            if let Some(((_, a1), (_, b1))) =
                ia.zip(ib).filter(|((a0, _), (b0, _))| *a0 >= 0 && *b0 >= 0)
                && let Some(ceiling) = bit_ceiling(a1, b1)
            {
                out.hull(r, Some((0, ceiling)), range);
            }
        }
        (Family::BitNot, _, _) => {
            out.holds(
                &term(r),
                Written::Equal,
                &sum(&[(a, -1)], range.0 + range.1),
            );
        }
        (Family::PopulationCount | Family::LeadingZeros | Family::TrailingZeros, _, _) => {
            let counts = integer_range(IntegerType::U32);
            let hull = ia.map(|(a0, a1)| match family {
                Family::PopulationCount if a0 >= 0 => (i128::from(a0 >= 1), bitlen(a1)),
                Family::LeadingZeros if a0 >= 0 => (width - bitlen(a1), width - bitlen(a0)),
                Family::TrailingZeros if a0 >= 1 => (0, bitlen(a1) - 1),
                _ => (0, width),
            });
            out.hull(r, hull, counts);
        }
        _ => {}
    }
    let linear = matches!(
        (family, mode),
        (Family::Add | Family::Subtract | Family::Negate, Mode::Exact) | (Family::BitNot, _)
    );
    if !linear
        && !matches!(mode, Mode::Defined | Mode::Checked)
        && let Some(values) = step
            .intervals
            .iter()
            .map(|interval| one(*interval))
            .collect::<Option<Vec<_>>>()
        && let Some(value) = row_value(step.operation, step.ty, &values)
        && out.hulled != Some((value, value))
    {
        out.holds(&term(r), Written::Equal, &number(value));
    }
    Ok(out.facts)
}

/// `z`'s K-bit two's complement.
const fn bits_of(ty: IntegerType, z: i128) -> u64 {
    let width = ty.width() as u32;
    (z as u64) & (u64::MAX >> (64 - width))
}

/// The value of `ty` congruent to `z` modulo 2^K.
pub(crate) fn wrapped(ty: IntegerType, z: i128) -> i128 {
    crate::semantic::constant_conversion::integer_value(ty, bits_of(ty, z))
}

/// The value at constant operands of a row whose own hull states none
/// there [OP-17]; `None` where its computation does not fit i128.
fn row_value(operation: IrIntegerOperation, ty: IntegerType, values: &[i128]) -> Option<i128> {
    let (family, mode) = integer_row(operation);
    let a = *values.first()?;
    let b = values.get(1).copied();
    let width = u32::from(ty.width());
    let (least, greatest) = integer_range(ty);
    // The exact result `z` under the row's mode.
    let moded = |z: Option<i128>| match mode {
        Mode::Exact => z.filter(|z| (least..=greatest).contains(z)),
        Mode::Saturating => z.map(|z| z.clamp(least, greatest)),
        _ => z.map(|z| wrapped(ty, z)),
    };
    let amount = || u32::try_from(b?.rem_euclid(i128::from(width))).ok();
    Some(match family {
        Family::Add => moded(a.checked_add(b?))?,
        Family::Subtract => moded(a.checked_sub(b?))?,
        Family::Multiply => moded(a.checked_mul(b?))?,
        Family::Negate => moded(a.checked_neg())?,
        Family::Absolute => moded(a.checked_abs())?,
        Family::ShiftLeft => wrapped(ty, scaled(a, amount()?)?),
        Family::Remainder => a.checked_rem(b?)?,
        Family::ShiftRight => a >> amount()?,
        Family::BitAnd => a & b?,
        Family::BitOr => a | b?,
        Family::BitXor => a ^ b?,
        Family::Rotate => {
            let left = match operation {
                IrIntegerOperation::RotateRight => (width - amount()?) % width,
                _ => amount()?,
            };
            let bits = u128::from(bits_of(ty, a));
            wrapped(ty, ((bits << left) | (bits >> (width - left))) as i128)
        }
        Family::ByteSwap => wrapped(ty, i128::from(bits_of(ty, a).swap_bytes() >> (64 - width))),
        Family::PopulationCount => i128::from(bits_of(ty, a).count_ones()),
        Family::LeadingZeros => i128::from(bits_of(ty, a).leading_zeros() + width - 64),
        Family::TrailingZeros => i128::from(bits_of(ty, a).trailing_zeros().min(width)),
        _ => return None,
    })
}

/// Whether the exact row of `family` is defined at constant operands.
fn defined_at(family: Family, ty: IntegerType, values: &[i128]) -> Option<bool> {
    let (least, greatest) = integer_range(ty);
    let inside =
        |value: Option<i128>| value.is_some_and(|value| (least..=greatest).contains(&value));
    Some(match (family, values) {
        (Family::Add, [a, b]) => inside(a.checked_add(*b)),
        (Family::Subtract, [a, b]) => inside(a.checked_sub(*b)),
        (Family::Multiply, [a, b]) => inside(a.checked_mul(*b)),
        (Family::Divide | Family::Remainder, [a, b]) => {
            *b != 0 && !(ty.signed() && *a == least && *b == -1)
        }
        (Family::Negate | Family::Absolute, [a]) => *a != least,
        (Family::ShiftLeft | Family::ShiftRight, [_, b]) => *b < i128::from(ty.width()),
        _ => return None,
    })
}

/// The value of the positive domain atom of `row` at the constant
/// operands `values` [OP-17].
pub(crate) fn constant_domain_value(row: &SelectedRow, values: &[CheckedValue]) -> Option<bool> {
    match (row.family, row.types.as_slice(), values) {
        ("cvt.defined", [source, destination], [value]) => {
            let (source, destination) = (
                CheckedNumericType::from_type(*source)?,
                CheckedNumericType::from_type(*destination)?,
            );
            if source.converts_totally_to(destination) {
                return Some(true);
            }
            constant_domain(source, destination, value)
        }
        (family, [CheckedType::Integer(ty)], values) => {
            let operation = INTEGER_OPERATIONS.iter().copied().find(|operation| {
                spelling(*operation) == family && integer_row(*operation).1 == Mode::Defined
            })?;
            let values = values
                .iter()
                .map(|value| match value {
                    CheckedValue::Integer { ty, bits } => Some(
                        crate::semantic::constant_conversion::integer_value(*ty, *bits),
                    ),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            defined_at(integer_row(operation).0, *ty, &values)
        }
        _ => None,
    }
}

/// The operand at `position` of `row` that is the integer `total`; `None`
/// where that operand is of no integer type or `total` is no value of it.
pub(crate) fn constant_operand(
    row: &SelectedRow,
    position: usize,
    total: &Num,
) -> Option<CheckedValue> {
    let ty = operand_type(row, position)?;
    let (least, greatest) = integer_range(ty);
    let total = total
        .small()
        .filter(|total| (least..=greatest).contains(total))?;
    Some(integer_checked(ty, total))
}

/// `value` as a constant of `ty`.
fn integer_checked(ty: IntegerType, value: i128) -> CheckedValue {
    CheckedValue::Integer {
        ty,
        bits: bits_of(ty, value),
    }
}

/// `/`'s result facts at `(a, b)` [OP-17].
fn quotient_facts(
    state: &mut State<'_>,
    step: &IntegerStep<'_>,
    out: &mut Out,
    a: ValueId,
    b: ValueId,
) -> Result<(), StateFailure> {
    let r = step.result;
    let (ia, ib) = (step.interval(0), step.interval(1));
    out.hull(
        r,
        ia.zip(ib).and_then(|(ia, ib)| quotient_hull(ia, ib)),
        integer_range(step.ty),
    );
    out.when(vec![nonnegative(a), nonnegative(b)], vec![ordered(r, a)]);
    if step.ty.signed() {
        return Ok(());
    }
    for (left, right) in [(r, b), (b, r)] {
        let product = step.apply(state, IrIntegerOperation::MultiplyExact, vec![left, right])?;
        out.push(ordered(product, a));
    }
    // For each j >= 0, `r <= j` where `a - (j + 1) * b <= -1`.
    out.facts.push(Fact::Family {
        when: FamilySum {
            terms: vec![(a, 1, 0), (b, -1, -1)],
            constant: (1, 0),
        },
        then: FamilySum {
            terms: vec![(r, 1, 0)],
            constant: (0, -1),
        },
    });
    if let Some(k) = one(ib) {
        out.holds(&sum(&[(r, k)], 0), Written::LessEqual, &term(a));
        out.holds(&term(a), Written::LessEqual, &sum(&[(r, k)], k - 1));
    }
    Ok(())
}

/// `%`'s result facts at `(a, b)` [OP-17].
fn remainder_facts(
    state: &mut State<'_>,
    step: &IntegerStep<'_>,
    out: &mut Out,
    a: ValueId,
    b: ValueId,
) -> Result<(), StateFailure> {
    let r = step.result;
    let (ia, ib) = (step.interval(0), step.interval(1));
    if let Some(((a0, a1), (b0, b1))) = ia.zip(ib)
        && let (Some(abs0), Some(abs1)) = (b0.checked_abs(), b1.checked_abs())
    {
        let d = abs0.max(abs1);
        out.hull(
            r,
            Some((0.min(a0.max(1 - d)), 0.max(a1.min(d - 1)))),
            integer_range(step.ty),
        );
    }
    out.when(
        vec![nonnegative(a), nonnegative(b)],
        vec![
            relation(&number(0), Written::LessEqual, &term(r)),
            ordered(r, a),
            relation(&term(r), Written::LessEqual, &sum(&[(b, 1)], -1)),
        ],
    );
    if !step.ty.signed()
        && let Some(k) = one(ib)
    {
        let q = step.apply(state, IrIntegerOperation::DivideExact, vec![a, b])?;
        out.holds(&term(r), Written::Equal, &sum(&[(a, 1), (q, -k)], 0));
        let quotient = IntegerStep {
            operation: IrIntegerOperation::DivideExact,
            result: q,
            ..*step
        };
        out.facts.extend(integer_facts(state, &quotient)?);
    }
    Ok(())
}

/// `ishr`'s result facts at `(a, b)` [OP-17].
fn right_shift_facts(
    state: &mut State<'_>,
    step: &IntegerStep<'_>,
    out: &mut Out,
    a: ValueId,
    b: ValueId,
) -> Result<(), StateFailure> {
    let r = step.result;
    let (ia, ib) = (step.interval(0), step.interval(1));
    let width = i128::from(step.ty.width());
    out.hull(r, right_shift_hull(ia, ib, width), integer_range(step.ty));
    out.when(vec![nonnegative(a)], vec![ordered(r, a)]);
    if step.ty.signed() {
        return Ok(());
    }
    let Some(unit) = state.constant(step.ty, 1)? else {
        return Ok(());
    };
    // `r` is the value of `/` at `(a, P)`, `P` that of `ishl` at `(1, b)`,
    // which the state names it as.
    let power = step.apply(state, IrIntegerOperation::ShiftLeftExact, vec![unit, b])?;
    let shifted = [unit, b];
    let shifted_intervals = [Some((1, 1)), ib];
    out.facts.extend(integer_facts(
        state,
        &IntegerStep {
            operation: IrIntegerOperation::ShiftLeftExact,
            operands: &shifted,
            result: power,
            intervals: &shifted_intervals,
            ..*step
        },
    )?);
    let divided_intervals = [
        ia,
        left_shift_hull(Some((1, 1)), ib, width, integer_range(step.ty)),
    ];
    let divided = IntegerStep {
        operation: IrIntegerOperation::DivideExact,
        intervals: &divided_intervals,
        ..*step
    };
    let mut quotient = Out::default();
    quotient_facts(state, &divided, &mut quotient, a, power)?;
    out.facts.extend(quotient.facts);
    Ok(())
}

/// `left == constant`.
pub(crate) fn equal(left: &Sum<ValueId>, constant: i128) -> Vec<Fact> {
    let mut out = Out::default();
    out.holds(left, Written::Equal, &number(constant));
    out.facts
}

/// The result facts of `reinterpret` between two integer types of one
/// width [OP-17].
pub(crate) fn reinterpret_facts(
    source: IntegerType,
    destination: IntegerType,
    a: ValueId,
    r: ValueId,
    interval: Option<(i128, i128)>,
) -> Vec<Fact> {
    let mut out = Out::default();
    let range = integer_range(destination);
    let modulus = 1_i128 << destination.width();
    let half = 1_i128 << (destination.width() - 1);
    if source.width() != destination.width() {
        return out.facts;
    }
    if let Some((a0, a1)) = interval {
        if a0 >= range.0 && a1 <= range.1 {
            out.hull(r, Some((a0, a1)), range);
        } else if a1 <= -1 && !destination.signed() {
            out.hull(r, Some((a0 + modulus, a1 + modulus)), range);
        } else if destination.signed() && a0 >= half {
            out.hull(r, Some((a0 - modulus, a1 - modulus)), range);
        }
    }
    out.when(
        vec![
            at_least(a, range.0),
            relation(&term(a), Written::LessEqual, &number(range.1)),
        ],
        vec![relation(&term(r), Written::Equal, &term(a))],
    );
    if destination.signed() {
        out.when(
            vec![at_least(a, half)],
            vec![relation(
                &term(r),
                Written::Equal,
                &sum(&[(a, 1)], -modulus),
            )],
        );
    } else {
        out.when(
            vec![relation(&term(a), Written::LessEqual, &number(-1))],
            vec![relation(&term(r), Written::Equal, &sum(&[(a, 1)], modulus))],
        );
    }
    out.facts
}

/// The result fact of an exact conversion between integer types, or within
/// one: `r == a` [OP-17].
pub(crate) fn conversion_facts(a: ValueId, r: ValueId) -> Vec<Fact> {
    let mut out = Out::default();
    out.push(relation(&term(r), Written::Equal, &term(a)));
    out.facts
}
