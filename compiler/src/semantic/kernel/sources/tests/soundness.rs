//! [OP-17] the facts a row publishes hold of every value it can compute.
//!
//! Each test here applies a row of the operation table to operand values
//! whose intervals it draws, and then runs the row at concrete operand values
//! inside those intervals, where its Domain holds. Every value a published
//! fact names, the row's own result and any other row's value at given
//! operands among them, is computed from the table's Result value column by
//! this file's own arithmetic over mathematical integers, and every fact, a
//! "when G" clause's and a "for each j" family's instances included, must
//! hold at those values. The reference is the table's Result value and
//! Domain columns and the meaning of each fact form [OP-17]; no fact the
//! compiler publishes is read as an expected value.

use std::cmp::Ordering;
use std::collections::HashMap;

use super::super::operations::{Family, INTEGER_OPERATIONS, Mode, integer_row, reinterpret_facts};
use super::{applied, entry_of, forms_of, kept};
use crate::ir::{
    IrBooleanOperation, IrConstant, IrIntegerOperation, IrOperation, IrType, IrValueId,
};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Atom, CompareOp, Relation};
use crate::semantic::kernel::state::facts::{Fact, FamilySum, Selected};
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{State, truth_tag};
use crate::semantic::kernel::truth;
use crate::semantic::model::{CheckedType, IntegerType};

/// The integer types the rows are applied at.
const TYPES: [IntegerType; 6] = [
    IntegerType::I8,
    IntegerType::U8,
    IntegerType::I32,
    IntegerType::U32,
    IntegerType::I64,
    IntegerType::U64,
];

/// A deterministic generator, so a failure names the same draw each run.
struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound.max(1)
    }

    /// A value of `[lo, hi]`.
    fn within(&mut self, (lo, hi): (i128, i128)) -> i128 {
        let span = (hi - lo) as u128 + 1;
        let draw = (u128::from(self.next()) << 64 | u128::from(self.next())) % span;
        lo + draw as i128
    }
}

/// `[m, M]` of `ty`: `[-2^(K - 1), 2^(K - 1) - 1]` when signed and
/// `[0, 2^K - 1]` when unsigned [OP-17].
fn bounds(ty: IntegerType) -> (i128, i128) {
    let width = u32::from(ty.width());
    if ty.signed() {
        (-(1_i128 << (width - 1)), (1_i128 << (width - 1)) - 1)
    } else {
        (0, (1_i128 << width) - 1)
    }
}

fn width(ty: IntegerType) -> u32 {
    u32::from(ty.width())
}

fn mask(ty: IntegerType) -> u128 {
    (1_u128 << width(ty)) - 1
}

/// `x`'s K-bit two's complement.
fn bits(ty: IntegerType, x: i128) -> u128 {
    (x as u128) & mask(ty)
}

/// The value of `ty` whose K bits are `u`.
fn from_bits(ty: IntegerType, u: u128) -> i128 {
    let u = u & mask(ty);
    let modulus = 1_i128 << width(ty);
    if ty.signed() && u >= 1_u128 << (width(ty) - 1) {
        u as i128 - modulus
    } else {
        u as i128
    }
}

/// wrap_T(z): the value of T congruent to z modulo 2^K.
fn wrap(ty: IntegerType, z: i128) -> i128 {
    from_bits(ty, bits(ty, z))
}

fn clamp(ty: IntegerType, z: i128) -> i128 {
    let (m, top) = bounds(ty);
    z.clamp(m, top)
}

fn bitlen(u: u128) -> u32 {
    128 - u.leading_zeros()
}

/// A value of the table: an integer or a `Bool`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Concrete {
    Integer(i128),
    Bool(bool),
}

/// The Result value of the integer row `operation` of `ty` at `args`, or
/// `None` where its Domain does not hold there [OP-17].
fn row_value(operation: IrIntegerOperation, ty: IntegerType, args: &[i128]) -> Option<Concrete> {
    use Concrete::{Bool, Integer};
    use IrIntegerOperation as Op;
    let (m, top) = bounds(ty);
    let k = width(ty);
    let a = args[0];
    let b = args.get(1).copied().unwrap_or(0);
    let in_range = |z: i128| (m..=top).contains(&z);
    let divides = b != 0 && !(ty.signed() && a == m && b == -1);
    let amount = |b: i128| u32::try_from(b.rem_euclid(i128::from(k))).unwrap_or(0);
    let shift_left = |a: i128, s: u32| from_bits(ty, bits(ty, a) << s);
    let rotate = |u: u128, s: u32| {
        if s == 0 {
            u
        } else {
            ((u << s) | (u >> (k - s))) & mask(ty)
        }
    };
    let product = a.checked_mul(b);
    let value = match operation {
        Op::AddExact => Integer(a + b),
        Op::SubtractExact => Integer(a - b),
        Op::MultiplyExact => Integer(product?),
        Op::DivideExact if divides => Integer(a / b),
        Op::RemainderExact if divides => Integer(a % b),
        Op::DivideExact | Op::RemainderExact => return None,
        Op::NegateExact => Integer(-a),
        Op::AbsoluteExact => Integer(a.abs()),
        Op::ShiftLeftExact if b < i128::from(k) => Integer(shift_left(a, u32::try_from(b).ok()?)),
        Op::ShiftRightExact if b < i128::from(k) => Integer(a >> b),
        Op::ShiftLeftExact | Op::ShiftRightExact => return None,
        Op::AddWrap => Integer(wrap(ty, a + b)),
        Op::SubtractWrap => Integer(wrap(ty, a - b)),
        Op::MultiplyWrap => Integer(from_bits(ty, bits(ty, a).wrapping_mul(bits(ty, b)))),
        Op::NegateWrap => Integer(wrap(ty, -a)),
        Op::AbsoluteWrap => Integer(wrap(ty, a.abs())),
        Op::ShiftLeftWrap => Integer(shift_left(a, amount(b))),
        Op::ShiftRightWrap => Integer(a >> amount(b)),
        Op::AddSaturating => Integer(clamp(ty, a + b)),
        Op::SubtractSaturating => Integer(clamp(ty, a - b)),
        // Only two values of u64 overflow i128, and their product is positive.
        Op::MultiplySaturating => Integer(product.map_or(top, |p| clamp(ty, p))),
        Op::Minimum => Integer(a.min(b)),
        Op::Maximum => Integer(a.max(b)),
        Op::MultiplyHigh => Integer(match product {
            Some(p) => p >> k,
            None => ((a as u128 * b as u128) >> k) as i128,
        }),
        Op::BitAnd => Integer(from_bits(ty, bits(ty, a) & bits(ty, b))),
        Op::BitOr => Integer(from_bits(ty, bits(ty, a) | bits(ty, b))),
        Op::BitXor => Integer(from_bits(ty, bits(ty, a) ^ bits(ty, b))),
        Op::BitNot => Integer(from_bits(ty, !bits(ty, a))),
        Op::RotateLeft => Integer(from_bits(ty, rotate(bits(ty, a), amount(b)))),
        Op::RotateRight => Integer(from_bits(ty, rotate(bits(ty, a), (k - amount(b)) % k))),
        Op::PopulationCount => Integer(i128::from(bits(ty, a).count_ones())),
        Op::LeadingZeros => Integer(i128::from(k - bitlen(bits(ty, a)))),
        Op::TrailingZeros => Integer(i128::from(if bits(ty, a) == 0 {
            k
        } else {
            bits(ty, a).trailing_zeros()
        })),
        Op::ByteSwap => {
            let u = bits(ty, a);
            let bytes = k / 8;
            let swapped = (0..bytes).fold(0_u128, |acc, i| {
                acc | (((u >> (8 * i)) & 0xff) << (8 * (bytes - 1 - i)))
            });
            Integer(from_bits(ty, swapped))
        }
        Op::Equal => Bool(a == b),
        Op::NotEqual => Bool(a != b),
        Op::Less => Bool(a < b),
        Op::LessEqual => Bool(a <= b),
        Op::Greater => Bool(a > b),
        Op::GreaterEqual => Bool(a >= b),
        Op::AddDefined => Bool(in_range(a + b)),
        Op::SubtractDefined => Bool(in_range(a - b)),
        Op::MultiplyDefined => Bool(product.is_some_and(in_range)),
        Op::DivideDefined | Op::RemainderDefined => Bool(divides),
        Op::NegateDefined | Op::AbsoluteDefined => Bool(a != m),
        Op::ShiftLeftDefined | Op::ShiftRightDefined => Bool(b < i128::from(k)),
        Op::AddChecked
        | Op::SubtractChecked
        | Op::MultiplyChecked
        | Op::DivideChecked
        | Op::RemainderChecked
        | Op::NegateChecked
        | Op::AbsoluteChecked => return None,
    };
    // An exact row is defined only where its value lies in its type.
    match (integer_row(operation).1, value) {
        (Mode::Exact, Integer(z)) if !in_range(z) => None,
        _ => Some(value),
    }
}

/// The integer type the phase's type `ty` is.
fn integer_type(state: &State<'_>, ty: IrType) -> Result<IntegerType, String> {
    match state.checked(ty) {
        Some(CheckedType::Integer(ty)) => Ok(ty),
        other => Err(format!("{ty:?} is no integer type: {other:?}")),
    }
}

/// A 256-bit two's complement integer, `high * 2^128 + low`, so that a sum
/// of products of i128 values is computed exactly.
#[derive(Clone, Copy, Debug)]
struct Wide {
    high: i128,
    low: u128,
}

impl Wide {
    fn from(x: i128) -> Self {
        Self {
            high: if x < 0 { -1 } else { 0 },
            low: x as u128,
        }
    }

    fn add(self, other: Self) -> Self {
        let (low, carry) = self.low.overflowing_add(other.low);
        Self {
            high: self
                .high
                .wrapping_add(other.high)
                .wrapping_add(i128::from(carry)),
            low,
        }
    }

    /// `a * b`, by 64-bit limbs of the magnitudes.
    fn product(a: i128, b: i128) -> Self {
        const LIMB: u128 = u64::MAX as u128;
        let (x, y) = (a.unsigned_abs(), b.unsigned_abs());
        let (x1, x0, y1, y0) = (x >> 64, x & LIMB, y >> 64, y & LIMB);
        let (p00, p01, p10, p11) = (x0 * y0, x0 * y1, x1 * y0, x1 * y1);
        let middle = (p00 >> 64) + (p01 & LIMB) + (p10 & LIMB);
        let low = (p00 & LIMB) | (middle << 64);
        let high = p11 + (p01 >> 64) + (p10 >> 64) + (middle >> 64);
        let magnitude = Self {
            high: high as i128,
            low,
        };
        if (a < 0) != (b < 0) {
            let (low, carry) = (!magnitude.low).overflowing_add(1);
            Self {
                high: (!magnitude.high).wrapping_add(i128::from(carry)),
                low,
            }
        } else {
            magnitude
        }
    }

    fn sign(self) -> Ordering {
        match self.high.cmp(&0) {
            Ordering::Equal if self.low == 0 => Ordering::Equal,
            Ordering::Equal => Ordering::Greater,
            other => other,
        }
    }

    fn narrow(self) -> Result<i128, String> {
        let value = self.low as i128;
        if self.high == if value < 0 { -1 } else { 0 } {
            Ok(value)
        } else {
            Err("a domain operand leaves i128".to_owned())
        }
    }
}

/// Concrete operand values, and the values every other value of the state
/// takes at them, computed from the table.
struct At<'s, 'a> {
    state: &'s State<'a>,
    known: HashMap<ValueId, i128>,
}

impl At<'_, '_> {
    fn value(&self, value: ValueId) -> Result<Concrete, String> {
        if let Some(known) = self.known.get(&value) {
            return Ok(Concrete::Integer(*known));
        }
        let operands = self.state.operands(value);
        match self.state.row(value) {
            Some(IrOperation::Constant(IrConstant::Integer { ty, bits })) => {
                let ty = integer_type(self.state, *ty)?;
                Ok(Concrete::Integer(from_bits(ty, u128::from(*bits))))
            }
            Some(IrOperation::Constant(IrConstant::Bool(truth))) => Ok(Concrete::Bool(*truth)),
            Some(IrOperation::Integer {
                operation,
                operand_type,
                ..
            }) => {
                let ty = integer_type(self.state, *operand_type)?;
                let args = operands
                    .iter()
                    .map(|operand| self.integer(*operand))
                    .collect::<Result<Vec<_>, _>>()?;
                row_value(*operation, ty, &args).ok_or_else(|| {
                    format!("{operation:?} at {args:?} is outside its domain or no value")
                })
            }
            Some(IrOperation::Reinterpret {
                destination_type, ..
            }) => {
                let ty = integer_type(self.state, *destination_type)?;
                Ok(Concrete::Integer(wrap(ty, self.integer(operands[0])?)))
            }
            Some(IrOperation::Boolean { operation, .. }) => {
                let args = operands
                    .iter()
                    .map(|operand| match self.value(*operand)? {
                        Concrete::Bool(truth) => Ok(truth),
                        other => Err(format!("a Bool operand is {other:?}")),
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(Concrete::Bool(match (operation, args.as_slice()) {
                    (IrBooleanOperation::And, [a, b]) => *a && *b,
                    (IrBooleanOperation::Or, [a, b]) => *a || *b,
                    (IrBooleanOperation::ExclusiveOr, [a, b]) => *a != *b,
                    (IrBooleanOperation::Not, [a]) => !*a,
                    other => return Err(format!("a Boolean row {other:?}")),
                }))
            }
            other => Err(format!(
                "{value:?} is no value the table computes: {other:?}"
            )),
        }
    }

    fn integer(&self, value: ValueId) -> Result<i128, String> {
        match self.value(value)? {
            Concrete::Integer(value) => Ok(value),
            other => Err(format!("{value:?} names the non-integer {other:?}")),
        }
    }

    /// `Σ c * v + constant`, over mathematical integers.
    fn sum(&self, terms: &[(ValueId, Num)], constant: &Num) -> Result<Wide, String> {
        let small = |number: &Num| {
            number
                .small()
                .ok_or_else(|| format!("{number} is past i128"))
        };
        terms.iter().try_fold(
            Wide::from(small(constant)?),
            |total, (value, coefficient)| {
                Ok(total.add(Wide::product(small(coefficient)?, self.integer(*value)?)))
            },
        )
    }

    fn relation(&self, relation: &Relation<ValueId>) -> Result<bool, String> {
        Ok(match relation {
            Relation::True => true,
            Relation::False => false,
            Relation::Atom(Atom::Compare(atom)) => {
                let total = self.sum(atom.terms(), atom.constant())?;
                match atom.op() {
                    CompareOp::Eq => total.sign() == Ordering::Equal,
                    CompareOp::Ne => total.sign() != Ordering::Equal,
                    CompareOp::Le => total.sign() != Ordering::Greater,
                }
            }
            Relation::Atom(Atom::Domain(atom)) => {
                let Some(operation) = INTEGER_OPERATIONS.iter().copied().find(|operation| {
                    super::super::operations::spelling(*operation) == atom.row.family
                }) else {
                    return Err(format!("a domain atom of {}", atom.row.family));
                };
                let [CheckedType::Integer(ty)] = atom.row.types.as_slice() else {
                    return Err(format!("a domain atom at {:?}", atom.row.types));
                };
                let args = atom
                    .operands
                    .iter()
                    .map(|operand| self.sum(&operand.terms, &operand.constant)?.narrow())
                    .collect::<Result<Vec<_>, _>>()?;
                match row_value(operation, *ty, &args) {
                    Some(Concrete::Bool(holds)) => holds == atom.positive,
                    other => return Err(format!("{operation:?} is no domain query: {other:?}")),
                }
            }
            // The programs here compare integers and hold no aggregate.
            Relation::Atom(Atom::Whole(atom)) => {
                return Err(format!("a whole equality of {:?}", atom.operands()));
            }
            Relation::Not(inner) => !self.relation(inner)?,
            Relation::And(parts) => parts.iter().try_fold(true, |all, part| {
                Ok::<_, String>(all && self.relation(part)?)
            })?,
            Relation::Xor(sides) => self.relation(&sides[0])? != self.relation(&sides[1])?,
            Relation::Or(parts) => parts.iter().try_fold(false, |any, part| {
                Ok::<_, String>(any || self.relation(part)?)
            })?,
        })
    }

    fn family_sum(&self, sum: &FamilySum, j: i128) -> Result<Wide, String> {
        let terms = sum
            .terms
            .iter()
            .map(|(value, c0, c1)| (*value, Num::from(c0 + c1 * j)))
            .collect::<Vec<_>>();
        self.sum(&terms, &Num::from(sum.constant.0 + sum.constant.1 * j))
    }

    /// Whether `fact` holds at these values: a "when G" clause where G
    /// holds, and a family at each `j` of `0..=300` and next to each value
    /// it names.
    fn holds(&self, fact: &Fact) -> Result<bool, String> {
        match fact {
            Fact::Relation(relation) => self.relation(relation),
            Fact::Selection {
                value,
                selected: Selected::Tag(tag),
            } => match self.value(*value)? {
                Concrete::Bool(truth) => Ok(truth_tag(truth) == *tag),
                other => Err(format!("a variant of {other:?}")),
            },
            Fact::When { guard, fact } => Ok(!self.holds(guard)? || self.holds(fact)?),
            Fact::Family { when, then } => {
                let mut js = (0..=300).collect::<Vec<i128>>();
                for value in when
                    .terms
                    .iter()
                    .chain(&then.terms)
                    .map(|(value, _, _)| *value)
                {
                    let named = self.integer(value)?;
                    js.extend(
                        [named - 1, named, named + 1]
                            .into_iter()
                            .filter(|j| *j >= 0),
                    );
                }
                for j in js {
                    if self.family_sum(when, j)?.sign() != Ordering::Greater
                        && self.family_sum(then, j)?.sign() == Ordering::Greater
                    {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            other => Err(format!("a fact of a form no row publishes: {other:?}")),
        }
    }
}

/// An operand interval of `range`: endpoints drawn among the range's edges,
/// the values near zero, and values anywhere in it, sometimes one value.
fn interval(draws: &mut Draws, range: (i128, i128), notable: &[i128]) -> (i128, i128) {
    let endpoint = |draws: &mut Draws| {
        let edges = [
            range.0,
            range.0 + 1,
            range.1 - 1,
            range.1,
            -2,
            -1,
            0,
            1,
            2,
            range.1 / 2,
            range.1 / 2 + 1,
        ];
        let pick = match draws.below(3) {
            0 => edges[draws.below(edges.len() as u64) as usize],
            1 if !notable.is_empty() => notable[draws.below(notable.len() as u64) as usize],
            _ => draws.within(range),
        };
        pick.clamp(range.0, range.1)
    };
    let lo = endpoint(draws);
    match draws.below(6) {
        0 => (lo, lo),
        1 => (lo, (lo + i128::from(draws.below(9))).min(range.1)),
        _ => {
            let hi = endpoint(draws);
            (lo.min(hi), lo.max(hi))
        }
    }
}

/// Values of `[lo, hi]`: all of them where there are few, and otherwise its
/// ends, the values next to them and to zero, and values anywhere in it.
fn samples(draws: &mut Draws, (lo, hi): (i128, i128)) -> Vec<i128> {
    if hi - lo <= 24 {
        return (lo..=hi).collect();
    }
    let mut values = vec![lo, lo + 1, hi - 1, hi];
    values.extend([-1, 0, 1].into_iter().filter(|x| (lo..=hi).contains(x)));
    for _ in 0..6 {
        values.push(draws.within((lo, hi)));
    }
    values
}

/// A state with two values of each integer type of [`TYPES`] and a shift
/// amount of `u32`.
fn with_typed_values(
    run: impl FnOnce(&mut State<'_>, &HashMap<IntegerType, ([ValueId; 2], IrType)>, ValueId),
) {
    let items = "fn rows(a8: i8, b8: i8, c8: u8, d8: u8, a32: i32, b32: i32, c32: u32, d32: u32, a64: i64, b64: i64, c64: u64, d64: u64, s: u32) -> r: u64 pure {\n  return c64;\n}\n";
    let names = [
        ("a8", "b8"),
        ("c8", "d8"),
        ("a32", "b32"),
        ("c32", "d32"),
        ("a64", "b64"),
        ("c64", "d64"),
    ];
    let forms = forms_of(items, &["rows"]);
    let form = kept(&forms, "rows");
    let mut state = form.state().expect("the state forms");
    let mut values = HashMap::new();
    for (ty, (first, second)) in TYPES.into_iter().zip(names) {
        let pair = [
            entry_of(form, &mut state, first),
            entry_of(form, &mut state, second),
        ];
        let ir = state
            .ir_type(CheckedType::Integer(ty))
            .expect("the phase names the type");
        values.insert(ty, (pair, ir));
    }
    let amount = entry_of(form, &mut state, "s");
    run(&mut state, &values, amount);
}

/// What the rows of a family take as operands: `(T, u32)` for a shift or a
/// rotation, `(T)` for one operand, and `(T, T)` otherwise; `None` for a
/// row of signed types only at an unsigned type, or a byte swap at width 8.
fn operand_shape(operation: IrIntegerOperation, ty: IntegerType) -> Option<(usize, bool)> {
    let (family, _) = integer_row(operation);
    match family {
        Family::Negate | Family::Absolute if !ty.signed() => None,
        Family::ByteSwap if ty.width() < 16 => None,
        Family::Negate
        | Family::Absolute
        | Family::BitNot
        | Family::PopulationCount
        | Family::LeadingZeros
        | Family::TrailingZeros
        | Family::ByteSwap => Some((1, false)),
        Family::ShiftLeft | Family::ShiftRight | Family::Rotate => Some((2, true)),
        _ => Some((2, false)),
    }
}

/// [OP-17] every result fact each integer row publishes at each integer type
/// holds at every pair of operand values drawn inside the operand intervals
/// where the row's Domain holds: the hulls, the order and offset relations,
/// the "when G" clauses and the "for each j" family, and the facts that name
/// another row's value, such as `*` at `(r, b)` and `/` at `(a, P)`.
#[test]
fn every_published_row_fact_holds_at_the_values_the_row_computes() {
    with_typed_values(|state, typed, amount| {
        let mut draws = Draws(0x9e37_79b9_7f4a_7c15);
        let mut failures: HashMap<String, (usize, String)> = HashMap::new();
        let mut checked = 0_usize;
        for ty in TYPES {
            let ([a, b], operand_type) = typed[&ty];
            let range = bounds(ty);
            let k = i128::from(ty.width());
            let amounts = (0, i128::from(u32::MAX));
            let notable_amounts = [0, 1, k - 2, k - 1, k, k + 1, 2 * k, 2 * k + 1];
            for operation in INTEGER_OPERATIONS {
                let Some((arity, shifts)) = operand_shape(operation, ty) else {
                    continue;
                };
                for draw in 0..60 {
                    let first = interval(&mut draws, range, &[]);
                    let second = if shifts {
                        interval(&mut draws, amounts, &notable_amounts)
                    } else {
                        interval(&mut draws, range, &[])
                    };
                    let second_value = if shifts { amount } else { b };
                    let operands = [a, second_value];
                    let intervals = [Some(first), Some(second)];
                    let (result, facts) = applied(
                        state,
                        operation,
                        ty,
                        operand_type,
                        &operands[..arity],
                        &intervals[..arity],
                    );
                    if facts.is_empty() {
                        continue;
                    }
                    let firsts = samples(&mut draws, first);
                    let seconds = if arity == 2 {
                        samples(&mut draws, second)
                    } else {
                        vec![0]
                    };
                    for x in &firsts {
                        for y in &seconds {
                            let args = [*x, *y];
                            // The Domain holds where the row has a value.
                            if row_value(operation, ty, &args[..arity]).is_none() {
                                continue;
                            }
                            let at = At {
                                state,
                                known: HashMap::from([(a, *x), (second_value, *y)]),
                            };
                            for fact in &facts {
                                checked += 1;
                                let verdict = at.holds(fact);
                                if verdict != Ok(true) {
                                    let key = format!("{operation:?} at {ty:?}");
                                    let entry = failures.entry(key).or_insert((0, String::new()));
                                    entry.0 += 1;
                                    if entry.1.is_empty() {
                                        entry.1 = format!(
                                            "draw {draw}: a in {first:?}, b in {second:?}, at a = {x}, b = {y}, r = {:?}: {fact:?} gives {verdict:?}",
                                            at.value(result)
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut report = failures
            .iter()
            .map(|(row, (count, first))| format!("{row}: {count} false; first: {first}"))
            .collect::<Vec<_>>();
        report.sort();
        assert!(checked > 100_000, "the draws check enough facts: {checked}");
        assert!(
            report.is_empty(),
            "facts that do not hold:\n{}",
            report.join("\n")
        );
    });
}

/// [OP-17] where every operand's interval is one value, the facts of each
/// row with an integer result leave it the row's value alone: with either
/// neighbor of the value in its place, or an end of its type's range, some
/// fact fails. The facts bound one expression over the result from two
/// sides, so what holds at no neighbor holds nowhere further out. A row
/// whose product does not fit i128 publishes none.
#[test]
fn single_operand_values_leave_each_result_one_value() {
    with_typed_values(|state, typed, amount| {
        let mut failures = Vec::new();
        let mut checked = 0_usize;
        for ty in TYPES {
            let ([a, b], operand_type) = typed[&ty];
            let (least, greatest) = bounds(ty);
            let k = i128::from(ty.width());
            let values = [
                least,
                least + 1,
                -7,
                -1,
                0,
                1,
                2,
                3,
                7,
                100,
                greatest - 1,
                greatest,
            ]
            .into_iter()
            .filter(|x| (least..=greatest).contains(x))
            .collect::<Vec<_>>();
            let amounts = vec![0, 1, k - 1, k, k + 3, i128::from(u32::MAX)];
            for operation in INTEGER_OPERATIONS {
                let Some((arity, shifts)) = operand_shape(operation, ty) else {
                    continue;
                };
                let seconds = match (arity, shifts) {
                    (1, _) => vec![0],
                    (_, true) => amounts.clone(),
                    _ => values.clone(),
                };
                let second_value = if shifts { amount } else { b };
                for x in &values {
                    for y in &seconds {
                        let args = [*x, *y];
                        let Some(Concrete::Integer(value)) =
                            row_value(operation, ty, &args[..arity])
                        else {
                            continue;
                        };
                        if arity == 2 && !shifts && x.checked_mul(*y).is_none() {
                            continue;
                        }
                        let (result, facts) = applied(
                            state,
                            operation,
                            ty,
                            operand_type,
                            &[a, second_value][..arity],
                            &[Some((*x, *x)), Some((*y, *y))][..arity],
                        );
                        checked += 1;
                        for other in [value - 1, value + 1, least, greatest] {
                            if other == value {
                                continue;
                            }
                            let at = At {
                                state,
                                known: HashMap::from([
                                    (a, *x),
                                    (second_value, *y),
                                    (result, other),
                                ]),
                            };
                            if !facts.iter().any(|fact| at.holds(fact) == Ok(false)) {
                                failures.push(format!("{operation:?} at {ty:?} of {x}, {y}: {other} is left beside {value}"));
                            }
                        }
                    }
                }
            }
        }
        assert!(checked > 3000, "the operands check enough rows: {checked}");
        assert!(
            failures.is_empty(),
            "{} results left open:\n{}",
            failures.len(),
            failures[..failures.len().min(60)].join("\n")
        );
    });
}

/// [OP-17] `reinterpret` between the integer types of one width: each fact
/// it publishes holds of wrap_Dst(a) at each value drawn inside a's
/// interval.
#[test]
fn every_reinterpret_fact_holds_at_the_value_it_computes() {
    with_typed_values(|state, typed, _| {
        let mut draws = Draws(0x0123_4567_89ab_cdef);
        let mut failures = Vec::new();
        let pairs = [
            (IntegerType::I8, IntegerType::U8),
            (IntegerType::U8, IntegerType::I8),
            (IntegerType::I32, IntegerType::U32),
            (IntegerType::U32, IntegerType::I32),
            (IntegerType::I64, IntegerType::U64),
            (IntegerType::U64, IntegerType::I64),
        ];
        for (source, destination) in pairs {
            let ([a, _], source_type) = typed[&source];
            let (_, destination_type) = typed[&destination];
            let r = state
                .apply_row(
                    &IrOperation::Reinterpret {
                        source_type,
                        destination_type,
                        value: IrValueId(0),
                    },
                    vec![a],
                )
                .expect("the row applies");
            for _ in 0..200 {
                let range = interval(&mut draws, bounds(source), &[]);
                let facts = reinterpret_facts(source, destination, a, r, Some(range));
                for x in samples(&mut draws, range) {
                    let at = At {
                        state,
                        known: HashMap::from([(a, x)]),
                    };
                    for fact in &facts {
                        let verdict = at.holds(fact);
                        if verdict != Ok(true) && failures.len() < 20 {
                            failures.push(format!(
                                "{source:?} to {destination:?}, a in {range:?}, a = {x}: {fact:?} gives {verdict:?}"
                            ));
                        }
                    }
                }
            }
        }
        assert!(
            failures.is_empty(),
            "facts that do not hold:\n{}",
            failures.join("\n")
        );
    });
}

/// [STATE-2] what a comparison's true edge and its false edge hold, through
/// `bnot`, `band` and `bor`: at every pair of values of a small type and of
/// values drawn from a wide one, each fact on the edge a condition takes
/// holds where the condition has that truth.
#[test]
fn every_branch_fact_holds_where_its_edge_is_taken() {
    with_typed_values(|state, typed, _| {
        use IrIntegerOperation as Op;
        let mut draws = Draws(0x5555_aaaa_1234_9876);
        let mut failures = Vec::new();
        let comparisons = [
            Op::Equal,
            Op::NotEqual,
            Op::Less,
            Op::LessEqual,
            Op::Greater,
            Op::GreaterEqual,
        ];
        let queries = [
            Op::AddDefined,
            Op::SubtractDefined,
            Op::MultiplyDefined,
            Op::DivideDefined,
        ];
        for ty in [
            IntegerType::I8,
            IntegerType::U8,
            IntegerType::I64,
            IntegerType::U64,
        ] {
            let ([a, b], operand_type) = typed[&ty];
            let integer = |state: &mut State<'_>, operation: Op| {
                state
                    .apply_row(
                        &IrOperation::Integer {
                            operation,
                            operand_type,
                            arguments: vec![IrValueId(0); 2],
                        },
                        vec![a, b],
                    )
                    .expect("the row applies")
            };
            let boolean =
                |state: &mut State<'_>, operation: IrBooleanOperation, operands: Vec<ValueId>| {
                    state
                        .apply_row(
                            &IrOperation::Boolean {
                                operation,
                                arguments: vec![IrValueId(0); operands.len()],
                            },
                            operands,
                        )
                        .expect("the row applies")
                };
            let mut conditions = Vec::new();
            for (first, second) in comparisons.iter().zip(comparisons.iter().cycle().skip(2)) {
                let left = integer(state, *first);
                let right = integer(state, *second);
                conditions.push(left);
                conditions.push(boolean(state, IrBooleanOperation::Not, vec![left]));
                conditions.push(boolean(state, IrBooleanOperation::And, vec![left, right]));
                conditions.push(boolean(state, IrBooleanOperation::Or, vec![left, right]));
                let negated = boolean(state, IrBooleanOperation::Not, vec![right]);
                conditions.push(boolean(state, IrBooleanOperation::Or, vec![left, negated]));
            }
            for query in queries {
                let value = integer(state, query);
                conditions.push(value);
                conditions.push(boolean(state, IrBooleanOperation::Not, vec![value]));
            }
            let range = bounds(ty);
            let values = if ty.width() == 8 {
                (range.0..=range.1)
                    .step_by(3)
                    .chain([range.1, 0, -1, 1])
                    .collect::<Vec<_>>()
            } else {
                let mut values = vec![range.0, range.0 + 1, -1, 0, 1, range.1 - 1, range.1];
                values.extend((0..12).map(|_| draws.within(range)));
                values
            };
            for condition in conditions {
                let edges = [true, false].map(|holds| {
                    (
                        holds,
                        truth::facts(state, condition, holds).expect("the facts form"),
                    )
                });
                for x in &values {
                    for y in &values {
                        if !(range.0..=range.1).contains(x) || !(range.0..=range.1).contains(y) {
                            continue;
                        }
                        let at = At {
                            state,
                            known: HashMap::from([(a, *x), (b, *y)]),
                        };
                        let Ok(Concrete::Bool(taken)) = at.value(condition) else {
                            failures.push(format!("{condition:?} has no truth at {x}, {y}"));
                            continue;
                        };
                        for (holds, facts) in &edges {
                            if *holds != taken {
                                continue;
                            }
                            for fact in facts {
                                let verdict = at.holds(fact);
                                if verdict != Ok(true) && failures.len() < 20 {
                                    failures.push(format!(
                                        "{ty:?} {:?} {:?}, edge {holds}, a = {x}, b = {y}: {fact:?} gives {verdict:?}",
                                        state.row(condition),
                                        state.operands(condition)
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(
            failures.is_empty(),
            "edge facts that do not hold:\n{}",
            failures.join("\n")
        );
    });
}
