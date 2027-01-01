//! The exact domain of a numeric conversion at a constant, read from the constant's bits, and the
//! value those bits hold: the one answer every reader uses.

use super::kernel::state::integer_range;
use super::model::{CheckedNumericType, CheckedValue, FloatType, IntegerType};

/// The mathematical value of one checked integer constant, whose `bits` hold
/// the type-width two's-complement pattern.
pub(crate) const fn integer_value(ty: IntegerType, bits: u64) -> i128 {
    let value = bits as i128;
    if ty.signed() {
        let width = ty.width() as u32;
        let sign_bit = 1_u64 << (width - 1);
        if bits & sign_bit != 0 {
            return value - (1_i128 << width);
        }
    }
    value
}

/// Exact finite decoding after removing powers of two. An all-ones exponent
/// identifies both infinities and NaNs; OP-17 treats them alike for domain.
fn finite_float(ty: FloatType, bits: u64) -> Option<(bool, u64, i32)> {
    let (fraction_bits, exponent_bits, bias) = match ty {
        FloatType::F32 => (23, 8, 127),
        FloatType::F64 => (52, 11, 1023),
    };
    let exponent_mask = (1_u64 << exponent_bits) - 1;
    let exponent = (bits >> fraction_bits) & exponent_mask;
    if exponent == exponent_mask {
        return None;
    }
    let negative = ((bits >> (fraction_bits + exponent_bits)) & 1) != 0;
    let fraction = bits & ((1_u64 << fraction_bits) - 1);
    let mut significand = fraction
        | if exponent == 0 {
            0
        } else {
            1_u64 << fraction_bits
        };
    let mut power = if exponent == 0 {
        1 - bias
    } else {
        exponent as i32 - bias
    } - fraction_bits;
    if significand != 0 {
        let zeros = significand.trailing_zeros();
        significand >>= zeros;
        power += zeros as i32;
    }
    Some((negative, significand, power))
}

/// Whether `value`, a constant of `source`, lies in the domain of `cvt` to
/// `destination` [OP-17]: at every type a type parameter admits, or at
/// none. `None` where the admitted types differ, or `value` is not of `source`.
pub(crate) fn constant_domain(
    source: CheckedNumericType,
    destination: CheckedNumericType,
    value: &CheckedValue,
) -> Option<bool> {
    if value.ty() != source.ty() {
        return None;
    }
    if source == destination {
        return Some(true);
    }
    // FORM-5 supplies the exact mathematical values zero and one even while
    // their numeric type is symbolic. Both are representable in every
    // numeric primitive, so their domain does not depend on either width.
    if matches!(value, CheckedValue::NumericIdentity { .. }) {
        return Some(true);
    }
    if matches!(
        destination,
        CheckedNumericType::GenericInteger(_) | CheckedNumericType::GenericFloat(_)
    ) {
        // A symbolic answer must hold for every permitted destination. A
        // mixture is unknown, not false: the negative sign would otherwise
        // make a valid specialization's requirement contradictory.
        let mut uniform = None;
        for destination in destination.concrete_domain() {
            let answer = constant_domain(source, *destination, value)?;
            if uniform.is_some_and(|previous| previous != answer) {
                return None;
            }
            uniform = Some(answer);
        }
        return uniform;
    }
    match (value, destination) {
        (CheckedValue::Integer { ty, bits }, CheckedNumericType::Integer(destination)) => {
            let value = integer_value(*ty, *bits);
            let (minimum, maximum) = integer_range(destination);
            Some(minimum <= value && value <= maximum)
        }
        (CheckedValue::Integer { ty, bits }, CheckedNumericType::Float(destination)) => {
            let magnitude = integer_value(*ty, *bits).unsigned_abs();
            let precision = match destination {
                FloatType::F32 => 24,
                FloatType::F64 => 53,
            };
            Some(
                magnitude == 0
                    || 128 - magnitude.leading_zeros() - magnitude.trailing_zeros() <= precision,
            )
        }
        (CheckedValue::Float { ty, bits }, CheckedNumericType::Integer(destination)) => {
            let Some((negative, significand, power)) = finite_float(*ty, *bits) else {
                return Some(false);
            };
            if significand == 0 {
                return Some(true);
            }
            if !(0..128).contains(&power) || 64 - significand.leading_zeros() + power as u32 > 127 {
                return Some(false);
            }
            let magnitude = i128::from(significand) << power;
            let value = if negative { -magnitude } else { magnitude };
            let (minimum, maximum) = integer_range(destination);
            Some(minimum <= value && value <= maximum)
        }
        (CheckedValue::Float { ty, bits }, CheckedNumericType::Float(destination)) => {
            let Some((_, significand, power)) = finite_float(*ty, *bits) else {
                return Some(true);
            };
            if significand == 0 || destination == FloatType::F64 {
                return Some(true);
            }
            let significant_bits = 64 - significand.leading_zeros();
            Some(
                significant_bits <= 24
                    && power >= -149
                    && power + significant_bits as i32 - 1 <= 127,
            )
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::model::IntegerType;
    use super::*;

    #[test]
    fn symbolic_constant_domains_require_one_uniform_truth_sign() {
        let source_parameter = crate::DeclarationId::from_index(0).unwrap();
        let destination_parameter = crate::DeclarationId::from_index(1).unwrap();
        let integer_destination = CheckedNumericType::GenericInteger(destination_parameter);
        let float_destination = CheckedNumericType::GenericFloat(destination_parameter);
        for source in [
            CheckedNumericType::GenericInteger(source_parameter),
            CheckedNumericType::GenericFloat(source_parameter),
        ] {
            for destination in [integer_destination, float_destination] {
                for one in [false, true] {
                    assert_eq!(
                        constant_domain(
                            source,
                            destination,
                            &CheckedValue::NumericIdentity {
                                ty: source.ty(),
                                one
                            }
                        ),
                        Some(true)
                    );
                }
            }
        }
        for (destination, integer, expected) in [
            (integer_destination, 127, Some(true)),
            (integer_destination, 128, None),
            (float_destination, 16_777_218, Some(true)),
            (float_destination, 16_777_217, None),
            (float_destination, u64::MAX, Some(false)),
        ] {
            assert_eq!(
                constant_domain(
                    CheckedNumericType::Integer(IntegerType::U64),
                    destination,
                    &CheckedValue::Integer {
                        ty: IntegerType::U64,
                        bits: integer
                    }
                ),
                expected
            );
        }
        assert_eq!(
            constant_domain(
                CheckedNumericType::Float(FloatType::F64),
                integer_destination,
                &CheckedValue::Float {
                    ty: FloatType::F64,
                    bits: 0x3ff8_0000_0000_0000
                }
            ),
            Some(false)
        );
    }

    #[test]
    fn exact_bit_domains_distinguish_rounding_collisions_and_subnormals() {
        for (integer, defined) in [
            (1_u64 << 24, true),
            ((1 << 24) + 1, false),
            ((1 << 24) + 2, true),
            (u64::MAX, false),
        ] {
            assert_eq!(
                constant_domain(
                    CheckedNumericType::Integer(IntegerType::U64),
                    CheckedNumericType::Float(FloatType::F32),
                    &CheckedValue::Integer {
                        ty: IntegerType::U64,
                        bits: integer
                    }
                ),
                Some(defined)
            );
        }
        for (bits, defined) in [
            (0x43e0_0000_0000_0000, false), // positive 2^63
            (0x43df_ffff_ffff_ffff, true),
            (0xc3e0_0000_0000_0000, true),  // negative 2^63
            (0x3ff8_0000_0000_0000, false), // one and a half
            (0x8000_0000_0000_0000, true),
            (0x7ff0_0000_0000_0000, false),
            (0x7ff8_0000_0000_0001, false),
        ] {
            assert_eq!(
                constant_domain(
                    CheckedNumericType::Float(FloatType::F64),
                    CheckedNumericType::Integer(IntegerType::I64),
                    &CheckedValue::Float {
                        ty: FloatType::F64,
                        bits
                    }
                ),
                Some(defined)
            );
        }
        for (bits, defined) in [
            (0x36a0_0000_0000_0000, true),  // 2^-149, smallest f32 subnormal
            (0x3690_0000_0000_0000, false), // 2^-150
            (0x47ef_ffff_e000_0000, true),  // largest finite f32
            (0x47f0_0000_0000_0000, false), // 2^128
            (0x8000_0000_0000_0000, true),
            (0x7ff0_0000_0000_0000, true),
            (0x7ff8_0000_0000_0001, true),
        ] {
            assert_eq!(
                constant_domain(
                    CheckedNumericType::Float(FloatType::F64),
                    CheckedNumericType::Float(FloatType::F32),
                    &CheckedValue::Float {
                        ty: FloatType::F64,
                        bits
                    }
                ),
                Some(defined)
            );
        }
    }

    #[test]
    fn a_float_constant_converts_where_it_is_finite_integral_and_in_range() {
        let f64_constant = |value: f64| (FloatType::F64, value.to_bits());
        let f32_constant = |value: f32| (FloatType::F32, u64::from(value.to_bits()));
        for ((ty, bits), destination, defined) in [
            (f64_constant(255.0), IntegerType::U8, true),
            (f64_constant(256.0), IntegerType::U8, false),
            (f64_constant(3.5), IntegerType::U8, false),
            (f64_constant(-1.0), IntegerType::U8, false),
            (f64_constant(-128.0), IntegerType::I8, true),
            (f64_constant(-129.0), IntegerType::I8, false),
            (f64_constant(f64::NAN), IntegerType::I64, false),
            (f64_constant(f64::INFINITY), IntegerType::U64, false),
            (
                f64_constant(9_007_199_254_740_992.0),
                IntegerType::U64,
                true,
            ),
            (
                f64_constant(18_446_744_073_709_551_616.0),
                IntegerType::U64,
                false,
            ),
            (f32_constant(2.0), IntegerType::U8, true),
            (f32_constant(0.5), IntegerType::U8, false),
        ] {
            assert_eq!(
                constant_domain(
                    CheckedNumericType::Float(ty),
                    CheckedNumericType::Integer(destination),
                    &CheckedValue::Float { ty, bits }
                ),
                Some(defined),
                "{bits:#x} of {ty:?} to {destination:?}"
            );
        }
    }
}
