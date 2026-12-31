use std::cmp::Ordering;

use super::super::model::{CheckedValue, FloatType};

/// A checked canonical literal, or its finite canonical spelling (suffix
/// included). Non-finite or unparsable candidates have no such spelling.
pub(super) fn parse_float_literal(bytes: &[u8]) -> Result<CheckedValue, Option<String>> {
    let (number, ty) = if let Some(number) = bytes.strip_suffix(b"_f32") {
        (number, FloatType::F32)
    } else {
        (bytes.strip_suffix(b"_f64").ok_or(None)?, FloatType::F64)
    };
    let number = std::str::from_utf8(number).map_err(|_| None)?;
    let (bits, canonical) = match ty {
        FloatType::F32 => {
            let value = number.parse::<f32>().map_err(|_| None)?;
            if !value.is_finite() {
                return Err(None);
            }
            (
                u64::from(value.to_bits()),
                canonical_f32(value).ok_or(None)?,
            )
        }
        FloatType::F64 => {
            let value = number.parse::<f64>().map_err(|_| None)?;
            if !value.is_finite() {
                return Err(None);
            }
            (value.to_bits(), canonical_f64(value).ok_or(None)?)
        }
    };
    if canonical != number {
        return Err(Some(float_value_spelling(ty, bits)));
    }
    Ok(CheckedValue::Float { ty, bits })
}

/// One float value in the source spelling that denotes it [FORM-5, OP-7].
///
/// A finite value is its unique canonical literal, suffix included, which is
/// the spelling [FORM-7] admits for it. No literal denotes a non-finite value
/// [FORM-5], so those render as the operation producing them: `finf` and its
/// `fneg`, and `fnan` for the one NaN, whatever its encoding [OP-17].
pub(in crate::semantic) fn float_value_spelling(ty: FloatType, bits: u64) -> String {
    let (suffix, finite, infinite, negative) = match ty {
        FloatType::F32 => {
            let value = f32::from_bits(u32::try_from(bits).unwrap_or(u32::MAX));
            (
                "f32",
                value.is_finite().then(|| canonical_f32(value)).flatten(),
                value.is_infinite(),
                value.is_sign_negative(),
            )
        }
        FloatType::F64 => {
            let value = f64::from_bits(bits);
            (
                "f64",
                value.is_finite().then(|| canonical_f64(value)).flatten(),
                value.is_infinite(),
                value.is_sign_negative(),
            )
        }
    };
    match finite {
        Some(literal) => format!("{literal}_{suffix}"),
        None if infinite && negative => format!("fneg(finf::<{suffix}>())"),
        None if infinite => format!("finf::<{suffix}>()"),
        None => format!("fnan::<{suffix}>()"),
    }
}

fn canonical_f32(value: f32) -> Option<String> {
    canonical_float(
        value.is_sign_negative(),
        value == 0.0,
        &format!("{:e}", value.abs()),
        |candidate| candidate.parse::<f32>().ok()?.partial_cmp(&value.abs()),
    )
}

fn canonical_f64(value: f64) -> Option<String> {
    canonical_float(
        value.is_sign_negative(),
        value == 0.0,
        &format!("{:e}", value.abs()),
        |candidate| candidate.parse::<f64>().ok()?.partial_cmp(&value.abs()),
    )
}

// Rounding to 17 decimal digits has relative error at most 5e-17,
// below the relative distance to a binary64 midpoint (at least 2^-54).
// Binary32 and subnormals have at least that margin too. A scientific
// witness therefore fits in 17 digits, a point and at most "e-324".
// Any contender for [FORM-5] fits in 23 unsigned bytes including a point.
const MAX_DIGITS: u32 = 22;

fn canonical_float(
    negative: bool,
    zero: bool,
    witness: &str,
    compare: impl Fn(&str) -> Option<Ordering>,
) -> Option<String> {
    if zero {
        return Some(with_sign("0.0".to_owned(), negative));
    }

    // Use the formatter only to locate a round-tripping decimal's decade E.
    // The ratio of rounding endpoints is at most 3 (the least subnormal),
    // so every candidate lies in decades E-1 through E+1. In units of
    // 10^(E-22) their 22-digit grids have strides 1, 10 and 100.
    let exponent = witness.split_once('e')?.1.parse::<i32>().ok()?;
    let scale = exponent - MAX_DIGITS as i32;
    let start = 10_u128.pow(MAX_DIGITS - 1);
    let mut low = start;
    let mut high = start * 1000;
    // Direct rounding to the target type is monotone and decides whether
    // a midpoint belongs to this value. The grid contains a witness.
    while low < high {
        let mid = low + (high - low) / 2;
        if compare(&format!("{mid}e{scale}"))? == Ordering::Less {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    if compare(&format!("{low}e{scale}"))? != Ordering::Equal {
        return None;
    }

    let mut best: Option<String> = None;
    for offset in 0..3 {
        let decade = start * 10_u128.pow(offset);
        if low >= decade * 10 {
            continue;
        }
        let scientific = exponent - 1 + offset as i32;
        let mut stride = decade;
        for digits in 1..=MAX_DIGITS {
            // Both layouts need at least the coefficient and a point.
            if best.as_ref().is_some_and(|s| s.len() <= digits as usize) {
                break;
            }
            // Each coarser grid is nested in the one searched above.
            // Its first point at or above the lower bound is the only
            // one needed: later points either overshoot or sort later
            // within both layouts, whose point positions are fixed.
            let coefficient = low.max(decade).div_ceil(stride);
            let point = coefficient * stride;
            stride /= 10;
            if point >= decade * 10 {
                continue;
            }
            if point != low && compare(&format!("{point}e{scale}"))? != Ordering::Equal {
                continue;
            }
            let decimal = scientific + 1 - digits as i32;
            let text = coefficient.to_string();
            let limit = best.as_ref().map_or(MAX_DIGITS as usize + 1, String::len);
            let mut consider = |candidate: String| {
                if best.as_ref().is_none_or(|current| {
                    (candidate.len(), candidate.as_bytes()) < (current.len(), current.as_bytes())
                }) {
                    best = Some(candidate);
                }
            };
            // Count the point and at least one digit on each side.
            let plain_len = (scientific + 1).max(1) + 1 + (-decimal).max(1);
            if plain_len as usize <= limit {
                consider(fixed_spelling(&text, decimal)?);
            }
            if scientific != 0 {
                let fraction = if text.len() == 1 { "0" } else { &text[1..] };
                consider(format!("{}.{fraction}e{scientific}", &text[..1]));
            }
        }
    }
    best.map(|spelling| with_sign(spelling, negative))
}

fn fixed_spelling(digits: &str, decimal_exponent: i32) -> Option<String> {
    if decimal_exponent >= 0 {
        let mut spelling = digits.to_owned();
        spelling.extend(std::iter::repeat_n(
            '0',
            usize::try_from(decimal_exponent).ok()?,
        ));
        spelling.push_str(".0");
        return Some(spelling);
    }
    let point = i32::try_from(digits.len())
        .ok()?
        .checked_add(decimal_exponent)?;
    if point > 0 {
        let point = usize::try_from(point).ok()?;
        return Some(format!("{}.{}", digits.get(..point)?, digits.get(point..)?));
    }
    let mut spelling = "0.".to_owned();
    spelling.extend(std::iter::repeat_n(
        '0',
        usize::try_from(point.checked_neg()?).ok()?,
    ));
    spelling.push_str(digits);
    Some(spelling)
}

fn with_sign(spelling: String, negative: bool) -> String {
    if negative {
        format!("-{spelling}")
    } else {
        spelling
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FloatType, canonical_f32, canonical_f64, float_value_spelling, parse_float_literal,
    };

    #[test]
    fn canonical_float_spelling_uses_the_shortest_grammar_form() {
        for spelling in [
            b"0.0_f32".as_slice(),
            b"-0.0_f64",
            b"1.5_f32",
            b"10.0_f64",
            b"1.0e2_f64",
            b"0.0001_f64",
            b"1.0e-5_f64",
            b"6.022e23_f64",
            b"1.2345e10_f64",
        ] {
            assert!(
                parse_float_literal(spelling).is_ok(),
                "{}",
                String::from_utf8_lossy(spelling)
            );
        }
        for spelling in [
            b"0.00_f32".as_slice(),
            b"-0.0e2_f64",
            b"1.50_f32",
            b"100.0_f64",
            b"0.00001_f64",
            b"6.0220e23_f64",
            b"1.0e999_f64",
            b"12.345e9_f64",
            b"0.5e3_f64",
        ] {
            assert!(
                parse_float_literal(spelling).is_err(),
                "{}",
                String::from_utf8_lossy(spelling)
            );
        }
    }

    #[test]
    fn least_spelling_respects_midpoints_and_decimal_decades() {
        for (first, later) in [
            // Spacing 16, odd significand. The first tenth above the
            // lower midpoint needs 19 digits. The sign is a shared prefix.
            ("-100000000000000008.1_f64", "-100000000000000016.0_f64"),
            // Spacing 2, even significand. The lower midpoint is included.
            ("10000000000000003.0_f64", "10000000000000004.0_f64"),
            // Spacing 8, even significand. The upper midpoint 100000020
            // permits an exponent spelling that wins the byte tie.
            ("1.0000002e8_f32", "100000012.0_f32"),
            // The second subnormal spans 1.5 to 2.5 units of 2^-1074.
            // Its first two-digit coefficient lies in the earlier decade,
            // but the next decade starts with a smaller ASCII digit.
            ("1.0e-323_f64", "7.5e-324_f64"),
        ] {
            assert!(parse_float_literal(first.as_bytes()).is_ok(), "{first}");
            assert_eq!(
                parse_float_literal(later.as_bytes())
                    .unwrap_err()
                    .as_deref(),
                Some(first),
                "{later}"
            );
        }
    }

    #[test]
    fn lexicographic_ties_are_not_delegated_to_the_host_formatter() {
        assert_eq!(canonical_f32(f32::MAX).as_deref(), Some("3.4028234e38"));
        assert_eq!(
            canonical_f32(f32::MIN_POSITIVE).as_deref(),
            Some("1.1754943e-38")
        );
        assert_eq!(canonical_f32(f32::from_bits(1)).as_deref(), Some("1.0e-45"));
        assert_eq!(
            canonical_f64(f64::MAX).as_deref(),
            Some("1.7976931348623157e308")
        );
        assert_eq!(
            canonical_f64(f64::MIN_POSITIVE).as_deref(),
            Some("2.2250738585072012e-308")
        );
        assert_eq!(
            canonical_f64(f64::from_bits(1)).as_deref(),
            Some("2.5e-324")
        );
    }

    /// [FORM-5] a finite value renders as the one literal the lexer admits
    /// for it, which a diagnostic once rendered as its bit pattern; a value no
    /// literal denotes renders as the operation producing it [OP-17].
    #[test]
    fn a_float_value_renders_as_its_canonical_source_spelling() {
        for (ty, bits, spelling) in [
            (FloatType::F64, 1.0_f64.to_bits(), "1.0_f64"),
            (FloatType::F64, (-0.0_f64).to_bits(), "-0.0_f64"),
            (FloatType::F64, 6.022e23_f64.to_bits(), "6.022e23_f64"),
            (FloatType::F32, u64::from(1.5_f32.to_bits()), "1.5_f32"),
            (FloatType::F32, u64::from(0.1_f32.to_bits()), "0.1_f32"),
            (FloatType::F64, f64::INFINITY.to_bits(), "finf::<f64>()"),
            (
                FloatType::F32,
                u64::from(f32::NEG_INFINITY.to_bits()),
                "fneg(finf::<f32>())",
            ),
            (FloatType::F64, 0x7ff8_0000_0000_0000, "fnan::<f64>()"),
            (FloatType::F64, 0xfff8_0000_0000_0001, "fnan::<f64>()"),
        ] {
            assert_eq!(float_value_spelling(ty, bits), spelling);
            if spelling.ends_with("_f64") || spelling.ends_with("_f32") {
                assert!(
                    parse_float_literal(spelling.as_bytes()).is_ok(),
                    "{spelling} must be the admitted literal"
                );
            }
        }
    }
}
