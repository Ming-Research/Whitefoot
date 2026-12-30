//! Integers of any magnitude, the large form of a [`super::Num`].
//!
//! A relation's sides denote mathematical integers, so folding constants and
//! scaling terms loses nothing: an intermediate value or a final coefficient
//! may pass `i128`, as in `2^64 * 2^64 * x <= y`.
//!
//! The limb arithmetic is taken from PR 477's range-term normalization, with
//! division and the greatest common divisor added.

use std::cmp::Ordering;
use std::fmt;

/// A signed integer of any magnitude: little-endian 64-bit limbs with no
/// high zero limb, so zero has no limbs and is never negative.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct Exact {
    negative: bool,
    limbs: Vec<u64>,
}

impl From<i128> for Exact {
    fn from(value: i128) -> Self {
        let magnitude = value.unsigned_abs();
        Self::signed(
            value < 0,
            trimmed(vec![magnitude as u64, (magnitude >> 64) as u64]),
        )
    }
}

impl Exact {
    fn signed(negative: bool, limbs: Vec<u64>) -> Self {
        Self {
            negative: negative && !limbs.is_empty(),
            limbs,
        }
    }

    pub(crate) fn one() -> Self {
        Self::from(1_i128)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub(crate) fn is_negative(&self) -> bool {
        self.negative
    }

    pub(crate) fn neg(&self) -> Self {
        Self::signed(!self.negative, self.limbs.clone())
    }

    pub(crate) fn plus(&self, other: &Self) -> Self {
        if self.negative == other.negative {
            return Self::signed(self.negative, magnitude_sum(&self.limbs, &other.limbs));
        }
        match magnitude_order(&self.limbs, &other.limbs) {
            Ordering::Equal => Self::default(),
            Ordering::Greater => Self::signed(
                self.negative,
                magnitude_difference(&self.limbs, &other.limbs),
            ),
            Ordering::Less => Self::signed(
                other.negative,
                magnitude_difference(&other.limbs, &self.limbs),
            ),
        }
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        self.plus(&other.neg())
    }

    pub(crate) fn times(&self, other: &Self) -> Self {
        Self::signed(
            self.negative != other.negative,
            magnitude_product(&self.limbs, &other.limbs),
        )
    }

    /// The greatest common divisor of the two magnitudes, nonnegative; the
    /// divisor of zero and zero is zero.
    pub(crate) fn gcd(&self, other: &Self) -> Self {
        let mut left = self.limbs.clone();
        let mut right = other.limbs.clone();
        while !right.is_empty() {
            let (_, remainder) = magnitude_division(&left, &right);
            left = right;
            right = remainder;
        }
        Self::signed(false, left)
    }

    /// `self / divisor` where `divisor` divides `self`, or `None` where it
    /// does not or is zero.
    pub(crate) fn div_exact(&self, divisor: &Self) -> Option<Self> {
        if divisor.is_zero() {
            return None;
        }
        let (quotient, remainder) = magnitude_division(&self.limbs, &divisor.limbs);
        remainder
            .is_empty()
            .then(|| Self::signed(self.negative != divisor.negative, quotient))
    }

    /// The least integer at least `self / divisor`, for a positive divisor.
    pub(crate) fn div_ceil(&self, divisor: &Self) -> Option<Self> {
        if divisor.is_zero() || divisor.negative {
            return None;
        }
        let (quotient, remainder) = magnitude_division(&self.limbs, &divisor.limbs);
        let quotient = Self::signed(self.negative, quotient);
        Some(if !self.negative && !remainder.is_empty() {
            quotient.plus(&Self::one())
        } else {
            quotient
        })
    }

    /// The value as an `i128`, or `None` where it lies outside.
    pub(crate) fn narrowed(&self) -> Option<i128> {
        let magnitude = match self.limbs.as_slice() {
            [] => 0,
            [low] => u128::from(*low),
            [low, high] => u128::from(*low) | (u128::from(*high) << 64),
            _ => return None,
        };
        if self.negative {
            0_i128.checked_sub_unsigned(magnitude)
        } else {
            i128::try_from(magnitude).ok()
        }
    }
}

impl Ord for Exact {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.negative, other.negative) {
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
            (false, false) => magnitude_order(&self.limbs, &other.limbs),
            (true, true) => magnitude_order(&other.limbs, &self.limbs),
        }
    }
}

/// The value in decimal.
impl fmt::Display for Exact {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        const DIGITS: u128 = 10_u128.pow(19);
        let mut limbs = self.limbs.clone();
        let mut groups = Vec::new();
        while !limbs.is_empty() {
            let mut remainder = 0_u128;
            for limb in limbs.iter_mut().rev() {
                let value = (remainder << 64) | u128::from(*limb);
                *limb = (value / DIGITS) as u64;
                remainder = value % DIGITS;
            }
            groups.push(remainder);
            limbs = trimmed(limbs);
        }
        if self.negative {
            out.write_str("-")?;
        }
        write!(out, "{}", groups.pop().unwrap_or(0))?;
        for group in groups.iter().rev() {
            write!(out, "{group:019}")?;
        }
        Ok(())
    }
}

impl PartialOrd for Exact {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn trimmed(mut limbs: Vec<u64>) -> Vec<u64> {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    limbs
}

fn limb(limbs: &[u64], position: usize) -> u64 {
    limbs.get(position).copied().unwrap_or(0)
}

fn magnitude_order(left: &[u64], right: &[u64]) -> Ordering {
    match left.len().cmp(&right.len()) {
        Ordering::Equal => left.iter().rev().cmp(right.iter().rev()),
        unequal => unequal,
    }
}

fn magnitude_sum(left: &[u64], right: &[u64]) -> Vec<u64> {
    let mut limbs = Vec::with_capacity(left.len().max(right.len()) + 1);
    let mut carry = 0_u128;
    for position in 0..left.len().max(right.len()) {
        let sum = u128::from(limb(left, position)) + u128::from(limb(right, position)) + carry;
        limbs.push(sum as u64);
        carry = sum >> 64;
    }
    limbs.push(carry as u64);
    trimmed(limbs)
}

/// `larger - smaller`, where `larger` is at least `smaller` in magnitude.
fn magnitude_difference(larger: &[u64], smaller: &[u64]) -> Vec<u64> {
    let mut limbs = Vec::with_capacity(larger.len());
    let mut borrow = false;
    for (position, &high) in larger.iter().enumerate() {
        let (difference, under) = high.overflowing_sub(limb(smaller, position));
        let (difference, under_borrow) = difference.overflowing_sub(u64::from(borrow));
        limbs.push(difference);
        borrow = under || under_borrow;
    }
    trimmed(limbs)
}

fn magnitude_product(left: &[u64], right: &[u64]) -> Vec<u64> {
    let mut limbs = vec![0_u64; left.len() + right.len()];
    for (at, &factor) in left.iter().enumerate() {
        let mut carry = 0_u128;
        for (offset, &other) in right.iter().enumerate() {
            // At most (2^64 - 1)^2 + 2 * (2^64 - 1) = 2^128 - 1: no overflow.
            let product =
                u128::from(factor) * u128::from(other) + u128::from(limbs[at + offset]) + carry;
            limbs[at + offset] = product as u64;
            carry = product >> 64;
        }
        limbs[at + right.len()] = carry as u64;
    }
    trimmed(limbs)
}

/// Quotient and remainder of two magnitudes by binary long division; the
/// divisor is nonzero.
fn magnitude_division(dividend: &[u64], divisor: &[u64]) -> (Vec<u64>, Vec<u64>) {
    if magnitude_order(dividend, divisor) == Ordering::Less {
        return (Vec::new(), dividend.to_vec());
    }
    let bits = dividend.len() * 64;
    let mut quotient = vec![0_u64; dividend.len()];
    let mut remainder: Vec<u64> = Vec::new();
    for bit in (0..bits).rev() {
        remainder = shifted_left_one(&remainder, (dividend[bit / 64] >> (bit % 64)) & 1);
        if magnitude_order(&remainder, divisor) != Ordering::Less {
            remainder = magnitude_difference(&remainder, divisor);
            quotient[bit / 64] |= 1 << (bit % 64);
        }
    }
    (trimmed(quotient), remainder)
}

fn shifted_left_one(limbs: &[u64], low_bit: u64) -> Vec<u64> {
    let mut shifted = Vec::with_capacity(limbs.len() + 1);
    let mut carry = low_bit;
    for &limb in limbs {
        shifted.push((limb << 1) | carry);
        carry = limb >> 63;
    }
    shifted.push(carry);
    trimmed(shifted)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAX_U64: i128 = u64::MAX as i128;

    const SAMPLES: [i128; 12] = [
        0,
        1,
        -1,
        2,
        -6,
        MAX_U64,
        -MAX_U64,
        i128::MAX,
        i128::MIN,
        i128::MIN + 1,
        1 << 64,
        -(1 << 64),
    ];

    #[test]
    fn exact_arithmetic_matches_i128_where_both_are_defined() {
        for left in SAMPLES {
            assert_eq!(Exact::from(left).narrowed(), Some(left));
            for right in SAMPLES {
                let (a, b) = (Exact::from(left), Exact::from(right));
                assert_eq!(
                    a.plus(&b).narrowed(),
                    left.checked_add(right),
                    "{left} + {right}"
                );
                assert_eq!(
                    a.times(&b).narrowed(),
                    left.checked_mul(right),
                    "{left} * {right}"
                );
                assert_eq!(a.cmp(&b), left.cmp(&right), "{left} cmp {right}");
                if right != 0 {
                    let expected = left
                        .checked_rem(right)
                        .filter(|remainder| *remainder == 0)
                        .and_then(|_| left.checked_div(right));
                    if left != i128::MIN || right != -1 {
                        assert_eq!(a.div_exact(&b).and_then(|q| q.narrowed()), expected);
                    }
                }
                if right > 0 {
                    let floor = left.div_euclid(right);
                    let ceil = if left.rem_euclid(right) == 0 {
                        floor
                    } else {
                        floor + 1
                    };
                    assert_eq!(
                        a.div_ceil(&b).and_then(|q| q.narrowed()),
                        Some(ceil),
                        "ceil({left} / {right})"
                    );
                }
            }
        }
    }

    #[test]
    fn the_divisor_of_two_magnitudes_ignores_sign_and_passes_i128() {
        let gcd = |left: i128, right: i128| Exact::from(left).gcd(&Exact::from(right)).narrowed();
        assert_eq!(gcd(12, -18), Some(6));
        assert_eq!(gcd(0, -7), Some(7));
        assert_eq!(gcd(0, 0), Some(0));
        assert_eq!(gcd(i128::MIN, 1 << 100), Some(1 << 100));
        // 2^127 * 3 and 2^127 * 5 pass i128; their divisor 2^127 does too.
        let big = Exact::from(1_i128 << 126).times(&Exact::from(2_i128));
        let left = big.times(&Exact::from(3_i128));
        let right = big.times(&Exact::from(5_i128));
        let divisor = left.gcd(&right);
        assert_eq!(divisor, big);
        assert_eq!(left.div_exact(&divisor).and_then(|q| q.narrowed()), Some(3));
    }

    #[test]
    fn a_side_whose_product_passes_i128_keeps_its_exact_value() {
        // (2^64 - 1) * ((2^64 - 1) * 1) - (2^64 - 1) * (2^63 * 1) is
        // (2^64 - 1) * (2^63 - 1), though its first product passes i128.
        let max = Exact::from(MAX_U64);
        let side = max
            .times(&max.times(&Exact::one()))
            .minus(&max.times(&Exact::from(1_i128 << 63).times(&Exact::one())));
        assert_eq!(max.times(&max).narrowed(), None);
        assert_eq!(side.narrowed(), Some(MAX_U64 * ((1 << 63) - 1)));
    }
}
