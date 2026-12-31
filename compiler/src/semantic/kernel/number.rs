//! The integers of relations [REL-1] and of the derivation [DER-1]: exact
//! over every magnitude, an `i128` while the value fits and the limbs of
//! [`Exact`] once it does not, so no relation and no problem stops on the
//! size of a number.

mod exact;

use std::cmp::Ordering;
use std::fmt;

use exact::Exact;

/// One exact integer. A value that fits `i128` is always `Small`, so the
/// derived equality and hash agree with the value.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Num {
    Small(i128),
    Big(Exact),
}

impl Default for Num {
    fn default() -> Self {
        Self::Small(0)
    }
}

impl From<i128> for Num {
    fn from(value: i128) -> Self {
        Self::Small(value)
    }
}

impl From<Exact> for Num {
    fn from(value: Exact) -> Self {
        value.narrowed().map_or(Self::Big(value), Self::Small)
    }
}

impl Num {
    pub(crate) const ZERO: Self = Self::Small(0);
    pub(crate) const ONE: Self = Self::Small(1);

    /// The value as an `i128`, or `None` where it lies outside.
    pub(crate) const fn small(&self) -> Option<i128> {
        match self {
            Self::Small(value) => Some(*value),
            Self::Big(_) => None,
        }
    }

    fn exact(&self) -> Exact {
        match self {
            Self::Small(value) => Exact::from(*value),
            Self::Big(value) => value.clone(),
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    pub(crate) fn is_negative(&self) -> bool {
        match self {
            Self::Small(value) => *value < 0,
            Self::Big(value) => value.is_negative(),
        }
    }

    pub(crate) fn is_positive(&self) -> bool {
        !self.is_zero() && !self.is_negative()
    }

    pub(crate) fn is_one_or_minus_one(&self) -> bool {
        matches!(self, Self::Small(1 | -1))
    }

    pub(crate) fn neg(&self) -> Self {
        match self {
            Self::Small(value) => value
                .checked_neg()
                .map_or_else(|| Self::from(Exact::from(*value).neg()), Self::Small),
            Self::Big(value) => Self::from(value.neg()),
        }
    }

    pub(crate) fn abs(&self) -> Self {
        if self.is_negative() {
            self.neg()
        } else {
            self.clone()
        }
    }

    pub(crate) fn plus(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(sum) = left.checked_add(*right)
        {
            return Self::Small(sum);
        }
        Self::from(self.exact().plus(&other.exact()))
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(difference) = left.checked_sub(*right)
        {
            return Self::Small(difference);
        }
        Self::from(self.exact().minus(&other.exact()))
    }

    pub(crate) fn times(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other)
            && let Some(product) = left.checked_mul(*right)
        {
            return Self::Small(product);
        }
        Self::from(self.exact().times(&other.exact()))
    }

    /// The greatest common divisor of the two magnitudes, nonnegative; that
    /// of zero and zero is zero.
    pub(crate) fn gcd(&self, other: &Self) -> Self {
        if let (Self::Small(left), Self::Small(right)) = (self, other) {
            let (mut left, mut right) = (left.unsigned_abs(), right.unsigned_abs());
            while right != 0 {
                (left, right) = (right, left % right);
            }
            if let Ok(divisor) = i128::try_from(left) {
                return Self::Small(divisor);
            }
        }
        Self::from(self.exact().gcd(&other.exact()))
    }

    /// `self / divisor` where `divisor` divides `self`.
    pub(crate) fn div_exact(&self, divisor: &Self) -> Option<Self> {
        if let (Self::Small(left), Self::Small(right)) = (self, divisor)
            && *right != 0
            && let Some(remainder) = left.checked_rem(*right)
        {
            return (remainder == 0).then(|| Self::Small(left / right));
        }
        self.exact().div_exact(&divisor.exact()).map(Self::from)
    }

    /// The greatest integer at most `self / divisor`, for a nonzero divisor.
    pub(crate) fn div_floor(&self, divisor: &Self) -> Option<Self> {
        if divisor.is_zero() {
            return None;
        }
        if let (Self::Small(left), Self::Small(right)) = (self, divisor)
            && let (Some(quotient), Some(remainder)) =
                (left.checked_div(*right), left.checked_rem(*right))
        {
            return Some(Self::Small(
                if remainder != 0 && ((remainder < 0) != (*right < 0)) {
                    quotient - 1
                } else {
                    quotient
                },
            ));
        }
        // floor(a / d) = -ceil(-a / d) for d > 0, and floor((-a) / (-d)).
        let (dividend, divisor) = if divisor.is_negative() {
            (self.neg(), divisor.neg())
        } else {
            (self.clone(), divisor.clone())
        };
        dividend
            .neg()
            .exact()
            .div_ceil(&divisor.exact())
            .map(|ceiling| Self::from(ceiling.neg()))
    }

    /// The least integer at least `self / divisor`, for a nonzero divisor.
    pub(crate) fn div_ceil(&self, divisor: &Self) -> Option<Self> {
        self.neg().div_floor(divisor).map(|floor| floor.neg())
    }
}

impl Ord for Num {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(left), Self::Small(right)) => left.cmp(right),
            _ => self.exact().cmp(&other.exact()),
        }
    }
}

/// The value in decimal.
impl fmt::Display for Num {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Small(value) => write!(out, "{value}"),
            Self::Big(value) => write!(out, "{value}"),
        }
    }
}

impl PartialOrd for Num {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(test)]
mod tests {
    use super::Num;

    fn big(power: u32) -> Num {
        let mut value = Num::ONE;
        for _ in 0..power {
            value = value.times(&Num::from(2_i128));
        }
        value
    }

    #[test]
    fn arithmetic_past_i128_stays_exact_and_comes_back_small() {
        let huge = big(130);
        assert!(matches!(huge, Num::Big(_)));
        let back = huge.minus(&big(130)).plus(&Num::from(7_i128));
        assert_eq!(back, Num::Small(7));
        assert_eq!(big(130).div_exact(&big(129)), Some(Num::from(2_i128)));
        assert_eq!(Num::from(i128::MIN).neg(), big(127));
        assert!(big(127) > Num::from(i128::MAX));
        assert!(big(127).neg().minus(&Num::ONE) < Num::from(i128::MIN));
    }

    #[test]
    fn floor_and_ceiling_round_toward_the_two_infinities() {
        let cases = [
            (7, 2, 3, 4),
            (-7, 2, -4, -3),
            (7, -2, -4, -3),
            (-7, -2, 3, 4),
            (6, 3, 2, 2),
        ];
        for (dividend, divisor, floor, ceiling) in cases {
            let (dividend, divisor) = (Num::from(dividend), Num::from(divisor));
            assert_eq!(dividend.div_floor(&divisor), Some(Num::from(floor)));
            assert_eq!(dividend.div_ceil(&divisor), Some(Num::from(ceiling)));
        }
        let huge = big(130).plus(&Num::ONE);
        assert_eq!(huge.div_floor(&big(129)), Some(Num::from(2_i128)));
        assert_eq!(huge.neg().div_floor(&big(129)), Some(Num::from(-3_i128)));
        assert_eq!(huge.div_ceil(&big(129).neg()), Some(Num::from(-2_i128)));
        assert_eq!(
            Num::from(i128::MIN).div_floor(&Num::from(-1_i128)),
            Some(big(127))
        );
    }

    #[test]
    fn a_number_past_i128_is_written_in_decimal() {
        assert_eq!(
            big(130).to_string(),
            "1361129467683753853853498429727072845824"
        );
        assert_eq!(
            big(130).neg().to_string(),
            "-1361129467683753853853498429727072845824"
        );
        let mut power = Num::from(1_i128);
        for _ in 0..40 {
            power = power.times(&Num::from(10_i128));
        }
        assert_eq!(power.to_string(), format!("1{}", "0".repeat(40)));
        assert_eq!(Num::from(-7_i128).to_string(), "-7");
    }

    #[test]
    fn the_divisor_of_i128_minimum_and_zero_is_exact() {
        assert_eq!(Num::from(i128::MIN).gcd(&Num::ZERO), big(127));
        assert_eq!(
            Num::from(12_i128).gcd(&Num::from(-18_i128)),
            Num::from(6_i128)
        );
    }
}
