//! The literals of a problem [DER-1]: each comparison written over the
//! integers as a bound `e <= 0`, an equality `e == 0` or a disequality
//! `e != 0`, an exclusion of an expression from a finite set, its opposite,
//! and a domain atom with its polarity.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::super::number::Num;

/// One atom of a problem: a value, a join's selector, or a name the
/// equality solving introduces.
pub(crate) type AtomId = u32;

/// An affine integer expression over atoms: terms sorted by atom, none with
/// a zero coefficient.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Lin {
    pub(crate) terms: Vec<(AtomId, Num)>,
    pub(crate) constant: Num,
}

impl Lin {
    pub(crate) fn constant(value: Num) -> Self {
        Self {
            terms: Vec::new(),
            constant: value,
        }
    }

    pub(crate) fn atom(atom: AtomId) -> Self {
        Self {
            terms: vec![(atom, Num::ONE)],
            constant: Num::ZERO,
        }
    }

    /// `sum coefficient * atom + constant`, merged and sorted.
    pub(crate) fn of(terms: impl IntoIterator<Item = (AtomId, Num)>, constant: Num) -> Self {
        let mut merged: BTreeMap<AtomId, Num> = BTreeMap::new();
        for (atom, coefficient) in terms {
            let entry = merged.entry(atom).or_default();
            *entry = entry.plus(&coefficient);
        }
        Self {
            terms: merged
                .into_iter()
                .filter(|(_, value)| !value.is_zero())
                .collect(),
            constant,
        }
    }

    pub(crate) fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    pub(crate) fn coefficient(&self, atom: AtomId) -> Num {
        self.terms
            .binary_search_by_key(&atom, |(candidate, _)| *candidate)
            .map_or(Num::ZERO, |position| self.terms[position].1.clone())
    }

    pub(crate) fn scaled(&self, factor: &Num) -> Self {
        if factor.is_zero() {
            return Self::default();
        }
        Self {
            terms: self
                .terms
                .iter()
                .map(|(atom, coefficient)| (*atom, coefficient.times(factor)))
                .collect(),
            constant: self.constant.times(factor),
        }
    }

    pub(crate) fn plus(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut left, mut right) = (0, 0);
        while left < self.terms.len() || right < other.terms.len() {
            let take_left = right == other.terms.len()
                || (left < self.terms.len() && self.terms[left].0 < other.terms[right].0);
            let take_right = left == self.terms.len()
                || (right < other.terms.len() && other.terms[right].0 < self.terms[left].0);
            if take_left {
                terms.push(self.terms[left].clone());
                left += 1;
            } else if take_right {
                terms.push(other.terms[right].clone());
                right += 1;
            } else {
                let sum = self.terms[left].1.plus(&other.terms[right].1);
                if !sum.is_zero() {
                    terms.push((self.terms[left].0, sum));
                }
                left += 1;
                right += 1;
            }
        }
        Self {
            terms,
            constant: self.constant.plus(&other.constant),
        }
    }

    pub(crate) fn minus(&self, other: &Self) -> Self {
        self.plus(&other.scaled(&Num::from(-1_i128)))
    }

    pub(crate) fn plus_constant(&self, value: &Num) -> Self {
        let mut out = self.clone();
        out.constant = out.constant.plus(value);
        out
    }

    pub(crate) fn atoms(&self) -> impl Iterator<Item = AtomId> + '_ {
        self.terms.iter().map(|(atom, _)| *atom)
    }

    /// The greatest common divisor of the coefficients; zero for a constant.
    pub(crate) fn divisor(&self) -> Num {
        self.terms
            .iter()
            .fold(Num::ZERO, |divisor, (_, coefficient)| {
                divisor.gcd(coefficient)
            })
    }

    /// The expression or its negation, whichever has a positive first
    /// coefficient.
    pub(crate) fn up_to_sign(&self) -> Self {
        match self.terms.first() {
            Some((_, coefficient)) if coefficient.is_negative() => self.scaled(&Num::from(-1_i128)),
            _ => self.clone(),
        }
    }
}

/// What a literal states of its expression.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Rel {
    /// `e <= 0`.
    Le,
    /// `e == 0`.
    Eq,
    /// `e != 0`.
    Ne,
    /// `e` is none of the members, sorted and distinct.
    Excluded(Arc<[Num]>),
    /// `e` is one of the members, sorted and distinct.
    Included(Arc<[Num]>),
    /// A domain atom [REL-1] with its polarity; its expression is zero.
    Domain { atom: DomainOf, positive: bool },
}

/// The components of a domain atom: its row, at its types, by the row's
/// number in the problem, and the row's operands. Two atoms of one row are one
/// where their operands agree at every solution [DER-1]. The equality of two
/// values compared whole is an atom of a row of its own, [`WHOLE`], its two
/// operands in either order, and holds where they are one value [REL-1].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct DomainOf {
    pub(crate) row: u32,
    pub(crate) operands: Arc<[Lin]>,
}

/// The number of the row of whole equalities, which is no row of the
/// operation table.
const WHOLE: u32 = u32::MAX;

impl DomainOf {
    /// The two values of a whole equality; `None` for a row of the table.
    pub(super) fn compared(&self) -> Option<(&Lin, &Lin)> {
        match &self.operands[..] {
            [left, right] if self.row == WHOLE => Some((left, right)),
            _ => None,
        }
    }
}

/// One literal of a problem.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Literal {
    pub(crate) lin: Lin,
    pub(crate) rel: Rel,
}

fn members(values: impl IntoIterator<Item = Num>) -> Arc<[Num]> {
    let mut values = values.into_iter().collect::<Vec<_>>();
    values.sort_unstable();
    values.dedup();
    values.into()
}

impl Literal {
    /// `left <= right`.
    pub(crate) fn at_most(left: &Lin, right: &Lin) -> Self {
        Self {
            lin: left.minus(right),
            rel: Rel::Le,
        }
    }

    /// `left < right`, which over the integers is `left - right + 1 <= 0`.
    pub(crate) fn below(left: &Lin, right: &Lin) -> Self {
        Self {
            lin: left.minus(right).plus_constant(&Num::ONE),
            rel: Rel::Le,
        }
    }

    pub(crate) fn equal(left: &Lin, right: &Lin) -> Self {
        Self {
            lin: left.minus(right),
            rel: Rel::Eq,
        }
    }

    pub(crate) fn unequal(left: &Lin, right: &Lin) -> Self {
        Self {
            lin: left.minus(right),
            rel: Rel::Ne,
        }
    }

    pub(crate) fn excluded(value: Lin, set: impl IntoIterator<Item = Num>) -> Self {
        Self {
            lin: value,
            rel: Rel::Excluded(members(set)),
        }
    }

    /// A value that is one member is an equality, which the solutions take.
    pub(crate) fn included(value: Lin, set: impl IntoIterator<Item = Num>) -> Self {
        let set = members(set);
        if let [member] = &set[..] {
            return Self::equal(&value, &Lin::constant(member.clone()));
        }
        Self {
            lin: value,
            rel: Rel::Included(set),
        }
    }

    pub(crate) fn domain(row: u32, operands: impl Into<Arc<[Lin]>>, positive: bool) -> Self {
        Self {
            lin: Lin::default(),
            rel: Rel::Domain {
                atom: DomainOf {
                    row,
                    operands: operands.into(),
                },
                positive,
            },
        }
    }

    /// The equality of two values compared whole, or where not `equal` its
    /// negation [REL-1]; a constant literal where they are written as one.
    pub(crate) fn whole(left: Lin, right: Lin, equal: bool) -> Self {
        if left == right {
            let one = Lin::constant(Num::ONE);
            return if equal {
                Self::at_most(&Lin::default(), &one)
            } else {
                Self::at_most(&one, &Lin::default())
            };
        }
        let mut operands = [left, right];
        operands.sort_unstable();
        Self::domain(WHOLE, operands, equal)
    }

    /// The atoms of the expression, a domain atom's operands not among them.
    pub(crate) fn atoms(&self) -> impl Iterator<Item = AtomId> + '_ {
        self.lin.atoms()
    }

    /// Every atom the literal names, a domain atom's operands' among them:
    /// what makes a join's choice near [DER-1].
    pub(crate) fn names(&self) -> impl Iterator<Item = AtomId> + '_ {
        let operands = match &self.rel {
            Rel::Domain { atom, .. } => &atom.operands[..],
            _ => &[],
        };
        self.lin.atoms().chain(operands.iter().flat_map(Lin::atoms))
    }

    /// Writes an equality or a disequality over the one of its expression
    /// and its negation that has a positive first number, so that two that
    /// swap their sides are one literal [PRF-1].
    pub(crate) fn orient(&mut self) {
        let first = self
            .lin
            .terms
            .first()
            .map_or(&self.lin.constant, |(_, coefficient)| coefficient);
        if matches!(self.rel, Rel::Eq | Rel::Ne) && first.is_negative() {
            self.lin = self.lin.scaled(&Num::from(-1_i128));
        }
    }

    /// The one literal that holds wherever this does not: an equality's
    /// disequality and an exclusion's inclusion among them, which
    /// [`Self::negation`] gives by cases.
    pub(crate) fn complement(&self) -> Self {
        match &self.rel {
            Rel::Eq => Self {
                lin: self.lin.clone(),
                rel: Rel::Ne,
            },
            Rel::Excluded(set) => Self {
                lin: self.lin.clone(),
                rel: Rel::Included(set.clone()),
            },
            Rel::Le => Self {
                lin: self
                    .lin
                    .scaled(&Num::from(-1_i128))
                    .plus_constant(&Num::ONE),
                rel: Rel::Le,
            },
            Rel::Ne => Self {
                lin: self.lin.clone(),
                rel: Rel::Eq,
            },
            Rel::Included(set) => Self {
                lin: self.lin.clone(),
                rel: Rel::Excluded(set.clone()),
            },
            Rel::Domain { atom, positive } => {
                Self::domain(atom.row, atom.operands.clone(), !positive)
            }
        }
    }

    /// The negation, as alternatives one of which holds wherever this does
    /// not: `e <= 0` as `-e + 1 <= 0`, an equality as either strict side, a
    /// disequality as the equality, an exclusion as its members, an
    /// inclusion as the exclusion, a domain atom as the other polarity.
    pub(crate) fn negation(&self) -> Vec<Self> {
        let lin = &self.lin;
        match &self.rel {
            Rel::Eq => vec![
                Self {
                    lin: lin.plus_constant(&Num::ONE),
                    rel: Rel::Le,
                },
                Self {
                    lin: lin.scaled(&Num::from(-1_i128)).plus_constant(&Num::ONE),
                    rel: Rel::Le,
                },
            ],
            Rel::Excluded(set) => set
                .iter()
                .map(|member| Self {
                    lin: lin.plus_constant(&member.neg()),
                    rel: Rel::Eq,
                })
                .collect(),
            Rel::Le | Rel::Ne | Rel::Included(_) | Rel::Domain { .. } => vec![self.complement()],
        }
    }
}

/// An exclusion's gaps [DER-1]: for the sorted set `s0 < ... < sn`, `e < s0`,
/// `si < e < s(i+1)` for each adjacent pair with an integer between, and
/// `sn < e`; the empty set has the one unrestricted gap.
pub(crate) fn gaps(value: &Lin, set: &[Num]) -> Vec<Vec<Literal>> {
    let Some(first) = set.first() else {
        return vec![Vec::new()];
    };
    let constant = |member: &Num| Lin::constant(member.clone());
    let mut cases = vec![vec![Literal::below(value, &constant(first))]];
    for pair in set.windows(2) {
        if pair[0].plus(&Num::ONE) < pair[1] {
            cases.push(vec![
                Literal::below(&constant(&pair[0]), value),
                Literal::below(value, &constant(&pair[1])),
            ]);
        }
    }
    if let Some(last) = set.last() {
        cases.push(vec![Literal::below(&constant(last), value)]);
    }
    cases
}
