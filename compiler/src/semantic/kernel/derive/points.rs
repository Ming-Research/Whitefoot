//! Integer points at which every literal a decision holds is true, kept to
//! answer without the theory step that literals are consistent with them.
//!
//! The theory step finds only sets contradictory that no integer point with
//! equal reads at equal subscripts makes true [DER-1]. So where one of these
//! points makes a further literal true, the step would not find it
//! contradictory with those held, and need not be asked. A point answers
//! nothing else: a literal false at every one of them is asked of the step.
//! An equality is asked of it too where a point gives two opposite domain
//! atoms of one row the same operands.
//!
//! A literal false at a point is first made true by a move of one atom. Where
//! that serves at none, a point is read off the elimination that left the set
//! consistent: each atom eliminated takes an integer between its bounds, the
//! last one first, as near as they allow to its value at a point of the set
//! before. An elimination reads no value an expression is kept from and no
//! two reads at one subscript, so such a literal is then made true by a move
//! as well. Either way a point is kept only where every literal is true at it.

use std::collections::BTreeMap;

use super::super::number::Num;
use super::literal::{AtomId, Lin, Literal, Rel};
use super::theory::AtomKind;

/// How many points a branch keeps.
pub(super) const KEPT: usize = 8;

/// The atoms an elimination took out, in order, each with the inequalities
/// that named it then.
pub(super) type Trail = Vec<(AtomId, Vec<Lin>)>;

/// The value of each atom, 0 where none is given.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Point(Vec<Num>);

impl Point {
    pub(super) fn value(&self, lin: &Lin) -> Num {
        let mut sum = lin.constant.clone();
        for (atom, coefficient) in &lin.terms {
            if let Some(value) = self.0.get(*atom as usize)
                && !value.is_zero()
            {
                sum = sum.plus(&coefficient.times(value));
            }
        }
        sum
    }

    /// Whether `literal` is true at the point; `None` for a domain atom,
    /// which no integer decides.
    pub(super) fn holds(&self, literal: &Literal) -> Option<bool> {
        let value = self.value(&literal.lin);
        Some(match &literal.rel {
            Rel::Le => !value.is_positive(),
            Rel::Eq => value.is_zero(),
            Rel::Ne => !value.is_zero(),
            Rel::Excluded(set) => set.binary_search(&value).is_err(),
            Rel::Included(set) => set.binary_search(&value).is_ok(),
            Rel::Domain { .. } => return None,
        })
    }

    /// Whether every one of `literals` is true at the point, none of them a
    /// domain atom.
    pub(super) fn holds_all(&self, literals: &[Literal]) -> bool {
        literals
            .iter()
            .all(|literal| self.holds(literal) == Some(true))
    }

    pub(super) fn at(&self, atom: AtomId) -> Num {
        self.0.get(atom as usize).cloned().unwrap_or_default()
    }

    pub(super) fn set(&mut self, atom: AtomId, value: Num) {
        let atom = atom as usize;
        if self.0.len() <= atom {
            self.0.resize(atom + 1, Num::ZERO);
        }
        self.0[atom] = value;
    }

    /// Gives each atom of `trail` an integer within its bounds, the last
    /// eliminated first; whether each had one.
    pub(super) fn follow(&mut self, trail: &Trail) -> bool {
        for (atom, bounds) in trail.iter().rev() {
            let old = self.at(*atom);
            let (mut least, mut greatest): (Option<Num>, Option<Num>) = (None, None);
            for bound in bounds {
                let weight = bound.coefficient(*atom);
                let rest = self.value(bound).minus(&weight.times(&old));
                if weight.is_positive() {
                    let end = rest.neg().div_floor(&weight);
                    if end
                        .as_ref()
                        .is_some_and(|end| greatest.as_ref().is_none_or(|known| end < known))
                    {
                        greatest = end;
                    }
                } else {
                    let end = rest.div_ceil(&weight.neg());
                    if end
                        .as_ref()
                        .is_some_and(|end| least.as_ref().is_none_or(|known| known < end))
                    {
                        least = end;
                    }
                }
            }
            if let (Some(least), Some(greatest)) = (&least, &greatest)
                && greatest < least
            {
                return false;
            }
            let value = match (least, greatest) {
                (Some(least), _) if old < least => least,
                (_, Some(greatest)) if greatest < old => greatest,
                _ => continue,
            };
            self.set(*atom, value);
        }
        true
    }

    /// Two reads of one version at equal subscripts that differ in value.
    pub(super) fn clash(&self, atoms: &[AtomKind]) -> Option<(AtomId, AtomId)> {
        let mut seen: BTreeMap<(u32, Vec<Num>), AtomId> = BTreeMap::new();
        (0..).zip(atoms).find_map(|(read, kind)| {
            let AtomKind::Read { base, subscripts } = kind else {
                return None;
            };
            let at = subscripts
                .iter()
                .map(|subscript| self.value(subscript))
                .collect();
            let first = *seen.entry((*base, at)).or_insert(read);
            (self.at(first) != self.at(read)).then_some((first, read))
        })
    }
}
