//! A relation as the literals of a problem [DER-1 step 2].
//!
//! A relation is a conjunction, a disjunction, an exclusive or, or a
//! literal, its negations pushed down to these. A conjunction is its
//! members. Every disjunction and every exclusive or stands in the
//! problem as one truth value of its own, one for each distinct combination
//! and its negation together, defined once by cases. So what a relation adds
//! to a problem grows with the relation and not with its ways to hold.

use super::super::super::number::Num;
use super::super::super::relation::{Atom, CompareOp, Relation};
use super::super::super::state::values::ValueId;
use super::super::super::state::{StateFailure, truth_tag};
use super::super::literal::{AtomId, Lin, Literal, Rel};
use super::super::search::Choice;
use super::{AtomKey, Former, range_of};

/// A combination a truth value of the problem stands for, over literals that
/// stand for its members.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Combination {
    /// Some member holds. A conjunction is the negation of one over its
    /// members' negations.
    Any(Vec<Literal>),
    /// Exactly one of the two truth values is `True`.
    Odd(AtomId, AtomId),
    /// A comparison or a domain atom that is a side of an exclusive or.
    Alone(Literal),
}

/// Whether `lin` is the number of the variant for `truth`.
pub(super) fn is(tag: &Lin, truth: bool) -> Literal {
    Literal::equal(tag, &Lin::constant(Num::from(i128::from(truth_tag(truth)))))
}

/// That two truth values hold the same variant, their numbers being equal,
/// or where not `same` that they do not, the numbers summing to 1.
pub(super) fn alike(left: &Lin, right: &Lin, same: bool) -> Literal {
    const { assert!(truth_tag(true) + truth_tag(false) == 1) };
    if same {
        Literal::equal(left, right)
    } else {
        Literal::equal(&left.plus(right), &Lin::constant(Num::ONE))
    }
}

/// A disequality's two sides, and any other literal itself.
pub(in super::super) fn ways_of(literal: &Literal) -> Vec<Vec<Literal>> {
    match literal.rel {
        Rel::Ne => literal
            .complement()
            .negation()
            .into_iter()
            .map(|side| vec![side])
            .collect(),
        _ => vec![vec![literal.clone()]],
    }
}

impl Former<'_, '_> {
    /// `ways`, several of them as the one way that the truth value of their
    /// disjunction is `True`: each is a member, and a conjunction the
    /// negation of the disjunction of its literals' negations.
    pub(crate) fn one_way(
        &mut self,
        ways: Vec<Vec<Literal>>,
    ) -> Result<Vec<Vec<Literal>>, StateFailure> {
        if ways.len() < 2 {
            return Ok(ways);
        }
        let mut members = Vec::with_capacity(ways.len());
        for way in ways {
            members.push(match way.as_slice() {
                [only] => only.clone(),
                _ => {
                    let failing = way
                        .iter()
                        .map(|literal| self.of_truth(literal.complement()))
                        .collect();
                    is(&Lin::atom(self.any(failing)?), false)
                }
            });
        }
        members.sort_unstable();
        members.dedup();
        Ok(vec![vec![is(&Lin::atom(self.any(members)?), true)]])
    }

    /// The literals whose conjunction is `relation`, or its negation where
    /// not `positive`: a disjunction's is that its truth value is `True`.
    pub(crate) fn literals(
        &mut self,
        relation: &Relation<ValueId>,
        positive: bool,
    ) -> Result<Vec<Literal>, StateFailure> {
        let (relation, positive) = signed(relation, positive);
        if is_all(relation, positive) {
            let mut members = Vec::new();
            return Ok(if self.members(relation, positive, true, &mut members)? {
                members
            } else {
                vec![constant(false)]
            });
        }
        Ok(vec![self.member(relation, positive)?])
    }

    /// Adds the literal of each member of a conjunction, or of a disjunction
    /// where not `all`, the members of a nested one of the same row in its
    /// place. `false` where a constant member, a domain atom over literals'
    /// values among them, decides the whole.
    pub(super) fn members(
        &mut self,
        relation: &Relation<ValueId>,
        positive: bool,
        all: bool,
        members: &mut Vec<Literal>,
    ) -> Result<bool, StateFailure> {
        let (relation, positive) = signed(relation, positive);
        match relation {
            Relation::True | Relation::False => {
                return Ok((matches!(relation, Relation::True) == positive) == all);
            }
            Relation::And(parts) | Relation::Or(parts)
                if (matches!(relation, Relation::And(_)) == positive) == all =>
            {
                for part in parts {
                    if !self.members(part, positive, all, members)? {
                        return Ok(false);
                    }
                }
            }
            _ => {
                if let Relation::Atom(Atom::Domain(atom)) = relation
                    && let Some(holds) = self.domain_value(atom)?
                {
                    return Ok((holds == positive) == all);
                }
                let member = self.member(relation, positive)?;
                if !members.contains(&member) {
                    members.push(member);
                }
            }
        }
        Ok(true)
    }

    /// The one literal that is `relation`, or its negation where not
    /// `positive`: a combination's is what its truth value holds.
    pub(crate) fn member(
        &mut self,
        relation: &Relation<ValueId>,
        positive: bool,
    ) -> Result<Literal, StateFailure> {
        let (relation, positive) = signed(relation, positive);
        Ok(match relation {
            Relation::True | Relation::False => {
                constant(matches!(relation, Relation::True) == positive)
            }
            // `signed` leaves no negation.
            Relation::Not(inner) => self.member(inner, !positive)?,
            Relation::Atom(Atom::Domain(atom)) => match self.domain_value(atom)? {
                Some(holds) => constant(holds == positive),
                None => self.domain(atom, positive)?,
            },
            Relation::Atom(Atom::Whole(atom)) => self.whole(atom, positive)?,
            Relation::Atom(Atom::Compare(atom)) => {
                let lin = self.sum(atom.terms(), atom.constant())?;
                let literal = match atom.op() {
                    CompareOp::Le => Literal::at_most(&lin, &Lin::default()),
                    CompareOp::Eq => Literal::equal(&lin.up_to_sign(), &Lin::default()),
                    CompareOp::Ne => Literal::unequal(&lin.up_to_sign(), &Lin::default()),
                };
                self.of_truth(if positive {
                    literal
                } else {
                    literal.complement()
                })
            }
            Relation::And(_) | Relation::Or(_) => {
                let any = is_any(relation, positive);
                let mut members = Vec::new();
                if !self.members(relation, positive, !any, &mut members)? {
                    return Ok(constant(any));
                }
                match members.as_slice() {
                    [] => constant(!any),
                    [only] => only.clone(),
                    _ => {
                        if !any {
                            members = members
                                .iter()
                                .map(|member| self.of_truth(member.complement()))
                                .collect();
                        }
                        is(&Lin::atom(self.any(members)?), any)
                    }
                }
            }
            Relation::Xor(sides) => {
                let (left, left_holds) = self.side(&sides[0])?;
                let (right, right_holds) = self.side(&sides[1])?;
                let whole = self.odd(left, right)?;
                is(&Lin::atom(whole), positive == (left_holds == right_holds))
            }
        })
    }

    /// The truth value a side of an exclusive or is, and which of its two
    /// variants the side states: a truth value's own tag, a combination's
    /// value, the exclusive or of two truth values it compares, or one that
    /// stands for another comparison.
    fn side(&mut self, relation: &Relation<ValueId>) -> Result<(AtomId, bool), StateFailure> {
        let literal = self.member(relation, true)?;
        if let Some(value) = self.truth_stated(&literal)? {
            return Ok(value);
        }
        let complement = self.of_truth(literal.complement());
        let (stated, holds) = if literal <= complement {
            (literal, true)
        } else {
            (complement, false)
        };
        let key = Combination::Alone(stated.clone());
        if let Some(atom) = self.combinations.get(&key) {
            return Ok((*atom, holds));
        }
        let atom = self.truth_value(key)?;
        let denied = self.of_truth(stated.complement());
        let this = Lin::atom(atom);
        self.defined_by(
            atom,
            vec![
                vec![is(&this, true), stated],
                vec![is(&this, false), denied],
            ],
        );
        Ok((atom, holds))
    }

    /// The truth value `literal` is about, and the variant it says that value
    /// holds: the one it compares with a variant, or the exclusive or of the
    /// two it compares with each other. `None` for any other literal.
    pub(super) fn truth_stated(
        &mut self,
        literal: &Literal,
    ) -> Result<Option<(AtomId, bool)>, StateFailure> {
        if let Some(tested) = self.tested(literal) {
            return Ok(Some(tested));
        }
        Ok(match self.paired(literal) {
            Some((left, right, same)) => Some((self.odd(left, right)?, !same)),
            None => None,
        })
    }

    /// The two truth values `literal` compares, and whether it says they hold
    /// the same variant, as [`alike`] does.
    fn paired(&self, literal: &Literal) -> Option<(AtomId, AtomId, bool)> {
        let [(left, one), (right, other)] = literal.lin.terms.as_slice() else {
            return None;
        };
        if literal.rel != Rel::Eq
            || !one.is_one_or_minus_one()
            || !self.is_truth(*left)
            || !self.is_truth(*right)
        {
            return None;
        }
        let constant = &literal.lin.constant;
        if one.plus(other) == Num::ZERO && *constant == Num::ZERO {
            Some((*left, *right, true))
        } else if one == other && *constant == one.neg() {
            Some((*left, *right, false))
        } else {
            None
        }
    }

    /// The truth value `literal` compares with one of its variants, and
    /// which.
    fn tested(&self, literal: &Literal) -> Option<(AtomId, bool)> {
        let [(atom, coefficient)] = literal.lin.terms.as_slice() else {
            return None;
        };
        if literal.rel != Rel::Eq || !coefficient.is_one_or_minus_one() || !self.is_truth(*atom) {
            return None;
        }
        let number = literal.lin.constant.times(coefficient).neg();
        [true, false]
            .into_iter()
            .find(|truth| number == Num::from(i128::from(truth_tag(*truth))))
            .map(|truth| (*atom, truth))
    }

    /// Whether the integers of `atom` are 0 and 1, the numbers of the two
    /// variants of a truth value.
    fn is_truth(&self, atom: AtomId) -> bool {
        match self.atom_keys.get(atom as usize) {
            Some((_, AtomKey::Combination(_))) => true,
            Some((_, AtomKey::Value(value))) => {
                range_of(self.state, *value) == Some((Num::ZERO, Num::ONE))
            }
            _ => false,
        }
    }

    /// `literal`, or where it says that a truth value is not one variant,
    /// that it is the other, and where it says that two are not alike or not
    /// different, the other of these.
    pub(super) fn of_truth(&self, literal: Literal) -> Literal {
        if literal.rel != Rel::Ne {
            return literal;
        }
        let equality = literal.complement();
        match self.tested(&equality) {
            Some((atom, truth)) => is(&Lin::atom(atom), !truth),
            None => match self.paired(&equality) {
                Some((left, right, same)) => alike(&Lin::atom(left), &Lin::atom(right), !same),
                None => literal,
            },
        }
    }

    fn truth_value(&mut self, combination: Combination) -> Result<AtomId, StateFailure> {
        let next = u32::try_from(self.combinations.len())
            .map_err(|_| StateFailure("too many combinations".to_owned()))?;
        let atom = self.atom_at(0, AtomKey::Combination(next))?;
        self.combinations.insert(combination, atom);
        Ok(atom)
    }

    /// Adds `cases` to the definition of the truth value `atom`.
    fn defined_by(&mut self, atom: AtomId, cases: Vec<Vec<Literal>>) {
        let index = self.problem.choices.len();
        self.problem.choices.push(Choice {
            alternatives: cases,
            join: None,
        });
        match self
            .problem
            .named
            .iter_mut()
            .find(|(named, _)| *named == atom)
        {
            Some((_, choices)) => choices.push(index),
            None => self.problem.named.push((atom, vec![index])),
        }
    }

    /// The truth value that is `True` where one of `members` holds.
    pub(super) fn any(&mut self, mut members: Vec<Literal>) -> Result<AtomId, StateFailure> {
        members.sort_unstable();
        let key = Combination::Any(members.clone());
        if let Some(atom) = self.combinations.get(&key) {
            return Ok(*atom);
        }
        let atom = self.truth_value(key)?;
        let this = Lin::atom(atom);
        let [cases, ways] = self.any_cases(&is(&this, true), &is(&this, false), &members);
        self.defined_by(atom, cases);
        self.defined_by(atom, ways);
        Ok(atom)
    }

    /// The two items of a truth value that `holds` where one of `members`
    /// does and `fails` where none does: its two cases, and its ways to
    /// hold. Where it holds, one of the members does, so that is no literal
    /// of its case but the other item.
    pub(super) fn any_cases(
        &self,
        holds: &Literal,
        fails: &Literal,
        members: &[Literal],
    ) -> [Vec<Vec<Literal>>; 2] {
        let mut none = vec![fails.clone()];
        none.extend(
            members
                .iter()
                .map(|member| self.of_truth(member.complement())),
        );
        let mut ways = vec![vec![fails.clone()]];
        ways.extend(members.iter().flat_map(ways_of));
        [vec![vec![holds.clone()], none], ways]
    }

    /// The truth value that is `True` where exactly one of `left` and
    /// `right` is.
    fn odd(&mut self, left: AtomId, right: AtomId) -> Result<AtomId, StateFailure> {
        let key = Combination::Odd(left, right);
        if let Some(atom) = self.combinations.get(&key) {
            return Ok(*atom);
        }
        let atom = self.truth_value(key)?;
        let sides = [Lin::atom(left), Lin::atom(right)];
        self.defined_by(atom, odd_cases(&Lin::atom(atom), &sides));
        self.parity([Lin::atom(atom), Lin::atom(left), Lin::atom(right)])?;
        Ok(atom)
    }

    /// The parity of an exclusive or [DER-1]: an even number of its two
    /// sides and itself is `True`, so an odd number of the three is
    /// `False`, whose number is 1, and the three sum to `2 m + 1` for an
    /// integer `m` of its own. It follows from the cases, and lets the
    /// theory step alone compare exclusive ors associated in different ways.
    /// It joins the definitions, which a judgment that opens none leaves out.
    pub(super) fn parity(&mut self, values: [Lin; 3]) -> Result<(), StateFailure> {
        const { assert!(truth_tag(true) == 0 && truth_tag(false) == 1) };
        let next = u32::try_from(self.parities.len())
            .map_err(|_| StateFailure("too many exclusive ors".to_owned()))?;
        let half = Lin::atom(self.atom_at(0, AtomKey::Parity(next))?);
        let sum = values
            .iter()
            .fold(Lin::default(), |sum, value| sum.plus(value));
        let odd = half.scaled(&Num::from(2_i128)).plus_constant(&Num::ONE);
        self.parities.push(Some(Literal::equal(&sum, &odd)));
        Ok(())
    }
}

/// The four cases of an exclusive or of `sides`.
pub(super) fn odd_cases(this: &Lin, [left, right]: &[Lin; 2]) -> Vec<Vec<Literal>> {
    [(true, false), (false, true), (true, true), (false, false)]
        .map(|(a, b)| vec![is(this, a != b), is(left, a), is(right, b)])
        .to_vec()
}

/// The relation under the negations `relation` starts with, and whether it
/// is that or its negation. A conjunction or a disjunction of one member is
/// that member.
fn signed(mut relation: &Relation<ValueId>, mut positive: bool) -> (&Relation<ValueId>, bool) {
    loop {
        match relation {
            Relation::Not(inner) => {
                relation = inner;
                positive = !positive;
            }
            Relation::And(parts) | Relation::Or(parts) => match parts.as_slice() {
                [only] => relation = only,
                _ => return (relation, positive),
            },
            _ => return (relation, positive),
        }
    }
}

fn is_any(relation: &Relation<ValueId>, positive: bool) -> bool {
    matches!(
        (relation, positive),
        (Relation::Or(_), true) | (Relation::And(_), false)
    )
}

fn is_all(relation: &Relation<ValueId>, positive: bool) -> bool {
    matches!(
        (relation, positive),
        (Relation::And(_), true) | (Relation::Or(_), false)
    )
}

/// A comparison that holds, or one that does not.
pub(super) fn constant(holds: bool) -> Literal {
    let one = Lin::constant(Num::ONE);
    if holds {
        Literal::at_most(&Lin::default(), &one)
    } else {
        Literal::at_most(&one, &Lin::default())
    }
}
