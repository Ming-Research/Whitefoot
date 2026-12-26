//! C5, the relation language [REL-1]: one formation for the five places a
//! relation is written, `requires`, `ensures`, a type invariant, a loop
//! header or local `invariant`, and a range clause.
//!
//! A formed relation is a Boolean combination of atoms. An atom is a
//! comparison of an affine integer expression with zero, built only by
//! [`compare`], or a domain atom: one row of the operation table at the types
//! its selection fixed, its operands in order, and a polarity. A range clause
//! adds one bounded `forall` outside. The place a relation is written
//! supplies only an environment, [`Env`]: which names resolve, whether an
//! entry version exists, whether a result is bound, and the binder a type
//! invariant reads. No site selects the shapes it admits. A form that fails
//! a condition of [REL-5] is refused at the smallest node that fails it,
//! with the [`Refusal`] a rejection under the draft's rules prints.
//!
//! The atoms are generic over their term key. Formation keys them by
//! [`Read`]: a read of the state, or the result of one pure and total row
//! applied to its operands, which [`Root::Apply`] names by the row and the
//! types its selection fixed, so `inot(0_u8)` and `inot(0_u64)` are two
//! terms. The state (C2) maps each key to a value with [`Relation::map_keys`],
//! which forms every comparison again through [`compare`], so one relation is
//! one atom wherever it is built.

mod equality;
mod form;
#[cfg(test)]
pub(crate) mod recording;
mod shared;
#[cfg(test)]
mod tests;

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::{DeclarationId, NodePath};

use super::super::model::{
    BindingId, CheckedMeasure, CheckedType, DerivedConstId, FloatType, IntegerType,
};
use super::number::Num;

pub(crate) use equality::{NoEquality, Part, Parts, equality_parts, in_one_order};
pub(crate) use form::{
    Arguments, CallForm, Conjoined, Env, Literal, Name, Operand, Oversized, PayloadRead, Selected, Selection, StepForm, Subscript,
    Unanswered, Untyped, WrittenText, computed, form_atoms, form_with_text, selections, value_failure, written_comparison,
};
pub(crate) use shared::{Shared, written_whole};

/// The place a relation is written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Site {
    Requires,
    Ensures,
    TypeInvariant,
    HeaderInvariant,
    LocalInvariant,
}

/// A formed relation: one plain relation, or a range clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Formed<K: Ord> {
    Plain(Relation<K>),
    Forall(RangeClause<K>),
}

/// What a name of a contract's own scope stands for in the source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Meaning {
    /// The expression a `define` writes.
    Define(String),
    /// An integer named const or a const generic: its literal, where the
    /// instance fixes it, or the name of the const generic it is given.
    Constant(Option<String>),
}

/// `forall` over bounded variables, each `lower <= v < upper`, of every
/// conclusion where the guards hold. Each conclusion is its own claim, held
/// where its own reads and those of the ranges and guards are defined.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct RangeClause<K: Ord> {
    pub(crate) binders: Vec<(Linear<K>, Linear<K>)>,
    /// Lower and upper endpoint reads, before cancellation, in the
    /// scope of the preceding binders [REL-1, REL-3, REL-4].
    pub(crate) endpoints: Vec<Endpoint<K>>,
    /// [INV-2] A lifted invariant holds only where the path to its
    /// declaring part is defined, even if its comparison is constant.
    pub(crate) path_reads: Vec<K>,
    pub(crate) guards: Vec<Relation<K>>,
    pub(crate) conclusions: Vec<Relation<K>>,
    /// [PRF-1] Repetition compares integer bounds before the theory
    /// step divides their coefficients. Copies of a fact share them.
    pub(crate) written: Arc<BTreeMap<RangePart, Bound<K>>>,
    /// [REL-4] A comparison may lose a subscript or payload selection
    /// when like terms cancel. Its definedness still uses that read.
    pub(crate) guard_reads: Vec<K>,
    pub(crate) conclusion_reads: Vec<Vec<K>>,
}

impl<K: Clone + Ord> RangeClause<K> {
    /// The clause's ranges with the reads they owe, and nothing concluded.
    pub(crate) fn ranges_alone(&self) -> Self {
        Self {
            guards: Vec::new(),
            conclusions: Vec::new(),
            written: Arc::default(),
            guard_reads: Vec::new(),
            conclusion_reads: Vec::new(),
            ..self.clone()
        }
    }
}

/// Position in the formed clause, including each part of a value equality.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum RangePart {
    Guard(usize),
    Conclusion(usize),
}

/// The complete reads select instances. Each selection along the way
/// owes its own condition before the clause is judged [REL-4].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Endpoint<K> {
    pub(crate) scope: usize,
    pub(crate) reads: Vec<K>,
    pub(crate) checks: Vec<ReadCheck<K>>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ReadCheck<K> {
    /// The read up to and including this subscript or payload.
    pub(crate) selection: K,
    pub(crate) condition: ReadCondition,
    pub(crate) spelling: String,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ReadCondition {
    Nonnegative,
    BelowLength,
    HasVariant,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Relation<K> {
    True,
    False,
    Atom(Atom<K>),
    Not(Box<Relation<K>>),
    And(Vec<Relation<K>>),
    Or(Vec<Relation<K>>),
    /// Exactly one of the two holds. Each side stands here once, however
    /// deeply exclusive ors nest.
    Xor(Box<[Relation<K>; 2]>),
}

/// The three kinds of atom [REL-1].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Atom<K> {
    Compare(CompareAtom<K>),
    Domain(DomainAtom<K>),
    /// Boxed, so that a relation takes no more room where it is walked.
    Whole(Box<WholeAtom<K>>),
}

/// The equality of two values compared whole, or its negation: of two arrays
/// that are one part of a value equality, a domain atom whose components are
/// the two values in either order [REL-1], or of two values whose equality has
/// more parts than a problem holds atoms [DER-2]. It holds where the two are
/// one value, and nothing else follows from it. Its fields are private, so
/// only [`whole`] and [`unlisted`] build one.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct WholeAtom<K> {
    /// Each one value, the lesser first.
    operands: [Linear<K>; 2],
    equal: bool,
    unlisted: bool,
}

impl<K> WholeAtom<K> {
    pub(crate) const fn operands(&self) -> &[Linear<K>; 2] {
        &self.operands
    }
    /// Whether it is the equality, and not its negation.
    pub(crate) const fn equal(&self) -> bool {
        self.equal
    }
    /// Whether every problem the atom enters is over the atoms' ceiling
    /// [DER-2].
    pub(crate) const fn unlisted(&self) -> bool {
        self.unlisted
    }
}

/// The domain predicate of one operation-table row over its operands, kept
/// in written order, with a polarity. An operand is an affine integer sum, or
/// a non-integer value as the one term of its read.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct DomainAtom<K> {
    pub(crate) row: SelectedRow,
    pub(crate) operands: Vec<Linear<K>>,
    pub(crate) positive: bool,
}

/// One operation-table row at the types its selection fixed [OP-2]: the
/// row's spelling, and the operand type of an integer or float row or the
/// source and destination of a conversion. The row's two spellings, such as
/// `iadd.sat` and `+sat`, are one row.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct SelectedRow {
    pub(crate) family: &'static str,
    pub(crate) types: Vec<CheckedType>,
}

impl SelectedRow {
    /// `*` of two integers, one of them a constant expression over const
    /// generics [REL-2]: at no type, since the product is the integer,
    /// whatever its size, and no value of the program.
    pub(crate) const fn product() -> Self {
        Self { family: "*", types: Vec::new() }
    }

    pub(crate) fn is_product(&self) -> bool {
        self.family == "*" && self.types.is_empty()
    }
}

/// One row applied to its operands: a pure, total one a relation writes, or
/// an exact sum, product or conversion below one. Each operand is the value
/// the program computes as written: one term, or a constant or a sum of const
/// generics.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Application {
    pub(crate) row: SelectedRow,
    pub(crate) operands: Vec<Linear<Read>>,
}

/// The comparison `terms + constant op 0` in its one canonical form: terms
/// merged, sorted by key and nonzero, their coefficients divided by their
/// greatest common divisor, and an equality or disequality oriented so its
/// first coefficient is positive. Its fields are private, so only
/// [`compare`] builds one.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct CompareAtom<K> {
    terms: Vec<(K, Num)>,
    constant: Num,
    op: CompareOp,
}

impl<K> CompareAtom<K> {
    pub(crate) fn terms(&self) -> &[(K, Num)] {
        &self.terms
    }
    pub(crate) const fn constant(&self) -> &Num {
        &self.constant
    }
    pub(crate) const fn op(&self) -> CompareOp {
        self.op
    }
}

/// `Le` is `<= 0`; the written orderings reach it by moving their sides.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum CompareOp {
    Eq,
    Ne,
    Le,
}

/// One of the six written comparisons.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Written {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

/// An affine sum, its terms merged, sorted and nonzero, but
/// not divided: an index offset or a domain operand denotes this value.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Linear<K> {
    pub(crate) terms: Vec<(K, Num)>,
    pub(crate) constant: Num,
}

impl<K> Linear<K> {
    pub(crate) fn constant(value: i128) -> Self {
        Self {
            terms: Vec::new(),
            constant: Num::from(value),
        }
    }

    /// The sum that is `key` alone.
    pub(crate) fn term(key: K) -> Self {
        Self {
            terms: vec![(key, Num::ONE)],
            constant: Num::ZERO,
        }
    }
}

impl<K: Ord + Clone> Linear<K> {
    pub(crate) fn sum(&self) -> Sum<K> {
        let mut sum = Sum::constant(self.constant.clone());
        for (key, coefficient) in &self.terms {
            sum.add_term(key.clone(), coefficient);
        }
        sum
    }

    /// The sum over other keys, each key standing for an affine value over
    /// them.
    pub(crate) fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Linear<L> {
        self.sum().map_keys(map).linear()
    }
}

/// An affine sum while a side is formed.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct Sum<K: Ord> {
    terms: BTreeMap<K, Num>,
    constant: Num,
}

impl<K: Ord + Clone> Sum<K> {
    pub(crate) fn constant(value: Num) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: value,
        }
    }

    pub(crate) fn term(key: K) -> Self {
        let mut sum = Self::constant(Num::ZERO);
        sum.add_term(key, &Num::ONE);
        sum
    }

    pub(crate) fn add_term(&mut self, key: K, coefficient: &Num) {
        let merged = self
            .terms
            .get(&key)
            .map_or_else(|| coefficient.clone(), |held| held.plus(coefficient));
        if merged.is_zero() {
            self.terms.remove(&key);
        } else {
            self.terms.insert(key, merged);
        }
    }

    /// Adds `scale` times `other`.
    pub(crate) fn add_scaled(&mut self, other: &Self, scale: &Num) {
        self.constant = self.constant.plus(&other.constant.times(scale));
        for (key, coefficient) in &other.terms {
            self.add_term(key.clone(), &coefficient.times(scale));
        }
    }

    pub(crate) fn scaled(&self, scale: &Num) -> Self {
        let mut sum = Self::constant(Num::ZERO);
        sum.add_scaled(self, scale);
        sum
    }

    /// The value where the sum names no term.
    pub(crate) fn as_constant(&self) -> Option<&Num> {
        self.terms.is_empty().then_some(&self.constant)
    }

    pub(crate) fn parts(&self) -> (&BTreeMap<K, Num>, &Num) {
        (&self.terms, &self.constant)
    }

    pub(crate) fn linear(&self) -> Linear<K> {
        Linear {
            terms: self
                .terms
                .iter()
                .map(|(key, coefficient)| (key.clone(), coefficient.clone()))
                .collect(),
            constant: self.constant.clone(),
        }
    }

    fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Sum<L> {
        let mut sum = Sum::constant(self.constant.clone());
        for (key, coefficient) in &self.terms {
            sum.add_scaled(&map(key).sum(), coefficient);
        }
        sum
    }
}

/// A comparison step as written: its operator and, where both sides are
/// integers, the comparison as [DER-1] writes it, which a multiplied step
/// scales and a repeated step is compared by [PRF-1].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct WrittenComparison<K: Ord> {
    pub(crate) written: Written,
    pub(crate) bound: Option<Bound<K>>,
}

/// `sum op 0` as [DER-1] writes a comparison: its sides moved and its terms
/// merged, before any division by a common divisor, which only the theory
/// step does.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Bound<K: Ord> {
    pub(crate) sum: Sum<K>,
    pub(crate) op: CompareOp,
}

impl<K: Ord + Clone> Bound<K> {
    /// Whether two bounds are one comparison: equal, or two equalities or
    /// two disequalities whose expressions are each the negation of the
    /// other, as `a == b` and `b == a` are written [PRF-1].
    pub(crate) fn is_one_with(&self, other: &Self) -> bool {
        self.op == other.op
            && (self.sum == other.sum || self.op != CompareOp::Le && self.sum.scaled(&Num::from(-1_i128)) == other.sum)
    }

    fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Bound<L> {
        Bound {
            sum: self.sum.map_keys(map),
            op: self.op,
        }
    }
}

/// The one constructor of a comparison atom: `left written right`, in its
/// canonical form, or the constant relation it reduces to.
///
/// Over exact integers it moves both sides to `sum op 0` as [`bound`] does,
/// decides a sum with no term, divides by the coefficients' greatest common
/// divisor g (`sum + c <= 0` keeps `ceil(c / g)`; an equality whose constant
/// g does not divide is false and such a disequality true), and orients an
/// equality or disequality so its first coefficient is positive.
pub(crate) fn compare<K: Ord + Clone>(left: &Sum<K>, written: Written, right: &Sum<K>) -> Relation<K> {
    let Bound { sum, op } = bound(left, written, right);
    canonical(sum, op)
}

/// `left == right` of two arrays compared whole [REL-1].
pub(crate) fn whole<K: Ord>(left: Linear<K>, right: Linear<K>) -> Relation<K> {
    whole_atom([left, right], true, false)
}

/// `left == right` of two values whose equality has more parts than a problem
/// holds atoms [REL-1, DER-2]: it takes the place of its parts and puts every
/// problem it enters over the atoms' ceiling, of one value twice as of two.
pub(crate) fn unlisted<K: Ord>(left: Linear<K>, right: Linear<K>) -> Relation<K> {
    whole_atom([left, right], true, true)
}

/// The atom of two values compared whole, its operands in one order, or the
/// constant it is where they are one value and its parts are not past the
/// ceiling.
fn whole_atom<K: Ord>(mut operands: [Linear<K>; 2], equal: bool, unlisted: bool) -> Relation<K> {
    if operands[0] == operands[1] && !unlisted {
        return if equal { Relation::True } else { Relation::False };
    }
    operands.sort_unstable();
    Relation::Atom(Atom::Whole(Box::new(WholeAtom { operands, equal, unlisted })))
}

/// `left written right` as [DER-1] writes it: `a < b` as `a - b + 1 <= 0`,
/// `a <= b` as `a - b <= 0`, `a > b` as `b - a + 1 <= 0`, `a >= b` as
/// `b - a <= 0`, `a == b` as `a - b == 0` and `a != b` as `a - b != 0`, its
/// terms merged.
pub(crate) fn bound<K: Ord + Clone>(left: &Sum<K>, written: Written, right: &Sum<K>) -> Bound<K> {
    let mut sum = Sum::constant(Num::ZERO);
    let op = match written {
        Written::Equal | Written::NotEqual | Written::LessEqual => {
            sum.add_scaled(left, &Num::ONE);
            sum.add_scaled(right, &Num::from(-1_i128));
            match written {
                Written::Equal => CompareOp::Eq,
                Written::NotEqual => CompareOp::Ne,
                _ => CompareOp::Le,
            }
        }
        Written::Less => {
            sum.add_scaled(left, &Num::ONE);
            sum.add_scaled(right, &Num::from(-1_i128));
            sum.constant = sum.constant.plus(&Num::ONE);
            CompareOp::Le
        }
        Written::GreaterEqual => {
            sum.add_scaled(right, &Num::ONE);
            sum.add_scaled(left, &Num::from(-1_i128));
            CompareOp::Le
        }
        Written::Greater => {
            sum.add_scaled(right, &Num::ONE);
            sum.add_scaled(left, &Num::from(-1_i128));
            sum.constant = sum.constant.plus(&Num::ONE);
            CompareOp::Le
        }
    };
    Bound { sum, op }
}

fn canonical<K: Ord + Clone>(sum: Sum<K>, op: CompareOp) -> Relation<K> {
    if sum.terms.is_empty() {
        let holds = match op {
            CompareOp::Eq => sum.constant.is_zero(),
            CompareOp::Ne => !sum.constant.is_zero(),
            CompareOp::Le => !sum.constant.is_positive(),
        };
        return if holds { Relation::True } else { Relation::False };
    }
    let divisor = sum
        .terms
        .values()
        .fold(Num::ZERO, |divisor, coefficient| divisor.gcd(coefficient));
    let mut constant = match op {
        CompareOp::Le => sum.constant.div_ceil(&divisor).expect("a nonzero divisor"),
        CompareOp::Eq | CompareOp::Ne => match sum.constant.div_exact(&divisor) {
            Some(constant) => constant,
            None if op == CompareOp::Eq => return Relation::False,
            None => return Relation::True,
        },
    };
    let mut terms = sum
        .terms
        .into_iter()
        .map(|(key, coefficient)| {
            let divided = coefficient
                .div_exact(&divisor)
                .expect("the divisor divides every coefficient");
            (key, divided)
        })
        .collect::<Vec<_>>();
    if op != CompareOp::Le && terms.first().is_some_and(|(_, first)| first.is_negative()) {
        for (_, coefficient) in &mut terms {
            *coefficient = coefficient.neg();
        }
        constant = constant.neg();
    }
    Relation::Atom(Atom::Compare(CompareAtom { terms, constant, op }))
}

fn mapped_reads<K, L>(reads: &[K], map: &mut impl FnMut(&K) -> Linear<L>) -> Vec<L> {
    reads.iter().flat_map(|key| map(key).terms).map(|(key, _)| key).collect()
}

impl<K> Endpoint<K> {
    fn map_keys<L>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Endpoint<L> {
        Endpoint {
            scope: self.scope,
            reads: mapped_reads(&self.reads, map),
            checks: self.checks.iter().flat_map(|check| {
                map(&check.selection).terms.into_iter().map(|(selection, _)| ReadCheck {
                    selection,
                    condition: check.condition,
                    spelling: check.spelling.clone(),
                })
            }).collect(),
        }
    }
}

impl<K: Ord + Clone> Formed<K> {
    /// The formed relation over other keys, as [`Relation::map_keys`] maps
    /// each relation and [`Linear::map_keys`] each bound.
    pub(crate) fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Formed<L> {
        match self {
            Self::Plain(relation) => Formed::Plain(relation.map_keys(map)),
            Self::Forall(clause) => Formed::Forall(RangeClause {
                binders: clause
                    .binders
                    .iter()
                    .map(|(start, end)| (start.map_keys(map), end.map_keys(map)))
                    .collect(),
                guards: clause.guards.iter().map(|guard| guard.map_keys(map)).collect(),
                path_reads: mapped_reads(&clause.path_reads, map),
                endpoints: clause.endpoints.iter().map(|endpoint| endpoint.map_keys(map)).collect(),
                written: Arc::new(clause.written.iter().map(|(&part, bound)| (part, bound.map_keys(map))).collect()),
                guard_reads: mapped_reads(&clause.guard_reads, map),
                conclusion_reads: clause.conclusion_reads.iter().map(|reads| mapped_reads(reads, map)).collect(),
                conclusions: clause.conclusions.iter().map(|conclusion| conclusion.map_keys(map)).collect(),
            }),
        }
    }
}

impl<K: Ord + Clone> Relation<K> {
    /// The relation over other keys, each key standing for an affine value
    /// over them: every comparison is formed again as [`compare`] forms it,
    /// and every equality of two whole values as [`whole`] or [`unlisted`].
    pub(crate) fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Relation<L> {
        match self {
            Self::True => Relation::True,
            Self::False => Relation::False,
            Self::Not(inner) => Relation::Not(Box::new(inner.map_keys(map))),
            Self::And(parts) => Relation::And(parts.iter().map(|part| part.map_keys(map)).collect()),
            Self::Or(parts) => Relation::Or(parts.iter().map(|part| part.map_keys(map)).collect()),
            Self::Xor(sides) => Relation::xor(sides[0].map_keys(map), sides[1].map_keys(map)),
            Self::Atom(Atom::Compare(atom)) => {
                let mut sum = Sum::constant(atom.constant.clone());
                for (key, coefficient) in &atom.terms {
                    sum.add_scaled(&map(key).sum(), coefficient);
                }
                canonical(sum, atom.op)
            }
            Self::Atom(Atom::Domain(atom)) => Relation::Atom(Atom::Domain(DomainAtom {
                row: atom.row.clone(),
                operands: atom.operands.iter().map(|operand| operand.map_keys(map)).collect(),
                positive: atom.positive,
            })),
            Self::Atom(Atom::Whole(atom)) => atom.map_keys(map),
        }
    }
}

impl<K: Ord + Clone> WholeAtom<K> {
    fn map_keys<L: Ord + Clone>(&self, map: &mut impl FnMut(&K) -> Linear<L>) -> Relation<L> {
        let [left, right] = &self.operands;
        whole_atom([left.map_keys(map), right.map_keys(map)], self.equal, self.unlisted)
    }
}

impl<K> Relation<K> {
    /// Exactly one of `left` and `right` holds.
    pub(crate) fn xor(left: Self, right: Self) -> Self {
        Self::Xor(Box::new([left, right]))
    }
}

impl<K> Relation<K> {
    /// Whether it names a domain atom.
    pub(crate) fn names_domain(&self) -> bool {
        match self {
            Self::True | Self::False | Self::Atom(Atom::Compare(_) | Atom::Whole(_)) => false,
            Self::Atom(Atom::Domain(_)) => true,
            Self::Not(inner) => inner.names_domain(),
            Self::And(parts) | Self::Or(parts) => parts.iter().any(Self::names_domain),
            Self::Xor(sides) => sides.iter().any(Self::names_domain),
        }
    }

    /// Whether it names an equality of more parts than a problem holds atoms
    /// ([`unlisted`]).
    pub(crate) fn names_unlisted(&self) -> bool {
        match self {
            Self::True | Self::False | Self::Atom(Atom::Compare(_) | Atom::Domain(_)) => false,
            Self::Atom(Atom::Whole(atom)) => atom.unlisted,
            Self::Not(inner) => inner.names_unlisted(),
            Self::And(parts) | Self::Or(parts) => parts.iter().any(Self::names_unlisted),
            Self::Xor(sides) => sides.iter().any(Self::names_unlisted),
        }
    }
}

impl<K: Clone> Relation<K> {
    /// The relation that holds where this one does not: an equality's
    /// disequality, and for any other relation its negation.
    pub(crate) fn denied(&self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Atom(Atom::Compare(atom)) if atom.op == CompareOp::Eq => Self::Atom(Atom::Compare(CompareAtom {
                op: CompareOp::Ne,
                ..atom.clone()
            })),
            Self::Atom(Atom::Whole(atom)) => Self::Atom(Atom::Whole(Box::new(WholeAtom {
                equal: !atom.equal,
                ..WholeAtom::clone(atom)
            }))),
            _ => Self::Not(Box::new(self.clone())),
        }
    }
}

/// What a read's root names.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Root {
    /// A parameter of the function the relation belongs to, by ordinal; a
    /// type invariant's binder is the one parameter of the requirement it is
    /// judged as.
    Parameter(u32),
    /// A result of the function, by ordinal, as an `ensures` names it.
    Result(u32),
    /// A field a routed `ensures` binds: the payload field `field`, of the
    /// variant whose number is `variant`, of the result at `ordinal` [REL-5].
    /// The clause is judged only where the result holds that variant.
    Routed {
        ordinal: u32,
        variant: u32,
        field: u32,
    },
    /// A binding live where an invariant is written.
    Local(BindingId),
    /// A range clause's bound variable, by position.
    Bound(u32),
    /// A separation certificate's iteration name, by position: `i` is 0 and
    /// `j` is 1 [PAR-3]. Only a read written in an `apart` clause names one.
    Iteration(u8),
    /// A const generic whose value this instance does not fix, with its
    /// declared integer type.
    ConstGeneric(DeclarationId, IntegerType),
    /// A const expression over const generics that no affine sum states, a
    /// quotient, a remainder or a product of two of them [CONST-1], with the
    /// integer type its terms are declared with.
    DerivedConst(DerivedConstId, IntegerType),
    /// A named const of a non-integer type, such as an array.
    Const(DeclarationId),
    /// The result of a pure, total row over its operands; read at the point
    /// and defined wherever its operands are.
    Apply(Shared<Application>),
    /// A float literal, by its bits.
    Float { ty: FloatType, bits: u64 },
}

/// One step below a read's root.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Step {
    /// A reference's referent, `^`.
    Referent,
    /// A struct field, or a `Box`'s `inner`, by ordinal.
    Field(u32),
    /// A payload field of the variant whose number is `variant`.
    Payload { variant: u32, field: u32 },
    /// One element, at an affine offset.
    Index(Shared<Linear<Read>>),
    /// A paged window's pages, whose elements are its pages.
    Pages,
    Measure(CheckedMeasure),
    /// The number of the variant an enum value holds.
    Tag,
    /// An integer read identifying the storage version of the whole
    /// selection, the read `unchanged` compares.
    WholeSelection,
}

impl Step {
    pub(crate) fn conditions(&self) -> &'static [ReadCondition] {
        match self {
            Self::Index(_) => &[ReadCondition::Nonnegative, ReadCondition::BelowLength],
            Self::Payload { .. } => &[ReadCondition::HasVariant],
            _ => &[],
        }
    }
}

/// Which version of the state a read reads.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Version {
    /// A function's entry: a requirement's state, or `entry(p)`.
    Entry,
    /// A function's exit, as a postcondition reads its result and written
    /// parameters.
    Exit,
    /// The program point where the relation is written.
    AtPoint,
}

/// Who answers for a read being defined: established before the relation is
/// used (a requirement by its caller, an invariant where it is proved), or
/// only claimed where the read is defined (a range clause's reads).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum DomainSide {
    ProvedBefore,
    HoldsWhereDefined,
}

/// One read a relation names.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct Read {
    pub(crate) root: Root,
    pub(crate) steps: Vec<Step>,
    pub(crate) version: Version,
    pub(crate) domain: DomainSide,
}

/// [REL-3] A proof read for which resolution succeeded, but delivery
/// belongs to a later executable point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PendingRead {
    pub(crate) binding: String,
    pub(crate) read: crate::SemanticLocation,
    pub(crate) declaration: crate::SemanticLocation,
    pub(crate) declaration_text: String,
    pub(crate) join: crate::SemanticLocation,
    pub(crate) join_text: String,
}

/// What a relation reads whole that is no value of its own [TYPE-7].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ReadWhole {
    /// A reference to one value, not followed by `^`.
    Reference,
    /// A reference to a run, not followed by `^`.
    RangeReference,
    /// A run a range reference or a segment or page selection names.
    Run,
    /// The pages of a paged window, each a run.
    Pages,
}

/// Why a relation is not formed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FormationFailure {
    Pending(Box<PendingRead>),
    /// The written form fails a condition of [REL-5]: the smallest node
    /// whose condition fails, and how it fails it.
    Refused { node: NodePath, reason: Refusal },
    /// The written form is one a rule the draft defines before [REL-5]
    /// rejects at the node REL-5 would cite, so that rule is the one
    /// rejection there [DIAG-4] and REL-5 cites nothing: a reference not
    /// followed by `^`, or a run or a window's pages read whole rather than
    /// by an element or a measure, which TYPE-7 rejects at the complete
    /// place. `whole` says which of them it is.
    Preceded { node: NodePath, rule: &'static str, whole: ReadWhole },
    /// An operation's operands or written type arguments meet no row of its
    /// family [OP-7]: at the operation, or at the operand whose type is not
    /// the row's, with the type the row takes there and the operand's.
    Untyped {
        node: NodePath,
        operand: Option<(CheckedType, CheckedType)>,
    },
    /// A range step over a base whose type gives no range kind, which REF-4
    /// rejects at the step and the draft defines before [REL-5].
    Rangeless { node: NodePath, base: CheckedType },
    /// The canonical tree or the environment broke an invariant: a compiler
    /// failure, never a source verdict.
    Malformed { node: NodePath },
}

/// How a written form fails a condition of [REL-5]; [`Refusal::condition`]
/// gives the condition's ordinal. A rejection under the draft's rules
/// prints the reason by its name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// A product of two factors neither of which is a constant expression,
    /// a const generic counting as a constant [REL-2].
    Product,
    /// A form that is no value of a relation [REL-2]: a call of a function
    /// or a constructor, a borrow, a `move`, a literal of no integer or
    /// float type, a truth value as an operand, or a row whose domain does
    /// not hold for every operand or that has no relation meaning.
    NotAValue,
    /// A value of a type that is not an integer where an affine integer
    /// expression is written: an operand of `+`, `-` or `*`, a range
    /// endpoint, or a side of an ordering comparison [REL-1, REL-2].
    NotAnInteger,
    /// A clause whose value states no atom, such as an integer written
    /// alone [REL-1].
    NotARelation,
    /// A truth value where a relation is written, as a clause or as a truth
    /// row's operand: only a variant atom reads one [REL-2].
    BareTruth,
    /// A relation where a value is written, as a side of `==` or `!=`: a
    /// comparison, a truth row, a variant atom and a domain query are
    /// relations and no values [REL-1, REL-2].
    RelationAsValue,
    /// A relation, or one end of a range, guard or conclusion of a range
    /// clause, of more than 4096 expression nodes once its definitions are
    /// substituted [REL-2].
    TooManyNodes,
    /// A step the selected value does not have: a field or payload its
    /// type does not declare, a subscript of a value with no elements, a
    /// range step, a step after a measure, or a step on a range binder, a
    /// constant or a definition that is not a read [REL-2].
    NoSuchStep,
    /// A root the place's row does not admit: a result outside a
    /// postcondition or in place of its route's field binders, or a
    /// binding not live where the relation is written [REL-3].
    UnboundRoot,
    /// The root is bound, but a spawn has not delivered it yet [REL-3].
    PendingSpawnResult,
    /// An entry former or `unchanged` over a read with no second version:
    /// outside a postcondition, or not below a reference parameter whose
    /// effect row writes it [MSR-3].
    NoTwoVersions,
    /// A variant atom whose operand has no variants, or which names a
    /// variant its operand's type does not declare.
    NotAVariant,
    /// A value equality whose two sides are not of one equality type
    /// [OP-16].
    NotAnEqualityType,
    /// A range binder, or an affine expression over one, as an operand of a
    /// row: it has no integer type to select the row by [REL-3].
    BinderOperand,
    /// A type invariant whose relation does not read its binder.
    BinderUnread,
    /// A range clause with more than two bound variables.
    ManyBinders,
    /// A range conclusion that requires two variants at one key, or a
    /// variant its guards exclude.
    ConflictingVariants,
}

impl Refusal {
    /// Every reason, in declaration order.
    #[cfg(test)]
    pub(crate) const ALL: [Self; 17] = [
        Self::Product,
        Self::NotAValue,
        Self::NotAnInteger,
        Self::NotARelation,
        Self::BareTruth,
        Self::RelationAsValue,
        Self::TooManyNodes,
        Self::NoSuchStep,
        Self::UnboundRoot,
        Self::PendingSpawnResult,
        Self::NoTwoVersions,
        Self::NotAVariant,
        Self::NotAnEqualityType,
        Self::BinderOperand,
        Self::BinderUnread,
        Self::ManyBinders,
        Self::ConflictingVariants,
    ];

    /// The ordinal of the condition of [REL-5] the form fails.
    #[must_use]
    pub const fn condition(self) -> u32 {
        match self {
            Self::Product
            | Self::NotAValue
            | Self::NotAnInteger
            | Self::NotARelation
            | Self::BareTruth
            | Self::RelationAsValue
            | Self::TooManyNodes
            | Self::NoSuchStep
            | Self::UnboundRoot
            | Self::PendingSpawnResult
            | Self::BinderOperand => 1,
            Self::NoTwoVersions | Self::NotAVariant | Self::NotAnEqualityType => 2,
            Self::BinderUnread => 4,
            Self::ManyBinders | Self::ConflictingVariants => 5,
        }
    }

    /// The rules the draft defines before [REL-5] whose own text rejects
    /// some form of this reason at the node REL-5 would cite: where the
    /// active checker rejects that node, or one containing it, by one of
    /// them, that rejection is the one there [DIAG-4]. TYPE-5 rejects a field
    /// or measure its base's type lacks, an operand whose type its position
    /// does not fix and a place base whose lookup fails; TYPE-7 a borrow or
    /// move of a run referent and a referent step after no reference; REF-4
    /// a range step over a base with no range kind; OP-4 a subscript of a
    /// base whose cell admits none.
    #[must_use]
    pub const fn earlier_rules(self) -> &'static [&'static str] {
        match self {
            Self::NotAValue => &["TYPE-5", "TYPE-7"],
            Self::NotAnInteger | Self::UnboundRoot => &["TYPE-5"],
            Self::NoSuchStep => &["TYPE-5", "TYPE-7", "REF-4", "OP-4"],
            Self::Product
            | Self::PendingSpawnResult
            | Self::NotARelation
            | Self::BareTruth
            | Self::RelationAsValue
            | Self::TooManyNodes
            | Self::NoTwoVersions
            | Self::NotAVariant
            | Self::NotAnEqualityType
            | Self::BinderOperand
            | Self::BinderUnread
            | Self::ManyBinders
            | Self::ConflictingVariants => &[],
        }
    }

    /// Whether the refusal follows from the place's environment: a root or a
    /// version it does not bind, or a binder it requires. The same relation
    /// under another place's environment may form.
    #[cfg(test)]
    pub(crate) const fn follows_from_place(self) -> bool {
        matches!(self, Self::UnboundRoot | Self::PendingSpawnResult | Self::NoTwoVersions | Self::BinderUnread)
    }
}
