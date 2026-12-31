//! The canonical comparison atom [REL-1]: one relation, one atom.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use super::*;
use crate::Production;
use crate::semantic::tests::with_resolved_semantics;
use crate::syntax::NodeId;
use crate::syntax::views::{PlaceSuffix, SyntaxView};

fn x() -> Sum<&'static str> {
    Sum::term("x")
}

fn y() -> Sum<&'static str> {
    Sum::term("y")
}

fn constant(value: i128) -> Sum<&'static str> {
    Sum::constant(Num::from(value))
}

/// `scale * sum`.
fn times(scale: i128, sum: &Sum<&'static str>) -> Sum<&'static str> {
    sum.scaled(&Num::from(scale))
}

fn plus(left: &Sum<&'static str>, right: &Sum<&'static str>) -> Sum<&'static str> {
    let mut sum = left.clone();
    sum.add_scaled(right, &Num::ONE);
    sum
}

fn minus(left: &Sum<&'static str>, right: &Sum<&'static str>) -> Sum<&'static str> {
    let mut sum = left.clone();
    sum.add_scaled(right, &Num::from(-1_i128));
    sum
}

fn formed(
    left: &Sum<&'static str>,
    written: Written,
    right: &Sum<&'static str>,
) -> Relation<&'static str> {
    compare(left, written, right)
}

fn atom<'relation>(
    relation: &'relation Relation<&'static str>,
) -> &'relation CompareAtom<&'static str> {
    match relation {
        Relation::Atom(Atom::Compare(atom)) => atom,
        other => panic!("not a comparison atom: {other:?}"),
    }
}

#[test]
fn relations_equal_after_merging_dividing_and_moving_sides_are_one_atom() {
    // x + x - 2y > 3, 2x - 2y >= 4 and x - y >= 2 are y - x + 2 <= 0.
    let first = formed(
        &minus(&plus(&x(), &x()), &times(2, &y())),
        Written::Greater,
        &constant(3),
    );
    let second = formed(
        &minus(&times(2, &x()), &times(2, &y())),
        Written::GreaterEqual,
        &constant(4),
    );
    let third = formed(&minus(&x(), &y()), Written::GreaterEqual, &constant(2));
    assert_eq!(first, second);
    assert_eq!(second, third);
    let atom = atom(&third);
    assert_eq!(atom.terms(), &[("x", Num::from(-1_i128)), ("y", Num::ONE)]);
    assert_eq!(
        (atom.constant(), atom.op()),
        (&Num::from(2_i128), CompareOp::Le)
    );
}

#[test]
fn dividing_a_bound_rounds_toward_the_stronger_integer_bound() {
    // 2x <= 1 is x <= 0; 2x >= 1 is x >= 1; 2x <= -1 is x <= -1.
    assert_eq!(
        formed(&times(2, &x()), Written::LessEqual, &constant(1)),
        formed(&x(), Written::LessEqual, &constant(0))
    );
    assert_eq!(
        formed(&times(2, &x()), Written::GreaterEqual, &constant(1)),
        formed(&x(), Written::GreaterEqual, &constant(1))
    );
    assert_eq!(
        formed(&times(2, &x()), Written::LessEqual, &constant(-1)),
        formed(&x(), Written::LessEqual, &constant(-1))
    );
    // Neither is the weaker x >= 0, which a floor of 1 / 2 would give.
    assert_ne!(
        formed(&times(2, &x()), Written::GreaterEqual, &constant(1)),
        formed(&x(), Written::GreaterEqual, &constant(0))
    );
}

#[test]
fn an_equality_and_a_disequality_have_one_orientation() {
    assert_eq!(
        formed(&x(), Written::Equal, &y()),
        formed(&y(), Written::Equal, &x())
    );
    assert_eq!(
        formed(&x(), Written::NotEqual, &y()),
        formed(&y(), Written::NotEqual, &x())
    );
    assert_eq!(
        atom(&formed(&y(), Written::Equal, &x())).terms(),
        &[("x", Num::ONE), ("y", Num::from(-1_i128))]
    );
    assert_ne!(
        formed(&x(), Written::Equal, &y()),
        formed(&x(), Written::NotEqual, &y())
    );
}

#[test]
fn a_comparison_without_terms_or_with_an_indivisible_constant_is_decided() {
    assert_eq!(
        formed(&times(2, &x()), Written::Equal, &constant(3)),
        Relation::False
    );
    assert_eq!(
        formed(&times(2, &x()), Written::NotEqual, &constant(3)),
        Relation::True
    );
    assert_eq!(
        formed(&minus(&x(), &x()), Written::LessEqual, &constant(3)),
        Relation::True
    );
    assert_eq!(
        formed(&constant(4), Written::Less, &constant(4)),
        Relation::False
    );
    // An equality whose constant the divisor divides stays an atom.
    assert_eq!(
        formed(&times(2, &x()), Written::Equal, &constant(4)),
        formed(&x(), Written::Equal, &constant(2))
    );
}

#[test]
fn coefficients_beyond_i128_form_when_their_divisor_brings_them_back() {
    // 2^127 * x <= 2^127 * y is x - y <= 0.
    let big = Num::from(1_i128 << 126).times(&Num::from(2_i128));
    let relation = compare(&x().scaled(&big), Written::LessEqual, &y().scaled(&big));
    assert_eq!(relation, formed(&x(), Written::LessEqual, &y()));
    // (2^64 - 1) * ((2^64 - 1) * 1) - (2^64 - 1) * (2^63 * 1) <= x forms
    // with the exact constant, though its first product passes i128.
    let max = Num::from(i128::from(u64::MAX));
    let mut side = Sum::constant(max.times(&max));
    side.add_scaled(&constant(1 << 63), &max.neg());
    let relation = compare(&side, Written::LessEqual, &x());
    assert_eq!(
        atom(&relation).constant(),
        &Num::from(i128::from(u64::MAX) * ((1 << 63) - 1))
    );
    // A constant of 2^127 beside coprime coefficients stays exact.
    let mut over = x();
    over.add_scaled(&Sum::constant(big.clone()), &Num::ONE);
    assert_eq!(
        atom(&compare(&over, Written::LessEqual, &y())).constant(),
        &big
    );
}

#[test]
fn mapping_keys_to_values_forms_each_atom_again() {
    // x - y <= 0 and a domain atom over x + 1, with both keys mapped to one
    // value v: the comparison merges to 0 <= 0, and no key of the old kind
    // remains in the domain atom.
    let relation = Relation::And(vec![
        formed(&x(), Written::LessEqual, &y()),
        Relation::Atom(Atom::Domain(DomainAtom {
            row: SelectedRow {
                family: "+defined",
                types: vec![CheckedType::Integer(
                    super::super::super::model::IntegerType::U64,
                )],
            },
            operands: vec![plus(&x(), &constant(1)).linear(), y().linear()],
            positive: true,
        })),
        formed(&times(3, &x()), Written::Equal, &times(6, &y())),
    ]);
    let mapped = relation.map_keys(&mut |_key: &&str| Linear::term("v"));
    let Relation::And(parts) = mapped else {
        panic!("an And maps to an And");
    };
    assert_eq!(parts[0], Relation::True);
    let Relation::Atom(Atom::Domain(domain)) = &parts[1] else {
        panic!("a domain atom maps to a domain atom");
    };
    assert_eq!(
        domain.operands[0],
        Linear {
            terms: vec![("v", Num::ONE)],
            constant: Num::ONE
        }
    );
    // 3v == 6v is v == 0 once formed again.
    assert_eq!(
        parts[2],
        compare(&Sum::term("v"), Written::Equal, &Sum::constant(Num::ZERO))
    );
}

/// Whether `value op 0` holds for a canonical atom's operator.
fn holds_at(op: CompareOp, value: i128) -> bool {
    match op {
        CompareOp::Eq => value == 0,
        CompareOp::Ne => value != 0,
        CompareOp::Le => value <= 0,
    }
}

/// Whether `left written right` holds over the mathematical integers.
fn written_holds(left: i128, written: Written, right: i128) -> bool {
    match written {
        Written::Equal => left == right,
        Written::NotEqual => left != right,
        Written::Less => left < right,
        Written::LessEqual => left <= right,
        Written::Greater => left > right,
        Written::GreaterEqual => left >= right,
    }
}

/// The truth of a formed comparison where x and y take these values.
fn truth(relation: &Relation<&'static str>, x: i128, y: i128) -> bool {
    match relation {
        Relation::True => true,
        Relation::False => false,
        Relation::Atom(Atom::Compare(atom)) => {
            let value = atom
                .terms()
                .iter()
                .map(|(key, coefficient)| {
                    coefficient.small().expect("small") * if *key == "x" { x } else { y }
                })
                .sum::<i128>()
                + atom.constant().small().expect("small");
            holds_at(atom.op(), value)
        }
        other => panic!("a comparison forms an atom or a constant: {other:?}"),
    }
}

/// `a * x + b * y + c` as a sum.
fn affine(a: i128, b: i128, c: i128) -> Sum<&'static str> {
    plus(&plus(&times(a, &x()), &times(b, &y())), &constant(c))
}

const ALL_WRITTEN: [Written; 6] = [
    Written::Equal,
    Written::NotEqual,
    Written::Less,
    Written::LessEqual,
    Written::Greater,
    Written::GreaterEqual,
];

/// The written comparison with its sides swapped.
const fn mirrored(written: Written) -> Written {
    match written {
        Written::Less => Written::Greater,
        Written::Greater => Written::Less,
        Written::LessEqual => Written::GreaterEqual,
        Written::GreaterEqual => Written::LessEqual,
        same => same,
    }
}

/// [REL-1] an atom compares an affine integer expression over the
/// mathematical integers [OP-17], so the canonical atom holds at exactly the
/// integer points where the written comparison holds; and it is in its one
/// form: no zero coefficient, coefficients with divisor 1, and an equality or
/// disequality whose first coefficient is positive. The reference is integer
/// arithmetic, evaluated point by point.
#[test]
fn a_canonical_atom_holds_exactly_where_the_written_comparison_holds() {
    let mut checked = 0_usize;
    for a in -4..=4 {
        for b in -4..=4 {
            for c in -5..=5 {
                for right_x in [-3, 0, 2] {
                    for written in ALL_WRITTEN {
                        let left = affine(a, b, c);
                        let right = times(right_x, &x());
                        let relation = formed(&left, written, &right);
                        if let Relation::Atom(Atom::Compare(atom)) = &relation {
                            assert!(
                                atom.terms()
                                    .iter()
                                    .all(|(_, coefficient)| !coefficient.is_zero())
                            );
                            let divisor =
                                atom.terms()
                                    .iter()
                                    .fold(0_i128, |divisor, (_, coefficient)| {
                                        gcd(divisor, coefficient.small().expect("small"))
                                    });
                            assert_eq!(divisor, 1, "{relation:?}");
                            if atom.op() != CompareOp::Le {
                                assert!(atom.terms()[0].1.is_positive(), "{relation:?}");
                            }
                        }
                        for x_value in -5..=5 {
                            for y_value in -5..=5 {
                                let expected = written_holds(
                                    a * x_value + b * y_value + c,
                                    written,
                                    right_x * x_value,
                                );
                                assert_eq!(
                                    truth(&relation, x_value, y_value),
                                    expected,
                                    "{a}x + {b}y + {c} {written:?} {right_x}x at x = {x_value}, y = {y_value}: {relation:?}"
                                );
                                checked += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(checked > 1_000_000);
}

fn gcd(left: i128, right: i128) -> i128 {
    let (mut left, mut right) = (left.unsigned_abs(), right.unsigned_abs());
    while right != 0 {
        (left, right) = (right, left % right);
    }
    i128::try_from(left).expect("small")
}

/// [REL-1] one relation is one atom: every comparison of one variable with
/// the same set of integer solutions forms the same atom (or the same
/// constant). Over one variable with these coefficients every threshold lies
/// well inside -60..=60, so two relations that agree there agree on every
/// integer. The reference is the solution set, computed point by point.
#[test]
fn comparisons_with_one_solution_set_form_one_atom() {
    let mut by_solutions: std::collections::HashMap<Vec<bool>, (String, Relation<&'static str>)> =
        std::collections::HashMap::new();
    let mut groups_with_two = 0_usize;
    for a in -6..=6 {
        for c in -10..=10 {
            for d in [-7, 0, 3] {
                for written in ALL_WRITTEN {
                    let relation = formed(&affine(a, 0, c), written, &constant(d));
                    let solutions = (-60..=60)
                        .map(|value| written_holds(a * value + c, written, d))
                        .collect::<Vec<_>>();
                    let spelling = format!("{a}x + {c} {written:?} {d}");
                    match by_solutions.entry(solutions) {
                        std::collections::hash_map::Entry::Occupied(first) => {
                            groups_with_two += 1;
                            assert_eq!(
                                &relation,
                                &first.get().1,
                                "`{spelling}` and `{}` have one solution set",
                                first.get().0
                            );
                        }
                        std::collections::hash_map::Entry::Vacant(slot) => {
                            slot.insert((spelling, relation));
                        }
                    }
                }
            }
        }
    }
    assert!(groups_with_two > 1000);
}

/// [REL-1] the canonical atom does not depend on how a comparison is
/// written: scaling both sides by a positive factor (2^100 included, past
/// `i128`), swapping the sides with the mirrored comparison, negating both
/// sides of an equality or disequality, or writing `a < b` as
/// `a + 1 <= b`, forms the atom the comparison forms. Each rewriting keeps
/// the integer solution set [OP-17].
#[test]
fn rewritings_that_keep_the_solution_set_keep_the_atom() {
    let huge = Num::from(1_i128 << 100);
    for a in -3..=3 {
        for b in -3..=3 {
            for c in -4..=4 {
                for right_x in [-2, 0, 5] {
                    let left = affine(a, b, c);
                    let right = times(right_x, &x());
                    for written in ALL_WRITTEN {
                        let expected = formed(&left, written, &right);
                        let spelling = format!("{a}x + {b}y + {c} {written:?} {right_x}x");
                        for scale in [Num::from(2_i128), Num::from(7_i128), huge.clone()] {
                            assert_eq!(
                                compare(&left.scaled(&scale), written, &right.scaled(&scale)),
                                expected,
                                "{spelling} scaled by {scale:?}"
                            );
                        }
                        assert_eq!(
                            formed(&right, mirrored(written), &left),
                            expected,
                            "{spelling} mirrored"
                        );
                        if matches!(written, Written::Equal | Written::NotEqual) {
                            let minus_one = Num::from(-1_i128);
                            assert_eq!(
                                formed(
                                    &left.scaled(&minus_one),
                                    written,
                                    &right.scaled(&minus_one)
                                ),
                                expected,
                                "{spelling} negated"
                            );
                        }
                        if written == Written::Less {
                            assert_eq!(
                                formed(&plus(&left, &constant(1)), Written::LessEqual, &right),
                                expected,
                                "{spelling} as <="
                            );
                        }
                    }
                }
            }
        }
    }
}

/// A deterministic sequence of 64-bit values (Knuth's MMIX generator).
struct Values(u64);

impl Values {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0
    }

    /// A signed value of up to `bits` bits, at least 1 in magnitude.
    fn signed(&mut self, bits: u32) -> i128 {
        let wide = (u128::from(self.next()) << 64) | u128::from(self.next());
        let length = 1 + u32::try_from(self.next() % u64::from(bits)).expect("small");
        let magnitude = i128::try_from(wide >> (128 - length))
            .expect("below 2^127")
            .max(1);
        if self.next().is_multiple_of(2) {
            magnitude
        } else {
            -magnitude
        }
    }

    /// A product of three such values: up to about 3 * `bits` bits.
    fn exact(&mut self, bits: u32) -> Num {
        Num::from(self.signed(bits))
            .times(&Num::from(self.signed(bits)))
            .times(&Num::from(self.signed(bits)))
    }
}

fn magnitude(value: &Num) -> Num {
    if value.is_negative() {
        value.neg()
    } else {
        value.clone()
    }
}

/// [REL-1] the exact integers the formation folds and divides with satisfy
/// the definitions of their operations on values of up to about 375 bits,
/// far past `i128`: a product divides exactly by its factor and not after
/// adding less than the factor, `div_ceil` is the least integer q with
/// q * d >= n, the divisor of g * a and g * b is |g| times that of a and b,
/// sums and differences undo each other, and zero has one form. The
/// reference is each operation's definition, checked through products and
/// orderings that the existing sample test compares with `i128`.
#[test]
fn exact_integers_satisfy_their_definitions_past_i128() {
    let mut values = Values(0x5eed);
    let zero = Num::ZERO;
    let one = Num::ONE;
    for round in 0..4000 {
        let n = values.exact(125);
        let d = values.exact(1 + u32::try_from(round % 125).expect("small"));
        // Exact division of a product by its factor, and its failure.
        let product = n.times(&d);
        assert_eq!(
            product.div_exact(&d),
            Some(n.clone()),
            "{n:?} * {d:?} / {d:?}"
        );
        assert_eq!(product.div_exact(&n), Some(d.clone()));
        // A multiple of d plus 1 or plus |d| - 1 is no multiple when |d| > 1.
        let below = magnitude(&d).minus(&one);
        if below > one {
            assert_eq!(product.plus(&one).div_exact(&d), None, "{product:?} + 1");
            assert_eq!(
                product.plus(&below).div_exact(&d),
                None,
                "{product:?} + {below:?}"
            );
        }
        // The ceiling: q * |d| >= n > (q - 1) * |d|.
        let positive = magnitude(&d);
        let q = n.div_ceil(&positive).expect("a positive divisor");
        assert!(
            q.times(&positive) >= n,
            "ceil({n:?} / {positive:?}) = {q:?} is too small"
        );
        assert!(
            q.minus(&one).times(&positive) < n,
            "ceil({n:?} / {positive:?}) = {q:?} is too large"
        );
        assert_eq!(n.div_ceil(&zero), None);
        assert_eq!(n.div_exact(&zero), None);
        // The divisor scales with a common factor.
        let (a, b) = (values.signed(40), values.signed(40));
        let common = values.exact(80);
        let expected = magnitude(&common).times(&Num::from(gcd(a, b)));
        assert_eq!(
            common
                .times(&Num::from(a))
                .gcd(&common.times(&Num::from(b))),
            expected
        );
        assert_eq!(common.gcd(&zero), magnitude(&common));
        // Sums, differences and zero.
        assert_eq!(n.plus(&d).minus(&d), n);
        assert_eq!(n.minus(&n), zero);
        assert_eq!(n.plus(&n.neg()), zero);
        assert!(!n.minus(&n).is_negative());
        assert_eq!(n.times(&zero), zero);
        assert!(!n.neg().times(&zero).is_negative());
        assert!(n < n.plus(&one));
        assert_eq!(n.neg().neg(), n);
    }
    // The ends of i128 and one past them.
    let top = Num::from(i128::MAX);
    assert_eq!(top.plus(&one).small(), None);
    assert_eq!(top.plus(&one).neg().small(), Some(i128::MIN));
    assert_eq!(Num::from(i128::MIN).minus(&one).small(), None);
}

/// A shared value is equal, ordered and hashed as the value it holds is,
/// whether two places hold one of it or each its own.
#[test]
fn a_shared_value_is_equal_and_ordered_as_its_value() {
    let linear = |key: &'static str, constant: i128| Linear {
        terms: vec![(key, Num::ONE)],
        constant: Num::from(constant),
    };
    let values = [
        linear("x", 0),
        linear("x", 1),
        linear("y", 0),
        linear("x", 0),
    ];
    let hashed = |shared: &Shared<Linear<&'static str>>| {
        let mut hasher = DefaultHasher::new();
        shared.hash(&mut hasher);
        hasher.finish()
    };
    for left in &values {
        for right in &values {
            let (one, other) = (Shared::new(left.clone()), Shared::new(right.clone()));
            assert_eq!(one.cmp(&other), left.cmp(right));
            assert_eq!(one == other, left == right);
            assert_eq!(hashed(&one) == hashed(&other), left == right);
        }
        let one = Shared::new(left.clone());
        assert!(one == one.clone());
    }
}

const U64: CheckedType = CheckedType::Integer(IntegerType::U64);
const F64: CheckedType = CheckedType::Float(FloatType::F64);

/// The row of `cvt.defined::<f64, u8>`.
fn narrowing() -> SelectedRow {
    SelectedRow {
        family: "cvt.defined",
        types: vec![F64, CheckedType::Integer(IntegerType::U8)],
    }
}

/// The environment of a clause of a function whose first parameter is a range reference over
/// elements of type `element`, its second, `at` or `i`, a `u64`, its result a `u64` `r`, and whose
/// row writes the first. It answers by the names the clause and its `define`s write, with no
/// checker behind it, so it also forms a clause the front end refuses before it forms the relation.
struct ByName<'unit> {
    tree: SyntaxView<'unit>,
    element: CheckedType,
}

impl ByName<'_> {
    /// The expression the `define` of `name` abbreviates.
    fn defined(&self, name: &str) -> Option<NodeId> {
        let defines = self
            .tree
            .descendants_with(self.tree.root(), Production::ContractDefine)
            .ok()?;
        let start = format!("define {name} =");
        let define = defines.into_iter().find(|node| {
            self.tree
                .source_spelling(*node)
                .is_ok_and(|text| text.starts_with(&start))
        })?;
        self.tree
            .first_child_with(define, Production::Relation)
            .ok()?
    }
}

impl Env for ByName<'_> {
    fn tree(&self) -> &SyntaxView<'_> {
        &self.tree
    }

    fn domain_side(&self) -> DomainSide {
        DomainSide::ProvedBefore
    }

    /// [MSR-3] the first parameter has an entry and an exit version, the
    /// second its one version at entry, and the result the exit's.
    fn version(&self, root: &Root, entry: bool) -> Option<Version> {
        match root {
            Root::Parameter(0) => Some(if entry { Version::Entry } else { Version::Exit }),
            Root::Parameter(_) => (!entry).then_some(Version::Entry),
            _ => (!entry).then_some(Version::Exit),
        }
    }

    fn binder(&self) -> Option<Root> {
        None
    }

    fn binder_declaration(&self, _: NodeId) -> Option<DeclarationId> {
        None
    }

    fn used_declaration(&self, _: NodeId) -> Option<DeclarationId> {
        None
    }

    fn pending_read(&self, _: NodeId) -> Option<PendingRead> {
        None
    }

    fn name(&self, _: NodeId, pbase: NodeId) -> Result<Name, Unanswered> {
        let text = self
            .tree
            .source_spelling(pbase)
            .map_err(|_| Unanswered::Malformed)?;
        if let Some(expression) = self.defined(&text) {
            return Ok(Name::Define(expression));
        }
        let (root, selected) = match text.as_str() {
            "r" => (Root::Result(0), Selected::Value(U64)),
            "at" | "i" => (Root::Parameter(1), Selected::Value(U64)),
            rows if rows == "rows" || rows.starts_with("entry(rows") => (
                Root::Parameter(0),
                Selected::Holder {
                    ty: self.element,
                    range: true,
                },
            ),
            _ => return Err(Unanswered::Malformed),
        };
        Ok(Name::Value { root, selected })
    }

    fn literal(&self, atom: NodeId, _: usize) -> Result<Literal, Unanswered> {
        let text = self
            .tree
            .source_spelling(atom)
            .map_err(|_| Unanswered::Malformed)?;
        let value = text
            .strip_suffix("_u64")
            .and_then(|digits| digits.parse().ok());
        Ok(Literal::Integer(value.ok_or(Unanswered::Malformed)?, U64))
    }

    fn step(
        &self,
        selected: Selected,
        suffix: NodeId,
        _: Option<NodeId>,
    ) -> Result<StepForm, Unanswered> {
        match (
            self.tree
                .place_suffix(suffix)
                .map_err(|_| Unanswered::Malformed)?,
            selected,
        ) {
            (PlaceSuffix::Dereference, Selected::Holder { ty, .. }) => {
                Ok(StepForm::Referent(Selected::Run(ty)))
            }
            (PlaceSuffix::Index { .. }, Selected::Run(ty)) => {
                Ok(StepForm::Element(Selected::Value(ty)))
            }
            (PlaceSuffix::Member(_), Selected::Run(_) | Selected::Value(_)) => {
                Ok(StepForm::Measure {
                    measure: CheckedMeasure::Length,
                    consumed: 1,
                })
            }
            _ => Err(Unanswered::Malformed),
        }
    }

    fn const_generic_name(&self, _: DeclarationId) -> Option<String> {
        None
    }

    fn const_field(&self, _: DeclarationId, _: &[u32]) -> Option<Num> {
        None
    }

    fn parts(&self, ty: CheckedType) -> Parts {
        if matches!(ty, CheckedType::Integer(_)) {
            Parts::Integer
        } else {
            Parts::Opaque
        }
    }

    fn argument(&self, _: CheckedType) -> bool {
        false
    }

    fn variant(&self, _: CheckedType, _: NodeId) -> Result<u32, Unanswered> {
        Err(Unanswered::Malformed)
    }

    fn call(&self, call: NodeId, _: &[CheckedType]) -> Result<CallForm, Unanswered> {
        let text = self
            .tree
            .source_spelling(call)
            .map_err(|_| Unanswered::Malformed)?;
        if text.starts_with("cvt::<f64, f64>") {
            Ok(CallForm::Widening(F64))
        } else if text.starts_with("cvt.defined::<f64, u8>") {
            Ok(CallForm::Domain(narrowing()))
        } else {
            Err(Unanswered::Malformed)
        }
    }

    fn infix(&self, _: NodeId, _: &[CheckedType]) -> Result<CallForm, Unanswered> {
        Err(Unanswered::Malformed)
    }
}

/// [MSR-3, REL-4] `entry(rows^[at].len)` and `entry(rows)^[at].len` are one
/// read, the length of the element `at` selects in `rows` as it was at entry,
/// and owe one subscript: `at`, at its one version, in the entry `rows`.
#[test]
fn a_subscript_inside_the_entry_former_and_after_it_form_one_read() {
    let clause = |written: &str| {
        let source = format!(
            "fn grown(rows: &[Slots<u8, 8>], at: u64) -> r: u64 writes(rows) contract {{\n  requires at < rows^.len;\n  ensures r <= {written};\n}} {{\n  return 0_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
        );
        with_resolved_semantics(source.as_bytes(), |resolved, _| {
            let env = ByName {
                tree: SyntaxView::new(resolved.syntax()).expect("the tree"),
                // The clause ends at a measure, so its rows' type is not asked.
                element: U64,
            };
            let node = env
                .tree
                .descendants_with(env.tree.root(), Production::Relation)
                .expect("the clauses")
                .into_iter()
                .find(|node| {
                    env.tree
                        .source_spelling(*node)
                        .is_ok_and(|text| text.contains(written))
                })
                .expect("the clause");
            let mut text = WrittenText::default();
            let formed = form_with_text(node, &env, &mut text).expect("the relation forms");
            let subscripts = text
                .subscripts
                .into_iter()
                .map(|owed| (owed.base, owed.offset))
                .collect::<Vec<_>>();
            (formed, subscripts)
        })
    };
    let read = |root, version, steps| Read {
        root: Root::Parameter(root),
        steps,
        version,
        domain: DomainSide::ProvedBefore,
    };
    let at = Linear::term(read(1, Version::Entry, Vec::new()));
    let rows = read(0, Version::Entry, vec![Step::Referent]);
    let width = read(
        0,
        Version::Entry,
        vec![
            Step::Referent,
            Step::Index(Shared::new(at.clone())),
            Step::Measure(CheckedMeasure::Length),
        ],
    );
    let result = Read {
        root: Root::Result(0),
        ..read(0, Version::Exit, Vec::new())
    };
    let expected = Formed::Plain(compare(
        &Sum::term(result),
        Written::LessEqual,
        &Sum::term(width),
    ));
    for written in ["entry(rows^[at].len)", "entry(rows)^[at].len"] {
        let (formed, subscripts) = clause(written);
        assert_eq!(formed, expected, "{written}");
        assert_eq!(subscripts, [(rows.clone(), at.clone())], "{written}");
    }
}

/// [REL-2, STATE-3] a float's conversion within its type is a row wherever it
/// is written, so a subscript below its operand is the sum the program
/// computes, a row too, and not the relation's exact integer.
#[test]
fn a_float_s_conversion_within_its_type_reads_the_program_s_subscript() {
    let clause = "cvt.defined::<f64, u8>(same)";
    let source = format!(
        "fn grown(rows: &[f64], i: u64) -> r: u64 writes(rows) contract {{\n  define at = i + 1_u64;\n  define same = cvt::<f64, f64>(rows^[at]);\n  requires {clause};\n}} {{\n  return 0_u64;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
    );
    let formed = with_resolved_semantics(source.as_bytes(), |resolved, _| {
        let env = ByName {
            tree: SyntaxView::new(resolved.syntax()).expect("the tree"),
            element: F64,
        };
        let node = env
            .tree
            .descendants_with(env.tree.root(), Production::Relation)
            .expect("the clauses")
            .into_iter()
            .find(|node| {
                env.tree
                    .source_spelling(*node)
                    .is_ok_and(|text| text == clause)
            })
            .expect("the clause");
        form_with_text(node, &env, &mut WrittenText::default()).expect("the relation forms")
    });
    let read = |root, version, steps| Read {
        root,
        steps,
        version,
        domain: DomainSide::ProvedBefore,
    };
    let applied = |family, types, operands| {
        let root = Root::Apply(Shared::new(Application {
            row: SelectedRow { family, types },
            operands,
        }));
        Linear::term(read(root, Version::AtPoint, Vec::new()))
    };
    let i = Linear::term(read(Root::Parameter(1), Version::Entry, Vec::new()));
    let one = Linear {
        terms: Vec::new(),
        constant: Num::ONE,
    };
    let at = applied("+", vec![U64], vec![i, one]);
    let element = read(
        Root::Parameter(0),
        Version::Exit,
        vec![Step::Referent, Step::Index(Shared::new(at))],
    );
    let expected = Relation::Atom(Atom::Domain(DomainAtom {
        row: narrowing(),
        operands: vec![applied("cvt", vec![F64, F64], vec![Linear::term(element)])],
        positive: true,
    }));
    assert_eq!(formed, Formed::Plain(expected));
}

/// [REL-1] how many parts a type has is counted once for each type, so each
/// more level of a struct of two structs of the level below asks for one more
/// type, though it has twice the parts.
#[test]
fn a_level_of_nested_structs_adds_one_type_to_count() {
    let word = CheckedType::Integer(crate::semantic::model::IntegerType::U64);
    let level = |level: u32| CheckedType::Nominal(crate::semantic::model::NominalId(level));
    let asked = |top: u32| {
        let count = std::cell::Cell::new(0_u32);
        let types = |ty| {
            count.set(count.get() + 1);
            match ty {
                CheckedType::Nominal(id) if id.0 == 0 => Parts::Struct(vec![(0, word), (1, word)]),
                CheckedType::Nominal(id) => {
                    Parts::Struct(vec![(0, level(id.0 - 1)), (1, level(id.0 - 1))])
                }
                _ => Parts::Integer,
            }
        };
        let side = |root| Read {
            root: Root::Parameter(root),
            steps: Vec::new(),
            version: Version::Entry,
            domain: DomainSide::ProvedBefore,
        };
        let parts =
            equality_parts(&side(0), &side(1), level(top), &types).expect("an equality type");
        (
            parts.len(),
            parts.iter().any(|part| part.relation.names_unlisted()),
            count.get(),
        )
    };
    // 2^12 parts are listed, 2^13 are not.
    assert_eq!((asked(11).0, asked(11).1), (4096, false));
    let (deep, deeper) = (asked(12), asked(13));
    assert_eq!((deep.0, deep.1, deeper.0, deeper.1), (1, true, 1, true));
    assert_eq!(deeper.2 - deep.2, 1, "{deep:?}, {deeper:?}");
    assert_eq!(asked(60).2 - deeper.2, 47);
}
