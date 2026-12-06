//! The canonical comparison atom [REL-1]: one relation, one atom.

use super::*;

fn x() -> Sum<&'static str> {
    Sum::term("x")
}

fn y() -> Sum<&'static str> {
    Sum::term("y")
}

fn constant(value: i128) -> Sum<&'static str> {
    Sum::constant(Exact::from(value))
}

/// `scale * sum`.
fn times(scale: i128, sum: &Sum<&'static str>) -> Sum<&'static str> {
    sum.scaled(&Exact::from(scale))
}

fn plus(left: &Sum<&'static str>, right: &Sum<&'static str>) -> Sum<&'static str> {
    let mut sum = left.clone();
    sum.add_scaled(right, &Exact::one());
    sum
}

fn minus(left: &Sum<&'static str>, right: &Sum<&'static str>) -> Sum<&'static str> {
    let mut sum = left.clone();
    sum.add_scaled(right, &Exact::from(-1_i128));
    sum
}

fn formed(left: &Sum<&'static str>, written: Written, right: &Sum<&'static str>) -> Relation<&'static str> {
    compare(left, written, right).expect("fits i128")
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
    let first = formed(&minus(&plus(&x(), &x()), &times(2, &y())), Written::Greater, &constant(3));
    let second = formed(&minus(&times(2, &x()), &times(2, &y())), Written::GreaterEqual, &constant(4));
    let third = formed(&minus(&x(), &y()), Written::GreaterEqual, &constant(2));
    assert_eq!(first, second);
    assert_eq!(second, third);
    let atom = atom(&third);
    assert_eq!(atom.terms(), &[("x", -1), ("y", 1)]);
    assert_eq!((atom.constant(), atom.op()), (2, CompareOp::Le));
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
    assert_eq!(formed(&x(), Written::Equal, &y()), formed(&y(), Written::Equal, &x()));
    assert_eq!(formed(&x(), Written::NotEqual, &y()), formed(&y(), Written::NotEqual, &x()));
    assert_eq!(atom(&formed(&y(), Written::Equal, &x())).terms(), &[("x", 1), ("y", -1)]);
    assert_ne!(formed(&x(), Written::Equal, &y()), formed(&x(), Written::NotEqual, &y()));
}

#[test]
fn a_comparison_without_terms_or_with_an_indivisible_constant_is_decided() {
    assert_eq!(formed(&times(2, &x()), Written::Equal, &constant(3)), Relation::False);
    assert_eq!(formed(&times(2, &x()), Written::NotEqual, &constant(3)), Relation::True);
    assert_eq!(formed(&minus(&x(), &x()), Written::LessEqual, &constant(3)), Relation::True);
    assert_eq!(formed(&constant(4), Written::Less, &constant(4)), Relation::False);
    // An equality whose constant the divisor divides stays an atom.
    assert_eq!(
        formed(&times(2, &x()), Written::Equal, &constant(4)),
        formed(&x(), Written::Equal, &constant(2))
    );
}

#[test]
fn coefficients_beyond_i128_form_when_their_divisor_brings_them_back() {
    // 2^127 * x <= 2^127 * y is x - y <= 0.
    let big = Exact::from(1_i128 << 126).times(&Exact::from(2_i128));
    let relation = compare(&x().scaled(&big), Written::LessEqual, &y().scaled(&big)).expect("fits");
    assert_eq!(relation, formed(&x(), Written::LessEqual, &y()));
    // (2^64 - 1) * ((2^64 - 1) * 1) - (2^64 - 1) * (2^63 * 1) <= x forms
    // with the exact constant, though its first product passes i128.
    let max = Exact::from(i128::from(u64::MAX));
    let mut side = Sum::constant(max.times(&max));
    side.add_scaled(&constant(1 << 63), &max.neg());
    let relation = compare(&side, Written::LessEqual, &x()).expect("fits");
    assert_eq!(atom(&relation).constant(), i128::from(u64::MAX) * ((1 << 63) - 1));
    // A final constant of 2^127 with coprime coefficients does not fit.
    let mut over = x();
    over.add_scaled(&Sum::constant(big), &Exact::one());
    assert_eq!(compare(&over, Written::LessEqual, &y()), Err(OverI128));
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
                types: vec![CheckedType::Integer(super::super::super::model::IntegerType::U64)],
            },
            operands: vec![plus(&x(), &constant(1)).linear().expect("fits"), y().linear().expect("fits")],
            positive: true,
        })),
        formed(&times(3, &x()), Written::Equal, &times(6, &y())),
    ]);
    let mapped = relation
        .map_keys(&mut |_key: &&str| Linear {
            terms: vec![("v", 1)],
            constant: 0,
        })
        .expect("fits");
    let Relation::And(parts) = mapped else {
        panic!("an And maps to an And");
    };
    assert_eq!(parts[0], Relation::True);
    let Relation::Atom(Atom::Domain(domain)) = &parts[1] else {
        panic!("a domain atom maps to a domain atom");
    };
    assert_eq!(domain.operands[0], Linear { terms: vec![("v", 1)], constant: 1 });
    // 3v == 6v is v == 0 once formed again.
    assert_eq!(
        parts[2],
        compare(&Sum::term("v"), Written::Equal, &Sum::constant(Exact::default())).expect("fits")
    );
}
