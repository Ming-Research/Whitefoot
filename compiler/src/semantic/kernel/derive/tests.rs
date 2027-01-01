//! The derivation's decision over finite problems, one test per sentence of
//! DER-1's theory and decision. Problems with a join's choice are also
//! checked against an enumeration of integer valuations over a small box:
//! where the decision says contradictory, no valuation in the box may
//! satisfy the problem.

use std::collections::BTreeMap;

use super::super::number::Num;
use super::super::relation::{self, Shared};
use super::super::state::StateFailure;
use super::held::Held;
use super::instances::{
    ATOMS, AtInstance, Ceiling, Clause, Conclusion, INSTANCES, Key, Reads, Stated, Template,
    TemplateLiteral,
};
use super::literal::{AtomId, Lin, Literal, Rel};
use super::search::{Choice, Given, JoinChoice, Problem, Rule, Verdict};
use super::theory::{AtomKind, Theory, TheoryWork, Unit};

mod levels;
mod near;
mod properties;
mod reference;

fn n(value: i128) -> Num {
    Num::from(value)
}

fn x(atom: AtomId) -> Lin {
    Lin::atom(atom)
}

fn c(value: i128) -> Lin {
    Lin::constant(n(value))
}

/// `sum coefficient * atom + constant`.
fn lin(terms: &[(AtomId, i128)], constant: i128) -> Lin {
    Lin::of(
        terms.iter().map(|(atom, value)| (*atom, n(*value))),
        n(constant),
    )
}

fn given(literals: Vec<Literal>) -> Vec<Given> {
    literals
        .into_iter()
        .map(|literal| Given {
            literal,
            reaches: true,
        })
        .collect()
}

fn plain(count: usize) -> Vec<AtomKind> {
    vec![AtomKind::Plain; count]
}

fn verdict(problem: &Problem) -> Verdict {
    problem.decide().0
}

fn contradictory(problem: &Problem) -> bool {
    verdict(problem) == Verdict::Contradictory
}

/// Whether some valuation of the atoms in `-span..=span` satisfies every
/// literal given, one alternative of every choice, and every rule.
fn has_model_in_box(problem: &Problem, span: i128) -> bool {
    let count = problem.atoms.len();
    let mut values = vec![-span; count];
    loop {
        let value_of = |lin: &Lin| {
            lin.terms
                .iter()
                .fold(lin.constant.clone(), |sum, (atom, coefficient)| {
                    sum.plus(&coefficient.times(&n(values[*atom as usize])))
                })
        };
        let holds = |literal: &Literal| {
            let value = value_of(&literal.lin);
            match &literal.rel {
                Rel::Le => value <= Num::ZERO,
                Rel::Eq => value.is_zero(),
                Rel::Ne => !value.is_zero(),
                Rel::Excluded(set) => set.binary_search(&value).is_err(),
                Rel::Included(set) => set.binary_search(&value).is_ok(),
                Rel::Domain { .. } => true,
            }
        };
        // Reads of one version at equal subscripts are one value.
        let congruent = problem.atoms.iter().enumerate().all(|(first, kind)| {
            problem
                .atoms
                .iter()
                .enumerate()
                .all(|(second, other)| match (kind, other) {
                    (
                        AtomKind::Read { base, subscripts },
                        AtomKind::Read {
                            base: other_base,
                            subscripts: other_subscripts,
                        },
                    ) if base == other_base
                        && subscripts.len() == other_subscripts.len()
                        && subscripts
                            .iter()
                            .zip(other_subscripts)
                            .all(|(left, right)| value_of(left) == value_of(right)) =>
                    {
                        values[first] == values[second]
                    }
                    _ => true,
                })
        });
        if congruent
            && problem.given.iter().all(|given| holds(&given.literal))
            && problem.choices.iter().all(|choice| {
                choice
                    .alternatives
                    .iter()
                    .any(|alternative| alternative.iter().all(holds))
            })
            && problem
                .rules
                .iter()
                .all(|rule| !rule.guards.iter().all(holds) || rule.conclusions.iter().all(holds))
        {
            return true;
        }
        let mut position = 0;
        loop {
            if position == count {
                return false;
            }
            if values[position] < span {
                values[position] += 1;
                break;
            }
            values[position] = -span;
            position += 1;
        }
    }
}

/// [DER-1] step 3: the equalities are solved over the integers, so
/// `x == 3z, x == -2y, x == 3` has no integer solution in either order.
#[test]
fn equalities_with_no_integer_solution_are_contradictory_in_every_order() {
    let (x0, y, z) = (0, 1, 2);
    let literals = [
        Literal::equal(&x(x0), &lin(&[(z, 3)], 0)),
        Literal::equal(&x(x0), &lin(&[(y, -2)], 0)),
        Literal::equal(&x(x0), &c(3)),
    ];
    for order in [[0, 1, 2], [2, 1, 0], [1, 2, 0]] {
        let problem = Problem {
            atoms: plain(3),
            given: given(order.iter().map(|index| literals[*index].clone()).collect()),
            ..Problem::default()
        };
        assert!(contradictory(&problem), "order {order:?}");
    }
    // `2x + 4y == 1`: no integer solution, though a rational one.
    let problem = Problem {
        atoms: plain(2),
        given: given(vec![Literal::equal(&lin(&[(0, 2), (1, 4)], 0), &c(1))]),
        ..Problem::default()
    };
    assert!(contradictory(&problem));
    // `3x + 5y == 1` has one, found by renaming with no unit coefficient.
    let problem = Problem {
        atoms: plain(2),
        given: given(vec![Literal::equal(&lin(&[(0, 3), (1, 5)], 0), &c(1))]),
        ..Problem::default()
    };
    assert!(!contradictory(&problem));
}

/// [DER-1] step 3: parity is kept by integer solving: `i == 2k`,
/// `j == 2m + 1`, `i == j` is contradictory.
#[test]
fn parity_of_solved_equalities_refutes() {
    let (i, j, k, m) = (0, 1, 2, 3);
    let problem = Problem {
        atoms: plain(4),
        given: given(vec![
            Literal::equal(&x(i), &lin(&[(k, 2)], 0)),
            Literal::equal(&x(j), &lin(&[(m, 2)], 1)),
            Literal::equal(&x(i), &x(j)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&problem));
}

/// [DER-1] step 3: two reads of one version whose subscripts agree at
/// every solution are one value; reads at subscripts held apart are not.
#[test]
fn reads_at_solved_equal_subscripts_are_one_value() {
    let (i, j, first, second) = (0, 1, 2, 3);
    let atoms = vec![
        AtomKind::Plain,
        AtomKind::Plain,
        AtomKind::Read {
            base: 7,
            subscripts: vec![x(i)],
        },
        AtomKind::Read {
            base: 7,
            subscripts: vec![lin(&[(j, 1)], -1)],
        },
    ];
    let problem = |relation: Literal| Problem {
        atoms: atoms.clone(),
        given: given(vec![
            relation,
            Literal::equal(&x(first), &c(5)),
            Literal::equal(&x(second), &c(6)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&problem(Literal::equal(
        &x(i),
        &lin(&[(j, 1)], -1)
    ))));
    // Held apart at a constant difference: consistent.
    assert!(!contradictory(&problem(Literal::equal(&x(i), &x(j)))));
    // Neither: the read pair splits into equal and apart, and apart is open.
    assert!(!contradictory(&problem(Literal::at_most(&x(i), &x(j)))));
    // Equal subscripts forced by bounds alone: the split refutes the equal
    // case and the apart case alike when the values must also agree.
    let forced = Problem {
        atoms: atoms.clone(),
        given: given(vec![
            Literal::at_most(&x(i), &lin(&[(j, 1)], -1)),
            Literal::at_most(&lin(&[(j, 1)], -1), &x(i)),
            Literal::equal(&x(first), &c(5)),
            Literal::equal(&x(second), &c(6)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&forced));
}

/// [DER-1] step 3 and step 4: an excluded expression fixed to a member is
/// contradictory, and an open exclusion splits into its nonempty gaps.
#[test]
fn exclusions_refute_at_a_member_and_split_over_their_gaps() {
    let v = 0;
    let fixed = |value| Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::excluded(x(v), [n(1), n(2), n(3)]),
            Literal::equal(&x(v), &c(value)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&fixed(2)));
    assert!(
        !contradictory(&fixed(5)),
        "a solved constant outside the set"
    );
    // 1 <= v <= 3 and v outside {1, 2, 3}: every gap is refuted.
    let boxed = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::excluded(x(v), [n(3), n(1), n(2)]),
            Literal::at_most(&c(1), &x(v)),
            Literal::at_most(&x(v), &c(3)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&boxed));
    assert!(!has_model_in_box(&boxed, 4));
    // 1 <= v <= 3 outside {1, 3}: the gap between them holds 2.
    let gap = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::excluded(x(v), [n(1), n(3)]),
            Literal::at_most(&c(1), &x(v)),
            Literal::at_most(&x(v), &c(3)),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&gap));
    // The empty set excludes nothing.
    let empty = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::excluded(x(v), []),
            Literal::equal(&x(v), &c(0)),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&empty));
}

/// [DER-1] step 3: a domain atom and the atom with the same components and
/// the other polarity are contradictory together, and only together.
#[test]
fn a_domain_atom_contradicts_its_other_polarity() {
    let both = Problem {
        given: given(vec![
            Literal::domain(4, Vec::<Lin>::new(), true),
            Literal::domain(4, Vec::<Lin>::new(), false),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&both));
    let other_row = Problem {
        given: given(vec![
            Literal::domain(4, Vec::<Lin>::new(), true),
            Literal::domain(5, Vec::<Lin>::new(), false),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&other_row));
}

/// [DER-1] step 3: an exclusion and the negation of an exclusion with the
/// same set are contradictory together where their expressions agree at every
/// solution, by an equality too, whichever comes first; for another set or
/// another value they are not. The theory step finds it asked of the whole
/// set and of literals added one by one, with no case tried.
#[test]
fn an_exclusion_contradicts_its_negation() {
    let (v, w) = (0, 1);
    let outside = Literal::excluded(x(v), [n(1), n(4)]);
    let within = |value, set: [i128; 2]| Literal::included(value, set.map(n));
    let one_more = Literal::equal(&x(w), &lin(&[(v, 1)], 0));
    let cases = [
        (vec![outside.clone(), within(x(v), [1, 4])], true),
        (
            vec![outside.clone(), one_more.clone(), within(x(w), [1, 4])],
            true,
        ),
        (vec![outside.clone(), within(x(w), [1, 4]), one_more], true),
        (vec![outside.clone(), within(x(v), [1, 5])], false),
        (vec![outside, within(x(w), [1, 4])], false),
    ];
    let atoms = plain(2);
    let theory = Theory { atoms: &atoms };
    for (literals, expected) in cases {
        for literals in [literals.clone(), literals.into_iter().rev().collect()] {
            let units = literals
                .iter()
                .cloned()
                .map(Unit::given)
                .collect::<Vec<_>>();
            let whole = theory
                .contradiction(&units, &mut TheoryWork::default())
                .is_some();
            assert_eq!(whole, expected, "{literals:?}");
            let bounded = theory.bounds(&units, &x(v), &mut TheoryWork::default());
            assert_eq!(bounded.is_none(), expected, "{literals:?}");
            let mut held = Held::new(&atoms);
            let mut added = false;
            for unit in &units {
                added = added
                    || held
                        .add(
                            [(&unit.literal, &unit.tags)],
                            false,
                            None,
                            &mut TheoryWork::default(),
                        )
                        .is_some();
            }
            assert_eq!(added, expected, "one by one: {literals:?}");
        }
    }
}

/// [DER-1] step 3: the components of two domain atoms are the same where they
/// agree at every solution, whether an equality or two reads at one subscript
/// makes them so, given or in the one case left of a choice; a trial's
/// equality refutes with them too.
#[test]
fn a_domain_atom_s_operands_are_compared_over_the_solutions() {
    // Atoms 0 to 2 are plain; 3 and 4 read one version at 0 + 1 and at 1.
    let atoms = || {
        let read = |subscript| AtomKind::Read {
            base: 0,
            subscripts: vec![subscript],
        };
        vec![
            AtomKind::Plain,
            AtomKind::Plain,
            AtomKind::Plain,
            read(lin(&[(0, 1)], 1)),
            read(x(1)),
        ]
    };
    let opposed = |left: Lin, right: Lin| {
        vec![
            Literal::domain(4, [left, x(2)], true),
            Literal::domain(4, [right, x(2)], false),
        ]
    };
    let next = Literal::equal(&x(1), &lin(&[(0, 1)], 1));
    let problem = |literals: Vec<Literal>, choices: Vec<Choice>| Problem {
        atoms: atoms(),
        given: given(literals),
        choices,
        ..Problem::default()
    };
    for (left, right) in [(lin(&[(0, 1)], 1), x(1)), (x(3), x(4))] {
        let pair = opposed(left, right);
        let with = [pair.as_slice(), std::slice::from_ref(&next)].concat();
        let mut last = with.clone();
        last.rotate_right(1);
        for literals in [with, last] {
            assert!(
                contradictory(&problem(literals.clone(), Vec::new())),
                "{literals:?}"
            );
        }
        assert!(
            !contradictory(&problem(pair.clone(), Vec::new())),
            "{pair:?}"
        );
        // The equality is the one case left of a choice, and not where two are.
        let choice = |other: Literal| {
            vec![Choice {
                alternatives: vec![vec![next.clone()], vec![other]],
                join: None,
            }]
        };
        let far = Literal::equal(&x(2), &c(5));
        let low = Literal::at_most(&x(2), &c(4));
        let one_left = [pair.as_slice(), std::slice::from_ref(&low)].concat();
        assert!(
            contradictory(&problem(one_left, choice(far.clone()))),
            "{pair:?}"
        );
        assert!(
            !contradictory(&problem(pair.clone(), choice(far))),
            "{pair:?}"
        );
    }
    let apart = opposed(lin(&[(0, 1)], 2), x(1));
    assert!(!contradictory(&problem(
        [apart.as_slice(), &[next]].concat(),
        Vec::new()
    )));
}

/// [REL-1, DER-1] the equality of two values compared whole is one atom in
/// either order of the two, holds where they are one value at every solution,
/// and follows from nothing else: not from two others that share a value.
#[test]
fn a_whole_equality_holds_of_one_value_and_follows_from_no_two_others() {
    let whole = |left, right, equal| Literal::whole(x(left), x(right), equal);
    let one = |left, right| Literal::equal(&x(left), &x(right));
    let decided = [
        (vec![whole(0, 1, true), whole(1, 0, false)], true),
        (vec![whole(0, 0, false)], true),
        (vec![whole(0, 1, false), one(0, 1)], true),
        (vec![whole(0, 1, true), whole(0, 2, false), one(1, 2)], true),
        // The value the two are of stands on the other side after the equality.
        (vec![whole(0, 1, true), whole(1, 2, false), one(0, 2)], true),
        (vec![whole(0, 1, false)], false),
        (vec![whole(0, 1, true), Literal::below(&x(0), &x(1))], false),
        (
            vec![whole(0, 1, true), whole(1, 2, true), whole(0, 2, false)],
            false,
        ),
        (
            vec![whole(0, 1, true), whole(2, 3, false), one(0, 2)],
            false,
        ),
    ];
    for (literals, expected) in decided {
        for first in 0..literals.len() {
            let mut literals = literals.clone();
            literals.rotate_left(first);
            let units = literals
                .iter()
                .cloned()
                .map(Unit::given)
                .collect::<Vec<_>>();
            let atoms = plain(4);
            let theory = Theory { atoms: &atoms }.contradiction(&units, &mut TheoryWork::default());
            assert_eq!(theory.is_some(), expected, "{literals:?}");
            // The last literal as the one case left of a choice.
            let mut given_first = literals.clone();
            let last = given_first.pop().expect("a literal");
            let left = vec![Choice {
                alternatives: vec![vec![last], vec![Literal::at_most(&c(1), &c(0))]],
                join: None,
            }];
            for (literals, choices) in [(literals.clone(), Vec::new()), (given_first, left)] {
                let problem = Problem {
                    atoms: atoms.clone(),
                    given: given(literals),
                    choices,
                    ..Problem::default()
                };
                assert_eq!(
                    contradictory(&problem),
                    expected,
                    "{:?} {:?}",
                    problem.given,
                    problem.choices
                );
            }
        }
    }
}

/// [DER-1] step 4: a domain atom names its operands, so the choice of a join
/// that defines one of them is near.
#[test]
fn a_domain_atom_makes_the_join_of_an_operand_near() {
    let (joined, other, first, second) = (0, 1, 2, 3);
    let passed = |value| vec![Literal::equal(&x(joined), &x(value))];
    let problem = |known: Vec<Literal>| Problem {
        atoms: plain(4),
        given: given(known),
        choices: vec![join_choice(
            1,
            0,
            vec![joined],
            vec![passed(first), passed(second)],
        )],
        ..Problem::default()
    };
    let whole = |left, right, equal| Literal::whole(x(left), x(right), equal);
    let table = |left, right, positive| Literal::domain(4, [x(left), x(right)], positive);
    for of in [&whole as &dyn Fn(AtomId, AtomId, bool) -> Literal, &table] {
        let denied = of(joined, other, false);
        assert!(contradictory(&problem(vec![
            denied.clone(),
            of(first, other, true),
            of(second, other, true)
        ])));
        assert!(!contradictory(&problem(vec![
            denied,
            of(first, other, true)
        ])));
    }
    // A whole equality's two values stand in either order.
    assert!(contradictory(&problem(vec![
        whole(other, joined, false),
        whole(first, other, true),
        whole(other, second, true)
    ])));
}

/// [DER-1] step 3: each inequality is tightened as it is written and
/// Fourier-Motzkin tightens nothing it derives: `z <= x, z <= 1 - x`,
/// `z >= w, z >= 1 - w` has the rational solution 1/2 and no integer one,
/// and the theory leaves it consistent.
#[test]
fn derived_inequalities_are_not_tightened_again() {
    let (z, x0, w) = (0, 1, 2);
    let problem = Problem {
        atoms: plain(3),
        given: given(vec![
            Literal::at_most(&x(z), &x(x0)),
            Literal::at_most(&x(z), &lin(&[(x0, -1)], 1)),
            Literal::at_most(&x(w), &x(z)),
            Literal::at_most(&lin(&[(w, -1)], 1), &x(z)),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&problem));
    assert!(
        !has_model_in_box(&problem, 3),
        "no integer solution, as the test claims"
    );
    // A literal written with a common divisor is tightened: 2z <= 1 is z <= 0.
    let written = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::at_most(&lin(&[(z, 2)], 0), &c(1)),
            Literal::at_most(&c(1), &x(z)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&written));
}

/// [DER-1] step 3: a bound whose end value a disequality or an exclusion
/// excludes is strict, whichever way either is written, and again where the
/// next value is excluded too. A disequality that holds of every integer
/// makes no bound strict.
#[test]
fn a_bound_whose_end_value_is_excluded_is_strict() {
    let (v, w) = (0, 1);
    let atoms = plain(2);
    let theory = Theory { atoms: &atoms };
    let bounds = |literals: Vec<Literal>, form: Lin| {
        let units = literals.into_iter().map(Unit::given).collect::<Vec<_>>();
        theory
            .bounds(&units, &form, &mut TheoryWork::default())
            .expect("consistent facts")
    };
    let at_most_one = Literal::at_most(&x(v), &c(1));
    let highest = |excluded: Literal| bounds(vec![at_most_one.clone(), excluded], x(v)).1;
    // 2v != 2 is v != 1, written either way; 2v != 3 always holds.
    assert_eq!(
        highest(Literal::unequal(&lin(&[(v, 2)], 0), &c(2))),
        Some(n(0))
    );
    assert_eq!(
        highest(Literal::unequal(&c(2), &lin(&[(v, 2)], 0))),
        Some(n(0))
    );
    assert_eq!(
        highest(Literal::unequal(&lin(&[(v, 2)], 0), &c(3))),
        Some(n(1))
    );
    // 2v <= 3 is v <= 1 before it is made strict.
    let halved = Literal::at_most(&lin(&[(v, 2)], 0), &c(3));
    assert_eq!(
        bounds(vec![halved, Literal::unequal(&x(v), &c(1))], x(v)).1,
        Some(n(0))
    );
    // An excluded set takes the bound past 1 and 0, and not past -2.
    assert_eq!(
        highest(Literal::excluded(x(v), [n(1), n(0), n(-2)])),
        Some(n(-1))
    );
    assert_eq!(
        highest(Literal::excluded(lin(&[(v, -3)], 1), [n(-2), n(5)])),
        Some(n(0))
    );
    // A lower bound, over two atoms, is raised.
    let sum = lin(&[(v, 1), (w, 1)], 0);
    let least = bounds(
        vec![Literal::at_most(&c(4), &sum), Literal::unequal(&sum, &c(4))],
        sum.clone(),
    )
    .0;
    assert_eq!(least, Some(n(5)));
    // The theory step alone finds the two contradictory, with no case tried.
    let units = [
        at_most_one,
        Literal::unequal(&x(v), &c(1)),
        Literal::at_most(&c(1), &x(v)),
    ]
    .map(Unit::given);
    assert!(
        theory
            .contradiction(&units, &mut TheoryWork::default())
            .is_some()
    );
    let loose = [
        Literal::at_most(&x(v), &c(1)),
        Literal::unequal(&lin(&[(v, 2)], 0), &c(3)),
        Literal::at_most(&c(1), &x(v)),
    ]
    .map(Unit::given);
    assert!(
        theory
            .contradiction(&loose, &mut TheoryWork::default())
            .is_none()
    );
}

/// [DER-1] step 4: a disequality splits as `<` and `>`.
#[test]
fn a_disequality_splits_into_its_two_sides() {
    let v = 0;
    let problem = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::unequal(&x(v), &c(1)),
            Literal::at_most(&c(1), &x(v)),
            Literal::at_most(&x(v), &c(1)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&problem));
    let open = Problem {
        atoms: plain(1),
        given: given(vec![
            Literal::unequal(&x(v), &c(1)),
            Literal::at_most(&c(0), &x(v)),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&open));
}

/// [DER-1] step 4: a rule asserts its conclusions once the literals entail
/// its premises, and not before.
#[test]
fn a_rule_fires_only_on_entailed_premises() {
    let (a, b) = (0, 1);
    let rule = Rule {
        condition: Vec::new(),
        under: None,
        guards: vec![Literal::at_most(&c(3), &x(a))],
        conclusions: vec![Literal::equal(&x(b), &c(0))],
    };
    let with = |lower| Problem {
        atoms: plain(2),
        given: given(vec![
            Literal::at_most(&c(lower), &x(a)),
            Literal::at_most(&c(1), &x(b)),
        ]),
        rules: vec![rule.clone()],
        ..Problem::default()
    };
    assert!(contradictory(&with(4)));
    assert!(!contradictory(&with(2)));
}

fn join_choice(
    join: u32,
    order: usize,
    names: Vec<AtomId>,
    alternatives: Vec<Vec<Literal>>,
) -> Choice {
    Choice {
        alternatives,
        join: Some(JoinChoice { join, order, names }),
    }
}

/// [DER-1] step 4: a near join's choice is probed, and a choice left with
/// one case adds it; a join that is not near stays undecided and is named.
#[test]
fn a_near_join_is_probed_and_one_that_is_not_near_is_named() {
    let (s, v, w) = (0, 1, 2);
    let choice = |names| {
        join_choice(
            9,
            1,
            names,
            vec![
                vec![Literal::equal(&x(s), &c(0)), Literal::equal(&x(v), &c(1))],
                vec![Literal::equal(&x(s), &c(1)), Literal::equal(&x(v), &c(2))],
            ],
        )
    };
    // v >= 2 names v: the choice is near, and probing keeps the second
    // case.
    let near = Problem {
        atoms: plain(3),
        given: given(vec![Literal::at_most(&c(2), &x(v))]),
        choices: vec![choice(vec![v])],
        ..Problem::default()
    };
    assert_eq!(near.decide().0, Verdict::Open { undecided: vec![] });
    // The root's probing alone decides it.
    let (undecided, work) = near.undecided();
    assert_eq!(undecided, Vec::<u32>::new());
    assert_eq!(work.decided_by_probes, 1);
    // With s != 1 beside it, probing refutes both cases.
    let mut refuted = near.clone();
    refuted
        .given
        .extend(given(vec![Literal::unequal(&x(s), &c(1))]));
    assert!(contradictory(&refuted));
    assert!(!has_model_in_box(&refuted, 3));
    // A choice that names only w, which nothing reaches, is not probed.
    let far = Problem {
        atoms: plain(3),
        given: given(vec![Literal::at_most(&c(2), &x(v))]),
        choices: vec![choice(vec![w])],
        ..Problem::default()
    };
    assert_eq!(far.decide().0, Verdict::Open { undecided: vec![9] });
}

/// [DER-1] step 4: a join's choice is probed and no item. Each case
/// of x's join, `x != y` and `z != w`, is consistent in the theory with
/// `x <= z <= y <= w <= x`: no bound there is of either difference, so none
/// is made strict, and only a trial of its disequality's sides refutes it. The
/// decision leaves the problem open, naming the join, though no valuation
/// satisfies it; the same cases as a choice that is no join's are tried, and
/// refute.
#[test]
fn a_join_s_choice_is_probed_and_never_split() {
    let (x0, y, z, w) = (0, 1, 2, 3);
    let problem = Problem {
        atoms: plain(4),
        given: given(vec![
            Literal::at_most(&x(x0), &x(z)),
            Literal::at_most(&x(z), &x(y)),
            Literal::at_most(&x(y), &x(w)),
            Literal::at_most(&x(w), &x(x0)),
        ]),
        choices: vec![join_choice(
            3,
            0,
            vec![x0],
            vec![
                vec![Literal::unequal(&x(x0), &x(y))],
                vec![Literal::unequal(&x(z), &x(w))],
            ],
        )],
        ..Problem::default()
    };
    assert_eq!(problem.decide().0, Verdict::Open { undecided: vec![3] });
    assert!(!has_model_in_box(&problem, 3));
    let mut split = problem.clone();
    split.choices[0].join = None;
    assert!(contradictory(&split));
}

/// [DER-1] step 4: probing repeats until nothing changes, newest join
/// first: deciding one join makes an older one near.
#[test]
fn probing_repeats_until_nothing_changes() {
    let (a, b) = (0, 1);
    let problem = Problem {
        atoms: plain(2),
        given: given(vec![Literal::at_most(&c(5), &x(a))]),
        choices: vec![
            // Older: b is 0 or 7; near only once b is reached.
            join_choice(
                1,
                0,
                vec![b],
                vec![
                    vec![Literal::equal(&x(b), &c(0))],
                    vec![Literal::equal(&x(b), &c(7))],
                ],
            ),
            // Newer: a is 1 with b == 0, or 6 with b == 7.
            join_choice(
                2,
                1,
                vec![a],
                vec![
                    vec![Literal::equal(&x(a), &c(1)), Literal::equal(&x(b), &c(0))],
                    vec![Literal::equal(&x(a), &c(6)), Literal::equal(&x(b), &c(7))],
                ],
            ),
        ],
        ..Problem::default()
    };
    assert_eq!(problem.decide().0, Verdict::Open { undecided: vec![] });
    // The root's probing alone decides both.
    let (undecided, work) = problem.undecided();
    assert_eq!(undecided, Vec::<u32>::new());
    assert_eq!(work.decided_by_probes, 2);
}

/// [OP-18] the bounds the theory gives a form with no case tried: `2x == y` with
/// `0 <= y <= 7` leaves x in [0, 3]; each bound is the one the definition
/// gives, asked of the theory at each candidate.
#[test]
fn bounds_agree_with_the_definition_of_an_interval() {
    let (x0, y) = (0, 1);
    let atoms = plain(2);
    let units = [
        Literal::equal(&lin(&[(x0, 2)], 0), &x(y)),
        Literal::at_most(&c(0), &x(y)),
        Literal::at_most(&x(y), &c(7)),
    ]
    .map(Unit::given)
    .to_vec();
    let theory = Theory { atoms: &atoms };
    let mut work = TheoryWork::default();
    let bounds = theory.bounds(&units, &x(x0), &mut work);
    assert_eq!(bounds, Some((Some(n(0)), Some(n(3)))));
    for form in [x(x0), x(y), lin(&[(x0, 3), (y, -1)], 2)] {
        let (low, high) = theory.bounds(&units, &form, &mut work).expect("consistent");
        let (low, high) = (low.expect("bounded"), high.expect("bounded"));
        // lo is the greatest c with the facts and form <= c - 1
        // contradictory; hi the least c with form >= c + 1 contradictory.
        let refutes = |literal: Literal| {
            let mut with = units.clone();
            with.push(Unit::given(literal));
            theory
                .contradiction(&with, &mut TheoryWork::default())
                .is_some()
        };
        let below = |bound: &Num| {
            refutes(Literal::at_most(
                &form,
                &Lin::constant(bound.minus(&Num::ONE)),
            ))
        };
        let above = |bound: &Num| {
            refutes(Literal::at_most(
                &Lin::constant(bound.plus(&Num::ONE)),
                &form,
            ))
        };
        assert!(
            below(&low) && !below(&low.plus(&Num::ONE)),
            "lo of {form:?}"
        );
        assert!(
            above(&high) && !above(&high.minus(&Num::ONE)),
            "hi of {form:?}"
        );
    }
    // Contradictory units give no bounds.
    let mut contradicting = units.clone();
    contradicting.push(Unit::given(Literal::at_most(&c(8), &x(y))));
    assert_eq!(theory.bounds(&contradicting, &x(x0), &mut work), None);
}

/// [DER-1] the arithmetic is exact: a problem whose Fourier-Motzkin
/// products pass `i128` is decided with no stop.
#[test]
fn products_past_i128_are_decided_exactly() {
    let (a, b) = (0, 1);
    let big = i128::MAX / 3;
    // a <= big * b, big * b <= a - 1: contradictory; the elimination of b
    // multiplies big by big.
    let problem = Problem {
        atoms: plain(2),
        given: given(vec![
            Literal::at_most(&x(a), &lin(&[(b, big)], 0)),
            Literal::at_most(&lin(&[(b, big)], 0), &lin(&[(a, 1)], -1)),
            Literal::at_most(&lin(&[(a, big - 1)], 0), &lin(&[(b, big)], 0)),
        ]),
        ..Problem::default()
    };
    assert!(contradictory(&problem));
    let open = Problem {
        atoms: plain(2),
        given: given(vec![
            Literal::at_most(&x(a), &lin(&[(b, big)], 0)),
            Literal::at_most(&lin(&[(a, big - 1)], 0), &lin(&[(b, big)], 0)),
        ]),
        ..Problem::default()
    };
    assert!(!contradictory(&open));
}

/// One deterministic stream of small numbers.
struct Stream(u64);

impl Stream {
    fn next(&mut self, below: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % below
    }

    fn small(&mut self, span: i128) -> i128 {
        i128::from(self.next(u64::try_from(2 * span + 1).unwrap_or(1)) as u8) - span
    }
}

/// A linear form as the generated problems hold it: coefficients by atom,
/// and a constant.
#[derive(Clone, Debug)]
struct Form(Vec<(u32, i128)>, i128);

impl Form {
    fn at(&self, values: &[i128]) -> i128 {
        self.0
            .iter()
            .map(|(atom, factor)| factor * values[*atom as usize])
            .sum::<i128>()
            + self.1
    }

    fn lin(&self) -> Lin {
        Lin::of(
            self.0.iter().map(|(atom, factor)| (*atom, n(*factor))),
            n(self.1),
        )
    }
}

/// A generated relation: equal, unequal, at most, below.
#[derive(Clone, Debug)]
struct Relation(Form, u64, Form);

impl Relation {
    fn holds(&self, values: &[i128]) -> bool {
        let (left, right) = (self.0.at(values), self.2.at(values));
        match self.1 {
            0 => left == right,
            1 => left != right,
            2 => left <= right,
            _ => left < right,
        }
    }

    fn literal(&self) -> Literal {
        let (left, right) = (self.0.lin(), self.2.lin());
        match self.1 {
            0 => Literal::equal(&left, &right),
            1 => Literal::unequal(&left, &right),
            2 => Literal::at_most(&left, &right),
            _ => Literal::below(&left, &right),
        }
    }
}

/// [DER-1] the theory, saturation and splits against every assignment of a
/// small box: generated problems over a few atoms, reads among them, with
/// equalities, disequalities, bounds, strict bounds, choices and rules. A
/// problem some assignment satisfies is never contradictory, and nearly
/// every problem whose atoms are bounded to the box and that no assignment
/// satisfies is. The derivation is not complete over the integers, so the
/// second is a count.
#[test]
fn no_generated_problem_an_assignment_satisfies_is_contradictory() {
    let mut stream = Stream(0x5eed_0470);
    let (mut satisfied, mut refuted, mut missed) = (0, 0, 0);
    for _ in 0..3000 {
        let atom_count = 2 + stream.next(3) as usize;
        // Each read's one subscript, by its atom.
        let mut subscripts = Vec::new();
        let kinds = (0..atom_count)
            .map(|atom| {
                if atom < 2 || stream.next(3) != 0 {
                    return AtomKind::Plain;
                }
                let subscript = Form(vec![(stream.next(2) as u32, 1)], stream.small(1));
                let kind = AtomKind::Read {
                    base: 0,
                    subscripts: vec![subscript.lin()],
                };
                subscripts.push((atom, subscript));
                kind
            })
            .collect();
        let side = |stream: &mut Stream| {
            let mut terms = BTreeMap::new();
            for _ in 0..1 + stream.next(2) {
                let atom = stream.next(atom_count as u64) as u32;
                *terms.entry(atom).or_insert(0) += stream.small(3);
            }
            Form(
                terms.into_iter().filter(|(_, value)| *value != 0).collect(),
                stream.small(4),
            )
        };
        let relation = |stream: &mut Stream| {
            let left = side(stream);
            let right = side(stream);
            Relation(left, stream.next(4), right)
        };
        let mut problem = Problem {
            atoms: kinds,
            ..Problem::default()
        };
        let mut given = Vec::new();
        for atom in 0..atom_count as u32 {
            given.push(Relation(Form(Vec::new(), -3), 2, Form(vec![(atom, 1)], 0)));
            given.push(Relation(Form(vec![(atom, 1)], 0), 2, Form(Vec::new(), 3)));
        }
        given.extend((0..2 + stream.next(4)).map(|_| relation(&mut stream)));
        problem.given.extend(given.iter().map(|relation| Given {
            literal: relation.literal(),
            reaches: true,
        }));
        let choices = (0..stream.next(2))
            .map(|_| [relation(&mut stream), relation(&mut stream)])
            .collect::<Vec<_>>();
        problem.choices.extend(choices.iter().map(|choice| {
            Choice {
                alternatives: choice
                    .iter()
                    .map(|relation| vec![relation.literal()])
                    .collect(),
                join: None,
            }
        }));
        let rule = (stream.next(2) == 0).then(|| [relation(&mut stream), relation(&mut stream)]);
        problem
            .rules
            .extend(rule.iter().map(|[guard, conclusion]| Rule {
                condition: Vec::new(),
                under: None,
                guards: vec![guard.literal()],
                conclusions: vec![conclusion.literal()],
            }));
        let models = |values: &[i128]| {
            given.iter().all(|relation| relation.holds(values))
                && choices.iter().all(|choice| choice.iter().any(|relation| relation.holds(values)))
                && rule.iter().all(|[guard, conclusion]| !guard.holds(values) || conclusion.holds(values))
                // Two reads at one position read one value.
                && subscripts.iter().all(|(left, at)| {
                    subscripts
                        .iter()
                        .all(|(right, other)| at.at(values) != other.at(values) || values[*left] == values[*right])
                })
        };
        let model = (0..7_u32.pow(atom_count as u32)).find_map(|number| {
            let values = (0..atom_count as u32)
                .map(|atom| i128::from(number / 7_u32.pow(atom) % 7) - 3)
                .collect::<Vec<_>>();
            models(&values).then_some(values)
        });
        match (model, contradictory(&problem)) {
            (Some(values), judged) => {
                assert!(!judged, "{values:?} satisfies {problem:#?}");
                satisfied += 1;
            }
            (None, true) => refuted += 1,
            (None, false) => missed += 1,
        }
    }
    assert!(
        satisfied > 100 && refuted > 100,
        "{satisfied} satisfied, {refuted} refuted"
    );
    assert!(
        missed * 20 < refuted,
        "{missed} of {} without a model are not refuted",
        refuted + missed
    );
}

/// A problem of `count` plain atoms, each at least zero: consistent.
fn wide(count: usize) -> Problem {
    Problem {
        atoms: plain(count),
        given: given(
            (0..count)
                .map(|atom| Literal::at_most(&c(0), &x(AtomId::try_from(atom).expect("an atom"))))
                .collect(),
        ),
        ..Problem::default()
    }
}

/// Reads of the version 0 at the subscripts 0, 2, 4, and so on, then
/// `extra` plain atoms.
fn reads(count: usize, extra: usize) -> Problem {
    let mut atoms = (0..count)
        .map(|index| AtomKind::Read {
            base: 0,
            subscripts: vec![c(2 * i128::try_from(index).expect("an index"))],
        })
        .collect::<Vec<_>>();
    atoms.extend(plain(extra));
    Problem {
        atoms,
        ..Problem::default()
    }
}

/// A problem whose clauses' reads are reads of the versions their numbers
/// name, with no definition behind them.
struct Versions<'p>(&'p mut Problem);

impl Reads for Versions<'_> {
    fn problem(&mut self) -> &mut Problem {
        self.0
    }

    fn read(&mut self, read: u32, subscripts: &[Lin]) -> Result<Lin, StateFailure> {
        let kind = AtomKind::Read {
            base: read,
            subscripts: subscripts.to_vec(),
        };
        let atom = self
            .0
            .atoms
            .iter()
            .position(|known| *known == kind)
            .unwrap_or_else(|| {
                self.0.atoms.push(kind);
                self.0.atoms.len() - 1
            });
        Ok(x(AtomId::try_from(atom).expect("an atom")))
    }

    fn applied(&mut self, _: u32, _: &[Lin], _: &mut AtInstance) -> Result<Lin, StateFailure> {
        Err(StateFailure("these clauses apply no row".to_owned()))
    }

    fn relation(
        &mut self,
        _: &relation::Relation<usize>,
        _: &[Lin],
    ) -> Result<Vec<Literal>, StateFailure> {
        Err(StateFailure(
            "these clauses state comparisons alone".to_owned(),
        ))
    }

    fn selected(&mut self, read: u32, position: usize) -> Result<Vec<Lin>, StateFailure> {
        Ok(self
            .0
            .atoms
            .iter()
            .filter_map(|kind| match kind {
                AtomKind::Read { base, subscripts } if *base == read => {
                    subscripts.get(position).cloned()
                }
                _ => None,
            })
            .collect())
    }

    fn define(&mut self) -> Result<(), StateFailure> {
        Ok(())
    }
}

/// The ceiling `problem` exceeds once step 1 forms the clauses' instances.
fn ceiling(problem: &mut Problem, clauses: &[Clause]) -> Option<Ceiling> {
    Versions(problem)
        .ceiling(clauses, ATOMS, &[])
        .expect("the instances form")
}

/// A read of the version 0 at the bound variable plus `offset`.
fn read_at_bound(offset: i128) -> Key {
    let mut subscript = Template::key(Key::Bound(0));
    subscript.constant = n(offset);
    Key::Read {
        base: 0,
        subscripts: vec![Shared::new(subscript)],
    }
}

/// `forall j in 0..1000: conclusions`.
fn clause(conclusions: Vec<Conclusion>) -> Clause {
    Clause {
        condition: Vec::new(),
        under: None,
        ranges: vec![(Template::constant(n(0)), Template::constant(n(1000)))],
        guards: Vec::new(),
        cancelled: Vec::new(),
        conclusions,
    }
}

/// `-a[j + offset] <= 0`, defined where `defined` holds.
fn nonnegative(offset: i128, defined: Vec<TemplateLiteral>) -> Conclusion {
    Conclusion {
        stated: Stated::Literal(TemplateLiteral {
            lin: Template {
                terms: vec![(read_at_bound(offset), n(-1))],
                constant: n(0),
            },
            rel: Rel::Le,
            whole: None,
        }),
        defined,
        unchanged: false,
    }
}

/// [DER-2] 4096 atoms are judged and 4097 are over the atoms' ceiling, an
/// exclusion counting its expression atom and one atom for each distinct
/// member of its set.
#[test]
fn a_problem_over_4096_atoms_is_over_the_atoms_ceiling() {
    let mut at = wide(ATOMS);
    assert_eq!(ceiling(&mut at, &[]), None);
    assert!(matches!(verdict(&at), Verdict::Open { .. }));
    let mut over = wide(ATOMS + 1);
    assert_eq!(ceiling(&mut over, &[]), Some(Ceiling::Atoms));
    let mut excluded = wide(ATOMS - 4);
    excluded.given.push(Given {
        literal: Literal::excluded(x(0), [n(1), n(2), n(3)]),
        reaches: true,
    });
    assert_eq!(ceiling(&mut excluded, &[]), None);
    assert_eq!(excluded.size(), ATOMS);
    let mut past = wide(ATOMS - 3);
    past.given.push(Given {
        literal: Literal::excluded(x(0), [n(1), n(2), n(3)]),
        reaches: true,
    });
    assert_eq!(ceiling(&mut past, &[]), Some(Ceiling::Atoms));
    // A second exclusion adds its own expression atom beside its member.
    let mut two = excluded;
    two.given.push(Given {
        literal: Literal::excluded(x(1), [n(5)]),
        reaches: true,
    });
    assert_eq!(two.size(), ATOMS + 2);
}

/// [DER-2] step 1 forms at most 256 instances of one fact: 256 are formed,
/// 257 are over the instances' ceiling, and a problem over both ceilings
/// names the atoms'.
#[test]
fn a_fact_with_257_instances_is_over_the_instances_ceiling() {
    let fact = clause(vec![nonnegative(0, Vec::new())]);
    let mut at = reads(INSTANCES, 0);
    assert_eq!(ceiling(&mut at, std::slice::from_ref(&fact)), None);
    assert_eq!(at.rules.len(), INSTANCES);
    let mut over = reads(INSTANCES + 1, 0);
    assert_eq!(
        ceiling(&mut over, std::slice::from_ref(&fact)),
        Some(Ceiling::Instances)
    );
    let mut both = reads(INSTANCES + 1, ATOMS);
    assert_eq!(ceiling(&mut both, &[fact]), Some(Ceiling::Atoms));
}

/// [DER-1] step 1 instantiates a fact at the reads already in the problem,
/// then once more at the reads those instances name, and no third time:
/// `a[j] <= a[j + 1]` from a read of `a[0]` reaches `a[2]` and not `a[3]`.
#[test]
fn instances_are_formed_in_two_rounds_and_no_third() {
    let ascending = clause(vec![Conclusion {
        stated: Stated::Literal(TemplateLiteral {
            lin: Template {
                terms: vec![(read_at_bound(0), n(1)), (read_at_bound(1), n(-1))],
                constant: n(0),
            },
            rel: Rel::Le,
            whole: None,
        }),
        defined: Vec::new(),
        unchanged: false,
    }]);
    let mut problem = reads(1, 0);
    assert_eq!(
        Versions(&mut problem)
            .instantiate(&[ascending], ATOMS, &[])
            .expect("the instances form"),
        Ok(2)
    );
    let read = |at: i128| AtomKind::Read {
        base: 0,
        subscripts: vec![c(at)],
    };
    assert!(problem.atoms.contains(&read(1)) && problem.atoms.contains(&read(2)));
    assert!(!problem.atoms.contains(&read(3)));
    assert_eq!(problem.rules.len(), 2);
}

/// [DER-1, REL-4] an instance asserts each conclusion only where the reads
/// that conclusion depends on are defined: `a[j] >= 0` defined where
/// `j < len`, with `a[0] < 0`, contradicts the problem where `len == 1` and
/// not where `len == 0`.
#[test]
fn each_conclusion_holds_only_where_its_reads_are_defined() {
    let live = TemplateLiteral {
        lin: Template {
            terms: vec![(Key::Bound(0), n(1)), (Key::Atom(1), n(-1))],
            constant: n(1),
        },
        rel: Rel::Le,
        whole: None,
    };
    let fact = clause(vec![nonnegative(0, vec![live])]);
    for (length, refuted) in [(0, false), (1, true)] {
        let mut problem = reads(1, 1);
        problem.given = given(vec![
            Literal::at_most(&x(0), &c(-1)),
            Literal::equal(&x(1), &c(length)),
        ]);
        assert_eq!(ceiling(&mut problem, std::slice::from_ref(&fact)), None);
        assert_eq!(contradictory(&problem), refuted, "len == {length}");
    }
}

/// [DER-2] a join's bound is subject to no ceiling: the theory step bounds a
/// form under a chain of 5000 atoms.
#[test]
fn a_bound_over_more_than_4096_atoms_is_computed() {
    let count: AtomId = 5000;
    let mut units = vec![Unit::given(Literal::at_most(&x(0), &c(1)))];
    for atom in 1..count {
        units.push(Unit::given(Literal::at_most(&x(atom), &x(atom - 1))));
    }
    let atoms = plain(count as usize);
    let theory = Theory { atoms: &atoms };
    assert_eq!(
        theory.bounds(&units, &x(count - 1), &mut TheoryWork::default()),
        Some((None, Some(n(1))))
    );
}

/// T2's C3 row, item 213 [REL-2, DER-1]: over a `u64` value r, the bound
/// (2^64-1)(2^63-1) that the formation folds exactly is decided as it
/// is: `r <= bound` is proved, and `r >= bound` is refuted, no `u64` value
/// reaching it.
#[test]
fn item_213_s_bound_past_the_product_s_i128_is_decided_exactly() {
    let top = (1_i128 << 64) - 1;
    let bound = top
        .checked_mul((1_i128 << 63) - 1)
        .expect("the folded bound fits i128");
    let range = [
        Literal::at_most(&c(0), &x(0)),
        Literal::at_most(&x(0), &c(top)),
    ];
    let with = |literal: Literal| Problem {
        atoms: plain(1),
        given: given(range.iter().cloned().chain([literal]).collect()),
        ..Problem::default()
    };
    // r <= bound: its negation r >= bound + 1 is contradictory.
    assert!(contradictory(&with(Literal::at_most(&c(bound + 1), &x(0)))));
    // r >= bound: its negation r <= bound - 1 is not, and the relation
    // itself is.
    assert!(!contradictory(&with(Literal::at_most(
        &x(0),
        &c(bound - 1)
    ))));
    assert!(contradictory(&with(Literal::at_most(&c(bound), &x(0)))));
}

/// T2's C3 row, `range2-neg-ordinary-disjunction` [DER-1 step 3]: a fact
/// `x != 2` proves `x < 2 || x > 2`, whose negation `2 <= x <= 2` it
/// contradicts, and its pair's `x != 3` does not.
#[test]
fn a_disequality_proves_the_disjunction_of_its_two_sides() {
    for (excluded, proved) in [(2, true), (3, false)] {
        let problem = Problem {
            atoms: plain(1),
            given: given(vec![
                Literal::unequal(&x(0), &c(excluded)),
                Literal::at_most(&c(2), &x(0)),
                Literal::at_most(&x(0), &c(2)),
            ]),
            ..Problem::default()
        };
        assert_eq!(contradictory(&problem), proved, "x != {excluded}");
    }
}

/// T2's C3 row, `range2-neg-ordinary-disjunction` and
/// `-signed-division` [DER-1 step 1]: the range fact `xs[k] == v` is
/// instanced at the problem's read `xs[0]`, which then is v.
#[test]
fn a_range_fact_is_instanced_at_the_read_it_selects() {
    for value in [2, 1] {
        let fact = clause(vec![Conclusion {
            stated: Stated::Literal(TemplateLiteral {
                lin: Template {
                    terms: vec![(read_at_bound(0), n(1))],
                    constant: n(-value),
                },
                rel: Rel::Eq,
                whole: None,
            }),
            defined: Vec::new(),
            unchanged: false,
        }]);
        let mut problem = reads(1, 0);
        problem.given = given(vec![Literal::unequal(&x(0), &c(value))]);
        assert_eq!(ceiling(&mut problem, std::slice::from_ref(&fact)), None);
        assert!(contradictory(&problem), "xs[0] == {value}");
    }
}

/// [DER-1] step 4: an instance of a range fact under a join's condition
/// makes the values it names reached only once that condition is entailed.
/// `forall j: a[j] <= v` holds where t is 0, and the join 9 names v alone:
/// it is named undecided until t is known to be 0, and then probed.
#[test]
fn a_range_fact_under_a_condition_makes_a_join_near_once_it_takes_part() {
    let (v, t, s_) = (1, 2, 3);
    let mut fact = clause(vec![Conclusion {
        stated: Stated::Literal(TemplateLiteral {
            lin: Template {
                terms: vec![(read_at_bound(0), n(1)), (Key::Atom(v), n(-1))],
                constant: n(0),
            },
            rel: Rel::Le,
            whole: None,
        }),
        defined: Vec::new(),
        unchanged: false,
    }]);
    fact.condition = vec![Literal::equal(&x(t), &c(0))];
    for (holds, undecided) in [(false, vec![9]), (true, Vec::new())] {
        let mut problem = reads(1, 3);
        problem.given = given(vec![Literal::unequal(&x(s_), &c(0))]);
        if holds {
            problem
                .given
                .extend(given(vec![Literal::equal(&x(t), &c(0))]));
        }
        problem.choices = vec![join_choice(
            9,
            1,
            vec![v],
            vec![
                vec![Literal::equal(&x(s_), &c(0)), Literal::equal(&x(v), &c(1))],
                vec![Literal::equal(&x(s_), &c(1)), Literal::equal(&x(v), &c(2))],
            ],
        )];
        assert_eq!(ceiling(&mut problem, std::slice::from_ref(&fact)), None);
        assert_eq!(problem.rules.len(), 1);
        assert_eq!(
            verdict(&problem),
            Verdict::Open { undecided },
            "the condition holds: {holds}"
        );
    }
}

/// T2's C3 row, the atoms pair of section 4 [DER-2], counted as DER-2's
/// atoms are counted here, one for each distinct value: a fill fact
/// `forall k: targets[k] == value` over arrays of `length` elements has one
/// instance at the owed read `targets[0][length - 1]`, with one conclusion
/// for each element, `targets[0][i] == value[i]`. With `value[length - 1] ==
/// expected`, the requirement `targets[0][length - 1] == expected` is proved
/// at 300 elements, and the problem at 4097 is over the atoms' ceiling.
#[test]
fn the_fill_fact_pair_is_within_the_atoms_ceiling_at_300_and_over_it_at_4097() {
    for (length, over) in [(300_i128, false), (4097, true)] {
        let conclusions = (0..length)
            .map(|element| Conclusion {
                stated: Stated::Literal(TemplateLiteral {
                    lin: Template {
                        terms: vec![
                            (
                                Key::Read {
                                    base: 0,
                                    subscripts: vec![
                                        Shared::new(Template::key(Key::Bound(0))),
                                        Shared::new(Template::constant(n(element))),
                                    ],
                                },
                                n(1),
                            ),
                            (
                                Key::Read {
                                    base: 1,
                                    subscripts: vec![Shared::new(Template::constant(n(element)))],
                                },
                                n(-1),
                            ),
                        ],
                        constant: n(0),
                    },
                    rel: Rel::Eq,
                    whole: None,
                }),
                defined: Vec::new(),
                unchanged: false,
            })
            .collect();
        let fill = Clause {
            condition: Vec::new(),
            under: None,
            ranges: vec![(Template::constant(n(0)), Template::constant(n(1)))],
            guards: Vec::new(),
            cancelled: Vec::new(),
            conclusions,
        };
        // The owed read, the expected value, and the value's last element.
        let mut problem = Problem {
            atoms: vec![
                AtomKind::Read {
                    base: 0,
                    subscripts: vec![c(0), c(length - 1)],
                },
                AtomKind::Plain,
                AtomKind::Read {
                    base: 1,
                    subscripts: vec![c(length - 1)],
                },
            ],
            ..Problem::default()
        };
        problem.given = given(vec![
            Literal::equal(&x(2), &x(1)),
            Literal::unequal(&x(0), &x(1)),
        ]);
        match ceiling(&mut problem, std::slice::from_ref(&fill)) {
            Some(ceiling) => {
                assert!(over, "{length} elements: {ceiling:?}");
                assert_eq!(ceiling, Ceiling::Atoms);
            }
            None => {
                assert!(!over, "{length} elements hold {} atoms", problem.size());
                assert!(contradictory(&problem), "{length} elements");
            }
        }
    }
}

/// T2's C3 row, the instance pair over two rounds [DER-2, DER-1 step 1]:
/// `a[j] <= a[j + 1000]` instanced at `count` reads in the first round and
/// at the `count` reads those instances add in the second forms
/// `2 * count` instances, so 128 reads stay within the ceiling of 256 and
/// 129 exceed it.
#[test]
fn instances_of_two_rounds_count_together_against_the_ceiling() {
    let reaching = clause(vec![Conclusion {
        stated: Stated::Literal(TemplateLiteral {
            lin: Template {
                terms: vec![(read_at_bound(0), n(1)), (read_at_bound(1000), n(-1))],
                constant: n(0),
            },
            rel: Rel::Le,
            whole: None,
        }),
        defined: Vec::new(),
        unchanged: false,
    }]);
    let mut within = reads(INSTANCES / 2, 0);
    assert_eq!(ceiling(&mut within, std::slice::from_ref(&reaching)), None);
    assert_eq!(within.rules.len(), INSTANCES);
    let mut over = reads(INSTANCES / 2 + 1, 0);
    assert_eq!(ceiling(&mut over, &[reaching]), Some(Ceiling::Instances));
}

/// [DER-2] a problem over both ceilings names the atoms' even where its
/// atoms pass theirs only through the instances past the 256th: each
/// instance of a fact over the reads of one version reads 15 versions the
/// problem does not read yet, so 256 instances bring the problem to 4096
/// atoms and 257 to 4112.
#[test]
fn atoms_past_the_instances_ceiling_are_counted_before_it_is_named() {
    let mut conclusions = vec![nonnegative(0, Vec::new())];
    conclusions.extend((1..=15).map(|base| Conclusion {
        stated: Stated::Literal(TemplateLiteral {
            lin: Template {
                terms: vec![(
                    Key::Read {
                        base,
                        subscripts: vec![Shared::new(Template::key(Key::Bound(0)))],
                    },
                    n(-1),
                )],
                constant: n(0),
            },
            rel: Rel::Le,
            whole: None,
        }),
        defined: Vec::new(),
        unchanged: false,
    }));
    let fact = clause(conclusions);
    let mut at = reads(INSTANCES, 0);
    assert_eq!(ceiling(&mut at, std::slice::from_ref(&fact)), None);
    assert_eq!(at.size(), ATOMS);
    let mut over = reads(INSTANCES + 1, 0);
    assert_eq!(ceiling(&mut over, &[fact]), Some(Ceiling::Atoms));
}

/// [DER-2] the atoms are counted with each distinct exclusion's
/// expression atom and members once, and a join's inclusion of its selector, whose members are input
/// numbers, adds none.
#[test]
fn an_exclusion_counts_its_members_once_and_an_inclusion_none() {
    let mut twice = wide(ATOMS - 4);
    for _ in 0..2 {
        twice.given.push(Given {
            literal: Literal::excluded(x(0), [n(1), n(2), n(3)]),
            reaches: true,
        });
    }
    assert_eq!(ceiling(&mut twice, &[]), None);
    let mut included = wide(ATOMS);
    included.given.push(Given {
        literal: Literal::included(x(0), [n(0), n(1)]),
        reaches: true,
    });
    assert_eq!(ceiling(&mut included, &[]), None);
}

/// [DER-1] step 4: a read makes a join near only where an open item, two
/// reads of one version held apart at no position, names it. A read named
/// only by a join's bound leaves the join undecided; a second read of its
/// version at a subscript nothing relates makes it near, and probing its
/// choice refutes the problem.
#[test]
fn a_read_makes_a_join_near_only_in_an_open_pair() {
    let (read, v, j) = (0, 1, 2);
    let mut atoms = vec![AtomKind::Read {
        base: 0,
        subscripts: vec![c(0)],
    }];
    atoms.extend(plain(2));
    let alone = Problem {
        atoms,
        given: vec![
            Given {
                literal: Literal::at_most(&x(read), &c(0)),
                reaches: false,
            },
            Given {
                literal: Literal::at_most(&c(3), &x(v)),
                reaches: true,
            },
        ],
        choices: vec![join_choice(
            9,
            1,
            vec![read],
            vec![
                vec![
                    Literal::equal(&x(read), &c(0)),
                    Literal::equal(&x(v), &c(1)),
                ],
                vec![
                    Literal::equal(&x(read), &c(1)),
                    Literal::equal(&x(v), &c(2)),
                ],
            ],
        )],
        ..Problem::default()
    };
    assert_eq!(alone.decide().0, Verdict::Open { undecided: vec![9] });
    let mut paired = alone.clone();
    paired.atoms.push(AtomKind::Read {
        base: 0,
        subscripts: vec![x(j)],
    });
    assert!(contradictory(&paired));
    assert!(!has_model_in_box(&paired, 3));
}

/// The shortcut's part of a problem [DER-1]: the literals given with no case
/// that are connected to the goal's negation, decided as the search decides,
/// a read no literal of the part names taken as a plain atom. Beside
/// `x - y <= 3` and `x - y != 3`, an open disequality `u != v` and two reads
/// of one version at the subscripts i and j, which nothing connects to x or
/// y, the part of the negation of `x - y <= 2` holds exactly the three
/// literals over x and y and is refuted with no case tried: the bound
/// `x - y >= 3` is strict, its end value excluded.
#[test]
fn the_shortcut_decides_only_the_literals_connected_to_the_goal() {
    let (x0, y, u, v, i, j) = (0, 1, 2, 3, 4, 5);
    let mut atoms = plain(6);
    for subscript in [i, j] {
        atoms.push(AtomKind::Read {
            base: 0,
            subscripts: vec![x(subscript)],
        });
    }
    let difference = lin(&[(x0, 1), (y, -1)], 0);
    let connected = vec![
        Literal::at_most(&difference, &c(3)),
        Literal::unequal(&difference, &c(3)),
    ];
    let mut literals = connected.clone();
    literals.push(Literal::unequal(&x(u), &x(v)));
    literals.push(Literal::at_most(&x(6), &x(7)));
    let mut problem = Problem {
        atoms,
        given: given(literals),
        ..Problem::default()
    };
    let negated = vec![vec![Literal::at_most(&c(3), &difference)]];
    super::problem::hold(&mut problem, negated.clone(), true);
    let part = super::shortcut::part(&problem, &negated).expect("a part");
    let mut expected = connected;
    expected.push(negated[0][0].clone());
    let taken = part
        .given
        .iter()
        .map(|given| given.literal.clone())
        .collect::<Vec<_>>();
    assert_eq!(taken, expected);
    assert!(
        part.atoms.iter().all(|kind| *kind == AtomKind::Plain),
        "{:?}",
        part.atoms
    );
    let (refuted, work) = super::shortcut::decide(&problem, &negated).expect("a part");
    assert!(refuted, "the part is refuted");
    assert_eq!(work.trials, 0);
    assert!(contradictory(&problem));
}

/// The literals a part takes, in order.
fn taken(part: &Problem) -> Vec<Literal> {
    part.given
        .iter()
        .map(|given| given.literal.clone())
        .collect()
}

/// A range instance mentions a[next[i]], whose type range is given
/// unconditionally. With only a[i] in the goal, the shortcut has no use
/// for the instance's read or its subscript. The whole decision needs
/// both and the rule: next[i] == i makes the reads agree [DER-1].
#[test]
fn the_shortcut_does_not_pair_a_read_named_only_by_an_instance_and_its_type_range() {
    let (i, at_i, next, at_next) = (0, 1, 2, 3);
    let mut atoms = plain(1);
    for (base, subscript) in [(0, i), (1, i), (0, next)] {
        atoms.push(AtomKind::Read {
            base,
            subscripts: vec![x(subscript)],
        });
    }
    let mut problem = Problem {
        atoms,
        given: [at_i, next, at_next]
            .map(|read| Given {
                literal: Literal::at_most(&c(0), &x(read)),
                reaches: false,
            })
            .to_vec(),
        rules: vec![Rule {
            condition: Vec::new(),
            under: None,
            guards: vec![Literal::at_most(&c(0), &x(i))],
            conclusions: vec![
                Literal::equal(&x(next), &x(i)),
                Literal::equal(&x(at_next), &c(0)),
            ],
        }],
        ..Problem::default()
    };
    let negated = vec![vec![
        Literal::at_most(&c(0), &x(i)),
        Literal::below(&c(0), &x(at_i)),
    ]];
    super::problem::hold(&mut problem, negated.clone(), true);
    let part = super::shortcut::part(&problem, &negated).expect("a part");
    assert_eq!(part.atoms[at_i as usize], problem.atoms[at_i as usize]);
    assert_eq!(part.atoms[next as usize..], plain(2));
    assert_eq!(
        taken(&part),
        [vec![Literal::at_most(&c(0), &x(at_i))], negated[0].clone()].concat()
    );
    assert!(!contradictory(&part));
    assert!(contradictory(&problem));
}

/// [DER-1] read congruence, "two reads of one version along one path whose
/// subscripts agree at every solution are one value", reaches through a
/// read's subscript that is itself a read. With `k == m`, the reads `a[b[k]]`
/// and `a[b[m]]` are one value, so `a[b[k]] != a[b[m]]` is contradictory.
/// The part of that negation keeps the four reads as reads, `b[k]` and
/// `b[m]` being named only through the subscripts of the reads the negation
/// names; leaves out `u <= 5`, which nothing connects to them; and is
/// refuted, as the problem is, which no valuation satisfies.
#[test]
fn the_shortcut_keeps_a_read_named_only_through_another_read_s_subscript() {
    let (k, m, u, b_k, b_m, a_b_k, a_b_m) = (0, 1, 2, 3, 4, 5, 6);
    let mut atoms = plain(3);
    for subscript in [k, m] {
        atoms.push(AtomKind::Read {
            base: 1,
            subscripts: vec![x(subscript)],
        });
    }
    for subscript in [b_k, b_m] {
        atoms.push(AtomKind::Read {
            base: 0,
            subscripts: vec![x(subscript)],
        });
    }
    let same = Literal::equal(&x(k), &x(m));
    let mut problem = Problem {
        atoms: atoms.clone(),
        given: given(vec![same.clone(), Literal::at_most(&x(u), &c(5))]),
        ..Problem::default()
    };
    let negated = vec![vec![Literal::unequal(&x(a_b_k), &x(a_b_m))]];
    super::problem::hold(&mut problem, negated.clone(), true);
    let part = super::shortcut::part(&problem, &negated).expect("a part");
    assert_eq!(taken(&part), vec![same, negated[0][0].clone()]);
    assert_eq!(
        part.atoms[b_k as usize..],
        atoms[b_k as usize..],
        "every read stays a read"
    );
    assert!(part.choices.is_empty() && part.rules.is_empty());
    assert_eq!(
        super::shortcut::decide(&problem, &negated).map(|(refuted, _)| refuted),
        Some(true)
    );
    assert!(contradictory(&problem));
    assert!(!has_model_in_box(&problem, 1));
}

/// [DER-1] the goal's negation, `x < y` or `y < x` for `x == y`, holds as
/// a choice whose cases are tried, and the part holds it as that one choice, the
/// unconnected choice over u left out. With `x <= y` and `y <= x` both cases
/// are contradictory, so the part is refuted, as the problem is. With
/// `x <= y` alone the case `x < y` stays consistent: the part is not
/// refuted, and a valuation, x = 0 and y = 1, satisfies the problem, so
/// neither the part nor the problem may be refuted.
#[test]
fn the_shortcut_holds_the_negation_s_alternatives_as_its_one_choice() {
    let (x0, y, u) = (0, 1, 2);
    let negated = vec![
        vec![Literal::below(&x(x0), &x(y))],
        vec![Literal::below(&x(y), &x(x0))],
    ];
    for (facts, proved) in [
        (
            vec![
                Literal::at_most(&x(x0), &x(y)),
                Literal::at_most(&x(y), &x(x0)),
            ],
            true,
        ),
        (vec![Literal::at_most(&x(x0), &x(y))], false),
    ] {
        let mut problem = Problem {
            conditions: Vec::new(),
            atoms: plain(3),
            given: given(facts.clone()),
            choices: vec![Choice {
                alternatives: vec![
                    vec![Literal::at_most(&x(u), &c(-1))],
                    vec![Literal::at_most(&c(1), &x(u))],
                ],
                join: None,
            }],
            rules: Vec::new(),
            named: Vec::new(),
            unlisted: false,
        };
        super::problem::hold(&mut problem, negated.clone(), true);
        let part = super::shortcut::part(&problem, &negated).expect("a part");
        assert_eq!(taken(&part), facts);
        assert_eq!(part.choices.len(), 1, "{part:#?}");
        assert_eq!(part.choices[0].alternatives, negated);
        assert!(part.choices[0].join.is_none() && part.rules.is_empty());
        assert_eq!(
            super::shortcut::decide(&problem, &negated).map(|(refuted, _)| refuted),
            Some(proved)
        );
        assert_eq!(contradictory(&problem), proved);
        assert_eq!(has_model_in_box(&problem, 2), !proved);
    }
}

/// [DER-1] a literal of a choice's alternative, of a join's alternative or of
/// a rule's conclusion holds only in its case, so the part, which takes only
/// the literals given with no case, takes none of them. The negation
/// `1 <= x` beside the choice `x <= 0 || u <= 0`, the join's choice
/// `x <= 0, s == 0 || u <= 0, s == 1` and the rule `u <= -1 => x <= 0`:
/// each would refute the negation if its first case were given, and the
/// valuation x = 1, u = 0, s = 1 satisfies the problem. The part holds only
/// the negation and is not refuted, and neither is the problem.
#[test]
fn the_shortcut_takes_no_literal_of_a_case() {
    let (x0, u, s) = (0, 1, 2);
    let none = Literal::at_most(&x(x0), &c(0));
    let low = Literal::at_most(&x(u), &c(0));
    let mut problem = Problem {
        conditions: Vec::new(),
        atoms: plain(3),
        given: given(vec![Literal::at_most(&x(s), &c(3))]),
        choices: vec![
            Choice {
                alternatives: vec![vec![none.clone()], vec![low.clone()]],
                join: None,
            },
            join_choice(
                0,
                0,
                vec![x0],
                vec![
                    vec![none.clone(), Literal::equal(&x(s), &c(0))],
                    vec![low, Literal::equal(&x(s), &c(1))],
                ],
            ),
        ],
        rules: vec![Rule {
            condition: Vec::new(),
            under: None,
            guards: vec![Literal::at_most(&x(u), &c(-1))],
            conclusions: vec![none],
        }],
        named: Vec::new(),
        unlisted: false,
    };
    let negated = vec![vec![Literal::at_most(&c(1), &x(x0))]];
    super::problem::hold(&mut problem, negated.clone(), true);
    let part = super::shortcut::part(&problem, &negated).expect("a part");
    assert_eq!(taken(&part), negated[0]);
    assert!(
        part.choices.is_empty() && part.rules.is_empty(),
        "{part:#?}"
    );
    assert_eq!(
        super::shortcut::decide(&problem, &negated).map(|(refuted, _)| refuted),
        Some(false)
    );
    assert!(has_model_in_box(&problem, 2));
    assert!(!contradictory(&problem));
}
