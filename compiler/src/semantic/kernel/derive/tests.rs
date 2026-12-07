//! The derivation's decision over finite problems, one test per sentence of
//! DER-1's theory and decision. Problems with a join's choice are also
//! checked against an enumeration of integer valuations over a small box:
//! where the decision says contradictory, no valuation in the box may
//! satisfy the problem. Join-free problems are checked against the range
//! judgment's solver, the active implementation of the same theory.

use std::collections::BTreeMap;

use super::literal::{AtomId, Lin, Literal, Rel};
use super::number::Num;
use super::search::{Choice, Given, JoinChoice, Problem, Rule, Verdict};
use super::theory::{AtomKind, Theory, TheoryWork, Unit};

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
    Lin::of(terms.iter().map(|(atom, value)| (*atom, n(*value))), n(constant))
}

fn given(literals: Vec<Literal>) -> Vec<Given> {
    literals
        .into_iter()
        .map(|literal| Given { literal, reaches: true })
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
            lin.terms.iter().fold(lin.constant.clone(), |sum, (atom, coefficient)| {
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
            problem.atoms.iter().enumerate().all(|(second, other)| match (kind, other) {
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
            && problem
                .choices
                .iter()
                .all(|choice| choice.alternatives.iter().any(|alternative| alternative.iter().all(holds)))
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
    assert!(contradictory(&problem(Literal::equal(&x(i), &lin(&[(j, 1)], -1)))));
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
    assert!(!contradictory(&fixed(5)), "a solved constant outside the set");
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
        given: given(vec![Literal::excluded(x(v), []), Literal::equal(&x(v), &c(0))]),
        ..Problem::default()
    };
    assert!(!contradictory(&empty));
}

/// [DER-1] step 3: a domain atom and the atom with the same components and
/// the other polarity are contradictory together, and only together.
#[test]
fn a_domain_atom_contradicts_its_other_polarity() {
    let both = Problem {
        given: given(vec![Literal::domain(4, true), Literal::domain(4, false)]),
        ..Problem::default()
    };
    assert!(contradictory(&both));
    let other_row = Problem {
        given: given(vec![Literal::domain(4, true), Literal::domain(5, false)]),
        ..Problem::default()
    };
    assert!(!contradictory(&other_row));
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
    assert!(!has_model_in_box(&problem, 3), "no integer solution, as the test claims");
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
        given: given(vec![Literal::unequal(&x(v), &c(1)), Literal::at_most(&c(0), &x(v))]),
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
        guards: vec![Literal::at_most(&c(3), &x(a))],
        conclusions: vec![Literal::equal(&x(b), &c(0))],
    };
    let with = |lower| Problem {
        atoms: plain(2),
        given: given(vec![Literal::at_most(&c(lower), &x(a)), Literal::at_most(&c(1), &x(b))]),
        rules: vec![rule.clone()],
        ..Problem::default()
    };
    assert!(contradictory(&with(4)));
    assert!(!contradictory(&with(2)));
}

fn join_choice(join: u32, order: usize, names: Vec<AtomId>, alternatives: Vec<Vec<Literal>>) -> Choice {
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
    let (outcome, work) = near.decide();
    assert_eq!(outcome, Verdict::Open { undecided: vec![] });
    assert_eq!(work.decided_by_probes, 1);
    // With s != 1 beside it, probing refutes both cases.
    let mut refuted = near.clone();
    refuted.given.extend(given(vec![Literal::unequal(&x(s), &c(1))]));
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

/// [DER-1] step 4: a join's choice is probed and never split. Each case
/// of x's join, `x != 0, x <= 0` and `x != 1, 1 <= x <= 1`, is consistent
/// in the theory with 0 <= x <= 1, and only a split of its disequality
/// refutes it, so the decision leaves the problem open, naming the join,
/// though no valuation satisfies it; the same cases as a choice that is no
/// join's are split, and refute.
#[test]
fn a_join_s_choice_is_probed_and_never_split() {
    let x0 = 0;
    let problem = Problem {
        atoms: plain(1),
        given: given(vec![Literal::at_most(&c(0), &x(x0)), Literal::at_most(&x(x0), &c(1))]),
        choices: vec![join_choice(
            3,
            0,
            vec![x0],
            vec![
                vec![Literal::unequal(&x(x0), &c(0)), Literal::at_most(&x(x0), &c(0))],
                vec![
                    Literal::unequal(&x(x0), &c(1)),
                    Literal::at_most(&c(1), &x(x0)),
                    Literal::at_most(&x(x0), &c(1)),
                ],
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
            join_choice(1, 0, vec![b], vec![vec![Literal::equal(&x(b), &c(0))], vec![Literal::equal(&x(b), &c(7))]]),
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
    let (outcome, work) = problem.decide();
    assert_eq!(outcome, Verdict::Open { undecided: vec![] });
    assert_eq!(work.decided_by_probes, 2);
}

/// [OP-18] the bounds the theory gives a form with no split: `2x == y` with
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
            theory.contradiction(&with, &mut TheoryWork::default()).is_some()
        };
        let below = |bound: &Num| refutes(Literal::at_most(&form, &Lin::constant(bound.minus(&Num::ONE))));
        let above = |bound: &Num| refutes(Literal::at_most(&Lin::constant(bound.plus(&Num::ONE)), &form));
        assert!(below(&low) && !below(&low.plus(&Num::ONE)), "lo of {form:?}");
        assert!(above(&high) && !above(&high.minus(&Num::ONE)), "hi of {form:?}");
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
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % below
    }

    fn small(&mut self, span: i128) -> i128 {
        i128::from(self.next(u64::try_from(2 * span + 1).unwrap_or(1)) as u8) - span
    }
}

/// [DER-1] the theory, saturation and splits agree with the range
/// judgment's solver on join-free problems: generated problems over a few
/// atoms, reads among them, with equalities, disequalities, bounds, strict
/// bounds, choices and rules, are contradictory exactly when that solver
/// refutes them.
#[test]
fn the_theory_agrees_with_the_range_solver_on_generated_problems() {
    use crate::semantic::range_judgment::solver as old;
    let mut stream = Stream(0x5eed_0470);
    let mut compared = 0;
    let mut refuted = 0;
    for _ in 0..3000 {
        let atom_count = 2 + stream.next(3) as usize;
        let mut kinds = Vec::new();
        let mut old_kinds = Vec::new();
        for atom in 0..atom_count {
            if atom >= 2 && stream.next(3) == 0 {
                let index = stream.next(2) as u32;
                let offset = stream.small(1);
                kinds.push(AtomKind::Read {
                    base: 0,
                    subscripts: vec![lin(&[(index, 1)], offset)],
                });
                old_kinds.push(old::AtomKind::Read {
                    place: 0,
                    indices: vec![old::Linear {
                        terms: vec![(index, 1)],
                        constant: offset,
                    }],
                });
            } else {
                kinds.push(AtomKind::Plain);
                old_kinds.push(old::AtomKind::Plain);
            }
        }
        let side = |stream: &mut Stream| {
            let mut terms = BTreeMap::new();
            for _ in 0..1 + stream.next(2) {
                let atom = stream.next(atom_count as u64) as u32;
                *terms.entry(atom).or_insert(0) += stream.small(3);
            }
            let terms = terms.into_iter().filter(|(_, value)| *value != 0).collect::<Vec<_>>();
            let constant = stream.small(4);
            (
                Lin::of(terms.iter().map(|(atom, value)| (*atom, n(*value))), n(constant)),
                old::Linear { terms, constant },
            )
        };
        let literal = |stream: &mut Stream| {
            let (left, old_left) = side(stream);
            let (right, old_right) = side(stream);
            match stream.next(4) {
                0 => (
                    Literal::equal(&left, &right),
                    old::Literal::new(old_left, old::Relation::Equal, old_right),
                ),
                1 => (
                    Literal::unequal(&left, &right),
                    old::Literal::new(old_left, old::Relation::NotEqual, old_right),
                ),
                2 => (
                    Literal::at_most(&left, &right),
                    old::Literal::new(old_left, old::Relation::LessEqual, old_right),
                ),
                _ => (
                    Literal::below(&left, &right),
                    old::Literal::new(old_left, old::Relation::Less, old_right),
                ),
            }
        };
        let mut problem = Problem {
            atoms: kinds,
            ..Problem::default()
        };
        let mut reference = old::Problem {
            atoms: old_kinds,
            ..old::Problem::default()
        };
        for _ in 0..2 + stream.next(4) {
            let (new, old) = literal(&mut stream);
            problem.given.push(Given { literal: new, reaches: true });
            reference.units.push(old);
        }
        for _ in 0..stream.next(2) {
            let mut alternatives = Vec::new();
            let mut old_alternatives = Vec::new();
            for _ in 0..2 {
                let (new, old) = literal(&mut stream);
                alternatives.push(vec![new]);
                old_alternatives.push(vec![old]);
            }
            problem.choices.push(Choice { alternatives, join: None });
            reference.choices.push(old_alternatives);
        }
        if stream.next(2) == 0 {
            let (guard, old_guard) = literal(&mut stream);
            let (conclusion, old_conclusion) = literal(&mut stream);
            problem.rules.push(Rule {
                guards: vec![guard],
                conclusions: vec![conclusion],
            });
            reference.rules.push(old::Rule {
                guards: vec![old_guard],
                conclusions: vec![old_conclusion],
            });
        }
        let Ok(expected) = reference.judge() else {
            continue;
        };
        compared += 1;
        let expected = expected == old::Verdict::Refuted;
        refuted += usize::from(expected);
        assert_eq!(contradictory(&problem), expected, "{problem:#?}");
    }
    assert!(compared > 2900, "the range solver judged {compared} of 3000");
    assert!(refuted > 100 && refuted + 100 < compared, "{refuted} of {compared} refuted");
}
