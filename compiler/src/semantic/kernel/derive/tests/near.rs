//! [DER-1] step 4: which joins are near, on problems whose outcome once
//! rested on the order of splits and probes, or on which of several reads was
//! met first. The first four are the Lean model's, by the same names
//! (`proof/Fixtures/DerivationStatementChecks.lean`).

use super::super::literal::Literal;
use super::super::search::{Choice, Given, Problem, Rule, Verdict};
use super::super::theory::AtomKind;
use super::{c, contradictory, given, join_choice, lin, plain, verdict, x};

/// Literals that make nothing near: joins' bounds and types' ranges.
fn silent(literals: Vec<Literal>) -> Vec<Given> {
    literals
        .into_iter()
        .map(|literal| Given {
            literal,
            reaches: false,
        })
        .collect()
}

fn within(atom: u32, least: i128, most: i128) -> Vec<Literal> {
    vec![
        Literal::at_most(&c(least), &x(atom)),
        Literal::at_most(&x(atom), &c(most)),
    ]
}

fn read(base: u32, subscript: u32) -> AtomKind {
    AtomKind::Read {
        base,
        subscripts: vec![x(subscript)],
    }
}

/// The problem both `near_bounds` and `near_probe` extend: a read `r` of a
/// version written at `p` with the join's value `v`, read at `i`, and the
/// join's bounds `v <= -w` and `v <= w`, both inputs in `0..=10`.
/// Atoms: 0 selector, 1 v, 2 w, 3 r, 4 i, 5 p, 6 g, 7 and 8 the inputs'
/// values, 9 the older version at `i`.
fn written_read(extra: usize) -> Problem {
    let (sel, v, w, r, i, p, g, a, b, old) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
    let mut atoms = plain(10 + extra);
    atoms[3] = read(2, i);
    atoms[9] = read(0, i);
    let mut held = given(vec![
        Literal::at_most(&x(r), &c(1000)),
        Literal::at_most(&c(1), &x(g)),
    ]);
    held.extend(silent(vec![
        Literal::at_most(&lin(&[(v, 1), (w, 1)], 0), &c(0)),
        Literal::at_most(&lin(&[(v, 1), (w, -1)], 0), &c(0)),
    ]));
    held.extend(silent(within(a, 0, 10)));
    held.extend(silent(within(b, 0, 10)));
    Problem {
        atoms,
        given: held,
        choices: vec![
            Choice {
                alternatives: vec![
                    vec![Literal::equal(&x(i), &x(p)), Literal::equal(&x(r), &x(v))],
                    vec![
                        Literal::unequal(&x(i), &x(p)),
                        Literal::equal(&x(r), &x(old)),
                    ],
                ],
                join: None,
            },
            join_choice(
                7,
                0,
                vec![v],
                vec![
                    vec![Literal::equal(&x(sel), &c(0)), Literal::equal(&x(v), &x(a))],
                    vec![Literal::equal(&x(sel), &c(1)), Literal::equal(&x(v), &x(b))],
                ],
            ),
        ],
        ..Problem::default()
    }
}

/// `nearBounds`: the join's value is named only by a case of the read's
/// definition that is not taken, and the join stays near. With `w == 0`
/// possible the state has a valuation, and nothing is refuted.
#[test]
fn a_value_named_by_a_case_not_taken_keeps_its_join_near() {
    let open = written_read(0);
    assert!(!contradictory(&open));
    let mut near_bounds = open;
    near_bounds
        .given
        .extend(given(vec![Literal::unequal(&x(2), &c(0))]));
    assert!(contradictory(&near_bounds));
}

/// `nearProbe`: a second join's one consistent case gives `w <= -1` and the
/// literals of the definition's other case; the first join is tried against
/// them whichever of the two is newer.
#[test]
fn a_join_is_probed_again_after_another_adds_its_case() {
    for newer in [1, 2] {
        let (w, r, i, p, old, sel, y, passed) = (2, 3, 4, 5, 9, 10, 11, 12);
        let mut problem = written_read(3);
        problem
            .given
            .extend(given(vec![Literal::at_most(&x(y), &c(1000))]));
        problem.choices[1]
            .join
            .as_mut()
            .expect("a join's choice")
            .order = 1;
        problem.choices.push(join_choice(
            8,
            if newer == 2 { 2 } else { 0 },
            vec![y],
            vec![
                vec![
                    Literal::equal(&x(sel), &c(0)),
                    Literal::unequal(&x(i), &x(p)),
                    Literal::equal(&x(r), &x(old)),
                    Literal::at_most(&x(w), &c(-1)),
                    Literal::equal(&x(y), &x(passed)),
                ],
                vec![Literal::at_most(&c(1), &c(0))],
            ],
        ));
        assert!(contradictory(&problem), "join 8 of rank {newer}");
    }
}

/// `nearSubscript`: a join whose inputs' facts name only the subscript of one
/// read of an open pair is near, and without the pair it is not.
#[test]
fn a_subscript_of_an_open_pair_makes_a_join_near() {
    let (sel, v, i, j, first, second, a, b) = (0, 1, 2, 3, 4, 5, 6, 7);
    let mut atoms = plain(8);
    atoms[4] = read(20, i);
    atoms[5] = read(20, j);
    let mut held = given(vec![Literal::at_most(&x(first), &x(second))]);
    held.extend(silent(vec![Literal::at_most(&x(v), &c(-1))]));
    held.extend(silent(within(a, 0, 10)));
    held.extend(silent(within(b, 0, 10)));
    let near = Problem {
        atoms,
        given: held,
        choices: vec![join_choice(
            7,
            0,
            vec![v, i],
            vec![
                vec![Literal::equal(&x(sel), &c(0)), Literal::equal(&x(v), &x(a))],
                vec![Literal::equal(&x(sel), &c(1)), Literal::equal(&x(v), &x(b))],
            ],
        )],
        ..Problem::default()
    };
    assert!(contradictory(&near));
    let mut alone = near;
    alone.atoms[5] = read(21, j);
    assert_eq!(verdict(&alone), Verdict::Open { undecided: vec![7] });
}

/// `paramNear`: a value that only a fact under a condition names is not near,
/// whatever parameters the theory step's solutions take.
#[test]
fn a_value_named_only_under_a_condition_leaves_its_join_undecided() {
    let (n, m, g, a, b, v, sel) = (0, 1, 2, 3, 4, 5, 6);
    let mut held = given(vec![
        Literal::equal(&lin(&[(n, 2)], 0), &lin(&[(m, 3)], 0)),
        Literal::equal(&x(m), &c(0)),
        Literal::at_most(&c(1), &x(g)),
    ]);
    held.extend(silent(within(a, 0, 10)));
    held.extend(silent(within(b, 0, 10)));
    let problem = Problem {
        atoms: plain(7),
        given: held,
        choices: vec![join_choice(
            7,
            0,
            vec![v],
            vec![
                vec![
                    Literal::equal(&x(sel), &c(0)),
                    Literal::at_most(&c(20), &x(a)),
                    Literal::equal(&x(v), &x(a)),
                ],
                vec![
                    Literal::equal(&x(sel), &c(1)),
                    Literal::at_most(&c(20), &x(b)),
                    Literal::equal(&x(v), &x(b)),
                ],
            ],
        )],
        rules: vec![Rule {
            condition: vec![Literal::equal(&x(sel), &c(0))],
            under: None,
            guards: Vec::new(),
            conclusions: vec![Literal::at_most(&x(v), &c(100))],
        }],
        ..Problem::default()
    };
    assert_eq!(verdict(&problem), Verdict::Open { undecided: vec![7] });
}

/// Of two reads at subscripts that are equal at every solution, each is near
/// in its open pair with a third read, so a join that names only the second
/// one's subscript is probed.
#[test]
fn each_read_at_one_solved_subscript_makes_a_join_near() {
    for named in [0, 1] {
        let (m, n, k, v) = (0, 1, 2, 3);
        let mut atoms = plain(4);
        atoms.extend([read(5, m), read(5, n), read(5, k)]);
        let mut held = silent(vec![
            Literal::at_most(&x(m), &x(n)),
            Literal::at_most(&x(n), &x(m)),
            Literal::at_most(&c(3), &x(v)),
        ]);
        held.extend(given(vec![Literal::at_most(&x(6), &c(9))]));
        let problem = Problem {
            atoms,
            given: held,
            choices: vec![join_choice(
                9,
                1,
                vec![named],
                vec![
                    vec![Literal::equal(&x(v), &c(1))],
                    vec![Literal::equal(&x(v), &c(2))],
                ],
            )],
            ..Problem::default()
        };
        assert!(contradictory(&problem), "subscript {named}");
    }
}
