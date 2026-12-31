//! What DER-1 and OP-18 state of every problem, checked on generated ones:
//! a set of literals some integer valuation satisfies is not contradictory;
//! the theory's verdict depends neither on the order of the literals nor on
//! the names of the atoms; a contradictory set stays contradictory as
//! literals are added; the decision's verdict, and the joins it names, do
//! not depend on the order of the problem's parts; and the bounds the theory
//! gives a form are the interval OP-18 defines through the theory step.
//! The problems mix bounds, equalities with coefficients past one,
//! disequalities, exclusions, inclusions, domain atoms, reads of one version,
//! choices, joins' choices and rules. The shortcut's part of a problem is
//! refuted only where the problem is.

use crate::semantic::kernel::derive::literal::{AtomId, Lin, Literal, Rel};
use crate::semantic::kernel::derive::problem::hold;
use crate::semantic::kernel::derive::search::{Choice, Given, JoinChoice, Problem, Rule, Verdict};
use crate::semantic::kernel::derive::shortcut;
use crate::semantic::kernel::derive::theory::{AtomKind, Theory, TheoryWork, Unit};
use crate::semantic::kernel::number::Num;

use super::{Stream, c, has_model_in_box, n, plain, x};

/// Atoms 0 and 1 are plain; atoms 2 and 3, where present, are plain or
/// reads of one version at an affine subscript over atoms 0 and 1.
pub(super) fn atoms(stream: &mut Stream) -> Vec<AtomKind> {
    let count = 2 + stream.next(3) as usize;
    (0..count)
        .map(|atom| {
            if atom >= 2 && stream.next(2) == 0 {
                AtomKind::Read {
                    base: 0,
                    subscripts: vec![Lin::of(
                        [(stream.next(2) as AtomId, Num::ONE)],
                        n(stream.small(1)),
                    )],
                }
            } else {
                AtomKind::Plain
            }
        })
        .collect()
}

fn side(stream: &mut Stream, count: usize) -> Lin {
    let mut terms = Vec::new();
    for _ in 0..1 + stream.next(2) {
        terms.push((stream.next(count as u64) as AtomId, n(stream.small(3))));
    }
    Lin::of(terms, n(stream.small(4)))
}

fn members(stream: &mut Stream) -> Vec<Num> {
    (0..1 + stream.next(3))
        .map(|_| n(stream.small(3)))
        .collect()
}

/// One literal; a domain atom only where `domains`.
fn literal(stream: &mut Stream, count: usize, domains: bool) -> Literal {
    let kinds = if domains { 7 } else { 6 };
    match stream.next(kinds) {
        0 => Literal::at_most(&side(stream, count), &side(stream, count)),
        1 => Literal::below(&side(stream, count), &side(stream, count)),
        2 => Literal::equal(&side(stream, count), &side(stream, count)),
        3 => Literal::unequal(&side(stream, count), &side(stream, count)),
        4 => Literal::excluded(side(stream, count), members(stream)),
        5 => Literal::included(side(stream, count), members(stream)),
        _ => Literal::domain(
            stream.next(2) as u32,
            [side(stream, count)],
            stream.next(2) == 0,
        ),
    }
}

pub(super) fn literals(
    stream: &mut Stream,
    count: usize,
    domains: bool,
    most: u64,
) -> Vec<Literal> {
    (0..1 + stream.next(most))
        .map(|_| literal(stream, count, domains))
        .collect()
}

fn units(literals: &[Literal]) -> Vec<Unit> {
    literals.iter().cloned().map(Unit::given).collect()
}

fn refutes(atoms: &[AtomKind], literals: &[Literal]) -> bool {
    Theory { atoms }
        .contradiction(&units(literals), &mut TheoryWork::default())
        .is_some()
}

/// A renaming of the atoms: atom `a` becomes `to[a]`.
struct Renaming {
    to: Vec<AtomId>,
}

impl Renaming {
    fn shuffled(stream: &mut Stream, count: usize) -> Self {
        let mut to = (0..count as AtomId).collect::<Vec<_>>();
        for index in (1..count).rev() {
            to.swap(index, stream.next(index as u64 + 1) as usize);
        }
        Self { to }
    }

    fn lin(&self, lin: &Lin) -> Lin {
        Lin::of(
            lin.terms
                .iter()
                .map(|(atom, coefficient)| (self.to[*atom as usize], coefficient.clone())),
            lin.constant.clone(),
        )
    }

    fn literal(&self, literal: &Literal) -> Literal {
        Literal {
            lin: self.lin(&literal.lin),
            rel: match &literal.rel {
                Rel::Domain { atom, positive } => {
                    if let Some((left, right)) = atom.compared() {
                        return Literal::whole(self.lin(left), self.lin(right), *positive);
                    }
                    let operands = atom
                        .operands
                        .iter()
                        .map(|operand| self.lin(operand))
                        .collect::<Vec<_>>();
                    Literal::domain(atom.row, operands, *positive).rel
                }
                rel => rel.clone(),
            },
        }
    }

    fn atoms(&self, atoms: &[AtomKind]) -> Vec<AtomKind> {
        let mut out = vec![AtomKind::Plain; atoms.len()];
        for (atom, kind) in atoms.iter().enumerate() {
            out[self.to[atom] as usize] = match kind {
                AtomKind::Plain => AtomKind::Plain,
                AtomKind::Read { base, subscripts } => AtomKind::Read {
                    base: *base,
                    subscripts: subscripts
                        .iter()
                        .map(|subscript| self.lin(subscript))
                        .collect(),
                },
            };
        }
        out
    }
}

pub(super) fn shuffle<T>(stream: &mut Stream, items: &mut [T]) {
    for index in (1..items.len()).rev() {
        items.swap(index, stream.next(index as u64 + 1) as usize);
    }
}

/// [DER-1, STATE-1] a set is contradictory only where no valuation makes
/// every literal true: each of step 3's conditions is false under an integer
/// valuation that satisfies the set, two reads at equal subscripts taking
/// one value. Where a valuation in a small box satisfies a generated set, the
/// theory finds no contradiction.
#[test]
fn the_theory_finds_no_contradiction_where_an_integer_valuation_exists() {
    let mut stream = Stream(0x0470_50a1);
    let (mut satisfied, mut refuted) = (0, 0);
    for _ in 0..1500 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), false, 5);
        let contradiction = refutes(&atoms, &literals);
        refuted += usize::from(contradiction);
        let problem = Problem {
            atoms: atoms.clone(),
            given: literals
                .iter()
                .cloned()
                .map(|literal| Given {
                    literal,
                    reaches: true,
                })
                .collect(),
            ..Problem::default()
        };
        if has_model_in_box(&problem, 3) {
            satisfied += 1;
            assert!(
                !contradiction,
                "a valuation satisfies {literals:?} over {atoms:?}"
            );
        }
    }
    assert!(
        satisfied > 300 && refuted > 300,
        "{satisfied} satisfied, {refuted} refuted"
    );
}

/// [DER-1] step 3: "No choice of parameters or order of solving changes
/// this". The theory's verdict on a set, and the bounds it gives a form
/// [OP-18], are the same with the literals in another order and the atoms
/// under other names.
#[test]
fn the_theory_does_not_depend_on_the_order_of_literals_or_the_names_of_atoms() {
    let mut stream = Stream(0x0470_0bde);
    let mut refuted = 0;
    for _ in 0..3000 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), true, 7);
        let form = side(&mut stream, atoms.len());
        let theory = Theory { atoms: &atoms };
        let verdict = refutes(&atoms, &literals);
        let bounds = theory.bounds(&units(&literals), &form, &mut TheoryWork::default());
        refuted += usize::from(verdict);
        for _ in 0..3 {
            let renaming = Renaming::shuffled(&mut stream, atoms.len());
            let renamed_atoms = renaming.atoms(&atoms);
            let mut renamed = literals
                .iter()
                .map(|literal| renaming.literal(literal))
                .collect::<Vec<_>>();
            shuffle(&mut stream, &mut renamed);
            assert_eq!(
                refutes(&renamed_atoms, &renamed),
                verdict,
                "{literals:?} over {atoms:?}, renamed {renamed:?} over {renamed_atoms:?}"
            );
            let renamed_bounds = Theory {
                atoms: &renamed_atoms,
            }
            .bounds(
                &units(&renamed),
                &renaming.lin(&form),
                &mut TheoryWork::default(),
            );
            assert_eq!(
                renamed_bounds, bounds,
                "bounds of {form:?} under {literals:?} over {atoms:?}"
            );
        }
    }
    assert!(refuted > 300, "{refuted} refuted");
}

/// [DER-1] step 4: "A set stays contradictory when literals are added to
/// it". Every generated contradictory set stays so with more literals before
/// or after it.
#[test]
fn a_contradictory_set_stays_contradictory_as_literals_are_added() {
    let mut stream = Stream(0x0470_3017);
    let mut checked = 0;
    for _ in 0..4000 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), true, 5);
        if !refutes(&atoms, &literals) {
            continue;
        }
        checked += 1;
        let more = self::literals(&mut stream, atoms.len(), true, 4);
        let after = literals.iter().chain(&more).cloned().collect::<Vec<_>>();
        let before = more.iter().chain(&literals).cloned().collect::<Vec<_>>();
        assert!(
            refutes(&atoms, &after),
            "{literals:?} then {more:?} over {atoms:?}"
        );
        assert!(
            refutes(&atoms, &before),
            "{more:?} then {literals:?} over {atoms:?}"
        );
    }
    assert!(checked > 500, "{checked} contradictory sets");
}

/// [OP-18] the interval of a value is [lo, hi], lo the greatest c for which
/// the facts with `v <= c - 1` are contradictory by the theory step, hi the
/// least c for which they are with `v >= c + 1`; where the facts are
/// contradictory with no case tried, no interval is read. On generated units and
/// forms, the theory's bounds are exactly these, asked of the theory step at
/// each side of each bound; a side the theory leaves unbounded has no c.
#[test]
fn the_bounds_of_a_form_are_the_interval_the_theory_step_defines() {
    let mut stream = Stream(0x0470_0018);
    let (mut bounded, mut contradictory) = (0, 0);
    let far = n(1_000_000_000);
    for _ in 0..3000 {
        let atoms = atoms(&mut stream);
        let literals = literals(&mut stream, atoms.len(), false, 5);
        let form = if stream.next(4) == 0 {
            Lin::constant(n(stream.small(4)))
        } else {
            side(&mut stream, atoms.len())
        };
        let theory = Theory { atoms: &atoms };
        let with = |literal: Literal| {
            let mut all = literals.clone();
            all.push(literal);
            refutes(&atoms, &all)
        };
        let below = |bound: &Num| {
            with(Literal::at_most(
                &form,
                &Lin::constant(bound.minus(&Num::ONE)),
            ))
        };
        let above = |bound: &Num| {
            with(Literal::at_most(
                &Lin::constant(bound.plus(&Num::ONE)),
                &form,
            ))
        };
        let bounds = theory.bounds(&units(&literals), &form, &mut TheoryWork::default());
        if refutes(&atoms, &literals) {
            contradictory += 1;
            assert_eq!(
                bounds, None,
                "the facts {literals:?} over {atoms:?} are contradictory; form {form:?}"
            );
            continue;
        }
        let Some((low, high)) = bounds else {
            panic!(
                "the facts {literals:?} over {atoms:?} are consistent, yet no bounds of {form:?}"
            );
        };
        match &low {
            Some(low) => {
                bounded += 1;
                assert!(
                    below(low) && !below(&low.plus(&Num::ONE)),
                    "lo {low:?} of {form:?} under {literals:?} over {atoms:?}"
                );
            }
            None => assert!(
                !below(&far.neg()),
                "{form:?} has a lower bound under {literals:?} over {atoms:?}"
            ),
        }
        match &high {
            Some(high) => {
                assert!(
                    above(high) && !above(&high.minus(&Num::ONE)),
                    "hi {high:?} of {form:?} under {literals:?} over {atoms:?}"
                );
            }
            None => assert!(
                !above(&far),
                "{form:?} has an upper bound under {literals:?} over {atoms:?}"
            ),
        }
    }
    assert!(
        bounded > 300 && contradictory > 100,
        "{bounded} bounded, {contradictory} contradictory"
    );
}

/// [OP-18] the smallest witness of the property above: `v == 5` with
/// `1 <= y` and `y <= 0`. The facts are contradictory by the theory step,
/// so for every c the facts with `v <= c - 1` are contradictory, no c is the
/// greatest, and no interval is read; the bounds of `v`, and of the constant
/// 5, are none.
#[test]
fn a_value_fixed_by_contradictory_facts_has_no_interval() {
    let (v, y) = (0, 1);
    let atoms = plain(2);
    let units = units(&[
        Literal::equal(&x(v), &c(5)),
        Literal::at_most(&c(1), &x(y)),
        Literal::at_most(&x(y), &c(0)),
    ]);
    let theory = Theory { atoms: &atoms };
    assert!(
        theory
            .contradiction(&units, &mut TheoryWork::default())
            .is_some()
    );
    assert_eq!(
        theory.bounds(&units, &x(v), &mut TheoryWork::default()),
        None
    );
    assert_eq!(
        theory.bounds(&units, &c(5), &mut TheoryWork::default()),
        None
    );
}

/// A generated problem: literals given, choices that are no join's, joins'
/// choices naming some atoms, and rules.
fn problem(stream: &mut Stream, domains: bool) -> Problem {
    let atoms = atoms(stream);
    problem_over(stream, atoms, domains)
}

/// A generated problem over the atoms `atoms`, as [`problem`] makes one.
pub(super) fn problem_over(stream: &mut Stream, atoms: Vec<AtomKind>, domains: bool) -> Problem {
    let count = atoms.len();
    let given = literals(stream, count, domains, 3)
        .into_iter()
        .map(|literal| Given {
            literal,
            reaches: stream.next(3) != 0,
        })
        .collect();
    let mut choices = Vec::new();
    for _ in 0..stream.next(2) {
        choices.push(Choice {
            alternatives: (0..2)
                .map(|_| literals(stream, count, domains, 1))
                .collect(),
            join: None,
        });
    }
    for join in 0..stream.next(3) as u32 {
        choices.push(Choice {
            alternatives: (0..2 + stream.next(2))
                .map(|_| literals(stream, count, domains, 1))
                .collect(),
            join: Some(JoinChoice {
                join,
                order: join as usize,
                names: (0..1 + stream.next(2))
                    .map(|_| stream.next(count as u64) as AtomId)
                    .collect(),
            }),
        });
    }
    let rules = (0..stream.next(2))
        .map(|_| Rule {
            condition: Vec::new(),
            under: None,
            guards: vec![literal(stream, count, domains)],
            conclusions: vec![literal(stream, count, domains)],
        })
        .collect();
    Problem {
        conditions: Vec::new(),
        atoms,
        given,
        choices,
        rules,
        named: Vec::new(),
        unlisted: false,
    }
}

fn sorted(verdict: Verdict) -> Verdict {
    match verdict {
        Verdict::Open { mut undecided } => {
            undecided.sort_unstable();
            Verdict::Open { undecided }
        }
        Verdict::Contradictory => Verdict::Contradictory,
    }
}

/// `problem` with its literals, choices, alternatives and rules in other
/// orders and its atoms under other names.
fn reordered(stream: &mut Stream, problem: &Problem) -> Problem {
    let renaming = Renaming::shuffled(stream, problem.atoms.len());
    let mut other = Problem {
        conditions: Vec::new(),
        atoms: renaming.atoms(&problem.atoms),
        given: problem
            .given
            .iter()
            .map(|given| Given {
                literal: renaming.literal(&given.literal),
                reaches: given.reaches,
            })
            .collect(),
        choices: problem
            .choices
            .iter()
            .map(|choice| Choice {
                alternatives: choice
                    .alternatives
                    .iter()
                    .map(|alternative| {
                        alternative
                            .iter()
                            .map(|literal| renaming.literal(literal))
                            .collect()
                    })
                    .collect(),
                join: choice.join.as_ref().map(|join| JoinChoice {
                    join: join.join,
                    order: join.order,
                    names: join
                        .names
                        .iter()
                        .map(|atom| renaming.to[*atom as usize])
                        .collect(),
                }),
            })
            .collect(),
        rules: problem
            .rules
            .iter()
            .map(|rule| Rule {
                condition: rule.condition.clone(),
                under: rule.under,
                guards: rule
                    .guards
                    .iter()
                    .map(|literal| renaming.literal(literal))
                    .collect(),
                conclusions: rule
                    .conclusions
                    .iter()
                    .map(|literal| renaming.literal(literal))
                    .collect(),
            })
            .collect(),
        named: Vec::new(),
        unlisted: false,
    };
    shuffle(stream, &mut other.given);
    shuffle(stream, &mut other.choices);
    shuffle(stream, &mut other.rules);
    for choice in &mut other.choices {
        if choice.join.is_none() {
            shuffle(stream, &mut choice.alternatives);
        }
    }
    other
}

/// [DER-1] step 4: "the order of steps, items and cases does not change the
/// outcome", and the joins an open
/// outcome names are those undecided once the root is probed. The decision
/// gives one verdict, naming one set of joins, with the problem's literals,
/// choices, alternatives and rules in other orders and its atoms under other
/// names.
#[test]
fn the_decision_does_not_depend_on_the_order_of_the_problem() {
    let mut stream = Stream(0x0470_de0d);
    let (mut contradictory, mut named) = (0, 0);
    for _ in 0..2000 {
        let problem = problem(&mut stream, true);
        let verdict = sorted(problem.decide().0);
        contradictory += usize::from(verdict == Verdict::Contradictory);
        named +=
            usize::from(matches!(&verdict, Verdict::Open { undecided } if !undecided.is_empty()));
        for _ in 0..2 {
            let other = reordered(&mut stream, &problem);
            assert_eq!(
                sorted(other.decide().0),
                verdict,
                "{problem:#?}\nreordered {other:#?}"
            );
        }
    }
    assert!(
        contradictory > 200 && named > 100,
        "{contradictory} contradictory, {named} naming joins"
    );
}

/// [DER-1] step 4: a value read from two versions, as in the Lean model's
/// `dupRead`, has one outcome in every order. The join's choice is refuted
/// where a comparison names `t`, a value its inputs name, and stays undecided
/// where none does: the pair of reads of the version 20 names `i` and `j`,
/// never the `t` that the other read of that value is at.
#[test]
fn a_value_read_from_two_versions_gives_one_outcome_in_every_order() {
    let [chosen, i, j, m, g, y, first_passed, second_passed] = [0, 1, 2, 3, 4, 5, 6, 7];
    let [t, p, at_t, at_i] = [8, 9, 10, 11];
    let read = |base: u32, subscript: AtomId| AtomKind::Read {
        base,
        subscripts: vec![x(subscript)],
    };
    let mut atoms = plain(8);
    atoms.extend([
        read(30, m),
        read(31, m),
        read(40, t),
        read(20, i),
        read(20, j),
    ]);
    let within = |atom: AtomId| {
        [
            Literal::at_most(&c(0), &x(atom)),
            Literal::at_most(&x(atom), &c(10)),
        ]
    };
    // The join's bound, what the two reads of one value say, and the ranges
    // reach nothing; the goal's negation does.
    let mut unreached = vec![
        Literal::at_most(&x(chosen), &c(-1)),
        Literal::equal(&x(at_t), &x(at_i)),
    ];
    unreached.extend(within(first_passed));
    unreached.extend(within(second_passed));
    let problem = Problem {
        conditions: Vec::new(),
        atoms,
        given: std::iter::once(Given {
            literal: Literal::at_most(&c(1), &x(g)),
            reaches: true,
        })
        .chain(unreached.into_iter().map(|literal| Given {
            literal,
            reaches: false,
        }))
        .collect(),
        choices: vec![
            Choice {
                alternatives: vec![
                    vec![Literal::equal(&x(t), &x(p))],
                    vec![Literal::at_most(&c(1), &c(0))],
                ],
                join: None,
            },
            Choice {
                alternatives: vec![
                    vec![Literal::equal(&x(chosen), &x(first_passed))],
                    vec![Literal::equal(&x(chosen), &x(second_passed))],
                ],
                join: Some(JoinChoice {
                    join: 7,
                    order: 0,
                    names: vec![t],
                }),
            },
        ],
        rules: vec![Rule {
            condition: Vec::new(),
            under: None,
            guards: vec![Literal::at_most(&x(y), &c(0))],
            conclusions: vec![Literal::at_most(&x(chosen), &x(y))],
        }],
        named: Vec::new(),
        unlisted: false,
    };
    let mut unnamed = problem.clone();
    unnamed.choices.remove(0);
    let mut stream = Stream(0x0470_d0b1);
    for (problem, expected) in [
        (problem, Verdict::Contradictory),
        (unnamed, Verdict::Open { undecided: vec![7] }),
    ] {
        assert_eq!(sorted(problem.decide().0), expected);
        for _ in 0..200 {
            let other = reordered(&mut stream, &problem);
            assert_eq!(
                sorted(other.decide().0),
                expected,
                "{problem:#?}\nreordered {other:#?}"
            );
        }
    }
}

/// [DER-1, STATE-1] the decision finds a problem contradictory only where
/// no case holds, so never where one valuation satisfies its literals,
/// one alternative of each choice, a join's among them, and each rule whose
/// guards it satisfies; two reads at equal subscripts taking one value.
#[test]
fn the_decision_is_not_contradictory_where_a_valuation_satisfies_the_problem() {
    let mut stream = Stream(0x0470_5e1f);
    let (mut satisfied, mut contradictory) = (0, 0);
    for _ in 0..1200 {
        let problem = problem(&mut stream, false);
        let verdict = problem.decide().0;
        contradictory += usize::from(verdict == Verdict::Contradictory);
        if has_model_in_box(&problem, 2) {
            satisfied += 1;
            assert_ne!(
                verdict,
                Verdict::Contradictory,
                "a valuation satisfies {problem:#?}"
            );
        }
    }
    assert!(
        satisfied > 200 && contradictory > 200,
        "{satisfied} satisfied, {contradictory} contradictory"
    );
}

/// [DER-1, DIAG-1] an open outcome names each join whose choice is
/// undecided once the problem is settled: a case that only a trial refutes
/// is not dropped there. With `a >= 2` and the facts `b == 0 || j == 5` and
/// `b == 1 || a <= b`, the join that passes `j == 5` or `j == 6` is near,
/// since the open item names `j`, and both of its cases are consistent; no
/// literal contradicts `b == 0`, which leaves the second fact no case, so the
/// trial of `b == 0` decides the join. The outcome is open and names it.
#[test]
fn an_open_outcome_names_a_join_only_a_trial_decides() {
    let (a, j, selector, b) = (0, 1, 2, 3);
    let problem = Problem {
        conditions: Vec::new(),
        atoms: plain(4),
        given: vec![Given {
            literal: Literal::at_most(&c(2), &x(a)),
            reaches: true,
        }],
        choices: vec![
            Choice {
                alternatives: vec![
                    vec![Literal::equal(&x(b), &c(0))],
                    vec![Literal::equal(&x(j), &c(5))],
                ],
                join: None,
            },
            Choice {
                alternatives: vec![
                    vec![Literal::equal(&x(b), &c(1))],
                    vec![Literal::at_most(&x(a), &x(b))],
                ],
                join: None,
            },
            Choice {
                alternatives: vec![
                    vec![
                        Literal::equal(&x(selector), &c(0)),
                        Literal::equal(&x(j), &c(5)),
                    ],
                    vec![
                        Literal::equal(&x(selector), &c(1)),
                        Literal::equal(&x(j), &c(6)),
                    ],
                ],
                join: Some(JoinChoice {
                    join: 7,
                    order: 0,
                    names: vec![j],
                }),
            },
        ],
        rules: Vec::new(),
        named: Vec::new(),
        unlisted: false,
    };
    assert_eq!(problem.decide().0, Verdict::Open { undecided: vec![7] });
}

/// Two to ten reads of two versions at one or two subscripts over atoms 0 to
/// 2, with literals that hold some of the subscripts equal or unequal.
fn with_reads(stream: &mut Stream) -> Problem {
    let mut atoms = plain(3);
    for _ in 0..2 + stream.next(9) {
        let base = stream.next(2) as u32;
        let subscripts = (0..=base)
            .map(|_| {
                Lin::of(
                    [(
                        stream.next(3) as AtomId,
                        n(i128::from(stream.next(3).min(1))),
                    )],
                    n(stream.small(2)),
                )
            })
            .collect();
        atoms.push(AtomKind::Read { base, subscripts });
    }
    let given = literals(stream, 3, false, 4)
        .into_iter()
        .map(|literal| Given {
            literal,
            reaches: false,
        })
        .collect();
    Problem {
        atoms,
        given,
        ..Problem::default()
    }
}

/// [DER-1] the search for one partner of each read finds the reads that all
/// the open pairs name, and no other.
#[test]
fn the_reads_found_open_are_those_the_open_pairs_name() {
    let mut stream = Stream(0x1853);
    let (mut some, mut not_all) = (0, 0);
    for round in 0..3000 {
        let problem = with_reads(&mut stream);
        let Some([found, paired]) = problem.open_reads_and_paired() else {
            continue;
        };
        assert_eq!(found, paired, "round {round}: {problem:?}");
        some += usize::from(!paired.is_empty());
        not_all += usize::from(!paired.is_empty() && paired.len() + 3 < problem.atoms.len());
    }
    assert!(
        some > 500 && not_all > 200,
        "{some} with open reads, {not_all} with others beside them"
    );
}

/// `literal` over atoms `offset` on.
fn shifted(literal: &Literal, offset: usize) -> Literal {
    Literal {
        lin: Lin::of(
            literal
                .lin
                .terms
                .iter()
                .map(|(atom, coefficient)| (*atom + offset as AtomId, coefficient.clone())),
            literal.lin.constant.clone(),
        ),
        rel: literal.rel.clone(),
    }
}

/// [DER-1] The shortcut keeps no join choice. Even when pairs open only
/// in the part, the model's `DerPartRefutes` gives agreement on success
/// (see the module comment of `shortcut`). A generated
/// problem, with two more atoms that literals of their own name, holds a
/// generated negation of one to three alternatives over its first atoms;
/// wherever the decision refutes the part connected to the negation, it
/// refutes the problem.
#[test]
fn a_part_the_decision_refutes_belongs_to_a_problem_it_refutes() {
    let mut stream = Stream(0x0761_5a17);
    let (mut parts, mut refuted) = (0, 0);
    for _ in 0..3000 {
        let mut problem = problem(&mut stream, true);
        let count = problem.atoms.len();
        problem.atoms.extend([AtomKind::Plain, AtomKind::Plain]);
        for literal in literals(&mut stream, 2, true, 2) {
            problem.given.push(Given {
                literal: shifted(&literal, count),
                reaches: true,
            });
        }
        let negated = (0..1 + stream.next(3))
            .map(|_| literals(&mut stream, count, true, 1))
            .collect::<Vec<_>>();
        hold(&mut problem, negated.clone(), true);
        let Some((contradictory, _)) = shortcut::decide(&problem, &negated) else {
            continue;
        };
        parts += 1;
        if contradictory {
            refuted += 1;
            assert!(
                problem.contradictory().0,
                "the part is refuted, the problem not: {negated:?}\n{problem:#?}"
            );
        }
    }
    assert!(
        parts > 1000 && refuted > 200,
        "{parts} parts, {refuted} refuted"
    );
}

/// Atoms 0 and 1 are plain; each further atom is plain or a read of one of
/// two versions at one or two subscripts, each over an earlier atom, so a
/// subscript may itself be a read.
pub(super) fn nested_atoms(stream: &mut Stream) -> Vec<AtomKind> {
    let count = 2 + stream.next(4) as usize;
    (0..count)
        .map(|atom| {
            if atom >= 2 && stream.next(3) != 0 {
                AtomKind::Read {
                    base: stream.next(2) as u32,
                    subscripts: (0..1 + stream.next(2))
                        .map(|_| {
                            Lin::of(
                                [(stream.next(atom as u64) as AtomId, Num::ONE)],
                                n(stream.small(1)),
                            )
                        })
                        .collect(),
                }
            } else {
                AtomKind::Plain
            }
        })
        .collect()
}

/// [DER-1, STATE-1] a problem is contradictory only where no valuation
/// satisfies its literals, one alternative of each choice, a join's among
/// them, and each rule whose guards it satisfies, two reads of one version at
/// equal subscripts taking one value. The model's `DerPartSound` excludes
/// such a valuation for any refuted part. `DerPartRefutes` also gives
/// refutation of the whole for the shortcut's parts without join choices
/// (see the module comment of `shortcut`). Over generated problems whose
/// reads nest, of two versions, beside a read of a third version and a plain
/// atom that literals of their own name, holding a generated negation of one
/// to three alternatives: wherever the shortcut's part is refuted, no
/// valuation in a small box satisfies the problem, and the decision refutes
/// the problem.
#[test]
fn a_refuted_part_leaves_its_problem_no_integer_valuation() {
    let mut stream = Stream(0x0761_7e57);
    let (mut parts, mut refuted, mut plain, mut cases) = (0, 0, 0, 0);
    for _ in 0..2000 {
        let atoms = nested_atoms(&mut stream);
        let mut problem = problem_over(&mut stream, atoms, false);
        let count = problem.atoms.len() as AtomId;
        problem.atoms.push(AtomKind::Plain);
        problem.atoms.push(AtomKind::Read {
            base: 2,
            subscripts: vec![Lin::atom(count)],
        });
        for literal in literals(&mut stream, 2, false, 2) {
            problem.given.push(Given {
                literal: shifted(&literal, count as usize),
                reaches: true,
            });
        }
        let negated = (0..1 + stream.next(3))
            .map(|_| literals(&mut stream, count as usize, false, 1))
            .collect::<Vec<_>>();
        hold(&mut problem, negated.clone(), true);
        let Some(part) = shortcut::part(&problem, &negated) else {
            continue;
        };
        parts += 1;
        if !part.contradictory().0 {
            continue;
        }
        refuted += 1;
        plain += usize::from(part.atoms != problem.atoms);
        cases += usize::from(
            !problem.rules.is_empty() || problem.choices.len() > usize::from(negated.len() > 1),
        );
        assert!(
            !has_model_in_box(&problem, 1),
            "the part is refuted and a valuation satisfies the problem: {negated:?}\n{part:#?}\n{problem:#?}"
        );
        assert!(
            problem.contradictory().0,
            "the part is refuted, the problem not: {negated:?}\n{problem:#?}"
        );
    }
    assert!(
        parts > 1000 && refuted > 150 && plain > 50 && cases > 50,
        "{parts} parts, {refuted} refuted, {plain} with a read made plain, {cases} beside a case"
    );
}

/// The generator above reaches every kind of literal, and coefficients past
/// one, so the properties are asked of each.
#[test]
fn the_generated_literals_reach_every_kind() {
    let mut stream = Stream(0x0470_7e57);
    let mut kinds = [0_usize; 7];
    for _ in 0..500 {
        let literal = literal(&mut stream, 4, true);
        let kind = match literal.rel {
            Rel::Le => 0,
            Rel::Eq => 1,
            Rel::Ne => 2,
            Rel::Excluded(_) => 3,
            Rel::Included(_) => 4,
            Rel::Domain { .. } => 5,
        };
        kinds[kind] += 1;
        if literal
            .lin
            .terms
            .iter()
            .any(|(_, coefficient)| coefficient.abs() > Num::ONE)
        {
            kinds[6] += 1;
        }
    }
    assert!(kinds.iter().all(|count| *count > 10), "{kinds:?}");
}
