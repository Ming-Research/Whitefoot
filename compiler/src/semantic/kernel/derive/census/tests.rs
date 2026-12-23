//! The counts on small problems whose values are derived by hand.

use super::super::literal::{Lin, Literal};
use super::super::search::{Choice, Given, JoinChoice, Problem};
use super::super::theory::AtomKind;
use super::super::super::number::Num;
use super::*;

fn problem(atoms: usize, given: Vec<Literal>, choices: &[(u32, i128, i128)]) -> Problem {
    Problem {
        atoms: vec![AtomKind::Plain; atoms],
        given: given.into_iter().map(|literal| Given { literal, reaches: true }).collect(),
        choices: choices
            .iter()
            .map(|(atom, one, other)| Choice {
                alternatives: vec![vec![is(*atom, *one)], vec![is(*atom, *other)]],
                join: None,
            })
            .collect(),
        rules: Vec::new(),
    }
}

fn constant(value: i128) -> Lin {
    Lin::constant(Num::from(value))
}

fn is(atom: u32, value: i128) -> Literal {
    Literal::equal(&Lin::atom(atom), &constant(value))
}

/// `x` and `y`, each 0 or 1 by a choice, neither equal to the other nor
/// summing to 1: contradictory, but only once both choices are tried.
fn two_choices(extra_first: bool) -> Problem {
    let (x, y) = if extra_first { (1, 2) } else { (0, 1) };
    let difference = Literal::unequal(&Lin::atom(x), &Lin::atom(y));
    let sum = Literal::unequal(&Lin::atom(x).plus(&Lin::atom(y)), &constant(1));
    let mut choices = vec![(x, 0, 1), (y, 0, 1)];
    if extra_first {
        choices.insert(0, (0, 0, 1));
    }
    problem(3, vec![difference, sum], &choices)
}

/// A case tried at level 0 refutes nothing without the other choice.
#[test]
fn two_choices_that_refute_together_need_two_levels() {
    let count = count("Relation", &two_choices(false));
    assert!(count.proved);
    assert_eq!(count.level, Some(Level::At(2)));
    assert_eq!(count.violation, None);
}

/// The first choice's atom takes no part, so its second case is skipped by
/// the backjump. Under its first case the search splits `x`, and each case of
/// `x` is refuted by the probing of `y`: three cases, where a search without
/// the backjump would examine six.
#[test]
fn a_case_a_backjump_skips_is_not_counted() {
    let count = count("Relation", &two_choices(true));
    assert!(count.proved);
    assert_eq!(count.cases, 3);
}

/// A bound that drops a case it has not refuted proves an open problem, and
/// the counts name it.
#[test]
fn a_bounded_proof_the_full_search_denies_is_a_violation() {
    let open = problem(1, Vec::new(), &[(0, 0, 1)]);
    assert_eq!(count("Relation", &open).violation, None);
    let wrong = count_with("Relation", &open, &|_, _| Some(true));
    assert!(!wrong.proved);
    assert!(wrong.violation.is_some(), "{wrong:?}");
}

/// A decision with joins nested that runs out of trials is no "not proved".
#[test]
fn a_nested_decision_out_of_trials_is_marked() {
    let mut open = problem(1, Vec::new(), &[(0, 0, 1)]);
    open.choices[0].join = Some(JoinChoice {
        join: 0,
        order: 0,
        names: vec![0],
    });
    assert!(!count("Relation", &open).joins_out_of_trials);
    let cut = count_with("Relation", &open, &|_, joins| (!joins).then_some(false));
    assert!(cut.joins_out_of_trials, "{cut:?}");
}

/// Three upper and three lower bounds of `x`, each against its own atom:
/// the elimination starts from those six.
#[test]
fn an_elimination_counts_the_inequalities_it_holds() {
    let given = (1..=3)
        .flat_map(|index| {
            [
                Literal::at_most(&Lin::atom(0), &Lin::atom(index)),
                Literal::at_most(&Lin::atom(index + 3), &Lin::atom(0)),
            ]
        })
        .collect();
    assert_eq!(count("Relation", &problem(7, given, &[])).inequalities, 6);
}
