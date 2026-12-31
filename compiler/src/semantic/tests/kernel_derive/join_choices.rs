//! [DER-1] step 2's one choice of each join, as the state forms it: the case
//! in which the join was bypassed, and the values its inputs' facts name.

use std::collections::HashSet;

use crate::ir::IrBlockId;
use crate::semantic::kernel::derive::Shortcuts;
use crate::semantic::kernel::derive::literal::{AtomId, Lin, Literal};
use crate::semantic::kernel::derive::negated_problem;
use crate::semantic::kernel::derive::search::{Choice, Given, JoinChoice, Problem};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::state::{Point, State};

use super::invariants::walk;
use super::{checked, each_invariant_of};

/// Runs `run` on the problem of the negation of each local invariant of the
/// function `probe` of `items`.
fn each_problem(items: &str, mut run: impl FnMut(&State<'_>, Point, Problem)) {
    let (kept, records) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::On);
    each_invariant_of(&kept, &records, &mut state, |_, state, point, _, goal| {
        let problem = negated_problem(state, point, goal).expect("a problem");
        run(state, point, problem);
    });
}

/// Each join's choice with the atom of its selector, whose value the first
/// literal of each case gives.
fn joins(problem: &Problem) -> Vec<(AtomId, &JoinChoice, &Choice)> {
    problem
        .choices
        .iter()
        .filter_map(|choice| {
            let selector = choice.alternatives[0][0].atoms().next()?;
            Some((selector, choice.join.as_ref()?, choice))
        })
        .collect()
}

/// A join on every path to the point is not bypassed: with its selector at
/// the bypass the problem is contradictory. The join inside one arm of the
/// later one is bypassed where that join took its other arm, so with its
/// selector there the problem has a valuation, and with the later join in
/// the arm it lies in none.
#[test]
fn a_join_is_bypassed_exactly_where_a_later_one_can_go_round_it() {
    let items = "fn probe(c: Bool, d: Bool) -> r: u64 pure {\n  let t = 0_u64;\n  if c {\n    set t = 1_u64;\n  } else {\n    set t = 2_u64;\n  }\n  let u = 0_u64;\n  if d {\n    if c {\n      set u = 1_u64;\n    } else {\n      set u = 2_u64;\n    }\n  } else {\n    set u = 3_u64;\n  }\n  invariant kept: t + u <= 2_u64;\n  return t;\n}\n";
    each_problem(items, |state, point, problem| {
        let joins = joins(&problem);
        let bypassed = joins
            .iter()
            .map(|(selector, join, choice)| {
                let last = Lin::constant(Num::from(choice.alternatives.len() as i128 - 1));
                let mut skipped = problem.clone();
                skipped.given.push(Given {
                    literal: Literal::equal(&Lin::atom(*selector), &last),
                    reaches: true,
                });
                (
                    state.dominates(IrBlockId(join.join), point.block),
                    !skipped.contradictory().0,
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            bypassed.iter().filter(|(passed, _)| *passed).count(),
            2,
            "{bypassed:?}"
        );
        assert_eq!(bypassed.len(), 3, "{bypassed:?}");
        for (passed, bypassed) in bypassed {
            assert_eq!(bypassed, !passed);
        }
    });
}

/// A range fact that one arm of a branch gives is held after the join under
/// its condition, and the values its instance's guards and conclusions name
/// are among those the join's choice names: the choice is near where one of
/// them is.
#[test]
fn a_join_s_choice_names_what_a_range_fact_under_it_does() {
    let items = "fn need(a: &Array<u64, 4>, w: u64) -> r: u64 reads(a) contract {\n  ensures forall low(k in 0_u64..4_u64): a^[k] <= w;\n} {\n  return need(a: a, w: w);\n}\n\nfn probe(a: &Array<u64, 4>, w: u64, c: Bool) -> r: u64 reads(a) {\n  let t = 0_u64;\n  if c {\n    set t = 1_u64;\n  } else {\n    set t = need(a: a, w: w);\n  }\n  let first = a^[0_u64];\n  invariant bounded: first <= w;\n  return t;\n}\n";
    let mut asked = 0;
    each_problem(items, |_, _, problem| {
        let joins = joins(&problem);
        let selectors = joins
            .iter()
            .map(|(selector, ..)| *selector)
            .collect::<HashSet<_>>();
        for rule in &problem.rules {
            let named = rule
                .guards
                .iter()
                .chain(&rule.conclusions)
                .flat_map(Literal::atoms)
                .collect::<HashSet<_>>();
            for (selector, join, _) in &joins {
                let under = rule.under.is_some_and(|under| {
                    problem.conditions[under]
                        .iter()
                        .flat_map(|(taken, _)| taken.atoms())
                        .any(|atom| atom == *selector)
                });
                if !under || named.iter().any(|atom| selectors.contains(atom)) {
                    continue;
                }
                asked += named.len();
                assert!(
                    named.iter().all(|atom| join.names.contains(atom)),
                    "{named:?} and {:?}",
                    join.names
                );
            }
        }
    });
    assert!(
        asked > 0,
        "the range fact's instance is a rule under the join's condition"
    );
}
