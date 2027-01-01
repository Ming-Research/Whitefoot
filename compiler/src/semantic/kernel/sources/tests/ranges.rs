//! Range clauses over slices and over written storage: a slice's element is
//! its base's [REF-4], a range clause is read at one version of what it
//! names, whose work grows with the writes and not with their product
//! [STATE-3, DER-1], and its answer rests on no goal judged before it.

use super::super::contracts::{ClauseKind, Contract, ContractTable};
use super::super::derivation::One;
use super::super::obligations::{OwnKind, RecordKind};
use super::super::{Claim, OwnGoal, Sources, Unsupported};
use super::{answer_of, forms_of, instructions, kept, with_sources_of};
use crate::ir::{IrAnalysisInstruction, IrInstruction};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::relation::Relation;

fn one() -> One {
    One::new(Shortcuts::On)
}

/// Why each fact or goal the walk lists was not formed.
fn reasons(sources: &Sources) -> Vec<Unsupported> {
    sources.unformed.iter().map(|gap| gap.why.clone()).collect()
}

/// The range requirements judged, in the order of the calls that owe them.
fn required(sources: &Sources) -> Vec<&OwnGoal> {
    let found = sources
        .own_goals()
        .filter(|goal| goal.kind == OwnKind::RangeRequirement);
    found.collect()
}

const SAME: &str = "fn same(x: u64, y: u64) -> r: unit pure contract {
  requires x == y;
} {
  return unit;
}
";

/// [REF-4] A read through a slice, and through a slice of a slice, is the
/// read of the base at the sum of the starts and the subscript: the two
/// values are one, so their equality is formed as a relation that always
/// holds. Where the base is read at a variable of that sum, the equality is
/// derived. One element beside it is another value.
#[test]
fn a_read_through_a_slice_is_the_value_of_its_base_s_element() {
    for (read, base, single, proved) in [
        ("part^[2_u64]", "v^[3_u64]", true, true),
        ("inner^[1_u64]", "v^[3_u64]", true, true),
        ("inner^[1_u64]", "part^[2_u64]", true, true),
        ("whole^[3_u64]", "v^[3_u64]", true, true),
        ("part^[i]", "v^[at]", false, true),
        ("part^[2_u64]", "v^[2_u64]", false, false),
        ("inner^[1_u64]", "v^[2_u64]", false, false),
    ] {
        let named = |name: &str| read.contains(name) || base.contains(name);
        let mut lines = String::new();
        for (needed, line) in [
            (named("whole"), "let whole = &v^[0_u64..4_u64];"),
            (
                named("part") || named("inner"),
                "let part = &v^[1_u64..4_u64];",
            ),
            (named("inner"), "let inner = &part^[1_u64..3_u64];"),
            (named("[at]"), "let at = 1_u64 + i;"),
        ] {
            if needed {
                lines.push_str(&format!("  {line}\n"));
            }
        }
        let items = format!(
            "{SAME}
fn looked(v: &Array<u64, 4>, i: u64) -> r: unit reads(v) contract {{
  requires i < 3_u64;
}} {{
{lines}  let left = {read};
  let right = {base};
  same(x: left, y: right);
  return unit;
}}
"
        );
        with_sources_of(&items, "looked", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::CallRequirement);
            assert_eq!(
                answer.goal.claim == Claim::Relation(Relation::True),
                single,
                "{read} and {base}: {:?}",
                answer.goal
            );
            assert_eq!(
                answer.outcome == Outcome::Proved,
                proved,
                "{read} and {base}: {:?}",
                answer.goal
            );
        });
    }
}

const NEED: &str = "fn need(v: &Array<u64, 64>) -> r: unit pure contract {
  requires forall small(k in 0_u64..64_u64): v^[k] < 4_u64;
} {
  return unit;
}

fn loose(v: &Array<u64, 64>) -> r: unit pure contract {
  requires forall wide(k in 0_u64..64_u64): v^[k] < 9_u64;
} {
  return unit;
}
";

/// `written` after `writes` element writes of 1 and `calls`.
fn after_writes(writes: usize, calls: &str) -> String {
    let writes = (0..writes)
        .map(|index| format!("  set a^[{index}_u64] = 1_u64;\n"))
        .collect::<String>();
    format!(
        "{NEED}
fn written(a: &Array<u64, 64>) -> r: unit writes(a) contract {{
  requires forall low(k in 0_u64..64_u64): a^[k] < 3_u64;
}} {{
{writes}{calls}  return unit;
}}
"
    )
}

/// The work of judging the goals of `written` after `writes` writes, each
/// of its range requirements proved.
fn work(writes: usize) -> usize {
    let mut derivation: One = one();
    with_sources_of(
        &after_writes(writes, "  need(v: a);\n"),
        "written",
        &mut derivation,
        |_, _, sources| {
            let goals = required(sources);
            assert_eq!(goals.len(), 1);
            assert_eq!(
                goals[0].answer.outcome,
                Outcome::Proved,
                "{writes} writes: {:?}",
                goals[0]
            );
        },
    );
    derivation.work.theory.literals
}

/// [DER-1, STATE-3] A range fact carried over a chain of writes splits once
/// at each write, so twice the writes is at most a quadratic's four times
/// the literals with room for the constant part, and never their product.
#[test]
fn the_work_of_a_range_goal_adds_over_a_chain_of_writes() {
    let counts = [8, 16, 32].map(work);
    println!("literals after 8, 16 and 32 writes: {counts:?}");
    for pair in counts.windows(2) {
        assert!(pair[1] < 5 * pair[0], "{counts:?}");
    }
}

/// The theory's calls to prove one element of an array of arrays of
/// `length` elements from the fact that every array is the filled one.
fn calls_over_parts(length: usize) -> usize {
    let last = length - 1;
    let items = format!(
        "fn need(targets: &[Array<u8, {length}>], expected: u8) -> r: unit pure contract {{
  requires forall last(k in 0_u64..targets^.len): targets^[k][{last}_u64] == expected;
}} {{
  return unit;
}}

fn forward(value: Array<u8, {length}>) -> r: unit pure {{
  let targets = array_filled::<Array<u8, {length}>, 1>(value: value);
  need(targets: &targets[0_u64..1_u64], expected: value[{last}_u64]);
  return unit;
}}
"
    );
    let mut derivation: One = one();
    with_sources_of(&items, "forward", &mut derivation, |_, _, sources| {
        let goals = required(sources);
        assert_eq!(goals.len(), 1);
        assert_eq!(
            goals[0].answer.outcome,
            Outcome::Proved,
            "{length} elements: {:?}",
            goals[0]
        );
    });
    derivation.work.theory.calls
}

/// [DER-1] An instance's conclusions share the guards of its ranges, so a
/// guard found entailed for one is not judged again for each of the others:
/// the theory's calls do not grow with the parts of the element.
#[test]
fn the_conclusions_of_one_instance_judge_their_guards_once() {
    let counts = [8, 32].map(calls_over_parts);
    println!("theory calls over 8 and 32 parts: {counts:?}");
    assert!(counts[1] < 2 * counts[0], "{counts:?}");
}

/// [DER-1] The outcome of a range goal is that of its state and itself: a
/// goal judged before it at the same writes changes neither it nor its
/// payload.
#[test]
fn a_range_goal_s_outcome_rests_on_no_earlier_goal() {
    let last = |calls: &str| {
        let mut kept = None;
        with_sources_of(
            &after_writes(4, calls),
            "written",
            &mut one(),
            |_, _, sources| {
                let goal = required(sources)
                    .pop()
                    .expect("a range requirement")
                    .answer
                    .clone();
                kept = Some((goal.outcome, goal.payload));
            },
        );
        kept.expect("judged")
    };
    let alone = last("  need(v: a);\n");
    assert_eq!(alone.0, Outcome::Proved);
    assert_eq!(last("  loose(v: a);\n  need(v: a);\n"), alone);
    assert_eq!(last("  set a^[9_u64] = 3_u64;\n  need(v: a);\n"), alone);
    let refused = last("  set a^[9_u64] = 4_u64;\n  need(v: a);\n");
    assert_ne!(refused.0, Outcome::Proved);
    assert_eq!(
        last("  set a^[9_u64] = 4_u64;\n  loose(v: a);\n  need(v: a);\n"),
        refused
    );
}

/// [REL-3, REL-6] A callee's range requirement whose relation is not formed
/// is listed as unformed, never dropped, so that the function stops as
/// unsupported.
#[test]
fn a_range_requirement_that_is_not_formed_is_reported() {
    let forms = forms_of(&after_writes(1, "  need(v: a);\n"), &["written"]);
    let mut form = kept(&forms, "written").clone();
    let called = |form: &super::KeptForm| {
        let calls = instructions(&form.form)
            .into_iter()
            .find_map(|(_, instruction)| match instruction {
                IrInstruction::Analysis(IrAnalysisInstruction::Call { call, .. }) => {
                    Some(call.callee)
                }
                _ => None,
            });
        calls.expect("the call of `need`")
    };
    let callee = called(&form);
    let mut contracts = ContractTable::default();
    for (function, clause) in [(form.function.id, None), (callee, Some("over a limit"))] {
        for contract in form.contracts.requirements(function) {
            let formed = clause.map_or_else(|| contract.formed.clone(), |why| Err(why.to_owned()));
            contracts.add(
                function,
                ClauseKind::Requires,
                Contract {
                    formed,
                    ..contract.clone()
                },
            );
        }
    }
    form.contracts = contracts;
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut one())
        .expect("the sources form");
    assert_eq!(
        reasons(&sources),
        [Unsupported::Unformed("over a limit".to_owned())]
    );
    assert!(required(&sources).is_empty(), "{:?}", sources.own_answers);
}

/// [REL-3, REL-6] A range clause of the function's own contract whose
/// relation is not formed is listed as unformed, a postcondition at the exit
/// that owes it and a requirement at the entry, and neither is dropped.
#[test]
fn an_own_range_clause_that_is_not_formed_is_reported() {
    let items = "fn kept(a: &Array<u64, 4>) -> r: u64 pure contract {
  requires forall low(k in 0_u64..4_u64): a^[k] < 3_u64;
  ensures forall small(k in 0_u64..4_u64): a^[k] < 4_u64;
} {
  return 0_u64;
}
";
    for unformed in [ClauseKind::Requires, ClauseKind::Ensures] {
        let forms = forms_of(items, &["kept"]);
        let mut form = kept(&forms, "kept").clone();
        let id = form.function.id;
        let mut contracts = ContractTable::default();
        for (kind, written) in [
            (ClauseKind::Requires, form.contracts.requirements(id)),
            (ClauseKind::Ensures, form.contracts.postconditions(id)),
        ] {
            let [contract] = written else {
                panic!("one clause: {written:?}")
            };
            let formed = if kind == unformed {
                Err("over a limit".to_owned())
            } else {
                contract.formed.clone()
            };
            contracts.add(
                id,
                kind,
                Contract {
                    formed,
                    ..contract.clone()
                },
            );
        }
        form.contracts = contracts;
        let mut state = form.state().expect("the state forms");
        let sources = form
            .sources(&mut state, &mut one())
            .expect("the sources form");
        assert_eq!(
            reasons(&sources),
            [Unsupported::Unformed("over a limit".to_owned())],
            "{unformed:?}"
        );
        assert!(
            sources.unselected_clauses.is_empty(),
            "{unformed:?}: {:?}",
            sources.unselected_clauses
        );
    }
}
