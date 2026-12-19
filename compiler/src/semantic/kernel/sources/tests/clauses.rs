//! [DER-1, DER-2, DER-3] step 1 on the state's range clauses: a range
//! requirement is instantiated at a read a goal compares, under the
//! conditions of the joins that guard it, at most 256 times for one fact,
//! and never by the basis.

use super::super::super::derive::instances::Ceiling;
use super::super::super::derive::{self, Outcome, Shortcuts};
use super::super::super::relation::{Formed as FormedRelation, RangeClause, Read, Relation, Written};
use super::super::derivation::One;
use super::super::obligations::{self, RecordKind};
use super::super::Claim;
use super::{answer_of, atom, block_id, forms_of, instructions, kept, point, return_point, with_sources_of};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof, IrTerminator};
use crate::semantic::kernel::state::facts::{Fact, relation_keys};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::IntegerType;

fn one() -> One {
    One::new(Shortcuts::On)
}

/// A local invariant over a read of an array whose every element the
/// range requirement `small` bounds.
const BOUNDED: &str = "fn inner(a: &Array<u64, 8>, i: u64) -> r: u64 reads(a) contract {\n  requires i < 8_u64;\n  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;\n} {\n  let x = a^[i];\n  invariant bounded: x <= 10_u64;\n  return x;\n}\n";

const SMALL: &str = "  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;\n";

/// [DER-1, REL-3] the local invariant `x <= 10` is derived from the range
/// requirement's instance at the read `a^[i]`, and is not proved without
/// the requirement.
#[test]
fn a_range_requirement_is_instantiated_at_the_read_a_goal_compares() {
    with_sources_of(BOUNDED, "inner", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
        assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
    });
    with_sources_of(&BOUNDED.replace(SMALL, ""), "inner", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
        assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
    });
}

/// [DER-3] the basis forms no instance: the requirement's clause is a fact
/// at the local invariant's point, and the basis does not decide `x <= 10`
/// there, which the one derivation proves.
#[test]
fn the_basis_forms_no_instance() {
    with_sources_of(BOUNDED, "inner", &mut one(), |kept, state, sources| {
        let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
        let Claim::Relation(goal) = &answer.goal.claim else {
            panic!("a relation: {answer:?}");
        };
        let at = local_invariant_point(kept);
        assert!(
            state.facts(at).expect("facts").iter().any(|fact| matches!(fact, Fact::Clause { .. })),
            "the requirement holds at the point"
        );
        assert!(!derive::basis(state, at, Some(goal)).expect("decided"), "the basis forms no instance");
        assert_eq!(derive::judge(state, at, goal).expect("judged").outcome, Outcome::Proved);
    });
}

/// Two functions of one signature: `with_fact` states the range
/// requirement, and `split` reads `a^[i]` after the join of a branch.
const SPLIT: &str = "fn with_fact(a: &Array<u64, 8>, i: u64, flag: Bool) -> r: u64 reads(a) contract {\n  requires i < 8_u64;\n  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;\n} {\n  let x = a^[i];\n  return x;\n}\n\nfn split(a: &Array<u64, 8>, i: u64, flag: Bool) -> r: u64 reads(a) contract {\n  requires i < 8_u64;\n} {\n  let m = if flag {\n    give 1_u64;\n  } else {\n    give 2_u64;\n  }\n  let x = a^[i];\n  return x;\n}\n";

/// [DER-1, STATE-4] a range clause that holds only on the paths through
/// one arm of a join is instantiated under that arm's condition: alone it
/// does not derive `x <= 10` after the join, and with the same clause
/// through the other arm, or held on every path, it does.
#[test]
fn a_guarded_range_clause_holds_only_through_its_arm() {
    let forms = forms_of(SPLIT, &["with_fact", "split"]);
    let clause = range_requirement(kept(&forms, "with_fact"));
    let split = kept(&forms, "split");
    let mut state = split.state().expect("the state forms");
    let x = returned(split, &mut state);
    let at = return_point(&split.form);
    let join = (0..split.form.blocks.len())
        .map(block_id)
        .find(|block| state.reachable(*block) && state.arm_sources(*block).len() == 2)
        .expect("the branch's join");
    let held = Fact::Clause {
        clause,
        at: point(0, 0),
        roots: Vec::new(),
    };
    let through = |excluded: usize| Fact::Guarded {
        join,
        excluded: vec![excluded],
        fact: Box::new(held.clone()),
    };
    let goal = atom(&[(x, 1)], Written::LessEqual, &[], 10);
    let mut judged = |facts: &[Fact]| {
        derive::judge_with(&mut state, at, facts, &goal, Shortcuts::On)
            .expect("judged")
            .outcome
    };
    assert_eq!(judged(std::slice::from_ref(&held)), Outcome::Proved, "held on every path");
    for excluded in [0, 1] {
        let outcome = judged(&[through(excluded)]);
        assert!(matches!(outcome, Outcome::Open { .. }), "through one arm: {outcome:?}");
    }
    assert_eq!(judged(&[through(0), through(1)]), Outcome::Proved, "through each arm");
}

/// [DER-2] step 1 forms at most 256 instances of one range clause: a goal
/// over 256 elements, each its own read, is derived from the requirement,
/// and one over 257 is over the instances ceiling.
#[test]
fn a_range_clause_with_257_instances_is_over_the_instances_ceiling() {
    let items = "fn inner(a: &Array<u64, 300>) -> r: u64 reads(a) contract {\n  requires forall small(k in 0_u64..300_u64): a^[k] <= 10_u64;\n} {\n  let x = a^[0_u64];\n  return x;\n}\n";
    let forms = forms_of(items, &["inner"]);
    let inner = kept(&forms, "inner");
    let clause = range_requirement(inner);
    let mut reads = Vec::new();
    for conclusion in &clause.conclusions {
        relation_keys(conclusion, &mut reads);
    }
    let [read] = reads.as_slice() else {
        panic!("one read in the conclusion: {reads:?}");
    };
    let mut state = inner.state().expect("the state forms");
    let entry = point(0, 0);
    let elements = (0..257)
        .map(|index| element(&mut state, entry, read, index))
        .collect::<Vec<_>>();
    let held = Fact::Clause {
        clause: clause.clone(),
        at: entry,
        roots: Vec::new(),
    };
    for (count, over) in [(256, false), (257, true)] {
        let goal = Relation::And(
            elements[..count]
                .iter()
                .map(|value| atom(&[(*value, 1)], Written::LessEqual, &[], 10))
                .collect(),
        );
        let outcome = derive::judge_with(&mut state, entry, std::slice::from_ref(&held), &goal, Shortcuts::On)
            .expect("judged")
            .outcome;
        if over {
            assert_eq!(outcome, Outcome::OverCeiling(Ceiling::Instances), "{count} elements");
        } else {
            assert_eq!(outcome, Outcome::Proved, "{count} elements");
        }
    }
}

/// The range requirement of `kept`'s function, as the relation formation
/// formed it.
fn range_requirement(kept: &KeptForm) -> RangeClause<Read> {
    kept.contracts
        .requirements(kept.function.id)
        .iter()
        .find_map(|contract| match &contract.formed {
            Ok(FormedRelation::Forall(clause)) => Some(clause.clone()),
            _ => None,
        })
        .expect("the range requirement forms")
}

/// The value of the element `index` of the clause's read `read` at `at`.
fn element(state: &mut State<'_>, at: Point, read: &Read, index: i128) -> ValueId {
    let subscript = state
        .constant(IntegerType::U64, index)
        .expect("a constant")
        .expect("a u64");
    state
        .clause_value(at, &Vec::new(), &[subscript], read)
        .expect("read")
        .expect("the state names the element")
}

/// The value the function returns.
fn returned(kept: &KeptForm, state: &mut State<'_>) -> ValueId {
    let value = kept
        .form
        .blocks
        .iter()
        .find_map(|block| match &block.terminator {
            IrTerminator::Return { value, .. } => Some(*value),
            _ => None,
        })
        .expect("a return");
    state.class(value).expect("a class")
}

/// Where the one local invariant record of `kept` is owed.
fn local_invariant_point(kept: &KeptForm) -> Point {
    instructions(&kept.form)
        .into_iter()
        .find_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation { record }))
                if kept.function.obligations.get(*record as usize).is_some_and(|entry| {
                    obligations::kind(&kept.function, entry) == RecordKind::LocalInvariant
                }) =>
            {
                Some(at)
            }
            _ => None,
        })
        .expect("a local invariant record")
}
