//! [DER-1, DER-2, DER-3] step 1 on the state's range clauses: a range
//! requirement is instantiated at a read a goal compares, under the
//! conditions of the joins that guard it, at most 256 times for one fact,
//! and never by the basis.

use super::super::super::derive::instances::{Ceiling, Reads};
use super::super::super::derive::literal::{Lin, Rel};
use super::super::super::derive::problem::Former;
use super::super::super::derive::{self, Outcome, Shortcuts};
use super::super::super::number::Num;
use super::super::super::relation::{
    Application, Atom, DomainAtom, Formed as FormedRelation, Linear, RangeClause, Read, Relation,
    Root, SelectedRow, Shared, Sum, Version, Written, compare, computed,
};
use super::super::derivation::{Derivation, One};
use super::super::obligations::{self, RecordKind};
use super::super::payloads::Disposition;
use super::super::{Claim, Goal};
use super::{
    answer_of, atom, bool_targets, entry_of, forms_of, holds, instructions, kept, point,
    return_point, with_sources_of,
};
use crate::ir::{IrAnalysisInstruction, IrInstruction, IrProof, IrTerminator};
use crate::semantic::kernel::state::facts::{ClauseName, Fact, Selected, relation_keys};
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, SumOf};
use crate::semantic::model::{CheckedType, IntegerType};

fn one() -> One {
    One::new(Shortcuts::On)
}

/// [INV-2] A comparison reduced to false still depends on every
/// payload along its path. Only Present(Some(_)) is impossible.
#[test]
fn a_cancelled_type_comparison_keeps_every_payload_condition() {
    use crate::semantic::kernel::state::values::Step;
    let items = "struct Empty {
  n: u64;
  invariant impossible(e): e.n < e.n;
}

enum Envelope {
  Absent();
  Present(item: Option<Empty>);
}

fn inner(x: &Envelope) -> r: unit pure {
  return unit;
}
";
    with_sources_of(items, "inner", &mut one(), |kept, state, _| {
        let at = return_point(&kept.form);
        let outer = entry_of(kept, state, "x");
        let present = state
            .variant_tag(state.type_of(outer).expect("Envelope"), "Present")
            .expect("Present");
        let inner = state
            .sub(
                outer,
                vec![Step::Payload {
                    variant: present,
                    field: 0,
                }],
            )
            .expect("the payload");
        let some = state
            .variant_tag(state.type_of(inner).expect("Option"), "Some")
            .expect("Some");
        let first = Fact::Selection {
            value: outer,
            selected: Selected::Tag(present),
        };
        let second = Fact::Selection {
            value: inner,
            selected: Selected::Tag(some),
        };
        for (facts, impossible) in [
            (vec![], false),
            (vec![first.clone()], false),
            (vec![second.clone()], false),
            (vec![first, second], true),
        ] {
            let judged = derive::judge_with(state, at, &facts, &Relation::False, Shortcuts::On)
                .expect("the clause forms");
            assert_eq!(judged.outcome == Outcome::Proved, impossible, "{facts:?}");
        }
    });
}

/// [REL-4, STATE-5] A bad endpoint fails before the clause, even
/// when the conclusion holds everywhere. The failed batch gives no fact.
#[test]
fn a_header_owes_its_range_endpoint_before_publishing_the_clause() {
    let items = "fn inner(a: &Array<u64, 1>) -> r: unit pure {
  loop (
    invariant forall bounded(k in 0_u64..a^[1_u64]): k <= k
  ) {
    return unit;
  }
}
";
    for (source, valid) in [
        (items.to_owned(), false),
        (items.replace("a^[1_u64]", "a^[0_u64]"), true),
    ] {
        with_sources_of(&source, "inner", &mut one(), |kept, state, sources| {
            let goal = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeHeaderInvariant)
                .expect("the range header is judged");
            assert_eq!(
                goal.answer.outcome,
                if valid {
                    Outcome::Proved
                } else {
                    Outcome::Refuted
                }
            );
            if !valid {
                let payload = goal.answer.payload.as_ref().expect("endpoint rejection");
                assert_eq!(payload.rule, "REL-6");
                assert_eq!(payload.disposition, Disposition::Refuted);
                assert_eq!(
                    payload.clause.as_deref(),
                    Some("forall bounded(k in 0_u64..a^[1_u64]): k <= k")
                );
                assert_eq!(payload.first_not_derived.as_deref(), Some("1_u64 < a^.len"));
            }
            let facts = state.facts(return_point(&kept.form)).expect("body facts");
            assert_eq!(
                facts.iter().any(|fact| matches!(fact, Fact::Clause { .. })),
                valid
            );
        });
    }
}

/// [REL-6] A later, refuted upper endpoint cannot replace the first
/// unproved subscript or its disposition.
#[test]
fn the_first_open_endpoint_precedes_a_refuted_one() {
    let items = "fn inner(a: &Array<u64, 1>, i: u64) -> r: unit pure {
  loop (
    invariant forall bounded(k in a^[i]..a^[1_u64]): k == k
  ) {
    return unit;
  }
}
";
    with_sources_of(items, "inner", &mut one(), |_, _, sources| {
        let goal = sources
            .own_goals()
            .find(|goal| goal.kind == obligations::OwnKind::RangeHeaderInvariant)
            .expect("the range header is judged");
        assert!(
            matches!(goal.answer.outcome, Outcome::Open { .. }),
            "{goal:?}"
        );
        let payload = goal.answer.payload.as_ref().expect("endpoint rejection");
        assert_eq!(payload.disposition, Disposition::Unproved);
        assert_eq!(payload.first_not_derived.as_deref(), Some("i < a^.len"));
    });
}

/// [REL-1, REL-4] A definition's two reads cancel before the empty range is checked. A range
/// postcondition has no shared record, so pose it at the walk's one exit.
#[test]
fn a_cancelled_endpoint_of_an_empty_postcondition_still_owes_its_read() {
    let items = "fn inner(a: &Array<Array<u64, 2>, 1>) -> r: u64 pure contract {
  define stop = a^[1_u64].len - a^[1_u64].len;
  ensures forall empty(k in 0_u64..stop): r == r;
} {
  return 0_u64;
}
";
    for (source, expected) in [
        (items.to_owned(), Outcome::Refuted),
        (items.replace("a^[1_u64]", "a^[0_u64]"), Outcome::Proved),
    ] {
        with_sources_of(&source, "inner", &mut one(), |kept, state, _| {
            let written = kept
                .contracts
                .postconditions(kept.function.id)
                .first()
                .expect("postcondition");
            let Ok(FormedRelation::Forall(clause)) = &written.formed else {
                panic!("range postcondition: {written:?}");
            };
            let at = return_point(&kept.form);
            let goal = Goal {
                claim: Claim::Clause {
                    clause: clause.clone(),
                    at,
                    roots: Vec::new(),
                },
                assuming: Vec::new(),
            };
            let judged = one()
                .judge(state, at, &goal)
                .expect("judgment")
                .expect("supported");
            assert_eq!(judged.outcome, expected);
        });
    }
}

/// [MSR-3, REL-4] A range end is read at the version it names: the
/// length of an element of the window as it was at entry is defined where
/// the entry length bounds the subscript, whatever the append adds.
#[test]
fn a_range_end_of_an_entry_element_owes_its_read_at_entry() {
    let items = |bound: &str| {
        format!(
            "fn inner(rows: &Slots<Slots<u8, 8>, 4>, at: u64) -> r: u64 writes(rows.len), writes(rows.next) contract {{
  requires rows^.len < rows^.cap;
  requires {bound};
  ensures forall below(k in 0_u64..entry(rows)^[at].len): k == k;
}} {{
  let fresh = slots_new::<u8, 8>();
  place_back(window: rows, value: move fresh);
  return 0_u64;
}}
"
        )
    };
    for (bound, proved) in [("at < rows^.len", true), ("at <= rows^.len", false)] {
        with_sources_of(&items(bound), "inner", &mut one(), |_, _, sources| {
            let goals = sources
                .own_goals()
                .filter(|goal| goal.kind == obligations::OwnKind::RangePostcondition)
                .collect::<Vec<_>>();
            let [goal] = goals.as_slice() else {
                panic!("one exit: {goals:?} {:?}", sources.unformed);
            };
            assert_eq!(
                goal.answer.outcome == Outcome::Proved,
                proved,
                "{bound}: {:?}",
                goal.answer.outcome
            );
        });
    }
}

/// [REL-3, REL-4] Both roots occur only in a cancelled lower
/// endpoint. It is owed when the first range has a tuple, even though
/// the second range is empty. The caller's first parameter is unrelated.
#[test]
fn a_cancelled_endpoint_keeps_its_call_arguments_and_scope() {
    let items = "fn need(a: &Array<Array<u64, 2>, 1>, index: u64) -> r: unit pure contract {
  define width = a^[index].len;
  define start = width - width;
  requires forall empty(i in 0_u64..1_u64, k in start..0_u64): k == k;
} {
  return unit;
}

fn inner(other: &Array<Array<u64, 2>, 2>, cells: &Array<Array<u64, 2>, 1>) -> r: unit pure contract {
  requires forall held(k in 0_u64..0_u64): cells^[k].len == 2_u64;
} {
  need(a: cells, index: 1_u64);
  return unit;
}
";
    for (source, valid) in [
        (items.to_owned(), false),
        (items.replace("index: 1_u64", "index: 0_u64"), true),
        (
            items.replace("i in 0_u64..1_u64", "i in 0_u64..0_u64"),
            true,
        ),
    ] {
        with_sources_of(&source, "inner", &mut one(), |_, _, sources| {
            let goal = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                .expect("the range requirement is judged");
            let Claim::Clause { roots, .. } = &goal.answer.goal.claim else {
                panic!("a range goal: {goal:?}");
            };
            assert_eq!(roots.len(), 2, "both actuals: {roots:?}");
            assert_eq!(goal.answer.outcome == Outcome::Proved, valid, "{goal:?}");
        });
    }
}

/// [REL-3, REL-4] The second range's endpoint is owed for every
/// value of the first binder, even if the second range is empty.
#[test]
fn a_call_owes_dependent_endpoints_over_the_earlier_range() {
    let items = "fn need(a: &Array<u64, 1>) -> r: unit pure contract {
  requires forall bounded(i in 0_u64..2_u64, k in a^[i]..0_u64): k <= k;
} {
  return unit;
}

fn inner(a: &Array<u64, 1>) -> r: unit pure contract {
  requires forall held(k in 0_u64..0_u64): a^[k] == 0_u64;
} {
  need(a: a);
  return unit;
}
";
    for (source, valid) in [
        (items.to_owned(), false),
        (items.replace("..2_u64", "..1_u64"), true),
    ] {
        with_sources_of(&source, "inner", &mut one(), |_, _, sources| {
            let goal = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                .expect("the call's range requirement is judged");
            assert_eq!(goal.answer.outcome == Outcome::Proved, valid, "{goal:?}");
        });
    }
}

/// A local invariant over a read of an array whose every element the
/// range requirement `small` bounds.
const BOUNDED: &str = "fn inner(a: &Array<u64, 8>, i: u64) -> r: u64 reads(a) contract {\n  requires i < 8_u64;\n  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;\n} {\n  let x = a^[i];\n  invariant bounded: x <= 10_u64;\n  return x;\n}\n";

const SMALL: &str = "  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;\n";

/// [DER-1, DER-3, REL-3] The walk derives `x <= 10` from the requirement
/// at the read `a^[i]`. The basis forms no instance, even with the
/// requirement present. Without it the full derivation leaves the goal open.
#[test]
fn a_range_requirement_is_instantiated_at_the_read_a_goal_compares() {
    with_sources_of(BOUNDED, "inner", &mut one(), |kept, state, sources| {
        let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
        assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
        let Claim::Relation(goal) = &answer.goal.claim else {
            panic!("a relation: {answer:?}");
        };
        let at = local_invariant_point(kept);
        assert!(
            state
                .facts(at)
                .expect("facts")
                .iter()
                .any(|fact| matches!(fact, Fact::Clause { .. })),
            "the requirement holds at the point"
        );
        assert!(
            !derive::basis(state, at, Some(goal)).expect("decided"),
            "the basis forms no instance"
        );
        assert_eq!(
            derive::judge(state, at, goal).expect("judged").outcome,
            Outcome::Proved
        );
        assert_untranslated_fact_stops_judgment(kept, state, at, answer.goal.clone());
    });
    with_sources_of(
        &BOUNDED.replace(SMALL, ""),
        "inner",
        &mut one(),
        |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
            assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
        },
    );
}

/// A guard over a row the operation table does not have, which has no value,
/// must stop the judgment, even when a different fact suffices for its goal.
fn assert_untranslated_fact_stops_judgment(
    kept: &KeptForm,
    state: &mut State<'_>,
    at: Point,
    mut goal: Goal,
) {
    let mut clause = range_requirement(kept);
    let unknown = computed(Root::Apply(Shared::new(Application {
        row: SelectedRow {
            family: "/",
            types: Vec::new(),
        },
        operands: vec![Linear::term(computed(Root::Bound(0)))],
    })));
    clause.guards.push(compare(
        &Sum::term(unknown),
        Written::LessEqual,
        &Sum::constant(Num::ZERO),
    ));
    goal.assuming.push(Fact::Clause {
        name: ClauseName::Unnamed,
        clause,
        at: point(0, 0),
        roots: Vec::new(),
    });
    let answer = one().judge(state, at, &goal).expect("judgment");
    assert!(answer.is_none(), "{answer:?}");
}

/// [DER-1] An instance of a clause and the same relations written over the
/// element are the same literals over the same atoms: one truth value for a
/// combination, one parity for an exclusive or, one atom for a domain
/// query, and the value of a query over literals.
#[test]
fn a_relation_of_an_instance_is_the_plain_relation_s_literal() {
    let items = "fn inner(v: &[u64], b: u64) -> r: unit pure contract {
  requires forall each(k in 0_u64..v^.len): v^[k] <= 4_u64, b <= 4_u64, v^[k] == b, v^[k] <= 7_u64;
} {
  return unit;
}
";
    with_sources_of(items, "inner", &mut one(), |kept, state, _| {
        let (at, roots) = (point(0, 0), Vec::new());
        // The grammar nests no comparison, so the combinations are made of the parsed ones.
        let mut clause = range_requirement(kept);
        let [low, low_b, same, seven] = clause.conclusions.as_slice() else {
            panic!("four comparisons: {:?}", clause.conclusions);
        };
        let read_of = |relation: &Relation<Read>| {
            let mut reads = Vec::new();
            relation_keys(relation, &mut reads);
            Linear::term(reads.first().expect("a read").clone())
        };
        let defined = |ty, operands| {
            Relation::Atom(Atom::Domain(DomainAtom {
                row: SelectedRow {
                    family: "+defined",
                    types: vec![CheckedType::Integer(ty)],
                },
                operands,
                positive: true,
            }))
        };
        let never = defined(
            IntegerType::U8,
            vec![Linear::constant(250), Linear::constant(6)],
        );
        clause.conclusions = vec![
            Relation::xor(low.clone(), low_b.clone()),
            Relation::Or(vec![low.clone(), same.clone()]),
            defined(IntegerType::U64, vec![read_of(low), read_of(low_b)]),
            Relation::Or(vec![never, seven.clone()]),
        ];
        let first = state
            .constant(IntegerType::U64, 1)
            .expect("constant")
            .expect("a u64");
        let written = clause
            .conclusions
            .iter()
            .map(|conclusion| {
                conclusion.map_keys(&mut |read| {
                    Linear::term(
                        state
                            .clause_value(at, &roots, &[first], read)
                            .expect("read")
                            .expect("a value"),
                    )
                })
            })
            .collect::<Vec<_>>();

        let mut former = Former::new(state, at);
        let plain = written
            .iter()
            .flat_map(|relation| former.literals(relation, true).expect("literals"))
            .collect::<Vec<_>>();
        assert_eq!(plain.len(), 4, "{plain:?}");
        let named = former.problem.named.len();
        // The two sides of the exclusive or, itself and the disjunction. The
        // query over literals is false, so its disjunction is its other
        // member.
        assert_eq!(named, 4, "{:?}", former.problem.named);

        let formed = former
            .clause(&clause, at, &roots)
            .expect("forms")
            .expect("each read has a value");
        let rules = former
            .instance(&formed, &[Lin::constant(Num::ONE)])
            .expect("an instance");
        let stated = rules
            .iter()
            .flat_map(|(_, rule)| rule.conclusions.clone())
            .collect::<Vec<_>>();
        assert_eq!(stated, plain);
        assert_eq!(
            former.problem.named.len(),
            named,
            "{:?}",
            former.problem.named
        );

        former.open_values().expect("the values open");
        let parities = former
            .problem
            .given
            .iter()
            .filter(|given| given.literal.rel == Rel::Eq && given.literal.lin.terms.len() == 4)
            .count();
        assert_eq!(parities, 1, "{:?}", former.problem.given);
    });
}

/// [DER-1, STATE-4] the walk gives the index its bound. Add the range
/// fact on one edge, then on both. After the join the fact applies only
/// where the inputs that carry it cover the paths to the read.
#[test]
fn a_guarded_range_clause_holds_only_through_its_arm() {
    let items = format!(
        "{BOUNDED}\nfn split(a: &Array<u64, 8>, i: u64) -> r: u64 reads(a) contract {{\n  requires i < 8_u64;\n}} {{\n  let m = if i < 4_u64 {{\n    give 1_u64;\n  }} else {{\n    give 2_u64;\n  }}\n  let x = a^[i];\n  return x;\n}}\n"
    );
    let forms = forms_of(&items, &["inner", "split"]);
    let clause = range_requirement(kept(&forms, "inner"));
    let split = kept(&forms, "split");
    let mut state = split.state().expect("the state forms");
    split
        .sources(&mut state, &mut one())
        .expect("the sources form");
    let x = returned(split, &mut state);
    let i = entry_of(split, &mut state, "i");
    let at = return_point(&split.form);
    let (yes, no) = bool_targets(&split.form, None);
    let held = Fact::Clause {
        name: ClauseName::Unnamed,
        clause,
        at: point(0, 0),
        roots: Vec::new(),
    };
    state.add(point(yes, 0), held.clone());
    let goal = atom(&[(x, 1)], Written::LessEqual, &[], 10);
    let mut judged = |facts: &[Fact]| {
        derive::judge_with(&mut state, at, facts, &goal, Shortcuts::On)
            .expect("judged")
            .outcome
    };
    assert!(matches!(judged(&[]), Outcome::Open { .. }));
    assert_eq!(
        judged(&[holds(&[(i, 1)], Written::Less, &[], 4)]),
        Outcome::Proved
    );
    assert!(matches!(
        judged(&[holds(&[(i, 1)], Written::GreaterEqual, &[], 4)]),
        Outcome::Open { .. }
    ));
    state.add(point(no, 0), held);
    assert_eq!(
        derive::judge(&mut state, at, &goal)
            .expect("judged")
            .outcome,
        Outcome::Proved
    );
}

/// [REL-3, CALL-6] a range postcondition on the second result is about
/// its selected payload and holds only when that result has the tag.
#[test]
fn a_routed_range_fact_requires_its_results_tag() {
    let items = "fn make() -> (count: u64, made: Option<Box<Array<u64>>>) pure contract {
  ensures when Some(value: cells): forall bounded(k in 0_u64..cells.inner.len): cells.inner[k] <= 7_u64;
} {
  let cells = box_array_filled::<u64>(count: 2_u64, value: 7_u64);
  let some = Some<Box<Array<u64>>>(value: move cells);
  return 2_u64, move some;
}

fn caller() -> result: u64 pure {
  let (n, made) = make();
  return n;
}
";
    with_sources_of(items, "caller", &mut one(), |kept, state, _| {
        let at = return_point(&kept.form);
        let facts = state.facts(at).expect("facts");
        let (guard, clause, roots) = facts
            .iter()
            .find_map(|fact| {
                let Fact::When { guard, fact } = fact else {
                    return None;
                };
                let Fact::Clause { clause, roots, .. } = &**fact else {
                    return None;
                };
                Some((&**guard, clause, roots))
            })
            .expect("the range clause is guarded by Some");
        let [
            (
                crate::semantic::kernel::relation::Root::Routed {
                    ordinal: 1,
                    field: 0,
                    ..
                },
                _,
                _,
            ),
        ] = roots.as_slice()
        else {
            panic!("the payload of result 1: {roots:?}");
        };
        let mut reads = Vec::new();
        relation_keys(&clause.conclusions[0], &mut reads);
        let zero = state
            .constant(IntegerType::U64, 0)
            .expect("constant")
            .expect("a u64");
        let cell = state
            .clause_value(at, roots, &[zero], &reads[0])
            .expect("read")
            .expect("the payload's first cell");
        let length = state
            .clause_linear(
                at,
                roots,
                &[zero],
                &clause.binders[0].1,
                SumOf::Operand(Some(IntegerType::U64)),
                &mut Default::default(),
            )
            .expect("upper bound")
            .expect("the payload's length");
        let exists = holds(&[(length, 1)], Written::Greater, &[], 0);
        let goal = atom(&[(cell, 1)], Written::LessEqual, &[], 7);
        let mut judge = |extra: &[Fact]| {
            derive::judge_with(state, at, extra, &goal, Shortcuts::On)
                .expect("judged")
                .outcome
        };
        assert!(matches!(
            judge(std::slice::from_ref(&exists)),
            Outcome::Open { .. }
        ));
        assert_eq!(judge(&[exists, guard.clone()]), Outcome::Proved);
    });
}

/// [DER-1, DER-2] The walk's requirement proves the comparison with just
/// its two reads. Each read selects both binders, so 17 reads give 289
/// pairs and the judgment must report the ceiling. The derivation tests
/// check the exact 256/257 boundary directly.
#[test]
fn a_state_clause_counts_selected_pairs_against_the_instances_ceiling() {
    let items = "fn inner(a: &Array<u64, 17>) -> r: u64 reads(a) contract {
  requires forall ordered(j in 0_u64..17_u64, k in 0_u64..17_u64): a^[j] <= a^[k];
} {
  let x = a^[0_u64];
  return x;
}
";
    with_sources_of(items, "inner", &mut one(), |kept, state, _| {
        let at = return_point(&kept.form);
        let mut reads = Vec::new();
        relation_keys(&range_requirement(kept).conclusions[0], &mut reads);
        let first = returned(kept, state);
        let second = element(state, at, &reads[0], 1);
        let goal = atom(&[(first, 1)], Written::LessEqual, &[(second, 1)], 0);
        assert_eq!(
            derive::judge(state, at, &goal).expect("judged").outcome,
            Outcome::Proved
        );

        let extra = (2..17)
            .map(|index| {
                let cell = element(state, at, &reads[0], index);
                holds(&[(cell, 1)], Written::GreaterEqual, &[], 0)
            })
            .collect::<Vec<_>>();
        let over = derive::judge_with(state, at, &extra, &goal, Shortcuts::On).expect("judged");
        assert_eq!(over.outcome, Outcome::OverCeiling(Ceiling::Instances));
    });
}

/// A callee keeps each element but one whole, and its caller knows the field
/// `slot` of each. An element has `fields` more fields.
fn kept_elements(fields: usize) -> String {
    let more = (0..fields)
        .map(|field| format!("  more{field}: u64;\n"))
        .collect::<String>();
    format!(
        "struct Block {{
  slot: u64;
{more}}}

fn keep(cell: &Array<Block, 4>, i: u64) -> r: unit writes(cell) contract {{
  requires i < 4_u64;
  ensures forall kept(k in 0_u64..4_u64) when k != i: cell^[k] unchanged;
}} {{
  set cell^[i].slot = 0_u64;
  return unit;
}}

fn inner(cell: &Array<Block, 4>) -> r: unit writes(cell) contract {{
  requires forall seven(k in 0_u64..4_u64): cell^[k].slot == 7_u64;
}} {{
  keep(cell: cell, i: 0_u64);
  return unit;
}}
"
    )
}

/// The outcome of "the element `index`'s `slot` is 7" after the call, and
/// the size of the largest problem formed for it.
fn slot_after_the_call(fields: usize, index: i128) -> (Outcome, usize) {
    let mut answer = None;
    with_sources_of(
        &kept_elements(fields),
        "inner",
        &mut one(),
        |kept, state, _| {
            let mut reads = Vec::new();
            relation_keys(&range_requirement(kept).conclusions[0], &mut reads);
            reads[0].version = Version::AtPoint;
            let slot = element(state, return_point(&kept.form), &reads[0], index);
            let goal = atom(&[(slot, 1)], Written::Equal, &[], 7);
            derive::census::start();
            let judged = derive::judge(state, return_point(&kept.form), &goal).expect("judged");
            let atoms = derive::census::take()
                .iter()
                .map(|problem| problem.size)
                .max();
            answer = Some((judged.outcome, atoms.expect("a problem")));
        },
    );
    answer.expect("judged")
}

/// [DER-1] An `unchanged` fact gives a field the problem reads below the
/// element, in either version, and the caller's own fact of that field is
/// then instantiated in the second round. The one element the callee does
/// not keep has no such equality.
#[test]
fn an_unchanged_element_gives_the_field_a_goal_reads() {
    assert_eq!(slot_after_the_call(0, 1).0, Outcome::Proved);
    assert!(matches!(slot_after_the_call(0, 0).0, Outcome::Open { .. }));
}

/// [DER-1, DER-2] Only the fields the problem reads are read below an
/// `unchanged` element, so the fields it does not read add no atom.
#[test]
fn an_unchanged_element_adds_no_field_the_problem_does_not_read() {
    let (narrow, wide) = (slot_after_the_call(0, 1), slot_after_the_call(40, 1));
    assert_eq!(wide.0, Outcome::Proved);
    assert_eq!(narrow.1, wide.1);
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
        .clause_read(at, &Vec::new(), read, &[subscript])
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

/// [CALL-6, REL-4] The callee reads the length of the run passed at the
/// call and subscripts that same run. The element has no length of its own.
#[test]
fn a_forwarded_range_retains_its_length_and_element_type() {
    let items = "fn need(a: &[u64]) -> r: unit pure contract {
  requires forall small(k in 0_u64..a^.len): a^[k] <= 10_u64;
} {
  return unit;
}

fn inner(a: &[u64]) -> r: unit pure contract {
  requires forall bounded(k in 0_u64..a^.len): a^[k] <= 10_u64;
} {
  need(a: a);
  return unit;
}
";
    with_sources_of(items, "inner", &mut one(), |_, _, sources| {
        let goal = sources
            .own_goals()
            .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
            .expect("the range requirement is judged");
        assert_eq!(goal.answer.outcome, Outcome::Proved, "{goal:?}");
    });
}

/// Where the one local invariant record of `kept` is owed.
fn local_invariant_point(kept: &KeptForm) -> Point {
    instructions(&kept.form)
        .into_iter()
        .find_map(|(at, instruction)| match instruction {
            IrInstruction::Analysis(IrAnalysisInstruction::Proof(IrProof::Obligation {
                record,
            })) if kept
                .function
                .obligations
                .get(*record as usize)
                .is_some_and(|entry| {
                    obligations::kind(&kept.function, entry) == RecordKind::LocalInvariant
                }) =>
            {
                Some(at)
            }
            _ => None,
        })
        .expect("a local invariant record")
}

/// [CONST-1, REL-3] A range that ends at a const argument no affine sum
/// states ends at one value: the caller's own range over the same argument
/// gives the requirement, and one over another argument does not.
#[test]
fn a_range_ends_at_a_derived_const_argument() {
    let items = "fn need<const n: u64>(a: &[u64]) -> r: unit pure contract {
  requires n <= a^.len;
  requires forall small(k in 0_u64..n): a^[k] <= 10_u64;
} {
  return unit;
}

fn hand<const n: u64>(a: &[u64]) -> r: unit writes(a) contract {
  requires n <= a^.len;
  ensures n <= a^.len;
  ensures forall small(k in 0_u64..n): a^[k] <= 10_u64;
} {
  for (
    i in 0_u64..n,
    invariant forall filled(k in 0_u64..i): a^[k] <= 10_u64
  ) {
    set a^[i] = 1_u64;
  }
  return unit;
}

fn inner<const m: u64>(a: &[u64]) -> r: unit writes(a) {
  hand::<m / 2>(a: a);
  need::<m / 2>(a: a);
  return unit;
}
";
    for (source, valid) in [
        (items.to_owned(), true),
        (items.replace("hand::<m / 2>", "hand::<m / 3>"), false),
    ] {
        with_sources_of(&source, "inner", &mut one(), |_, _, sources| {
            assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
            let goal = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                .expect("the range requirement is judged");
            assert_eq!(goal.answer.outcome == Outcome::Proved, valid, "{goal:?}");
        });
    }
}

/// A callee whose range clause names its parameters and a `define`.
const VALID: &str = "fn need(cells: &Array<u64, 4>, m: u64) -> r: unit pure contract {
  define limit = 4_u64;
  requires m <= limit;
  requires forall valid(j in 0_u64..m): cells^[j] < limit;
} {
  return unit;
}
";

/// The outcome of every goal the sources judged, the records' and the specification-only ones.
fn outcomes(sources: &super::super::Sources) -> Vec<Outcome> {
    use super::super::{ExitAnswer, Slot};
    let mut outcomes = sources
        .own_goals()
        .map(|goal| goal.answer.outcome.clone())
        .collect::<Vec<_>>();
    for slot in &sources.answers {
        match slot {
            Slot::One(answer) => outcomes.push(answer.outcome.clone()),
            Slot::Inputs(answers) => {
                outcomes.extend(answers.iter().map(|(_, answer)| answer.outcome.clone()))
            }
            Slot::Exits(exits) => outcomes.extend(exits.iter().filter_map(|exit| match exit {
                ExitAnswer::Judged { answer, .. } => Some(answer.outcome.clone()),
                _ => None,
            })),
            Slot::Condition(_) | Slot::Unowed => {}
            other => panic!("an unanswered record: {other:?}"),
        }
    }
    outcomes
}

/// A call that passes a character literal still gives its clause in the
/// caller's names, and a literal the clause writes is no parameter
/// [FORM-5].
#[test]
fn a_range_requirement_keeps_the_character_literals_of_its_call() {
    use crate::diagnostic_repairs::sources as words;
    let mut wrong = Vec::new();
    for passed in ["','_u8", "')'_u8", "'('_u8", r"'\''_u8"] {
        let call = format!("need(cells: &rows, m: t, a: {passed})");
        let source = format!(
            "fn need(cells: &Array<u8, 4>, m: u64, a: u8) -> r: unit pure contract {{\n  requires m <= 4_u64;\n  requires forall valid(j in 0_u64..m): cells^[j] < a, cells^[j] <= 'a'_u8;\n}} {{\n  return unit;\n}}\n\nfn inner(v: u8, n: u64) -> r: unit pure contract {{\n  requires n <= 4_u64;\n}} {{\n  let t = n;\n  let rows = array_filled::<u8, 4>(value: v);\n  {call};\n  return unit;\n}}\n"
        );
        let clause = format!("forall valid(j in 0_u64..t): rows[j] < {passed}, rows[j] <= 'a'_u8");
        with_sources_of(&source, "inner", &mut one(), |_, _, sources| {
            let payload = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                .and_then(|goal| goal.answer.payload.as_ref());
            if payload
                .is_none_or(|payload| payload.repairs != [words::add_range_loop(&call, &clause)])
            {
                wrong.push(format!(
                    "{passed}: {payload:?}; unformed {:?}",
                    sources.unformed
                ));
            }
        });
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [DIAG-5, REL-1] an unproved range requirement's repair names what the
/// caller names: a requirement where the caller's entry has a name for each
/// value the clause reads, never a condition, and always a loop before the
/// call. Each route, carried out, is a valid program and proves the call's
/// range requirement, with every other goal of its.
#[test]
fn a_range_requirements_repair_is_in_its_callers_names() {
    use crate::diagnostic_repairs::sources as words;
    let program =
        |head: &str, body: &str| format!("{VALID}\nfn inner({head} {{\n{body}  return unit;\n}}\n");
    let passed = "rows: &Array<u64, 4>, n: u64) -> r: unit pure contract {\n  requires n <= 4_u64;\n  requires forall held(k in 0_u64..0_u64): rows^[k] < n;\n}";
    let written = "rows: &Array<u64, 4>, n: u64) -> r: unit writes(rows) contract {\n  requires n <= 4_u64;\n}";
    let own = "v: u64, n: u64) -> r: unit pure contract {\n  requires n <= 4_u64;\n}";
    let filled = "  let rows = array_filled::<u64, 4>(value: v);\n";
    let establish = |place: &str| {
        format!(
            "  for (\n    i in 0_u64..t,\n    invariant forall small(j in 0_u64..i): {place}[j] < 4_u64\n  ) {{\n    set {place}[i] = 0_u64;\n  }}\n"
        )
    };
    let cases = [
        (
            program(passed, "  let t = n;\n  need(cells: rows, m: t);\n"),
            vec![
                words::add_requirement("forall valid(j in 0_u64..n): rows^[j] < 4_u64"),
                words::add_range_loop(
                    "need(cells: rows, m: t)",
                    "forall valid(j in 0_u64..t): rows^[j] < 4_u64",
                ),
            ],
            vec![
                program(
                    &passed.replace(
                        "\n}",
                        "\n  requires forall valid(j in 0_u64..n): rows^[j] < 4_u64;\n}",
                    ),
                    "  let t = n;\n  need(cells: rows, m: t);\n",
                ),
                program(
                    written,
                    &format!(
                        "  let t = n;\n{}  need(cells: rows, m: t);\n",
                        establish("rows^")
                    ),
                ),
            ],
        ),
        (
            program(
                own,
                &format!("  let t = n;\n{filled}  need(cells: &rows, m: t);\n"),
            ),
            vec![words::add_range_loop(
                "need(cells: &rows, m: t)",
                "forall valid(j in 0_u64..t): rows[j] < 4_u64",
            )],
            vec![program(
                own,
                &format!(
                    "  let t = n;\n{filled}{}  need(cells: &rows, m: t);\n",
                    establish("rows")
                ),
            )],
        ),
    ];
    let mut wrong = Vec::new();
    for (case, (rejected, repairs, repaired)) in cases.iter().enumerate() {
        with_sources_of(rejected, "inner", &mut one(), |_, _, sources| {
            let payload = sources
                .own_goals()
                .find(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                .and_then(|goal| goal.answer.payload.as_ref());
            match payload {
                Some(payload)
                    if payload.disposition == Disposition::Unproved
                        && payload.instance.as_deref() == Some("need")
                        && payload.repairs == *repairs => {}
                _ => wrong.push(format!(
                    "case {case}: {payload:?}; unformed {:?}",
                    sources.unformed
                )),
            }
        });
        for (index, source) in repaired.iter().enumerate() {
            with_sources_of(source, "inner", &mut one(), |_, _, sources| {
                let called = sources
                    .own_goals()
                    .filter(|goal| goal.kind == obligations::OwnKind::RangeRequirement)
                    .map(|goal| goal.answer.outcome.clone())
                    .collect::<Vec<_>>();
                let outcomes = outcomes(sources);
                if called != [Outcome::Proved]
                    || outcomes.iter().any(|outcome| *outcome != Outcome::Proved)
                    || !sources.unformed.is_empty()
                {
                    wrong.push(format!(
                        "case {case}, repair {index}: {outcomes:?}; unformed {:?}",
                        sources.unformed
                    ));
                }
            });
            crate::semantic::tests::with_semantics(
                format!("{source}{}", super::MAIN).as_bytes(),
                |outcome| {
                    if !matches!(outcome, crate::SemanticOutcome::Complete(_)) {
                        wrong.push(format!("case {case}, repair {index}: {outcome:?}"));
                    }
                },
            );
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// An enum whose payload's type, or a field's of it, carries an invariant,
/// and a call that gives one.
fn carriers(deep: bool) -> String {
    let leaf = "struct Leaf {\n  v: u64;\n  invariant small(leaf): leaf.v <= 9_u64;\n}\n\n";
    let (outer, payload, built) = if deep {
        (
            "struct Outer {\n  leaf: Leaf;\n  pad: u64;\n}\n\n",
            "outer: Outer",
            "  let outer = Outer(leaf: leaf, pad: 0_u64);\n  return Pick::Just(outer: outer);\n",
        )
    } else {
        ("", "leaf: Leaf", "  return Pick::Just(leaf: leaf);\n")
    };
    format!(
        "{leaf}{outer}enum Pick {{\n  Nothing();\n  Just({payload});\n}}\n\nfn at_most(value: u64, limit: u64) -> r: unit pure contract {{\n  requires value <= limit;\n}} {{\n  return unit;\n}}\n\nfn pick(n: u64) -> p: Pick pure contract {{\n  requires n <= 9_u64;\n}} {{\n  let leaf = Leaf(v: n);\n{built}}}\n\n"
    )
}

/// [INV-2, CALL-6, REL-6] a type invariant an enum's payload carries, or a
/// field of it does, holds of a joined value where it holds the variant:
/// each input gives it while that input is taken. It is proved where every
/// input's type carries it, and not where one builds the payload with a
/// bound nothing gives.
#[test]
fn a_joined_values_payload_keeps_its_types_invariant() {
    let inner = |requires: &str, body: &str| {
        format!(
            "fn inner(flag: Bool, a: u64, b: u64) -> p: Pick pure contract {{\n  requires a <= 9_u64;\n{requires}}} {{\n{body}}}\n"
        )
    };
    let both = "  requires b <= 9_u64;\n";
    let joined = |second: &str| {
        format!(
            "  let r = if flag {{\n    give pick(n: a);\n  }} else {{\n{second}  }}\n  return r;\n"
        )
    };
    let called = "    give pick(n: b);\n";
    let deep = "    let leaf = Leaf(v: b);\n    let outer = Outer(leaf: leaf, pad: 1_u64);\n    give Pick::Just(outer: outer);\n";
    let flat = "    let leaf = Leaf(v: b);\n    give Pick::Just(leaf: leaf);\n";
    let used = |arm: &str, limit: u64| {
        format!(
            "  let r = if flag {{\n    give pick(n: a);\n  }} else {{\n{called}  }}\n  match r {{\n    {arm} => {{\n      at_most(value: got, limit: {limit}_u64);\n    }}\n    Nothing() => {{\n    }}\n  }}\n  return Pick::Nothing();\n"
        ).replace("got,", if arm.starts_with("Just(outer") { "got.leaf.v," } else { "got.v," })
    };
    let mut wrong = Vec::new();
    for (name, items, proved) in [
        (
            "one call",
            format!(
                "{}{}",
                carriers(false),
                inner(both, "  return pick(n: a);\n")
            ),
            true,
        ),
        (
            "two calls",
            format!("{}{}", carriers(false), inner(both, &joined(called))),
            true,
        ),
        (
            "a call and a construction",
            format!("{}{}", carriers(false), inner(both, &joined(flat))),
            true,
        ),
        (
            "no bound of the construction",
            format!("{}{}", carriers(false), inner("", &joined(flat))),
            false,
        ),
        (
            "a match of the join",
            format!(
                "{}{}",
                carriers(false),
                inner(both, &used("Just(leaf: got)", 9))
            ),
            true,
        ),
        (
            "a match past the bound",
            format!(
                "{}{}",
                carriers(false),
                inner(both, &used("Just(leaf: got)", 8))
            ),
            false,
        ),
        (
            "one call, in a field",
            format!(
                "{}{}",
                carriers(true),
                inner(both, "  return pick(n: a);\n")
            ),
            true,
        ),
        (
            "two calls, in a field",
            format!("{}{}", carriers(true), inner(both, &joined(called))),
            true,
        ),
        (
            "no bound of the construction, in a field",
            format!("{}{}", carriers(true), inner("", &joined(deep))),
            false,
        ),
        (
            "a match of the join, in a field",
            format!(
                "{}{}",
                carriers(true),
                inner(both, &used("Just(outer: got)", 9))
            ),
            true,
        ),
    ] {
        with_sources_of(&items, "inner", &mut one(), |_, _, sources| {
            let outcomes = outcomes(sources);
            let all = sources.unformed.is_empty()
                && outcomes.iter().all(|outcome| *outcome == Outcome::Proved);
            if all != proved {
                wrong.push(format!(
                    "{name}: {outcomes:?}; unformed {:?}",
                    sources.unformed
                ));
            }
        });
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [DER-1, OP-17] The read selects a clause whose guard is the only
/// comparison with 3. The next round can select the family for i.
#[test]
fn a_range_instance_selects_a_quotient_bound() {
    let items = BOUNDED
        .replace("i: u64)", "i: u64, n: u64, d: u64)")
        .replace("8_u64): a^[k]", "8_u64) when i <= 3_u64: a^[k]");
    with_sources_of(&items, "inner", &mut one(), |kept, state, sources| {
        let answer = answer_of(kept, sources, RecordKind::LocalInvariant);
        let Claim::Relation(goal) = &answer.goal.claim else {
            panic!("a relation: {answer:?}");
        };
        let at = local_invariant_point(kept);
        let i = entry_of(kept, state, "i");
        let n = entry_of(kept, state, "n");
        let d = entry_of(kept, state, "d");
        for factor in [4, 5] {
            let facts = [
                super::one::quotient_family(n, d, i),
                Fact::Relation(atom(&[(n, 1)], Written::Less, &[(d, factor)], 0)),
                Fact::Relation(atom(&[(d, 1)], Written::GreaterEqual, &[], 1)),
            ];
            let judged = derive::judge_with(state, at, &facts, goal, Shortcuts::Off).unwrap();
            if factor == 4 {
                assert_eq!(judged.outcome, Outcome::Proved);
            } else {
                assert!(matches!(judged.outcome, Outcome::Open { .. }), "{judged:?}");
            }
        }
    });
}
