//! [DER-1, STATE-2] the fact sources answered by the one derivation: a
//! clause "when G:" judged where it is read, a family instantiated at the
//! values the problem compares its value with, a routed postcondition
//! judged under its variant, a range goal left open without a bound, and a row
//! silent where the theory step refutes its point with no case tried.

use super::super::super::derive::literal::{Lin, Literal};
use super::super::super::derive::problem::{AtomKey, Former};
use super::super::super::derive::{self, Outcome, Shortcuts};
use super::super::super::number::Num;
use super::super::contracts::{ClauseKind, Contract, ContractTable};
use super::super::derivation::One;
use super::super::obligations::RecordKind;
use super::super::{Claim, ExitAnswer, Slot};
use super::{
    answer_of, atom, define_of, entry_of, forms_of, holds, instructions, kept, next, storage_root,
    with_row_state, with_sources_of,
};
use crate::ir::{
    IrAnalysisInstruction, IrInstruction, IrIntegerOperation, IrOperation, IrType, IrValueId,
};
use crate::semantic::kernel::relation::{Formed as FormedRelation, Relation, Written};
use crate::semantic::kernel::state::facts::{Fact, FamilySum};
use crate::semantic::kernel::state::values::{Step, ValueId};
use crate::semantic::kernel::state::{Point, State};
use crate::semantic::model::{CheckedType, IntegerType};
use crate::semantic::obligations::ObligationSubject;

fn one() -> One {
    One::new(Shortcuts::On)
}

const AT_MOST: &str = "fn at_most(value: i64, limit: i64) -> result: unit pure contract {\n  requires value <= limit;\n} {\n  return unit;\n}\n\n";

/// [OP-17, DER-1] the `/` row's clause "when a >= 0 and b >= 0: r <= a" is
/// judged where it is read: a guard written after the division supplies
/// a >= 0, and without it the call's requirement is not proved.
#[test]
fn a_when_clause_holds_where_its_guard_is_entailed() {
    let guarded = format!(
        "{AT_MOST}fn probe(dividend: i64, divisor: i64) -> result: unit pure contract {{\n  requires 1_i64 <= divisor;\n}} {{\n  let quotient = dividend / divisor;\n  if dividend >= 0_i64 {{\n    at_most(value: quotient, limit: dividend);\n  }}\n  return unit;\n}}\n"
    );
    with_sources_of(&guarded, "probe", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::CallRequirement);
        assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
    });
    let unguarded = format!(
        "{AT_MOST}fn probe(dividend: i64, divisor: i64) -> result: unit pure contract {{\n  requires 1_i64 <= divisor;\n}} {{\n  let quotient = dividend / divisor;\n  at_most(value: quotient, limit: dividend);\n  return unit;\n}}\n"
    );
    with_sources_of(&unguarded, "probe", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::CallRequirement);
        assert!(
            matches!(answer.outcome, Outcome::Open { .. }),
            "the clause's guard a >= 0 is not entailed: {answer:?}"
        );
    });
}

/// [REL-2, DER-1] a requirement whose merged coefficient of `x`, three times
/// the square of 2^63 - 1, is beyond `i128` is decided at the arguments'
/// exact values.
#[test]
fn a_coefficient_beyond_i128_is_decided_exactly() {
    let product = "(x * 9223372036854775807_i64) * 9223372036854775807_i64";
    for (x, outcome) in [(0, Outcome::Proved), (1, Outcome::Refuted)] {
        let items = format!(
            "fn need(x: i64, y: i64) -> result: unit pure contract {{\n  requires{product} +{product} +{product} <= y;\n}} {{\n  return unit;\n}}\n\nfn probe() -> result: unit pure {{\n  need(x: {x}_i64, y: 0_i64);\n  return unit;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::CallRequirement);
            assert_eq!(answer.outcome, outcome, "x = {x}: {answer:?}");
        });
    }
}

/// [REL-1] a computed equality of two arrays forms whatever their length, a
/// symbolic one included.
#[test]
fn an_equality_of_arrays_forms_at_every_length() {
    for (parameters, length) in [("", "4097"), ("<const n: u64>", "n"), ("", "4")] {
        let items = format!(
            "fn probe{parameters}(a: Array<u8, {length}>, b: Array<u8, {length}>) -> result: Bool pure {{\n  let same = a == b;\n  return same;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |_, _, sources| {
            assert!(
                sources.unformed.is_empty(),
                "{length}: {:?}",
                sources.unformed
            );
        });
    }
}

/// [REL-4, STATE-2] a range clause under `when nodes^[k].live is True` gives
/// its conclusion on the edge where the element's `live` is True and not on
/// the other: the clause and the edge number the variant alike.
#[test]
fn a_range_guard_holds_on_the_edge_of_its_truth_alone() {
    let read = "    let slot = nodes^[0_u64].slot;\n    need_zero(slot: slot);\n";
    for (arms, proved) in [
        (format!("{{\n{read}  }}"), true),
        (format!("{{\n  }} else {{\n{read}  }}"), false),
    ] {
        let items = format!(
            "struct Node {{\n  live: Bool;\n  slot: u64;\n}}\n\nfn need_zero(slot: u64) -> result: unit pure contract {{\n  requires slot == 0_u64;\n}} {{\n  return unit;\n}}\n\nfn probe(nodes: &Slots<Node, 1>) -> result: unit reads(nodes) contract {{\n  requires nodes^.len == 1_u64;\n  requires forall observed(k in 0_u64..nodes^.len) when nodes^[k].live is True: nodes^[k].slot == 0_u64;\n}} {{\n  if nodes^[0_u64].live {arms}\n  return unit;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::CallRequirement);
            assert_eq!(
                answer.outcome == Outcome::Proved,
                proved,
                "{arms}: {answer:?}"
            );
        });
    }
}

/// [STATE-3] a write of a payload field leaves the variant its enum holds: in
/// the arm of `Full`, the tag read after the write is the one tested. After a
/// write of the whole enum it is not known.
#[test]
fn a_payload_write_keeps_the_variant_that_was_tested() {
    for (write, known) in [("cell^.Full.value = 41_u64", true), ("cell^ = next", false)] {
        let items = format!(
            "enum Room {{\n  Empty();\n  Full(value: u64);\n}}\n\nfn mark() -> result: unit pure {{\n  return unit;\n}}\n\nfn probe(cell: &Room, next: Room) -> result: unit writes(cell) {{\n  match cell^ {{\n    Full(..) => {{\n      set {write};\n      mark();\n    }}\n    Empty() => {{\n    }}\n  }}\n  return unit;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, state, _| {
            let at = instructions(&kept.form)
                .into_iter()
                .find(|(_, instruction)| {
                    matches!(
                        instruction,
                        IrInstruction::Analysis(IrAnalysisInstruction::Call { .. })
                    )
                })
                .map(|(at, _)| at)
                .expect("the call of mark");
            let entry = entry_of(kept, state, "cell");
            let full = state
                .variant_tag(state.type_of(entry).expect("Room"), "Full")
                .expect("Full");
            let tag = state
                .value_at(at, storage_root(kept, "cell"), &[Step::Tag])
                .expect("a value")
                .expect("the cell holds one");
            let goal = atom(&[(tag, 1)], Written::Equal, &[], i128::from(full));
            let outcome = derive::judge(state, at, &goal).expect("judged").outcome;
            assert_eq!(
                outcome == Outcome::Proved,
                known,
                "after `set {write}`: {outcome:?}"
            );
            assert_ne!(outcome, Outcome::Refuted, "after `set {write}`");
        });
    }
}

/// [OP-17] a positive domain atom is derived by its row's Domain cell: the
/// `+` of two values each at most 10 is defined and publishes its sum, and
/// with no bound it is not proved; the `*` of two values is defined where
/// the products of their intervals' endpoints lie in the type's range.
#[test]
fn a_domain_atom_is_derived_by_its_row_s_domain_cell() {
    let cases = [
        (
            "a + b",
            "requires a <= 10_u64;\n  requires b <= 10_u64;",
            true,
        ),
        ("a + b", "requires a <= b;", false),
        (
            "a * b",
            "requires a <= 1000_u64;\n  requires b <= 1000_u64;",
            true,
        ),
        (
            "a * b",
            "requires a <= 4294967296_u64;\n  requires b <= 4294967296_u64;",
            false,
        ),
    ];
    for (expression, requirements, defined) in cases {
        let items = format!(
            "fn row(a: u64, b: u64) -> r: u64 pure contract {{\n  {requirements}\n}} {{\n  let s = {expression};\n  return s;\n}}\n"
        );
        with_sources_of(&items, "row", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::IntegerDomain);
            if defined {
                assert_eq!(
                    answer.outcome,
                    Outcome::Proved,
                    "{expression} under {requirements}: {answer:?}"
                );
            } else {
                assert!(
                    matches!(answer.outcome, Outcome::Open { .. }),
                    "{expression} under {requirements}: {answer:?}"
                );
            }
        });
    }
}

const NINE: &str = "fn at_most_nine(value: u64) -> result: unit pure contract {\n  requires value <= 9_u64;\n} {\n  return unit;\n}\n\n";

/// [OP-17, DER-1] the unsigned `/` row's family "r <= j where a - (j + 1) *
/// b <= -1" is instantiated at the j the goal compares the quotient with:
/// `total < 10 * divisor` bounds the quotient by 9, and `total < 11 *
/// divisor` does not.
#[test]
fn a_family_bounds_the_quotient_at_the_compared_value() {
    let program = |factor: u64| {
        format!(
            "{NINE}fn probe(total: u64, divisor: u64) -> result: unit pure contract {{\n  requires 1_u64 <= divisor;\n  requires divisor <= 1152921504606846976_u64;\n  requires total < {factor}_u64 * divisor;\n}} {{\n  let quotient = total / divisor;\n  at_most_nine(value: quotient);\n  return unit;\n}}\n"
        )
    };
    with_sources_of(&program(10), "probe", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::CallRequirement);
        assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
    });
    with_sources_of(&program(11), "probe", &mut one(), |kept, _, sources| {
        let answer = answer_of(kept, sources, RecordKind::CallRequirement);
        assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
    });
}

/// The family of `/` over `a` and `b` with result `r`: for each j >= 0,
/// `r <= j` where `a - (j + 1) * b <= -1`.
pub(super) fn quotient_family(a: ValueId, b: ValueId, r: ValueId) -> Fact {
    Fact::Family {
        when: FamilySum {
            terms: vec![(a, 1, 0), (b, -1, -1)],
            constant: (1, 0),
        },
        then: FamilySum {
            terms: vec![(r, 1, 0)],
            constant: (0, -1),
        },
    }
}

/// The `u64` quotient of `a` by `b`.
fn quotient_of(state: &mut State<'_>, a: ValueId, b: ValueId, unsigned: IrType) -> ValueId {
    let r = state
        .apply_row(
            &IrOperation::Integer {
                operation: IrIntegerOperation::DivideExact,
                operand_type: unsigned,
                arguments: vec![IrValueId(0); 2],
            },
            vec![a, b],
        )
        .expect("the row applies");
    state
        .note_type(r, CheckedType::Integer(IntegerType::U64))
        .expect("the quotient is typed");
    r
}

/// The rules a problem over `facts` and the goal's literals `goal` forms
/// at the function's entry, each as its premises and conclusions.
type Rules = Vec<(Vec<Literal>, Vec<Literal>)>;

fn rules_of(
    state: &mut State<'_>,
    facts: &[Fact],
    goal: impl FnOnce(&mut Former<'_, '_>) -> Vec<Literal>,
) -> (Rules, bool) {
    let entry = Point::at(0, 0).expect("a point");
    let mut former = Former::new(state, entry);
    for fact in facts {
        former.fact(fact).expect("the fact forms");
    }
    let goal = goal(&mut former);
    former.open_with(&[goal]).expect("the problem opens");
    let over = former.over_instances;
    (
        former
            .problem
            .rules
            .iter()
            .map(|rule| (rule.guards.clone(), rule.conclusions.clone()))
            .collect(),
        over,
    )
}

/// [DER-1] step 1 instantiates a family at each j a literal compares its
/// value with, and nowhere else: the goal `r <= 9` and its negation give
/// j = 9 alone, beside the type's greatest value, which the type range's
/// literal compares `r` with.
#[test]
fn a_family_is_instantiated_only_at_the_compared_values() {
    with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
        let r = quotient_of(state, a, b, unsigned);
        let (rules, over) = rules_of(state, &[quotient_family(a, b, r)], |former| {
            let r = former.lin(AtomKey::Value(r)).expect("an atom");
            vec![Literal::at_most(&r, &Lin::constant(Num::from(9)))]
        });
        assert!(!over);
        let greatest = Num::from(i128::from(u64::MAX));
        let bounds = rules
            .iter()
            .map(|(_, conclusions)| match conclusions.as_slice() {
                [conclusion] => conclusion.lin.constant.neg(),
                other => panic!("one conclusion: {other:?}"),
            })
            .collect::<Vec<_>>();
        assert_eq!(bounds, vec![Num::from(9), greatest], "{rules:?}");
    });
}

/// [DER-2] step 1 forms at most 256 instances of one family: 255 compared
/// values and the type's greatest value are within the ceiling, and one
/// more compared value puts the problem over it.
#[test]
fn a_family_with_257_instances_is_over_the_instances_ceiling() {
    for (compared, over) in [(255_i128, false), (256, true)] {
        with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
            let r = quotient_of(state, a, b, unsigned);
            let mut facts = vec![quotient_family(a, b, r)];
            facts.extend(
                (0..compared).map(|c| Fact::Relation(atom(&[(r, 1)], Written::LessEqual, &[], c))),
            );
            let (_, formed_over) = rules_of(state, &facts, |_| Vec::new());
            assert_eq!(formed_over, over, "{compared} compared values");
            let goal = atom(&[(a, 1)], Written::GreaterEqual, &[], 0);
            let entry = Point::at(0, 0).expect("a point");
            let judged =
                derive::judge_with(state, entry, &facts, &goal, Shortcuts::On).expect("judged");
            assert_eq!(
                judged.outcome == Outcome::OverCeiling(derive::instances::Ceiling::Instances),
                over,
                "{compared} compared values: {:?}",
                judged.outcome
            );
        });
    }
}

const RELAYED: &str = "fn bounded() -> s: Slot pure contract {\n  ensures when Full(value: v): v <= 5_u64;\n} {\n  return Slot::Full(value: 3_u64);\n}\n\nfn relay() -> s: Slot pure contract {\n  ensures when Full(value: v): v <= 5_u64;\n} {\n  let o = bounded();\n  return o;\n}\n";

/// [REL-6, CALL-6] a routed postcondition is judged where its result holds
/// its variant: the callee's routed fact gives it under that assumption,
/// and the same goal with nothing assumed is not proved.
#[test]
fn a_routed_postcondition_is_judged_under_its_variant() {
    with_sources_of(RELAYED, "relay", &mut one(), |kept, state, sources| {
        let record = kept
            .function
            .obligations
            .iter()
            .position(|record| matches!(record.subject, ObligationSubject::Postcondition { .. }))
            .expect("a postcondition record");
        let Slot::Exits(exits) = &sources.answers[record] else {
            panic!("exits: {:?}", sources.answers[record]);
        };
        let [ExitAnswer::Judged { point, answer, .. }] = exits.as_slice() else {
            panic!("one judged exit: {exits:?}");
        };
        assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
        assert!(!answer.goal.assuming.is_empty(), "{answer:?}");
        let Claim::Relation(goal) = &answer.goal.claim else {
            panic!("a relation: {answer:?}");
        };
        let alone = derive::judge_with(state, *point, &[], goal, Shortcuts::On).expect("judged");
        assert_ne!(alone.outcome, Outcome::Proved, "nothing assumed: {alone:?}");
    });
}

/// [DER-1] a clause "when G:" whose conclusion is no one conjunction is
/// asserted where G is entailed as a guarded disjunction: with `b <= 1`,
/// `when b <= 1: a <= 3 or a >= 7` leaves `a` no room for 5, and without it
/// nothing follows; `when b <= 1: false` makes a state that entails `b <= 1`
/// contradictory, so a goal no fact gives is proved there and only there.
/// No admitted `ensures` writes such a conclusion [REL-3], so the facts are
/// given to the derivation as a row's or a routed contract's would be.
#[test]
fn a_when_clause_with_several_alternatives_or_none_holds_where_its_guard_is_entailed() {
    with_row_state(|state, [a, b, _, _, _, _], _| {
        let entry = Point::at(0, 0).expect("a point");
        let guard = atom(&[(b, 1)], Written::LessEqual, &[], 1);
        let clause = |conclusion: Relation<ValueId>| Fact::When {
            guard: Box::new(Fact::Relation(guard.clone())),
            fact: Box::new(Fact::Relation(conclusion)),
        };
        let apart = clause(Relation::Or(vec![
            atom(&[(a, 1)], Written::LessEqual, &[], 3),
            atom(&[(a, 1)], Written::GreaterEqual, &[], 7),
        ]));
        let never = clause(Relation::False);
        let not_five = atom(&[(a, 1)], Written::NotEqual, &[], 5);
        let zero = atom(&[(a, 1)], Written::LessEqual, &[], 0);
        let guarded = Fact::Relation(guard.clone());
        for (facts, goal, proved) in [
            (vec![apart.clone(), guarded.clone()], &not_five, true),
            (vec![apart], &not_five, false),
            (vec![never.clone(), guarded], &zero, true),
            (vec![never], &zero, false),
        ] {
            for shortcuts in [Shortcuts::On, Shortcuts::Off] {
                let judged =
                    derive::judge_with(state, entry, &facts, goal, shortcuts).expect("judged");
                if proved {
                    assert_eq!(
                        judged.outcome,
                        Outcome::Proved,
                        "{facts:?} {goal:?} {shortcuts:?}"
                    );
                } else {
                    assert!(
                        matches!(judged.outcome, Outcome::Open { .. }),
                        "{facts:?} {goal:?} {shortcuts:?}: {:?}",
                        judged.outcome
                    );
                }
            }
        }
    });
}

/// [DER-1] Transfer the requirement to the exit with no fact to
/// establish it. Its arbitrary element is unconstrained.
#[test]
fn a_range_clause_goal_without_a_bound_is_open() {
    let items = "fn narrowed(items: &Slots<i64>, x: i64) -> result: i64 pure contract {\n  requires forall bounds(k in 0_u64..items^.len): x < items^[k];\n  ensures result <= x;\n} {\n  return x;\n}\n";
    let forms = forms_of(items, &["narrowed"]);
    let mut form = kept(&forms, "narrowed").clone();
    let id = form.function.id;
    let clause = form
        .contracts
        .requirements(id)
        .iter()
        .find_map(|contract| match &contract.formed {
            Ok(FormedRelation::Forall(clause)) => Some(clause.clone()),
            _ => None,
        })
        .expect("the range requirement is formed");
    let written = form
        .contracts
        .postconditions(id)
        .first()
        .cloned()
        .expect("the postcondition is formed");
    let mut contracts = ContractTable::default();
    contracts.add(
        id,
        ClauseKind::Ensures,
        Contract {
            range: true,
            formed: Ok(FormedRelation::Forall(clause)),
            ..written
        },
    );
    form.contracts = contracts;
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut one())
        .expect("the sources form");
    let record = form
        .function
        .obligations
        .iter()
        .position(|record| matches!(record.subject, ObligationSubject::Postcondition { .. }))
        .expect("a postcondition record");
    let Slot::Exits(exits) = &sources.answers[record] else {
        panic!("exits: {:?}", sources.answers[record]);
    };
    let [ExitAnswer::Judged { answer, .. }] = exits.as_slice() else {
        panic!("one judged exit: {exits:?}");
    };
    assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
}

/// [OP-17, OP-18] under the one derivation a row publishes nothing at a
/// point whose facts the theory step refutes with no case tried, and publishes
/// at a point contradictory only through a trial of cases [STATE-1].
#[test]
fn a_row_publishes_nothing_where_the_theory_step_refutes_its_point_with_no_split() {
    let cases = [
        ("requires a <= 3_u64;\n  requires a >= 5_u64;", false),
        (
            "define low = a <= 3_u64;\n  define high = a >= 7_u64;\n  requires a >= 4_u64;\n  requires a <= 6_u64;\n  requires bor(low, high);",
            true,
        ),
    ];
    for (requirements, published) in cases {
        let items = format!(
            "fn summed(a: u64, b: u64) -> r: u64 pure contract {{\n  {requirements}\n  requires b <= 10_u64;\n}} {{\n  let s = a + b;\n  return s;\n}}\n"
        );
        with_sources_of(&items, "summed", &mut one(), |kept, state, sources| {
            assert_eq!(
                answer_of(kept, sources, RecordKind::IntegerDomain).outcome,
                Outcome::Proved
            );
            let (at, result, _) = define_of(&kept.form, IrIntegerOperation::AddExact);
            let (whole, _) = derive::contradictory(state, at).expect("the state forms");
            let (no_split, _) =
                derive::contradictory_with_no_case(state, at).expect("the state forms");
            assert_eq!(
                (whole, no_split),
                (true, !published),
                "under {requirements}: the whole state, then the theory step with no split"
            );
            let result = state.class(result).expect("a class");
            let (a, b) = (entry_of(kept, state, "a"), entry_of(kept, state, "b"));
            let facts = state.facts(next(at)).expect("facts");
            let sum = holds(&[(result, 1)], Written::Equal, &[(a, 1), (b, 1)], 0);
            assert_eq!(
                facts.contains(&sum),
                published,
                "under {requirements}: {facts:?}"
            );
        });
    }
}

/// [OP-17] a conversion's atom over a constant is refuted where it fails at
/// every admitted pair, and unproved where the pairs differ: the cell of all
/// pairs together suffices for the atom and does not equal it.
#[test]
fn a_constant_conversion_is_refuted_only_where_every_pair_fails() {
    let cases = [
        ("<D: Int>", "D", "cvt::<u32, D>(100_u32)", "proved"),
        ("<D: Int>", "D", "cvt::<u32, D>(200_u32)", "open"),
        ("<D: Int>", "D", "cvt::<f64, D>(2.5_f64)", "refuted"),
        ("", "u8", "cvt::<u32, u8>(300_u32)", "refuted"),
        ("", "f32", "cvt::<u32, f32>(16777217_u32)", "refuted"),
        ("", "f32", "cvt::<u32, f32>(16777218_u32)", "proved"),
    ];
    for (generics, result, expression, expected) in cases {
        let items =
            format!("fn row{generics}() -> r: {result} pure {{\n  return {expression};\n}}\n");
        with_sources_of(&items, "row", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::ConversionDomain);
            let reached = match answer.outcome {
                Outcome::Proved => "proved",
                Outcome::Refuted => "refuted",
                Outcome::Open { .. } => "open",
                _ => "over a ceiling",
            };
            assert_eq!(reached, expected, "{expression}: {answer:?}");
        });
    }
}

/// [REL-6, DIAG-1] a requirement whose domain query is over constants names
/// its first conjunct not derived, as it is written: not the whole
/// conjunction, and not a conjunct the constants prove.
#[test]
fn a_constant_domain_conjunct_leaves_the_first_conjunct_not_derived() {
    let cases = [
        (
            "band(fits, low)",
            "16777218_u32",
            Outcome::Open {
                undecided: Vec::new(),
            },
            "x <= 9_u64",
        ),
        (
            "band(low, fits)",
            "16777217_u32",
            Outcome::Refuted,
            "x <= 9_u64",
        ),
        (
            "band(fits, low)",
            "16777217_u32",
            Outcome::Refuted,
            "cvt.defined::<u32, f32>(16777217_u32)",
        ),
    ];
    for (clause, constant, expected, first) in cases {
        let items = format!(
            "fn need(f: u32, x: u64) -> r: unit pure contract {{\n  define fits = cvt.defined::<u32, f32>(f);\n  define low = x <= 9_u64;\n  requires {clause};\n}} {{\n  return unit;\n}}\n\nfn probe(x: u64) -> r: unit pure {{\n  need(f: {constant}, x: x);\n  return unit;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::CallRequirement);
            assert_eq!(
                std::mem::discriminant(&answer.outcome),
                std::mem::discriminant(&expected),
                "{clause} at {constant}: {answer:?}"
            );
            let payload = answer
                .payload
                .as_ref()
                .expect("a goal not proved has a payload");
            assert_eq!(
                payload.first_not_derived.as_deref(),
                Some(first),
                "{clause} at {constant}"
            );
        });
    }
}

/// [DER-1] joins that share their inputs have many more paths than values;
/// the facts of the checked results they reach, held at the routed exit and
/// taken by it, grow with the joins and not with the paths, and so does the
/// work of naming the payload below them.
#[test]
fn checked_facts_of_shared_joins_grow_with_the_values() {
    let count = |joins: usize| {
        let mut body = String::from(
            "fn chain(value: u64, c: Bool) -> result: Result<u8, NarrowError> pure contract {\n  ensures when Ok(value: payload): payload < 8_u8;\n} {\n  let r0 = cvt.checked::<u64, u8>(value);\n  let low = iand(value, 3_u64);\n  let r1 = cvt.checked::<u64, u8>(low);\n",
        );
        for step in 2..joins + 2 {
            body.push_str(&format!(
                "  let r{step} = if c {{\n    give r{};\n  }} else {{\n    give r{};\n  }}\n",
                step - 1,
                step - 2
            ));
        }
        body.push_str(&format!("  return r{};\n}}\n", joins + 1));
        let forms = forms_of(&body, &["chain"]);
        let form = kept(&forms, "chain");
        let mut state = form.state().expect("the state forms");
        let mut derivation = super::Scripted::all(Outcome::Proved);
        form.sources(&mut state, &mut derivation)
            .expect("the sources form");
        let (exit, taken) = derivation
            .judged
            .iter()
            .map(|(point, goal)| (*point, goal.assuming.len()))
            .max_by_key(|(_, taken)| *taken)
            .expect("the exit is judged");
        let facts = taken + state.facts(exit).expect("the exit's facts").len();
        (facts, state.joined_paths_formed)
    };
    let (counts, formed): (Vec<_>, Vec<_>) = [6, 12, 18, 24, 30].map(count).into_iter().unzip();
    assert!(counts[0] > 1, "the exit takes facts: {counts:?}");
    assert!(
        counts[4] <= 5 * counts[0],
        "five times the joins: {counts:?}"
    );
    assert!(
        formed[0] > 0,
        "the exit names a payload below the joins: {formed:?}"
    );
    // Every six joins more add the same work.
    let added = formed
        .windows(2)
        .map(|pair| pair[1] - pair[0])
        .collect::<Vec<_>>();
    assert!(
        added.iter().all(|more| *more == added[0]),
        "paths formed below joined values: {formed:?}"
    );
}

/// [MSR-6, REL-2] at a generic function's symbolic instance a const generic
/// is one symbolic constant, read in a local invariant and in the body alike:
/// the invariant is answered, derived where the requirement bounds the other
/// term and not derived where it does not [REL-6]. The postcondition makes
/// the symbolic instance one the check analyzes.
#[test]
fn a_const_generic_is_one_symbolic_constant_at_the_symbolic_instance() {
    for (requirement, holds_there) in [("index <= 3_u64", true), ("index == 4_u64", false)] {
        let items = format!(
            "fn probe<const n: u64>(index: u64) -> r: u64 pure contract {{\n  requires {requirement};\n  ensures r == n;\n}} {{\n  invariant within: n + index <= n + 3_u64;\n  return n;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
            assert!(
                sources.unanswered.is_empty(),
                "under {requirement}: {:?}",
                sources.unanswered
            );
            let invariant = answer_of(kept, sources, RecordKind::LocalInvariant);
            assert_eq!(
                invariant.outcome == Outcome::Proved,
                holds_there,
                "under {requirement}: {invariant:?}"
            );
            if holds_there {
                let Some(Slot::Exits(exits)) = kept
                    .function
                    .obligations
                    .iter()
                    .position(|record| {
                        super::super::obligations::kind(&kept.function, record)
                            == RecordKind::Postcondition
                    })
                    .map(|index| &sources.answers[index])
                else {
                    panic!("one postcondition record");
                };
                assert!(
                    exits.iter().all(|exit| matches!(exit, ExitAnswer::Judged { answer, .. } if answer.outcome == Outcome::Proved)),
                    "the returned const generic is the one the postcondition reads: {exits:?}"
                );
            }
        });
    }
}

/// [MSR-1, MSR-6] a window whose type fixes its capacity at a const generic
/// has that capacity in every state [STATE-2]: at the symbolic instance its
/// `cap` is the const generic, in an invariant with no read before it and in
/// a body read alike, after a loop whose `place_front` writes the whole
/// window too, where no row fact enters the header [EFF-5, STATE-5].
#[test]
fn a_fixed_capacity_named_by_a_const_generic_is_the_const_generic() {
    let items = "fn probe<const n: u64>() -> r: u64 pure contract {\n  ensures r == n;\n} {\n  let built = ring_new::<u8, n>();\n  for @fill (\n    at in 0_u64..n,\n    invariant spare: built.cap - built.len + at >= n\n  ) {\n    place_front(window: &built, value: 7_u8);\n  }\n  invariant whole: built.cap == n;\n  let capacity = built.cap;\n  return capacity;\n}\n";
    with_sources_of(items, "probe", &mut one(), |kept, _, sources| {
        let whole = answer_of(kept, sources, RecordKind::LocalInvariant);
        assert_eq!(
            whole.outcome,
            Outcome::Proved,
            "the capacity the invariant names: {whole:?}"
        );
        let Some(Slot::Exits(exits)) = kept
            .function
            .obligations
            .iter()
            .position(|record| {
                super::super::obligations::kind(&kept.function, record) == RecordKind::Postcondition
            })
            .map(|index| &sources.answers[index])
        else {
            panic!("one postcondition record");
        };
        assert!(
            exits.iter().all(|exit| matches!(exit, ExitAnswer::Judged { answer, .. } if answer.outcome == Outcome::Proved)),
            "the capacity read is the const generic: {exits:?}"
        );
    });
}

/// [STATE-2, TYPE-12] a capacity fixed by a const expression over a const
/// generic is what the expression computes, where a relation names it and
/// where the body reads it. A quotient is one value of which nothing else is
/// known.
#[test]
fn a_fixed_capacity_named_by_a_const_expression_is_its_value() {
    for (argument, right, holds_there) in [
        ("n * 2", "2_u64 * n", true),
        ("2 * n", "n + n", true),
        ("n + 1", "n + 1_u64", true),
        ("8 - n", "8_u64 - n", true),
        ("n * 2", "n", false),
        ("n / 2", "n", false),
    ] {
        for left in ["w.cap", "read"] {
            let items = format!(
                "fn probe<const n: u64>(w: Slots<u8, {argument}>) -> r: u64 pure contract {{\n  ensures r >= 0_u64;\n}} {{\n  let read = w.cap;\n  invariant whole: {left} == {right};\n  return read;\n}}\n"
            );
            with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
                let whole = answer_of(kept, sources, RecordKind::LocalInvariant);
                assert_eq!(
                    whole.outcome == Outcome::Proved,
                    holds_there,
                    "{left} at {argument}: {whole:?}"
                );
            });
        }
    }
}

/// [CONST-2, REL-2] a relation that names a named constant's struct field
/// reads the integer the constant holds there, below a nested field too: a
/// requirement gives it to the body, and owes it at a call.
#[test]
fn a_relation_reads_a_named_constant_s_field() {
    let declared = "struct Pair {\n  low: u64;\n  high: u64;\n}\n\nstruct Limits {\n  most: u64;\n  span: Pair;\n}\n\nconst limits: Limits = Limits(most: 7_u64, span: Pair(low: 2_u64, high: 9_u64));\n\n";
    for (required, stated, holds_there) in [
        ("limits.most", "7_u64", true),
        ("limits.most", "6_u64", false),
        ("limits.span.high", "9_u64", true),
    ] {
        let items = format!(
            "{declared}fn probe(x: u64) -> r: u64 pure contract {{\n  requires x <= {required};\n}} {{\n  invariant within: x <= {stated};\n  return x;\n}}\n"
        );
        with_sources_of(&items, "probe", &mut one(), |kept, _, sources| {
            assert!(
                sources.unanswered.is_empty(),
                "{required}, {stated}: {:?}",
                sources.unanswered
            );
            let within = answer_of(kept, sources, RecordKind::LocalInvariant);
            assert_eq!(
                within.outcome == Outcome::Proved,
                holds_there,
                "{required}, {stated}: {within:?}"
            );
        });
    }
    for (argument, holds_there) in [("7_u64", true), ("8_u64", false)] {
        let items = format!(
            "{declared}fn need(x: u64) -> r: u64 pure contract {{\n  requires x <= limits.most;\n}} {{\n  return x;\n}}\n\nfn caller() -> r: u64 pure {{\n  let given = need(x: {argument});\n  return given;\n}}\n"
        );
        with_sources_of(&items, "caller", &mut one(), |kept, _, sources| {
            let owed = answer_of(kept, sources, RecordKind::CallRequirement);
            assert_eq!(
                owed.outcome == Outcome::Proved,
                holds_there,
                "need(x: {argument}): {owed:?}"
            );
        });
    }
}

/// [CONST-2] a read of a named constant's struct field is the integer the
/// constant holds there, a field named `len` included [TYPE-5]: the
/// narrowing conversion of the read 7 is defined, and of a field holding 300
/// it is refuted, the operand being that one constant [OP-17].
#[test]
fn a_named_constant_s_field_read_is_the_integer_it_holds() {
    for (length, defined) in [("7_u32", true), ("300_u32", false)] {
        let items = format!(
            "struct Span {{\n  len: u32;\n  cap: u16;\n}}\n\nconst fixed: Span = Span(len: {length}, cap: 9_u16);\n\nfn narrowed() -> r: u8 pure {{\n  let read = fixed.len;\n  let narrow = cvt::<u32, u8>(read);\n  return narrow;\n}}\n"
        );
        with_sources_of(&items, "narrowed", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::ConversionDomain);
            let expected = if defined {
                Outcome::Proved
            } else {
                Outcome::Refuted
            };
            assert_eq!(
                answer.outcome, expected,
                "a field holding {length}: {answer:?}"
            );
        });
    }
}

/// A function of the body `statements`, which takes the last value of a shared
/// object's window.
fn takes_back(statements: &str) -> String {
    format!(
        "struct Queue {{\n  chunks: Box<Slots<u64>>;\n}}\n\nfn probe(queue: Shared<Queue>) -> result: u64 pure waits {{\n{statements}}}\n"
    )
}

/// [STATE-3, SHARE-2] the state an atomic statement holds is a place whose
/// parts keep their values from one read to the next: a length tested in the
/// block, or by the guard [STATE-2], is the length `take_back` requires to be
/// positive. Without the test, and where an earlier statement on the object
/// made it, the requirement is not proved.
#[test]
fn a_length_below_the_state_an_atomic_statement_holds_is_one_value() {
    const TAKE: &str = "let last = take_back(window: &state^.chunks.inner);";
    for (statements, proved) in [
        (
            format!(
                "  atomic state = &queue {{\n    if state^.chunks.inner.len > 0_u64 {{\n      {TAKE}\n      return last;\n    }}\n  }}\n  return 0_u64;\n"
            ),
            true,
        ),
        (
            format!(
                "  atomic state = &queue when state^.chunks.inner.len > 0_u64 {{\n    {TAKE}\n    return last;\n  }}\n"
            ),
            true,
        ),
        (
            format!("  atomic state = &queue {{\n    {TAKE}\n    return last;\n  }}\n"),
            false,
        ),
        (
            format!(
                "  let seen = False();\n  atomic state = &queue {{\n    set seen = state^.chunks.inner.len > 0_u64;\n  }}\n  atomic state = &queue {{\n    if seen {{\n      {TAKE}\n      return last;\n    }}\n  }}\n  return 0_u64;\n"
            ),
            false,
        ),
    ] {
        with_sources_of(
            &takes_back(&statements),
            "probe",
            &mut one(),
            |kept, _, sources| {
                let answer = answer_of(kept, sources, RecordKind::CallRequirement);
                if proved {
                    assert_eq!(answer.outcome, Outcome::Proved, "{statements}{answer:?}");
                } else {
                    assert!(
                        matches!(answer.outcome, Outcome::Open { .. }),
                        "{statements}{answer:?}"
                    );
                }
            },
        );
    }
}

/// [STATE-2, INV-2] each invariant the type of the state an atomic statement
/// holds carries is a fact where its block begins, of the state as it is
/// there: a value written into the state before the call is not bounded by it.
#[test]
fn the_invariants_of_the_state_an_atomic_statement_holds_are_facts_at_its_entry() {
    for (write, proved) in [("", true), ("    set c^.n = given;\n", false)] {
        let source = format!(
            "struct Tally {{\n  n: u64;\n  invariant few(tally): tally.n <= 9_u64;\n}}\n\nfn few(value: u64) -> result: unit pure contract {{\n  requires value <= 9_u64;\n}} {{\n  return unit;\n}}\n\nfn probe(tally: Shared<Tally>, given: u64) -> result: u64 pure waits {{\n  atomic c = &tally {{\n{write}    few(value: c^.n);\n  }}\n  return 0_u64;\n}}\n"
        );
        with_sources_of(&source, "probe", &mut one(), |kept, _, sources| {
            let answer = answer_of(kept, sources, RecordKind::CallRequirement);
            if proved {
                assert_eq!(answer.outcome, Outcome::Proved, "{answer:?}");
            } else {
                assert!(matches!(answer.outcome, Outcome::Open { .. }), "{answer:?}");
            }
        });
    }
}

const JOINED_LABELS: &str = "fn probe(a: u64, b: u64) -> r: u64 pure {
  let m = if a < b {
    give 1_u64;
  } else {
    give 2_u64;
  }
  return m;
}
";

/// [DER-1, DER-2] The first comparison exists only on one input of a
/// join. Its instance selects 3 for q, even though its guard is not given.
#[test]
fn join_input_selects_a_second_quotient_bound() {
    let forms = forms_of(JOINED_LABELS, &["probe"]);
    let form = kept(&forms, "probe");
    let mut state = form.state().unwrap();
    let join = (0..state.form().blocks.len())
        .map(super::block_id)
        .find(|block| state.arm_sources(*block).len() == 2)
        .unwrap();
    let a = entry_of(form, &mut state, "a");
    let b = entry_of(form, &mut state, "b");
    let ty = state
        .ir_type(CheckedType::Integer(IntegerType::U64))
        .unwrap();
    let two = state.constant(IntegerType::U64, 2).unwrap().unwrap();
    let q = quotient_of(&mut state, a, b, ty);
    let k = quotient_of(&mut state, q, two, ty);
    let trigger = state
        .on_arms(
            join,
            vec![0],
            Fact::Relation(atom(&[(k, 1)], Written::Greater, &[], 1)),
        )
        .unwrap();
    let guarded = state
        .on_arms(join, vec![0], quotient_family(a, b, q))
        .unwrap();
    let bound = |value: &Lin, j: i128| Literal::at_most(value, &Lin::constant(Num::from(j)));
    for (count, repeated) in [(253, false), (254, false), (253, true)] {
        let mut former = Former::new(&mut state, super::point(0, 0));
        for fact in [guarded.clone(), quotient_family(q, two, k), trigger.clone()] {
            former.fact(&fact).unwrap();
        }
        let inner = former.lin(AtomKey::Value(q)).unwrap();
        let outer = former.lin(AtomKey::Value(k)).unwrap();
        // Two additional indices come from the u64 maxima of q and k.
        let mut goal = (10..10 + count)
            .map(|j| bound(&inner, j))
            .collect::<Vec<_>>();
        if repeated {
            // The guard of k <= 1 will select this same index again.
            goal.push(bound(&inner, 3));
        }
        goal.push(bound(&inner, 10));
        former.open_with(&[goal]).unwrap();
        let problem = &former.problem;
        let guard = bound(&inner, 3);
        assert!(
            problem
                .rules
                .iter()
                .any(|r| r.conclusions == [bound(&outer, 1)] && r.guards == [guard.clone()])
        );
        let mut selected = problem
            .rules
            .iter()
            .filter(|r| r.conclusions == [guard.clone()]);
        assert!(selected.next().unwrap().under.is_some());
        assert!(selected.next().is_none());
        assert!(
            !problem.given.iter().any(|g| g.literal == guard
                || g.literal == Literal::below(&Lin::constant(Num::ONE), &outer))
        );
        assert_eq!(former.over_instances, count == 254);
    }

    // Refute the same negated goal with the same arithmetic on both
    // inputs. Only input zero supplies the inner quotient family.
    for arm in [0, 1] {
        let mut former = Former::new(&mut state, super::point(0, 0));
        former.fact(&guarded).unwrap();
        former.fact(&quotient_family(q, two, k)).unwrap();
        former
            .fact(&holds(&[(a, 1)], Written::Less, &[(b, 4)], 0))
            .unwrap();
        let selector = former.lin(AtomKey::Selector(join)).unwrap();
        let outer = former.lin(AtomKey::Value(k)).unwrap();
        let chosen = Literal::equal(&selector, &Lin::constant(Num::from(arm)));
        former.hold(vec![vec![chosen, bound(&outer, 1).complement()]], true);
        former.open_with(&[]).unwrap();
        assert_eq!(former.problem.contradictory().0, arm == 0);
    }

    // Have the basis omit the sole triggering input. Keep its conditional
    // comparison in the problem so selection must consult the omitted arms.
    let first = state.arm_sources(join)[0];
    state.add(
        Point {
            block: first,
            index: 0,
        },
        holds(&[(a, 1)], Written::Less, &[], 0),
    );
    let at = Point {
        block: join,
        index: 0,
    };
    state.facts_at(at).unwrap();
    assert_eq!(state.left_out(join), &[0]);
    let mut former = Former::new(&mut state, at);
    for fact in [
        quotient_family(a, b, q),
        quotient_family(q, two, k),
        trigger,
    ] {
        former.fact(&fact).unwrap();
    }
    let inner = former.lin(AtomKey::Value(q)).unwrap();
    let outer = former.lin(AtomKey::Value(k)).unwrap();
    former.open_with(&[]).unwrap();
    for missing in [bound(&outer, 1), bound(&inner, 3)] {
        assert!(
            !former
                .problem
                .rules
                .iter()
                .any(|r| r.conclusions.contains(&missing))
        );
    }
}

/// [DER-1] Both polarities need the same two instances. Selecting the
/// inner bound must not discharge its own premise.
#[test]
fn nested_quotient_goals_use_both_polarities() {
    with_row_state(|state, [a, b, _, _, _, _], [unsigned, _]| {
        let two = state.constant(IntegerType::U64, 2).unwrap().unwrap();
        let q = quotient_of(state, a, b, unsigned);
        let k = quotient_of(state, q, two, unsigned);
        for factor in [4, 5] {
            let facts = [
                quotient_family(q, two, k),
                quotient_family(a, b, q),
                Fact::Relation(atom(&[(a, 1)], Written::Less, &[(b, factor)], 0)),
                Fact::Relation(atom(&[(b, 1)], Written::GreaterEqual, &[], 1)),
            ];
            for (op, expected) in [
                (Written::LessEqual, Outcome::Proved),
                (Written::Greater, Outcome::Refuted),
            ] {
                let goal = atom(&[(k, 1)], op, &[], 1);
                let result =
                    derive::judge_with(state, super::point(0, 0), &facts, &goal, Shortcuts::Off)
                        .unwrap();
                if factor == 4 {
                    assert_eq!(result.outcome, expected);
                } else {
                    assert!(matches!(result.outcome, Outcome::Open { .. }), "{result:?}");
                }
            }
        }
    });
}

/// [DER-1] Opening the joined value after the first round leaves only
/// one round for its input equalities. Naming it up front leaves two.
#[test]
fn a_joined_value_selects_bounds_only_after_its_definition_opens() {
    let forms = forms_of(JOINED_LABELS, &["probe"]);
    let form = kept(&forms, "probe");
    let mut state = form.state().unwrap();
    let delivered = form
        .form
        .blocks
        .iter()
        .find_map(|block| {
            block
                .parameters
                .iter()
                .zip(&block.parameter_roles)
                .find_map(|((value, _), role)| {
                    matches!(role.of, crate::ir::IrParameterOf::Delivered).then_some(*value)
                })
        })
        .expect("the if expression delivers its value");
    let joined = state.class(delivered).unwrap();
    let a = entry_of(form, &mut state, "a");
    let b = entry_of(form, &mut state, "b");
    let ty = state
        .ir_type(CheckedType::Integer(IntegerType::U64))
        .unwrap();
    let two = state.constant(IntegerType::U64, 2).unwrap().unwrap();
    let q = quotient_of(&mut state, a, b, ty);
    let k = quotient_of(&mut state, joined, b, ty);
    for early in [false, true] {
        let mut former = Former::new(&mut state, super::point(0, 0));
        for fact in [
            quotient_family(a, b, q),
            quotient_family(q, two, joined),
            quotient_family(joined, b, k),
        ] {
            former.fact(&fact).unwrap();
        }
        if early {
            former.lin(AtomKey::Value(joined)).unwrap();
        }
        // The first guard compares joined with 2*b, never a constant.
        let outer = former.lin(AtomKey::Value(k)).unwrap();
        let one = Lin::constant(Num::ONE);
        former
            .open_with(&[vec![Literal::at_most(&outer, &one)]])
            .unwrap();
        let middle = former.lin(AtomKey::Value(joined)).unwrap();
        let inner = former.lin(AtomKey::Value(q)).unwrap();
        let selected = |bound| {
            former
                .problem
                .rules
                .iter()
                .any(|r| r.conclusions.contains(&bound))
        };
        assert!(selected(Literal::at_most(&middle, &one)));
        assert_eq!(
            selected(Literal::at_most(&inner, &Lin::constant(Num::from(3)))),
            early
        );
    }
}
