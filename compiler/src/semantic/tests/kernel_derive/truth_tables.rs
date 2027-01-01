//! [DER-1, REL-1, OP-7, OP-16] combinations of `Bool`s against their truth
//! tables: over `Bool` parameters every valuation can be listed, so whether
//! a goal follows from facts is known without the derivation. What is
//! derived must follow, and what the parameters' own values fix must be
//! derived. An equality of two `Bool`s is the negation of their exclusive or
//! [DER-1 step 2], so it is one value however it is associated.

use std::fmt::Write as _;

use super::adversarial::holds;
use super::truths::{at_marks, is};
use super::*;

struct Stream(u64);

impl Stream {
    fn next(&mut self, below: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as usize % below
    }
}

/// Runs `run` over `count` `Bool` parameters with no fact about them.
fn over_flags(count: usize, run: impl FnOnce(&mut State<'_>, Point, &[ValueId])) {
    let flags = (0..count)
        .map(|at| format!("f{at}: Bool"))
        .collect::<Vec<_>>()
        .join(", ");
    let marks = (0..count)
        .map(|at| format!("  mark(flag: f{at});\n"))
        .collect::<String>();
    at_marks(
        &format!("fn probe({flags}) -> result: unit pure {{\n{marks}  return unit;\n}}\n"),
        |state, marks| {
            let flags = marks.iter().map(|(_, value)| *value).collect::<Vec<_>>();
            let (point, _) = marks.last().expect("a mark");
            run(state, *point, &flags);
        },
    );
}

fn leaf(stream: &mut Stream, state: &mut State<'_>, flags: &[ValueId]) -> Relation<ValueId> {
    let [one, other] = [stream.next(flags.len()), stream.next(flags.len())];
    let [tag, second] = [one, other].map(|at| state.tag(flags[at]).expect("a tag"));
    match stream.next(9) {
        0..=2 => is(state, flags[one], true),
        3 => is(state, flags[one], false),
        4 => compare(&Sum::term(tag), Written::NotEqual, &constant(1)),
        5 if one != other => compare(&Sum::term(tag), Written::Equal, &Sum::term(second)),
        6 if one != other => {
            let mut sum = Sum::term(tag);
            sum.add_term(second, &Num::from(1_i128));
            at_most(&sum, &constant(1))
        }
        7 if one != other => at_most(&Sum::term(tag), &Sum::term(second)),
        _ => [Relation::True, Relation::False][stream.next(2)].clone(),
    }
}

fn combination(
    stream: &mut Stream,
    state: &mut State<'_>,
    flags: &[ValueId],
    depth: usize,
) -> Relation<ValueId> {
    if depth == 0 || stream.next(5) == 0 {
        return leaf(stream, state, flags);
    }
    let row = stream.next(6);
    let parts = if row == 0 {
        1
    } else {
        2 + usize::from(row < 3 && stream.next(3) == 0)
    };
    let mut parts = (0..parts)
        .map(|_| combination(stream, state, flags, depth - 1))
        .collect::<Vec<_>>();
    match row {
        0 => Relation::Not(Box::new(parts.remove(0))),
        1 | 3 => Relation::And(parts),
        2 | 4 => Relation::Or(parts),
        _ => {
            let right = parts.remove(1);
            Relation::xor(parts.remove(0), right)
        }
    }
}

/// [DER-1, REL-1] over generated facts, one of them "when G:", a goal is
/// proved only where each valuation of the facts makes it true and refuted
/// only where none does, with the shortcut on and off alike; and where the
/// facts fix each parameter the goal has its value, with no case tried.
#[test]
fn a_combination_is_derived_only_where_its_truth_table_gives_it() {
    over_flags(3, |state, point, flags| {
        let tags = flags
            .iter()
            .map(|flag| state.tag(*flag).expect("a tag"))
            .collect::<Vec<_>>();
        let mut stream = Stream(0x1749_7ab1);
        let (mut proved, mut refuted, mut open) = (0, 0, 0);
        for round in 0..700_usize {
            let goal = combination(&mut stream, state, flags, 3);
            let plain = (0..stream.next(3))
                .map(|_| combination(&mut stream, state, flags, 2))
                .collect::<Vec<_>>();
            let [guard, then] = [1, 2].map(|depth| combination(&mut stream, state, flags, depth));
            let mut facts = plain
                .iter()
                .cloned()
                .map(Fact::Relation)
                .collect::<Vec<_>>();
            let conditional = stream.next(2) == 0;
            if conditional {
                facts.push(Fact::When {
                    guard: Box::new(Fact::Relation(guard.clone())),
                    fact: Box::new(Fact::Relation(then.clone())),
                });
            }
            let truth = |relation: &Relation<ValueId>, row: usize| {
                let value = |value: ValueId| {
                    tags.iter()
                        .position(|tag| *tag == value)
                        .map(|at| (row >> at & 1) as i128)
                };
                holds(relation, &value).expect("a relation over the parameters")
            };
            let models = (0..8)
                .filter(|row| {
                    plain.iter().all(|fact| truth(fact, *row))
                        && !(conditional && truth(&guard, *row) && !truth(&then, *row))
                })
                .collect::<Vec<_>>();
            let judge = |state: &mut State<'_>, facts: &[Fact], shortcuts| {
                judge_with(state, point, facts, &goal, shortcuts).expect("judged")
            };
            let found = judge(state, &facts, Shortcuts::Off);
            let shown = || format!("round {round}: {goal:?} from {facts:?}, true in {models:?}");
            assert_eq!(
                judge(state, &facts, Shortcuts::On).outcome,
                found.outcome,
                "{}",
                shown()
            );
            match found.outcome {
                Outcome::Proved => {
                    proved += 1;
                    assert!(
                        models.iter().all(|row| truth(&goal, *row)),
                        "proved, {}",
                        shown()
                    );
                }
                Outcome::Refuted => {
                    refuted += 1;
                    assert!(
                        !models.iter().any(|row| truth(&goal, *row)),
                        "refuted, {}",
                        shown()
                    );
                }
                Outcome::Open { .. } => open += 1,
                Outcome::OverCeiling(ceiling) => panic!("over {ceiling:?}, {}", shown()),
            }
            if let Some(row) = models.get(round % models.len().max(1)) {
                for (at, flag) in flags.iter().enumerate() {
                    let holds = i128::from(crate::semantic::kernel::state::truth_tag(true))
                        == (row >> at & 1) as i128;
                    facts.push(Fact::Relation(is(state, *flag, holds)));
                }
                let fixed = judge(state, &facts, Shortcuts::Off);
                let expected = if truth(&goal, *row) {
                    Outcome::Proved
                } else {
                    Outcome::Refuted
                };
                assert_eq!(
                    (fixed.outcome, fixed.work.trials),
                    (expected, 0),
                    "round {round}, row {row}: {goal:?} from {facts:?}"
                );
            }
        }
        assert!(
            proved > 100 && refuted > 50 && open > 100,
            "{proved} proved, {refuted} refuted, {open} open"
        );
    });
}

/// [DER-1, OP-7, OP-16] rows computed over three `Bool`s, one tested and
/// another asked for on each arm: a truth is derived only where the truth
/// table gives it there.
#[test]
fn a_computed_truth_is_derived_only_where_its_truth_table_gives_it() {
    let mut stream = Stream(0x1749_c0de);
    let (mut proved, mut refuted) = (0, 0);
    for _ in 0..40 {
        let mut names = vec!["f0".to_owned(), "f1".to_owned(), "f2".to_owned()];
        let mut tables = vec![0xaa_u8, 0xcc, 0xf0];
        let mut body = String::new();
        for at in 0..6 {
            let [left, right] = [stream.next(names.len()), stream.next(names.len())];
            let (a, b) = (&names[left], &names[right]);
            let (x, y) = (tables[left], tables[right]);
            let (row, table) = match stream.next(6) {
                0 => (format!("band({a}, {b})"), x & y),
                1 => (format!("bor({a}, {b})"), x | y),
                2 => (format!("bxor({a}, {b})"), x ^ y),
                3 => (format!("bnot({a})"), !x),
                4 => (format!("{a} == {b}"), !(x ^ y)),
                _ => (format!("{a} != {b}"), x ^ y),
            };
            writeln!(body, "  let g{at} = {row};").expect("written");
            names.push(format!("g{at}"));
            tables.push(table);
        }
        let [tested, asked] = [stream.next(6) + 3, stream.next(6) + 3];
        let (test, ask) = (&names[tested], &names[asked]);
        let items = format!(
            "fn probe(f0: Bool, f1: Bool, f2: Bool) -> result: unit pure {{\n{body}  if {test} {{\n    mark(flag: {ask});\n  }} else {{\n    mark(flag: {ask});\n  }}\n  return unit;\n}}\n"
        );
        at_marks(&items, |state, marks| {
            for ((point, value), rows) in marks.iter().zip([tables[tested], !tables[tested]]) {
                let goal = is(state, *value, true);
                match judge(state, *point, &goal).expect("judged").outcome {
                    Outcome::Proved => {
                        proved += 1;
                        assert_eq!(rows & !tables[asked], 0, "proved at {point:?} of\n{items}");
                    }
                    Outcome::Refuted => {
                        refuted += 1;
                        assert_eq!(rows & tables[asked], 0, "refuted at {point:?} of\n{items}");
                    }
                    Outcome::Open { .. } => {}
                    Outcome::OverCeiling(ceiling) => panic!("over {ceiling:?}"),
                }
            }
        });
    }
    assert!(
        proved > 10 && refuted > 5,
        "{proved} proved, {refuted} refuted"
    );
}

/// [DER-1] step 2: the result of an equality of two truth values is one
/// equality with their exclusive or, which states its parity. So a chain of
/// `==`, or of `!=`, over `Bool`s is `True` where the same chain associated
/// the other way is, as a chain of `bxor` is.
#[test]
fn a_computed_equality_of_bools_is_one_value_in_every_association() {
    for (written, count) in [
        ("==", 4),
        ("!=", 4),
        ("==", 6),
        ("!=", 6),
        ("==", 16),
        ("!=", 16),
    ] {
        let flags = (1..=count)
            .map(|at| format!("flag{at}: Bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let forward = (2..=count)
            .map(|at| format!("  let a{at} = a{} {written} flag{at};\n", at - 1))
            .collect::<String>();
        let backward = (1..count)
            .rev()
            .map(|at| format!("  let b{at} = flag{at} {written} b{};\n", at + 1))
            .collect::<String>();
        let items = format!(
            "fn probe({flags}) -> result: unit pure {{\n  let a1 = flag1;\n{forward}  let b{count} = flag{count};\n{backward}  if a{count} {{\n    mark(flag: b1);\n  }}\n  return unit;\n}}\n"
        );
        at_marks(&items, |state, marks| {
            let [(point, value)] = marks else {
                panic!("one mark: {marks:?}");
            };
            let goal = is(state, *value, true);
            let judged = judge_with(state, *point, &[], &goal, Shortcuts::Off).expect("judged");
            assert_eq!(
                (judged.outcome, judged.work.trials),
                (Outcome::Proved, 0),
                "{count} truth values by {written}"
            );
        });
    }
}

/// [DER-1] step 2: the result of `bnot` is one equality with its operand, so
/// a chain of negated exclusive ors, which is how a program writes that two
/// propositions are equal, is one value in every association, with no case
/// tried however long it is.
#[test]
fn a_computed_negation_keeps_the_parity_of_its_operand() {
    for count in [4, 8, 16] {
        let flags = (1..=count)
            .map(|at| format!("flag{at}: Bool"))
            .collect::<Vec<_>>()
            .join(", ");
        let step = |name: &str, at: usize, left: &str, right: &str| {
            format!(
                "  let odd{name}{at} = bxor({left}, {right});\n  let {name}{at} = bnot(odd{name}{at});\n"
            )
        };
        let forward = (2..=count)
            .map(|at| step("a", at, &format!("a{}", at - 1), &format!("flag{at}")))
            .collect::<String>();
        let backward = (1..count)
            .rev()
            .map(|at| step("b", at, &format!("flag{at}"), &format!("b{}", at + 1)))
            .collect::<String>();
        let items = format!(
            "fn probe({flags}) -> result: unit pure {{\n  let a1 = flag1;\n{forward}  let b{count} = flag{count};\n{backward}  if a{count} {{\n    mark(flag: b1);\n  }}\n  return unit;\n}}\n"
        );
        at_marks(&items, |state, marks| {
            let [(point, value)] = marks else {
                panic!("one mark: {marks:?}");
            };
            let goal = is(state, *value, true);
            let judged = judge_with(state, *point, &[], &goal, Shortcuts::Off).expect("judged");
            assert_eq!(
                (judged.outcome, judged.work.trials),
                (Outcome::Proved, 0),
                "{count} truth values"
            );
        });
    }
}

/// [DER-1] step 2, for the equalities a contract writes of two `Bool` places
/// [REL-1]: the exclusive or of `a != b` over the pairs of a ring of eight
/// `Bool`s is the same whichever way the ring is cut into pairs.
#[test]
fn a_written_equality_of_bools_is_one_value_in_every_pairing() {
    over_flags(8, |state, point, flags| {
        let tags = flags
            .iter()
            .map(|flag| state.tag(*flag).expect("a tag"))
            .collect::<Vec<_>>();
        let paired = |from: usize| {
            [0, 2, 4, 6]
                .map(|at| {
                    let [left, right] =
                        [at + from, at + from + 1].map(|at| Sum::term(tags[at % 8]));
                    compare(&left, Written::NotEqual, &right)
                })
                .into_iter()
                .reduce(Relation::xor)
                .expect("a pair")
        };
        let judged = judge_with(
            state,
            point,
            &[Fact::Relation(paired(0))],
            &paired(1),
            Shortcuts::Off,
        )
        .expect("judged");
        assert_eq!((judged.outcome, judged.work.trials), (Outcome::Proved, 0));
    });
}

const ENUMS: &str = "enum Step {\n  Small();\n  Large();\n}\n\nenum Wide {\n  Low();\n  Middle();\n  High();\n}\n\nenum Slot {\n  Empty();\n  Full(value: Bool);\n}\n\n";

/// [DER-1] step 2 takes the tag of every type of two variants for a truth
/// value, and no other tag. So rows computed over equalities of a type of two
/// variants, one of three and one whose second variant has a payload are
/// derived only where the table of all values of the parameters gives them,
/// and a chain of `==` over those equalities is one value in every
/// association.
#[test]
fn an_equality_of_enum_values_is_derived_only_where_the_values_give_it() {
    // Each parameter's value by number: `Slot`'s are `Empty`, and `Full` of
    // either `Bool`.
    let rows = (0..648_usize).map(|row| {
        [
            row % 2,
            row / 2 % 2,
            row / 4 % 3,
            row / 12 % 3,
            row / 36 % 3,
            row / 108 % 3,
            row / 324,
        ]
    });
    let rows = rows.collect::<Vec<_>>();
    let table = |holds: &dyn Fn(&[usize; 7]) -> bool| rows.iter().map(holds).collect::<Vec<bool>>();
    let leaves = [
        ("s == t", table(&|row| row[0] == row[1])),
        ("s != t", table(&|row| row[0] != row[1])),
        ("v == w", table(&|row| row[2] == row[3])),
        ("v != w", table(&|row| row[2] != row[3])),
        ("p == q", table(&|row| row[4] == row[5])),
        ("p != q", table(&|row| row[4] != row[5])),
        ("bnot(f)", table(&|row| row[6] != 0)),
    ];
    let probe = |body: &str, test: &str, ask: &str| {
        format!(
            "{ENUMS}fn probe(s: Step, t: Step, v: Wide, w: Wide, p: Slot, q: Slot, f: Bool) -> result: unit pure {{\n{body}  if {test} {{\n    mark(flag: {ask});\n  }} else {{\n    mark(flag: {ask});\n  }}\n  return unit;\n}}\n"
        )
    };
    let written = leaves
        .iter()
        .enumerate()
        .map(|(at, (row, _))| format!("  let g{at} = {row};\n"))
        .collect::<String>();

    let mut stream = Stream(0x1749_e4a3);
    let (mut proved, mut refuted, mut open) = (0, 0, 0);
    for _ in 0..30 {
        let mut body = written.clone();
        let mut tables = leaves
            .iter()
            .map(|(_, table)| table.clone())
            .collect::<Vec<_>>();
        for at in leaves.len()..leaves.len() + 4 {
            let [left, right] = [stream.next(at), stream.next(at)];
            let (row, holds): (String, fn(bool, bool) -> bool) = match stream.next(5) {
                0 => (format!("band(g{left}, g{right})"), |x, y| x && y),
                1 => (format!("bor(g{left}, g{right})"), |x, y| x || y),
                2 => (format!("bxor(g{left}, g{right})"), |x, y| x != y),
                3 => (format!("g{left} == g{right}"), |x, y| x == y),
                _ => (format!("g{left} != g{right}"), |x, y| x != y),
            };
            writeln!(body, "  let g{at} = {row};").expect("written");
            tables.push(
                tables[left]
                    .iter()
                    .zip(&tables[right])
                    .map(|(x, y)| holds(*x, *y))
                    .collect(),
            );
        }
        let [tested, asked] = [stream.next(tables.len()), stream.next(tables.len())];
        let items = probe(&body, &format!("g{tested}"), &format!("g{asked}"));
        at_marks(&items, |state, marks| {
            assert_eq!(marks.len(), 2, "{items}");
            for ((point, value), arm) in marks.iter().zip([true, false]) {
                let mut asked = tables[tested]
                    .iter()
                    .zip(&tables[asked])
                    .filter(|(test, _)| **test == arm)
                    .map(|(_, ask)| *ask);
                let goal = is(state, *value, true);
                match judge(state, *point, &goal).expect("judged").outcome {
                    Outcome::Proved => {
                        proved += 1;
                        assert!(
                            asked.all(|ask| ask),
                            "proved where the test is {arm} in\n{items}"
                        );
                    }
                    Outcome::Refuted => {
                        refuted += 1;
                        assert!(
                            asked.all(|ask| !ask),
                            "refuted where the test is {arm} in\n{items}"
                        );
                    }
                    Outcome::Open { .. } => open += 1,
                    Outcome::OverCeiling(ceiling) => panic!("over {ceiling:?}"),
                }
            }
        });
    }
    assert!(
        proved > 3 && refuted > 3 && open > 3,
        "{proved} proved, {refuted} refuted, {open} open"
    );

    let chains = "  let a1 = g0 == g2;\n  let a2 = a1 == g4;\n  let a3 = a2 == f;\n  let b1 = g4 == f;\n  let b2 = g2 == b1;\n  let b3 = g0 == b2;\n";
    at_marks(
        &probe(&format!("{written}{chains}"), "a3", "b3"),
        |state, marks| {
            for ((point, value), arm) in marks.iter().zip([true, false]) {
                let goal = is(state, *value, arm);
                let judged = judge_with(state, *point, &[], &goal, Shortcuts::Off).expect("judged");
                assert_eq!(
                    (judged.outcome, judged.work.trials),
                    (Outcome::Proved, 0),
                    "where the test is {arm}"
                );
            }
        },
    );

    // In no arm does the variant of `v` say whether `w` has it: a third
    // variant taken for no variant would leave its arm contradictory.
    let arms = ["Low", "Middle", "High"]
        .map(|name| format!("    {name}() => {{\n      mark(flag: same);\n    }}\n"))
        .concat();
    let items = format!(
        "{ENUMS}fn probe(v: Wide, w: Wide) -> result: unit pure {{\n  let same = v == w;\n  match v {{\n{arms}  }}\n  return unit;\n}}\n"
    );
    at_marks(&items, |state, marks| {
        assert_eq!(marks.len(), 3, "{items}");
        for (at, (point, value)) in marks.iter().enumerate() {
            let goal = is(state, *value, true);
            let outcome = judge(state, *point, &goal).expect("judged").outcome;
            assert!(
                matches!(outcome, Outcome::Open { .. }),
                "arm {at}: {outcome:?}"
            );
        }
    });
}
