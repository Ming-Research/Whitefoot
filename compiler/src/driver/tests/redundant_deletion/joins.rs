//! [OP-5, WAIT-3] whether deleting a decided test moves a started strand's join, over every small
//! function of a few shapes, against a model of [WAIT-3] and of the deletion written here from the
//! specification's text and sharing nothing with the checker's join plan.
//!
//! The model runs each function twice, as written and with the test deleted,
//! for each way its undecided tests and its `match` may go, and records what
//! executes and where the strand is joined. The deletion does what the program
//! did, so far as joins go, exactly where the two records are equal.

use std::collections::HashMap;

use super::{
    Change, SourceInput, canonical, checker_unit, program, redundancy, span_of, spelled, with_main,
};
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;
use crate::syntax::views::SyntaxView;

/// The condition of the test to delete.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Test {
    /// A comparison the parameter's bound decides.
    Fact,
    /// A parameter, which nothing decides: what its deletion would change is
    /// asked of the checker directly, as for every condition below.
    Flag,
    /// A comparison that reads the first strand's binding.
    Names,
    /// A call, which stays in front of the kept branch as a statement.
    Call,
    /// A call that reads the first strand's binding.
    NamingCall,
}

use Test::{Call, Fact, Flag, Names, NamingCall};

impl Test {
    fn calls(self) -> bool {
        matches!(self, Call | NamingCall)
    }

    fn names(self) -> bool {
        matches!(self, Names | NamingCall)
    }

    fn text(self, truth: bool) -> &'static str {
        match self {
            Fact if truth => "x < 9_u64",
            Fact => "x >= 9_u64",
            Flag => "flag",
            Names => "seen0 < 5_u64",
            Call => "take_one(queue: &q)",
            NamingCall => "is_low(value: seen0)",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Stmt {
    /// Starts a strand under the binding `seen0` or `seen1`.
    Start(usize),
    Plain,
    /// Reads the binding of a strand.
    Name(usize),
    Return,
    Break,
    Continue,
    /// `break @outer`.
    BreakOuter,
    /// An `if` on the undecided condition of this number in [`OPEN`]: two that
    /// stand in one body have two conditions, so neither decides the other.
    Open(usize, Vec<Stmt>, Option<Vec<Stmt>>),
    /// `match pick`, on an `Option` parameter: its `Some` and `None` arms.
    Match(Vec<Stmt>, Vec<Stmt>),
    /// A counted loop, and whether it is the one labelled `@outer`.
    For(bool, Vec<Stmt>),
    /// The test to delete: its condition, its truth and its branches.
    Decided(Test, bool, Vec<Stmt>, Option<Vec<Stmt>>),
    /// `let got = if …`, whose test is the one to delete.
    Value(Test, bool, Vec<Stmt>, Vec<Stmt>),
    /// `let got = ` and an [`Open`] or a [`Match`] that delivers.
    BoundBy(Box<Stmt>),
    /// `give`, of `seen0` or of a literal.
    Give(bool),
    /// What a deletion makes of a `give`: `let got = …`.
    Bound(bool),
    /// What the deletion leaves of a condition that calls, and whether it
    /// reads the first strand's binding.
    Called(bool),
}

use Stmt::{
    Bound, BoundBy, Break, BreakOuter, Called, Continue, Decided, For, Give, Match, Name, Open,
    Plain, Return, Start, Value,
};

/// The conditions nothing decides: a comparison and two parameters.
const OPEN: [&str; 3] = ["x < 2_u64", "left", "right"];

/// What encloses a part of a statement, inside that statement.
#[derive(Clone, Copy, Default)]
struct Inside {
    value: bool,
    any_loop: bool,
    outer: bool,
}

impl Stmt {
    fn blocks(&self) -> Vec<&Vec<Stmt>> {
        match self {
            Open(_, then, other) | Decided(_, _, then, other) => {
                std::iter::once(then).chain(other).collect()
            }
            Value(_, _, then, other) | Match(then, other) => vec![then, other],
            For(_, body) => vec![body],
            BoundBy(inner) => inner.blocks(),
            _ => Vec::new(),
        }
    }

    /// [WAIT-3] the executable subtree names the strand's binding or has an
    /// edge that leaves the block the statement stands in.
    fn joins(&self, strand: usize, inside: Inside) -> bool {
        match self {
            Name(named) => *named == strand,
            Return => true,
            Break | Continue => !inside.any_loop,
            BreakOuter => !inside.outer,
            Give(named) => (*named && strand == 0) || !inside.value,
            Bound(named) | Called(named) => *named && strand == 0,
            Decided(test, ..) | Value(test, ..) if test.names() && strand == 0 => true,
            _ => {
                let inside = Inside {
                    value: inside.value || matches!(self, Value(..) | BoundBy(_)),
                    any_loop: inside.any_loop || matches!(self, For(..)),
                    outer: inside.outer || matches!(self, For(true, _)),
                };
                self.blocks()
                    .into_iter()
                    .flatten()
                    .any(|inner| inner.joins(strand, inside))
            }
        }
    }

    fn diverges(&self) -> bool {
        match self {
            Return | Give(_) | Break | Continue | BreakOuter => true,
            Open(_, then, Some(other)) | Decided(_, _, then, Some(other)) | Match(then, other) => {
                ends(then) && ends(other)
            }
            _ => false,
        }
    }

    fn write(&self, out: &mut String) {
        let block = |out: &mut String, body: &[Stmt]| {
            out.push_str("{\n");
            body.iter().for_each(|inner| inner.write(out));
            out.push('}');
        };
        match self {
            Start(strand) => out.push_str(&format!(
                "let handle{strand} = shared_share::<u64>(shared: &kept);\nlet seen{strand} = spawn hold(handle: move handle{strand});\n"
            )),
            Plain => out.push_str("set y = 3_u64;\n"),
            Name(strand) => out.push_str(&format!("set y = seen{strand};\n")),
            Return => out.push_str("return 7_u64;\n"),
            Break => out.push_str("break;\n"),
            Continue => out.push_str("continue;\n"),
            BreakOuter => out.push_str("break @outer;\n"),
            Give(true) => out.push_str("give seen0;\n"),
            Give(false) => out.push_str("give 1_u64;\n"),
            Bound(_) | Called(_) => unreachable!("only the model reads a deletion's result"),
            BoundBy(inner) => {
                out.push_str("let got = ");
                inner.write(out);
            }
            For(outer, body) => {
                // The place in the text keeps nested loops' binders apart.
                out.push_str(&format!("for {}(i{} in 0_u64..x) ", if *outer { "@outer " } else { "" }, out.len()));
                block(out, body);
                out.push('\n');
            }
            Match(some, none) => {
                out.push_str("match pick {\nSome(value: held_value) => ");
                block(out, some);
                out.push_str("\nNone() => ");
                block(out, none);
                out.push_str("\n}\n");
            }
            Value(test, truth, then, other) => {
                out.push_str(&format!("let got = if {} ", test.text(*truth)));
                block(out, then);
                write_else(out, other);
            }
            Open(_, then, other) | Decided(_, _, then, other) => {
                out.push_str(&match self {
                    Decided(test, truth, ..) => format!("if {} ", test.text(*truth)),
                    Open(number, ..) => format!("if {} ", OPEN[*number]),
                    _ => unreachable!("the arm's two statements"),
                });
                block(out, then);
                match other {
                    None => out.push('\n'),
                    Some(other) => write_else(out, other),
                }
            }
        }
    }
}

/// [GRAM-6] an `else` that holds one `if` is a chain.
fn write_else(out: &mut String, other: &[Stmt]) {
    out.push_str(" else ");
    if let [only @ (Open(..) | Decided(..))] = other {
        only.write(out);
    } else {
        out.push_str("{\n");
        other.iter().for_each(|inner| inner.write(out));
        out.push_str("}\n");
    }
}

fn ends(block: &[Stmt]) -> bool {
    block.last().is_some_and(Stmt::diverges)
}

/// Whether some statement of `block`, or below it, follows one that never
/// continues, which FN-11 rejects.
fn unreachable(block: &[Stmt]) -> bool {
    block.iter().rev().skip(1).any(Stmt::diverges)
        || block
            .iter()
            .flat_map(Stmt::blocks)
            .any(|inner| unreachable(inner))
}

/// `block` with its one test deleted: the kept branch's statements stand in
/// the test's place, behind the condition's call where it makes one, and a
/// value's delivery becomes the binding's value.
fn deleted(block: &[Stmt]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for stmt in block {
        match stmt {
            Decided(test, truth, then, other) => {
                out.extend(test.calls().then_some(Called(test.names())));
                out.extend(if *truth {
                    then.clone()
                } else {
                    other.clone().unwrap_or_default()
                });
            }
            Value(test, truth, then, other) => {
                out.extend(test.calls().then_some(Called(test.names())));
                let (last, before) = (if *truth { then } else { other })
                    .split_last()
                    .expect("the kept branch delivers");
                out.extend(before.iter().cloned());
                out.push(match last {
                    Give(named) => Bound(*named),
                    last => BoundBy(Box::new(last.clone())),
                });
            }
            Open(number, then, other) => {
                out.push(Open(*number, deleted(then), other.as_deref().map(deleted)))
            }
            Match(some, none) => out.push(Match(deleted(some), deleted(none))),
            For(outer, body) => out.push(For(*outer, deleted(body))),
            BoundBy(inner) => out.push(BoundBy(Box::new(
                deleted(std::slice::from_ref(inner.as_ref())).remove(0),
            ))),
            other => out.push(other.clone()),
        }
    }
    out
}

/// Where one execution of the model goes: each undecided test, by its
/// condition's number, and its `match`.
#[derive(Clone, Copy)]
struct Path {
    open: [bool; OPEN.len()],
    some: bool,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Flow {
    Next,
    Return,
    Give,
    Break,
    Continue,
    BreakOuter,
}

/// What one execution does, a join by its strand.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Event {
    Join(usize),
    Did(&'static str),
}

/// Runs `block` along `path` into `record`. A test to delete leaves no record
/// of itself but its condition's call, and each loop runs its body twice.
fn run(block: &[Stmt], path: Path, record: &mut Vec<Event>) -> Flow {
    let mut pending = Vec::new();
    for stmt in block {
        pending.retain(|&strand| {
            let joined = stmt.joins(strand, Inside::default());
            if joined {
                record.push(Event::Join(strand));
            }
            !joined
        });
        let mut did = |what| record.push(Event::Did(what));
        let taken = match stmt {
            Start(strand) => {
                did("start");
                pending.push(*strand);
                continue;
            }
            Plain | Name(_) => {
                did("statement");
                continue;
            }
            Called(_) => {
                did("call");
                continue;
            }
            Bound(_) => {
                did("delivery");
                continue;
            }
            Give(_) => {
                did("delivery");
                return Flow::Give;
            }
            Return => {
                did("return");
                return Flow::Return;
            }
            Break => {
                did("break");
                return Flow::Break;
            }
            Continue => {
                did("continue");
                return Flow::Continue;
            }
            BreakOuter => {
                did("break outer");
                return Flow::BreakOuter;
            }
            For(outer, body) => {
                did("loop");
                for _ in 0..2 {
                    record.push(Event::Did("iteration"));
                    match run(body, path, record) {
                        Flow::Next | Flow::Continue => {}
                        Flow::Break => break,
                        Flow::BreakOuter if *outer => break,
                        leaving => return leaving,
                    }
                }
                continue;
            }
            BoundBy(inner) => match run(std::slice::from_ref(inner.as_ref()), path, record) {
                Flow::Give => continue,
                leaving => return leaving,
            },
            Open(number, then, other) => {
                did("test");
                if path.open[*number] {
                    Some(then)
                } else {
                    other.as_ref()
                }
            }
            Match(some, none) => {
                did("test");
                Some(if path.some { some } else { none })
            }
            Decided(test, truth, then, other) => {
                if test.calls() {
                    did("call");
                }
                if *truth { Some(then) } else { other.as_ref() }
            }
            Value(test, truth, then, other) => {
                if test.calls() {
                    did("call");
                }
                match run(if *truth { then } else { other }, path, record) {
                    Flow::Give => continue,
                    leaving => return leaving,
                }
            }
        };
        if let Some(taken) = taken {
            match run(taken, path, record) {
                Flow::Next => {}
                leaving => return leaving,
            }
        }
    }
    record.extend(pending.into_iter().map(Event::Join));
    Flow::Next
}

/// The record of `block` along `path`, joins that nothing separates in the
/// order of their strands.
fn record(block: &[Stmt], path: Path) -> Vec<Event> {
    let mut record = Vec::new();
    run(block, path, &mut record);
    record
        .chunk_by_mut(|a, b| matches!((a, b), (Event::Join(_), Event::Join(_))))
        .for_each(<[Event]>::sort_unstable);
    record
}

/// Whether deleting the test of `body` moves a join.
fn moves(body: &[Stmt]) -> bool {
    let after = deleted(body);
    (0..1 << (OPEN.len() + 1))
        .map(|ways: usize| Path {
            open: std::array::from_fn(|number| (ways >> number) & 1 == 1),
            some: (ways >> OPEN.len()) & 1 == 1,
        })
        .any(|path| record(body, path) != record(&after, path))
}

const CALLEES: &str = "fn hold(handle: Shared<u64>) -> r: u64 pure waits {\n  let seen = 0_u64;\n  atomic count = &handle {\n    set seen = count^;\n  }\n  return seen;\n}\n\nfn take_one(queue: &u64) -> taken: Bool writes(queue) {\n  set queue^ = 0_u64;\n  return True();\n}\n\nfn is_low(value: u64) -> low: Bool pure {\n  let low = value < 5_u64;\n  return low;\n}\n\n";

/// One function for each body.
fn functions(bodies: &[Vec<Stmt>]) -> String {
    let mut source = String::from(CALLEES);
    for (index, body) in bodies.iter().enumerate() {
        source.push_str(&format!("fn case_{index}(x: u64, flag: Bool, left: Bool, right: Bool, pick: Option<u64>) -> r: u64 pure waits contract {{\n  requires x < 8_u64;\n}} {{\n  let kept = shared_new::<u64>(value: 0_u64);\n  let q = x;\n  let y = x;\n"));
        body.iter().for_each(|stmt| stmt.write(&mut source));
        source.push_str("}\n\n");
    }
    canonical(&with_main(&source))
}

/// Compares the checker's answer for each body with the model's.
fn compare(bodies: &[Vec<Stmt>], found: &[bool]) {
    let expected = bodies.iter().map(|body| moves(body)).collect::<Vec<_>>();
    let moved = expected.iter().filter(|moved| **moved).count();
    assert!(
        moved > 0 && moved < bodies.len(),
        "the bodies hold both answers: {moved} of {}",
        bodies.len()
    );
    let wrong = bodies
        .iter()
        .zip(expected.iter().zip(found))
        .filter(|(_, (expected, found))| expected != found)
        .map(|(body, (moved, _))| {
            let mut text = String::new();
            body.iter().for_each(|stmt| stmt.write(&mut text));
            format!(
                "the join {}, and the checker says otherwise:\n{text}",
                if *moved { "moves" } else { "stays" }
            )
        })
        .collect::<Vec<_>>();
    assert!(
        wrong.is_empty(),
        "{} of {} differ\n{}",
        wrong.len(),
        bodies.len(),
        wrong[..wrong.len().min(6)].join("\n")
    );
}

/// Judges every body, each the body of one function with one decided test,
/// and compares the delay the checker finds with the model's.
fn agree(bodies: &[Vec<Stmt>]) {
    let source = functions(bodies);
    let mut failure = None;
    let judged = judge_unit(|| {
        failure = program(&[SourceInput::new("joins.wf", source.as_bytes())]).err();
    })
    .expect("the states form");
    let failure = failure.expect("a decided test is rejected");
    assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
    assert!(judged.stopped.is_empty(), "{:?}", judged.stopped);
    let found = judged
        .redundant
        .iter()
        .map(|(name, found)| (name.as_str(), !found.repair.changes.is_empty()))
        .collect::<HashMap<_, _>>();
    assert_eq!(
        found.len(),
        bodies.len(),
        "one decided test of each function is judged"
    );
    compare(
        bodies,
        &(0..bodies.len())
            .map(|index| found[format!("case_{index}").as_str()])
            .collect::<Vec<_>>(),
    );
}

/// The test to delete of `block`, with its truth.
fn the_test(block: &[Stmt]) -> Option<(Test, bool)> {
    block.iter().find_map(|stmt| match stmt {
        Decided(test, truth, ..) | Value(test, truth, ..) => Some((*test, *truth)),
        stmt => stmt.blocks().into_iter().find_map(|inner| the_test(inner)),
    })
}

/// Asks the checker what deleting each body's test with the given truth would
/// change, whether or not anything decides it, and compares that with the
/// model. No body holds a release that does work, so a join is all a deletion
/// can delay, and a call it loses is named exactly where the condition calls.
fn agree_undecided(bodies: &[Vec<Stmt>]) {
    let mut found = Vec::new();
    for bodies in bodies.chunks(200) {
        let source = functions(bodies);
        let inputs = [SourceInput::new("joins.wf", source.as_bytes())];
        let states = Recording::keeping_all();
        if let Err(failure) = program(&inputs) {
            panic!("the checker rejects the source: {failure}");
        }
        let (_, kept) = states.finish();
        let unit = checker_unit(&inputs);
        let view = SyntaxView::new(&unit).expect("a view");
        let forms = kept
            .iter()
            .filter_map(|form| {
                Some((
                    form.function
                        .name
                        .rsplit("::")
                        .next()?
                        .strip_prefix("case_")?
                        .parse::<usize>()
                        .ok()?,
                    form,
                ))
            })
            .collect::<HashMap<_, _>>();
        for (index, body) in bodies.iter().enumerate() {
            let form = forms[&index];
            let (test, truth) = the_test(body).expect("a test to delete");
            let conditions = redundancy::conditions(&form.form, &form.function);
            let condition = conditions
                .iter()
                .find(|found| spelled(&inputs, span_of(&view, &found.site)) == test.text(truth))
                .expect("the test's condition");
            let mut state = form.state().expect("the state forms");
            let changes =
                redundancy::changes(&mut state, &form.form, &form.function, condition, truth)
                    .expect("the changes are judged");
            assert_eq!(
                changes.contains(&Change::LostCall),
                test.calls(),
                "{body:?}"
            );
            found.push(changes.iter().any(|change| *change != Change::LostCall));
        }
    }
    compare(bodies, &found);
}

/// Every pair of branches the statement shapes below take.
fn branches() -> Vec<Vec<Stmt>> {
    vec![
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Plain, Name(0)],
        vec![Name(0), Plain],
        vec![Return],
        vec![Plain, Return],
    ]
}

fn decided() -> Vec<Stmt> {
    let mut all = Vec::new();
    for truth in [true, false] {
        for then in branches() {
            for other in branches() {
                all.push(Decided(
                    Fact,
                    truth,
                    then.clone(),
                    (!other.is_empty()).then_some(other),
                ));
            }
        }
    }
    all
}

fn admitted(bodies: impl IntoIterator<Item = Vec<Stmt>>) -> Vec<Vec<Stmt>> {
    bodies
        .into_iter()
        .filter(|body| !unreachable(body) && ends(body))
        .collect()
}

/// A strand started before the statement that holds the test.
#[test]
fn a_test_after_a_started_strand_is_decided_exactly_where_its_deletion_moves_the_join() {
    agree(&admitted(decided().into_iter().flat_map(|test| {
        [
            vec![Start(0), test.clone(), Plain, Return],
            vec![Start(0), Plain, test.clone(), Name(0), Return],
            vec![Start(0), Open(0, vec![test.clone()], None), Plain, Return],
            vec![
                Start(0),
                Open(0, vec![Plain], Some(vec![test])),
                Plain,
                Return,
            ],
        ]
    })));
}

/// A test beside another statement in the statement that joins the strand,
/// and a strand of the block that holds the test and ends there.
#[test]
fn a_test_inside_the_joining_statement_or_its_block_is_decided_exactly_where_the_join_moves() {
    agree(&admitted(decided().into_iter().flat_map(|test| {
        [
            vec![
                Start(0),
                Open(0, vec![test.clone(), Name(0)], None),
                Plain,
                Return,
            ],
            vec![
                Start(0),
                Open(0, vec![test.clone()], Some(vec![Return])),
                Plain,
                Return,
            ],
            vec![Open(0, vec![Start(0), test.clone()], None), Plain, Return],
            vec![Open(0, vec![Start(0), test, Plain], None), Plain, Return],
        ]
    })));
}

/// A strand the kept branch starts, in the first link and in a later one.
#[test]
fn a_strand_the_kept_branch_starts_is_judged_by_where_its_join_goes() {
    let mut bodies = Vec::new();
    for rest in branches() {
        let kept = std::iter::once(Start(0)).chain(rest).collect::<Vec<_>>();
        for test in [
            Decided(Fact, true, kept.clone(), None),
            Decided(Fact, true, kept.clone(), Some(vec![Plain])),
            Decided(Fact, false, vec![Plain], Some(kept.clone())),
        ] {
            bodies.push(vec![test.clone(), Plain, Return]);
            bodies.push(vec![test.clone(), Return]);
            bodies.push(vec![Open(0, vec![test.clone()], None), Plain, Return]);
            bodies.push(vec![Open(0, vec![Plain], Some(vec![test])), Plain, Return]);
        }
    }
    agree(&admitted(bodies));
}

/// A value `if` after the strand, and one whose kept branch starts it.
#[test]
fn a_value_test_is_decided_exactly_where_its_deletion_moves_the_join() {
    let mut bodies = Vec::new();
    let delivering = [vec![], vec![Plain], vec![Name(0)], vec![Plain, Name(0)]]
        .into_iter()
        .flat_map(|rest| {
            [false, true].map(|named| {
                rest.iter()
                    .cloned()
                    .chain([Give(named)])
                    .collect::<Vec<_>>()
            })
        })
        .chain([vec![Return], vec![Plain, Return]])
        .collect::<Vec<_>>();
    for (truth, then, other) in delivering.iter().flat_map(|then| {
        delivering
            .iter()
            .flat_map(move |other| [true, false].map(|truth| (truth, then.clone(), other.clone())))
    }) {
        // At least one path delivers, and here the kept one does [GIVE-1].
        if matches!((if truth { &then } else { &other }).last(), Some(Return)) {
            continue;
        }
        bodies.push(vec![
            Start(0),
            Value(Fact, truth, then.clone(), other.clone()),
            Plain,
            Return,
        ]);
        let names = |block: &[Stmt]| {
            block
                .iter()
                .any(|stmt| matches!(stmt, Name(0) | Give(true)))
        };
        let (kept, dead) = if truth {
            (&then, &other)
        } else {
            (&other, &then)
        };
        if !names(dead) {
            let started = std::iter::once(Start(0))
                .chain(kept.iter().cloned())
                .collect::<Vec<_>>();
            let value = if truth {
                Value(Fact, true, started, dead.clone())
            } else {
                Value(Fact, false, dead.clone(), started)
            };
            bodies.push(vec![value, Plain, Return]);
        }
    }
    agree(&admitted(bodies));
}

/// Every pair of a kept and a dead branch of `branches` under each of
/// `conditions`, the kept one the then branch of every second pair and the
/// else branch of the others: [`decided`] has each pair both ways.
fn pairs(conditions: &[Test], branches: &[Vec<Stmt>]) -> Vec<Stmt> {
    let mut all = Vec::new();
    for &test in conditions {
        for (index, kept) in branches.iter().enumerate() {
            for (other, dead) in branches.iter().enumerate() {
                let truth = (index + other).is_multiple_of(2);
                let (then, other) = if truth { (kept, dead) } else { (dead, kept) };
                all.push(Decided(
                    test,
                    truth,
                    then.clone(),
                    (!other.is_empty()).then(|| other.clone()),
                ));
            }
        }
    }
    all
}

/// A test in a loop's body: a `break` or `continue` leaves the strand's block
/// where the loop encloses the strand, and does not where the loop stands in
/// the joining statement.
#[test]
fn a_test_in_a_loop_is_decided_exactly_where_its_deletion_moves_the_join() {
    let inner = |body: Vec<Stmt>| For(false, body);
    let leaves = |number: usize, stmt: Stmt| Open(number, vec![stmt], None);
    let branches = [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Plain, Name(0)],
        vec![Break],
        vec![Plain, Continue],
        vec![leaves(1, Break)],
        vec![inner(vec![leaves(1, Break), Plain])],
        vec![inner(vec![Name(0)]), Plain],
    ];
    let mut bodies = Vec::new();
    for test in pairs(&[Flag], &branches) {
        bodies.push(vec![
            inner(vec![Start(0), test.clone(), Plain]),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            inner(vec![Start(0), Open(0, vec![test.clone()], None), Plain]),
            Return,
        ]);
        bodies.push(vec![Start(0), inner(vec![test, Plain]), Plain, Return]);
    }
    let outward = [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Break],
        vec![BreakOuter],
        vec![Plain, BreakOuter],
        vec![Return],
    ];
    for test in pairs(&[Flag], &outward) {
        bodies.push(vec![
            For(
                true,
                vec![Start(0), inner(vec![test.clone(), Plain]), Plain],
            ),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            For(true, vec![inner(vec![test, Plain]), Plain]),
            Plain,
            Return,
        ]);
    }
    for rest in &branches {
        let kept = std::iter::once(Start(0))
            .chain(rest.clone())
            .collect::<Vec<_>>();
        for test in [
            Decided(Flag, true, kept.clone(), None),
            Decided(Flag, false, vec![Break], Some(kept)),
        ] {
            for after in [
                vec![],
                vec![Plain],
                vec![leaves(2, Continue), Plain],
                vec![inner(vec![leaves(2, Break)]), Plain],
            ] {
                bodies.push(vec![
                    inner(std::iter::once(test.clone()).chain(after).collect()),
                    Return,
                ]);
            }
        }
    }
    agree_undecided(&admitted(bodies));
}

/// A test in an arm of a `match`, and branches that hold one.
#[test]
fn a_test_beside_a_match_is_decided_exactly_where_its_deletion_moves_the_join() {
    let plain = [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Plain, Name(0)],
        vec![Return],
        vec![Plain, Return],
    ];
    let mut bodies = Vec::new();
    for test in pairs(&[Flag], &plain) {
        bodies.push(vec![
            Start(0),
            Match(vec![test.clone()], vec![]),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            Match(vec![Plain], vec![test.clone(), Name(0)]),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            Match(vec![Return], vec![test.clone()]),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Match(vec![Start(0), test.clone()], vec![Plain]),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Match(vec![], vec![Start(0), test, Plain]),
            Plain,
            Return,
        ]);
    }
    let matching = [
        vec![],
        vec![Plain],
        vec![Match(vec![Name(0)], vec![])],
        vec![Match(vec![], vec![Return])],
        vec![Match(vec![Plain], vec![]), Name(0)],
        vec![Match(vec![Return], vec![Plain, Return])],
    ];
    for test in pairs(&[Flag], &matching) {
        bodies.push(vec![Start(0), test.clone(), Plain, Return]);
        bodies.push(vec![
            Start(0),
            Open(0, vec![Plain], Some(vec![test])),
            Plain,
            Return,
        ]);
    }
    for rest in &matching {
        let kept = std::iter::once(Start(0))
            .chain(rest.clone())
            .collect::<Vec<_>>();
        for after in [
            vec![Return],
            vec![Plain, Return],
            vec![Match(vec![], vec![Return]), Return],
            vec![Match(vec![], vec![Plain]), Return],
        ] {
            bodies.push(
                std::iter::once(Decided(Flag, true, kept.clone(), None))
                    .chain(after)
                    .collect(),
            );
        }
    }
    agree_undecided(&admitted(bodies));
}

/// Two strands, joined before the same statement or before two, one of them
/// started before the test, after the other's start or in the kept branch.
#[test]
fn a_test_beside_two_strands_is_decided_exactly_where_its_deletion_moves_either_join() {
    let branches = [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Name(1)],
        vec![Plain, Name(0)],
        vec![Name(0), Name(1)],
        vec![Name(1), Plain, Name(0)],
        vec![Return],
    ];
    let mut bodies = Vec::new();
    for test in pairs(&[Flag], &branches) {
        bodies.push(vec![Start(0), Start(1), test.clone(), Plain, Return]);
        bodies.push(vec![
            Start(0),
            Start(1),
            test.clone(),
            Name(1),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            Open(0, vec![Start(1), test.clone()], None),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            Open(0, vec![Plain], Some(vec![Start(1), test, Plain])),
            Name(0),
            Return,
        ]);
    }
    for rest in [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Name(1)],
        vec![Plain, Name(0)],
        vec![Return],
    ] {
        let started = std::iter::once(Start(1)).chain(rest).collect::<Vec<_>>();
        for kept in [
            started.clone(),
            std::iter::once(Name(0)).chain(started.clone()).collect(),
            std::iter::once(Plain).chain(started).collect(),
        ] {
            for dead in [vec![], vec![Name(0)], vec![Return]] {
                let test = Decided(Flag, false, dead, Some(kept.clone()));
                for after in [
                    vec![Plain, Return],
                    vec![Name(0), Return],
                    vec![Plain, Name(0), Return],
                ] {
                    bodies.push([Start(0), test.clone()].into_iter().chain(after).collect());
                }
            }
        }
    }
    // A test in front of a second start: deleting it can delay the first
    // strand's join past that start.
    for test in pairs(&[Flag], &[vec![], vec![Plain], vec![Name(0)], vec![Return]]) {
        bodies.push(vec![Start(0), test, Start(1), Name(0), Name(1), Return]);
    }
    agree_undecided(&admitted(bodies));
}

/// A condition that reads the strand's binding, calls a function or does
/// both. The call stays as a statement in front of the kept branch, which is
/// where it can come before a join it came after.
#[test]
fn a_condition_that_names_the_strand_or_calls_is_decided_exactly_where_its_deletion_moves_the_join()
{
    let mut bodies = Vec::new();
    // A branch joins by its first statement or by a later one, by a name or by
    // leaving: one of each is enough beside a condition.
    let branches = [
        vec![],
        vec![Plain],
        vec![Name(0)],
        vec![Plain, Name(0)],
        vec![Return],
    ];
    for test in pairs(&[Names, Call, NamingCall], &branches) {
        bodies.push(vec![Start(0), test.clone(), Plain, Return]);
        bodies.push(vec![Start(0), test.clone(), Name(0), Return]);
        bodies.push(vec![
            Start(0),
            Open(0, vec![test.clone()], None),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Start(0),
            Open(0, vec![Plain], Some(vec![test.clone()])),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            Open(0, vec![Start(0), test.clone()], None),
            Plain,
            Return,
        ]);
        bodies.push(vec![For(false, vec![Start(0), test, Plain]), Plain, Return]);
    }
    for rest in branches {
        let kept = std::iter::once(Start(0)).chain(rest).collect::<Vec<_>>();
        for after in [vec![Return], vec![Plain, Return]] {
            bodies.push(
                std::iter::once(Decided(Call, true, kept.clone(), None))
                    .chain(after)
                    .collect(),
            );
        }
    }
    agree_undecided(&admitted(bodies));
}

/// A value `if` whose kept branch ends in an `if` or a `match` that delivers,
/// under every condition, and a test inside a value form that stays.
#[test]
fn a_value_test_that_delivers_through_a_statement_is_decided_exactly_where_the_join_moves() {
    let last = [
        Give(false),
        Give(true),
        Open(0, vec![Give(false)], Some(vec![Plain, Give(false)])),
        Open(0, vec![Give(true)], Some(vec![Give(false)])),
        Match(vec![Give(false)], vec![Give(false)]),
        Match(vec![Give(false)], vec![Return]),
        Match(vec![Name(0), Give(false)], vec![Give(false)]),
    ];
    let kept = last
        .iter()
        .flat_map(|last| [vec![last.clone()], vec![Plain, last.clone()]])
        .collect::<Vec<_>>();
    let mut bodies = Vec::new();
    for test in [Flag, Names, Call, NamingCall] {
        for kept in &kept {
            // The dead branch joins nothing, by a name or by leaving; a
            // condition that names the strand joins it whatever that branch
            // holds.
            let dead = [vec![Give(false)], vec![Give(true)], vec![Return]];
            for dead in &dead[..if test.names() { 1 } else { 3 }] {
                bodies.push(vec![
                    Start(0),
                    Value(test, true, kept.clone(), dead.clone()),
                    Plain,
                    Return,
                ]);
                bodies.push(vec![
                    Start(0),
                    Value(test, false, dead.clone(), kept.clone()),
                    Name(0),
                    Return,
                ]);
            }
        }
    }
    for test in [Flag, Call] {
        for kept in &kept {
            let started = std::iter::once(Start(0))
                .chain(kept.clone())
                .collect::<Vec<_>>();
            for after in [vec![Return], vec![Plain, Return]] {
                bodies.push(
                    std::iter::once(Value(test, true, started.clone(), vec![Give(false)]))
                        .chain(after)
                        .collect(),
                );
            }
        }
    }
    let delivering = [
        vec![Give(false)],
        vec![Give(true)],
        vec![Plain, Give(false)],
        vec![Return],
    ];
    for test in pairs(&[Flag], &delivering) {
        bodies.push(vec![
            Start(0),
            BoundBy(Box::new(Open(
                0,
                vec![test.clone()],
                Some(vec![Give(false)]),
            ))),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            BoundBy(Box::new(Match(vec![Start(0), test], vec![Give(false)]))),
            Plain,
            Return,
        ]);
    }
    for test in pairs(
        &[Flag],
        &[
            vec![],
            vec![Plain],
            vec![Name(0)],
            vec![Return],
            vec![Give(false)],
        ],
    ) {
        bodies.push(vec![
            Start(0),
            BoundBy(Box::new(Match(
                vec![test.clone(), Give(false)],
                vec![Give(false)],
            ))),
            Plain,
            Return,
        ]);
        bodies.push(vec![
            BoundBy(Box::new(Open(
                0,
                vec![Start(0), test, Give(false)],
                Some(vec![Give(false)]),
            ))),
            Plain,
            Return,
        ]);
    }
    agree_undecided(&admitted(bodies));
}
