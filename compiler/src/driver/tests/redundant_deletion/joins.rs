//! [OP-5, WAIT-3] whether deleting a decided test moves a started strand's
//! join, over every small function of a few shapes, against a model of
//! [WAIT-3] and of the deletion written here from the draft's text and
//! sharing nothing with the checker's join plan.
//!
//! The model runs each function twice, as written and with the test deleted,
//! for each way its one undecided test may go, and records what executes and
//! where the strand is joined. The deletion does what the program did, so far
//! as joins go, exactly where the two records are equal.

use std::collections::HashMap;

use super::{SourceInput, canonical, program, with_main};
use crate::semantic::tests::kernel_derive::redundancy::judge_unit;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Stmt {
    /// Starts the strand under the binding `seen`.
    Start,
    Plain,
    /// Reads `seen`.
    Name,
    Return,
    /// `if x < 2_u64`, which nothing decides.
    Open(Vec<Stmt>, Option<Vec<Stmt>>),
    /// The decided test: its truth and its branches.
    Decided(bool, Vec<Stmt>, Option<Vec<Stmt>>),
    /// `let got = if …`, whose test is the decided one.
    Value(bool, Vec<Stmt>, Vec<Stmt>),
    /// `give`, of `seen` or of a literal.
    Give(bool),
    /// What a deletion makes of a `give`: `let got = …`.
    Bound(bool),
}

use Stmt::{Bound, Decided, Give, Name, Open, Plain, Return, Start, Value};

impl Stmt {
    fn blocks(&self) -> Vec<&Vec<Stmt>> {
        match self {
            Open(then, other) | Decided(_, then, other) => std::iter::once(then).chain(other).collect(),
            Value(_, then, other) => vec![then, other],
            _ => Vec::new(),
        }
    }

    /// [WAIT-3] the executable subtree names the binding or has an edge that
    /// leaves the block the statement stands in.
    fn joins(&self, in_value: bool) -> bool {
        match self {
            Name | Return | Give(true) | Bound(true) => true,
            Give(false) => !in_value,
            _ => {
                let in_value = in_value || matches!(self, Value(..));
                self.blocks().into_iter().flatten().any(|inner| inner.joins(in_value))
            }
        }
    }

    fn diverges(&self) -> bool {
        match self {
            Return | Give(_) => true,
            Open(then, Some(other)) | Decided(_, then, Some(other)) => ends(then) && ends(other),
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
            Start => out.push_str("let second = shared_share::<u64>(shared: &kept);\nlet seen = spawn hold(handle: move second);\n"),
            Plain => out.push_str("set y = 3_u64;\n"),
            Name => out.push_str("set y = seen;\n"),
            Return => out.push_str("return 7_u64;\n"),
            Give(true) => out.push_str("give seen;\n"),
            Give(false) => out.push_str("give 1_u64;\n"),
            Bound(_) => unreachable!("only the model reads a deletion's result"),
            Value(truth, then, other) => {
                out.push_str("let got = ");
                out.push_str(if *truth { "if x < 9_u64 " } else { "if x >= 9_u64 " });
                block(out, then);
                out.push_str(" else ");
                block(out, other);
                out.push('\n');
            }
            Open(then, other) | Decided(_, then, other) => {
                out.push_str(match self {
                    Decided(true, ..) => "if x < 9_u64 ",
                    Decided(false, ..) => "if x >= 9_u64 ",
                    _ => "if x < 2_u64 ",
                });
                block(out, then);
                match other.as_deref() {
                    None => out.push('\n'),
                    // [GRAM-6] an `else` that holds one `if` is a chain.
                    Some([only @ (Open(..) | Decided(..))]) => {
                        out.push_str(" else ");
                        only.write(out);
                    }
                    Some(other) => {
                        out.push_str(" else ");
                        block(out, other);
                        out.push('\n');
                    }
                }
            }
        }
    }
}

fn ends(block: &[Stmt]) -> bool {
    block.last().is_some_and(Stmt::diverges)
}

/// Whether some statement of `block`, or below it, follows one that never
/// continues, which FN-11 rejects.
fn unreachable(block: &[Stmt]) -> bool {
    block.iter().rev().skip(1).any(Stmt::diverges)
        || block.iter().flat_map(Stmt::blocks).any(|inner| unreachable(inner))
}

/// `block` with its decided test deleted: the kept branch's statements stand
/// in the test's place, a value's delivery as the binding's value.
fn deleted(block: &[Stmt]) -> Vec<Stmt> {
    let mut out = Vec::new();
    for stmt in block {
        match stmt {
            Decided(truth, then, other) => {
                out.extend(if *truth { then.clone() } else { other.clone().unwrap_or_default() });
            }
            Value(truth, then, other) => out.extend((if *truth { then } else { other }).iter().map(|kept| match kept {
                Give(named) => Bound(*named),
                kept => kept.clone(),
            })),
            Open(then, other) => out.push(Open(deleted(then), other.as_deref().map(deleted))),
            other => out.push(other.clone()),
        }
    }
    out
}

/// Runs `block`, with the open test going `open`, into `record`; whether it
/// continues. A decided test leaves no record of itself.
fn run(block: &[Stmt], open: bool, record: &mut Vec<&'static str>) -> bool {
    let mut pending = false;
    for stmt in block {
        if pending && stmt.joins(false) {
            record.push("join");
            pending = false;
        }
        let taken = match stmt {
            Start => {
                record.push("start");
                pending = true;
                continue;
            }
            Plain | Name => {
                record.push("statement");
                continue;
            }
            Give(_) | Bound(_) => {
                record.push("delivery");
                if matches!(stmt, Bound(_)) {
                    continue;
                }
                return true;
            }
            Return => {
                record.push("return");
                return false;
            }
            Open(then, other) => {
                record.push("test");
                if open { Some(then) } else { other.as_ref() }
            }
            Decided(truth, then, other) => if *truth { Some(then) } else { other.as_ref() },
            Value(truth, then, other) => Some(if *truth { then } else { other }),
        };
        if let Some(taken) = taken
            && !run(taken, open, record)
        {
            return false;
        }
    }
    if pending {
        record.push("join");
    }
    true
}

/// Whether deleting the decided test of `body` moves the join.
fn moves(body: &[Stmt]) -> bool {
    [true, false].into_iter().any(|open| {
        let (mut before, mut after) = (Vec::new(), Vec::new());
        run(body, open, &mut before);
        run(&deleted(body), open, &mut after);
        before != after
    })
}

/// Judges every body, each the body of one function with one decided test,
/// and compares the delay the checker finds with the model's.
fn agree(bodies: &[Vec<Stmt>]) {
    let mut source = String::from("fn hold(handle: Shared<u64>) -> r: u64 pure waits {\n  let seen = 0_u64;\n  atomic count = &handle {\n    set seen = count^;\n  }\n  return seen;\n}\n\n");
    for (index, body) in bodies.iter().enumerate() {
        source.push_str(&format!("fn case_{index}(x: u64) -> r: u64 pure waits contract {{\n  requires x < 8_u64;\n}} {{\n  let kept = shared_new::<u64>(value: 0_u64);\n  let y = x;\n"));
        body.iter().for_each(|stmt| stmt.write(&mut source));
        source.push_str("}\n\n");
    }
    let source = canonical(&with_main(&source));
    let mut failure = None;
    let judged = judge_unit(|| {
        failure = program(&[SourceInput::new("joins.wf", source.as_bytes())]).err();
    })
    .expect("the states form");
    let failure = failure.expect("a decided test is rejected");
    assert_eq!(failure.rule_id(), Some("OP-5"), "{failure}");
    assert!(judged.stopped.is_empty(), "{:?}", judged.stopped);
    let found = judged.redundant.iter().map(|(name, found)| (name.as_str(), !found.repair.changes.is_empty())).collect::<HashMap<_, _>>();
    assert_eq!(found.len(), bodies.len(), "one decided test of each function is judged");
    let moved = bodies.iter().filter(|body| moves(body)).count();
    assert!(moved > 0 && moved < bodies.len(), "the bodies hold both answers: {moved} of {}", bodies.len());
    let wrong = bodies
        .iter()
        .enumerate()
        .filter(|(index, body)| found[format!("case_{index}").as_str()] != moves(body))
        .map(|(_, body)| {
            let mut text = String::new();
            body.iter().for_each(|stmt| stmt.write(&mut text));
            format!("the join {}, and the checker says otherwise:\n{text}", if moves(body) { "moves" } else { "stays" })
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{} of {} differ\n{}", wrong.len(), bodies.len(), wrong[..wrong.len().min(6)].join("\n"));
}

/// Every pair of branches the statement shapes below take.
fn branches() -> Vec<Vec<Stmt>> {
    vec![vec![], vec![Plain], vec![Name], vec![Plain, Name], vec![Name, Plain], vec![Return], vec![Plain, Return]]
}

fn decided() -> Vec<Stmt> {
    let mut all = Vec::new();
    for truth in [true, false] {
        for then in branches() {
            for other in branches() {
                all.push(Decided(truth, then.clone(), (!other.is_empty()).then_some(other)));
            }
        }
    }
    all
}

fn admitted(bodies: impl IntoIterator<Item = Vec<Stmt>>) -> Vec<Vec<Stmt>> {
    bodies.into_iter().filter(|body| !unreachable(body) && ends(body)).collect()
}

/// A strand started before the statement that holds the test.
#[test]
fn a_test_after_a_started_strand_is_decided_exactly_where_its_deletion_moves_the_join() {
    agree(&admitted(decided().into_iter().flat_map(|test| {
        [
            vec![Start, test.clone(), Plain, Return],
            vec![Start, Plain, test.clone(), Name, Return],
            vec![Start, Open(vec![test.clone()], None), Plain, Return],
            vec![Start, Open(vec![Plain], Some(vec![test])), Plain, Return],
        ]
    })));
}

/// A test beside another statement in the statement that joins the strand,
/// and a strand of the block that holds the test and ends there.
#[test]
fn a_test_inside_the_joining_statement_or_its_block_is_decided_exactly_where_the_join_moves() {
    agree(&admitted(decided().into_iter().flat_map(|test| {
        [
            vec![Start, Open(vec![test.clone(), Name], None), Plain, Return],
            vec![Start, Open(vec![test.clone()], Some(vec![Return])), Plain, Return],
            vec![Open(vec![Start, test.clone()], None), Plain, Return],
            vec![Open(vec![Start, test, Plain], None), Plain, Return],
        ]
    })));
}

/// A strand the kept branch starts, in the first link and in a later one.
#[test]
fn a_strand_the_kept_branch_starts_is_judged_by_where_its_join_goes() {
    let mut bodies = Vec::new();
    for rest in branches() {
        let kept = std::iter::once(Start).chain(rest).collect::<Vec<_>>();
        for test in [Decided(true, kept.clone(), None), Decided(true, kept.clone(), Some(vec![Plain])), Decided(false, vec![Plain], Some(kept.clone()))] {
            bodies.push(vec![test.clone(), Plain, Return]);
            bodies.push(vec![test.clone(), Return]);
            bodies.push(vec![Open(vec![test.clone()], None), Plain, Return]);
            bodies.push(vec![Open(vec![Plain], Some(vec![test])), Plain, Return]);
        }
    }
    agree(&admitted(bodies));
}

/// A value `if` after the strand, and one whose kept branch starts it.
#[test]
fn a_value_test_is_decided_exactly_where_its_deletion_moves_the_join() {
    let mut bodies = Vec::new();
    let delivering = [vec![], vec![Plain], vec![Name], vec![Plain, Name]]
        .into_iter()
        .flat_map(|rest| [false, true].map(|named| rest.iter().cloned().chain([Give(named)]).collect::<Vec<_>>()))
        .chain([vec![Return], vec![Plain, Return]])
        .collect::<Vec<_>>();
    for (truth, then, other) in delivering.iter().flat_map(|then| {
        delivering.iter().flat_map(move |other| [true, false].map(|truth| (truth, then.clone(), other.clone())))
    }) {
        // At least one path delivers, and here the kept one does [GIVE-1].
        if matches!((if truth { &then } else { &other }).last(), Some(Return)) {
            continue;
        }
        bodies.push(vec![Start, Value(truth, then.clone(), other.clone()), Plain, Return]);
        let names = |block: &[Stmt]| block.iter().any(|stmt| matches!(stmt, Name | Give(true)));
        let (kept, dead) = if truth { (&then, &other) } else { (&other, &then) };
        if !names(dead) {
            let started = std::iter::once(Start).chain(kept.iter().cloned()).collect::<Vec<_>>();
            let value = if truth { Value(true, started, dead.clone()) } else { Value(false, dead.clone(), started) };
            bodies.push(vec![value, Plain, Return]);
        }
    }
    agree(&admitted(bodies));
}
