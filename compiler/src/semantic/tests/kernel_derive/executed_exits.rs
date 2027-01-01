//! [STATE-4, DER-1, REL-3] generated functions whose loops are left from the
//! loops inside them, with facts a call states on some paths alone: what the
//! derivation finds of their invariants, against every execution over small
//! inputs. The reference is the source order of the statements: a goal one
//! execution falsifies is never proved, and one an execution meets is never
//! refuted.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Outcome, Shortcuts};

use super::checked;
use super::invariants::walk;

pub(super) struct Stream(pub(super) u64);

impl Stream {
    pub(super) fn below(&mut self, below: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % below
    }
}

/// What a test, a call or a goal reads: a parameter that only branches test,
/// one that calls state facts of, a variable, or `y`, an element of the array,
/// every one of which holds one value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Place {
    N(usize),
    A(usize),
    V(usize),
    Element,
}

#[derive(Clone, Copy, Debug)]
enum Side {
    At(Place),
    Constant(u64),
}

#[derive(Clone, Copy, Debug)]
struct Test {
    left: Place,
    written: &'static str,
    right: Side,
}

/// Each function returns only where its postcondition holds of its argument:
/// its name, the postcondition, and whether it is of an array's elements.
const CALLEES: [(&str, &str, u64, bool); 5] = [
    ("cap", "<=", 1, false),
    ("wide", "<=", 2, false),
    ("least", ">=", 1, false),
    ("low", "<=", 1, true),
    ("high", ">=", 1, true),
];

#[derive(Debug)]
enum Statement {
    Set(usize, Side),
    Call(usize, Place),
    If(Test, Vec<Statement>, Vec<Statement>),
    Loop(usize, Vec<Statement>),
    Break(usize),
    Goal(String, Test),
}

struct World {
    n: [u64; 3],
    a: [u64; 2],
    v: [u64; 2],
    element: u64,
}

impl World {
    fn read(&self, place: Place) -> u64 {
        match place {
            Place::N(at) => self.n[at],
            Place::A(at) => self.a[at],
            Place::V(at) => self.v[at],
            Place::Element => self.element,
        }
    }

    fn side(&self, side: Side) -> u64 {
        match side {
            Side::At(place) => self.read(place),
            Side::Constant(value) => value,
        }
    }

    fn holds(&self, test: Test) -> bool {
        compared(self.read(test.left), test.written, self.side(test.right))
    }
}

fn compared(left: u64, written: &str, right: u64) -> bool {
    match written {
        "<=" => left <= right,
        ">=" => left >= right,
        "==" => left == right,
        _ => left != right,
    }
}

enum Flow {
    Next,
    Left(usize),
    /// A call did not return.
    Stopped,
}

/// Whether each goal was once true and once false where an execution met it.
type Seen = BTreeMap<String, [bool; 2]>;

fn run(statements: &[Statement], world: &mut World, seen: &mut Seen) -> Flow {
    for statement in statements {
        let flow = match statement {
            Statement::Set(to, from) => {
                world.v[*to] = world.side(*from);
                Flow::Next
            }
            Statement::Call(callee, at) => {
                let (_, written, bound, _) = CALLEES[*callee];
                if compared(world.read(*at), written, bound) {
                    Flow::Next
                } else {
                    Flow::Stopped
                }
            }
            Statement::If(test, then, other) => {
                run(if world.holds(*test) { then } else { other }, world, seen)
            }
            // Each loop's body ends with a `break` of the loop.
            Statement::Loop(name, body) => match run(body, world, seen) {
                Flow::Left(left) if left != *name => Flow::Left(left),
                Flow::Stopped => Flow::Stopped,
                Flow::Next | Flow::Left(_) => Flow::Next,
            },
            Statement::Break(name) => Flow::Left(*name),
            Statement::Goal(name, test) => {
                seen.entry(name.clone()).or_default()[usize::from(!world.holds(*test))] = true;
                Flow::Next
            }
        };
        if !matches!(flow, Flow::Next) {
            return flow;
        }
    }
    Flow::Next
}

impl std::fmt::Display for Place {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::N(at) => write!(out, "n{at}"),
            Self::A(at) => write!(out, "a{at}"),
            Self::V(at) => write!(out, "v{at}"),
            Self::Element => write!(out, "y"),
        }
    }
}

impl std::fmt::Display for Side {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::At(place) => write!(out, "{place}"),
            Self::Constant(value) => write!(out, "{value}_u64"),
        }
    }
}

impl std::fmt::Display for Test {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "{} {} {}", self.left, self.written, self.right)
    }
}

fn written(statements: &[Statement], within: usize, calls: &mut usize, out: &mut String) {
    let pad = "  ".repeat(within);
    for statement in statements {
        let _ = match statement {
            Statement::Set(to, from) => writeln!(out, "{pad}set v{to} = {from};"),
            Statement::Call(callee, at) => {
                *calls += 1;
                let (name, _, _, elements) = CALLEES[*callee];
                let argument = if elements {
                    "c: c".to_owned()
                } else {
                    format!("v: {at}")
                };
                writeln!(out, "{pad}let k{calls} = {name}({argument});")
            }
            Statement::If(test, then, other) => {
                let _ = writeln!(out, "{pad}if {test} {{");
                written(then, within + 1, calls, out);
                if !other.is_empty() {
                    let _ = writeln!(out, "{pad}}} else {{");
                    written(other, within + 1, calls, out);
                }
                writeln!(out, "{pad}}}")
            }
            Statement::Loop(name, body) => {
                let _ = writeln!(out, "{pad}loop @e{name} {{");
                written(body, within + 1, calls, out);
                writeln!(out, "{pad}  break @e{name};\n{pad}}}")
            }
            Statement::Break(name) => writeln!(out, "{pad}break @e{name};"),
            Statement::Goal(name, test) => writeln!(out, "{pad}invariant {name}: {test};"),
        };
    }
}

struct Maker {
    random: Stream,
    loops: usize,
    goals: usize,
    /// The next constant a path marks itself with, which no other does.
    mark: u64,
    /// Each mark with the variable it is in and the call beside it.
    marked: Vec<(usize, u64, usize, Place)>,
}

impl Maker {
    fn constant(&mut self) -> Side {
        Side::Constant(self.random.below(3) as u64)
    }

    fn test(&mut self) -> Test {
        Test {
            left: Place::N(self.random.below(3)),
            written: ["==", "<=", "!=", ">="][self.random.below(4)],
            right: Side::Constant(1 + self.random.below(2) as u64),
        }
    }

    fn goal(&mut self, test: Test) -> Statement {
        self.goals += 1;
        Statement::Goal(format!("g{}", self.goals), test)
    }

    fn any_goal(&mut self) -> Statement {
        let left = [
            Place::A(0),
            Place::A(1),
            Place::V(0),
            Place::V(1),
            Place::Element,
        ][self.random.below(5)];
        let written = ["<=", ">=", "=="][self.random.below(3)];
        let right = if self.random.below(4) == 0 && left != Place::A(0) {
            Side::At(Place::A(0))
        } else {
            self.constant()
        };
        self.goal(Test {
            left,
            written,
            right,
        })
    }

    /// Statements that mark the path and, often, a call on it.
    fn marks(&mut self, out: &mut Vec<Statement>) {
        let to = self.random.below(2);
        self.mark += 1;
        out.push(Statement::Set(to, Side::Constant(self.mark)));
        if self.random.below(4) > 0 {
            let callee = self.random.below(CALLEES.len());
            let at = if CALLEES[callee].3 {
                Place::Element
            } else {
                Place::A(self.random.below(2))
            };
            out.push(Statement::Call(callee, at));
            self.marked.push((to, self.mark, callee, at));
        }
    }

    fn statements(&mut self, depth: usize, open: &mut Vec<usize>) -> Vec<Statement> {
        let mut out = Vec::new();
        for _ in 0..1 + self.random.below(3) {
            match self.random.below(8) {
                0 | 1 if depth > 0 => {
                    let test = self.test();
                    let then = self.statements(depth - 1, open);
                    let mut other = Vec::new();
                    if self.random.below(2) == 0 {
                        self.marks(&mut other);
                        other.extend(self.statements(depth - 1, open));
                    }
                    out.push(Statement::If(test, then, other));
                }
                2 | 3 if depth > 0 => {
                    self.loops += 1;
                    let name = self.loops;
                    open.push(name);
                    let body = self.statements(depth - 1, open);
                    open.pop();
                    out.push(Statement::Loop(name, body));
                }
                4 | 5 if !open.is_empty() => {
                    let test = self.test();
                    let mut then = Vec::new();
                    self.marks(&mut then);
                    then.push(Statement::Break(open[self.random.below(open.len())]));
                    out.push(Statement::If(test, then, Vec::new()));
                }
                6 => {
                    let goal = self.any_goal();
                    out.push(goal);
                }
                _ => self.marks(&mut out),
            }
        }
        out
    }
}

/// One generated program: its text, and what it does.
pub(super) struct Program {
    pub(super) items: String,
    body: Vec<Statement>,
}

impl Program {
    /// The function `probe`, which begins with the goals `pa0` and `pa1`,
    /// each about that parameter alone, and ends with a goal about the facts
    /// of each of some marked paths and some goals about any path.
    pub(super) fn generated(seed: u64) -> Self {
        let mut maker = Maker {
            random: Stream(seed.wrapping_mul(7919).wrapping_add(0x1853)),
            loops: 0,
            goals: 0,
            mark: 2,
            marked: Vec::new(),
        };
        let mut body = maker.statements(3, &mut Vec::new());
        body.extend(maker.statements(3, &mut Vec::new()));
        for _ in 0..maker.marked.len().min(6) {
            let (variable, mark, callee, at) = maker.marked[maker.random.below(maker.marked.len())];
            let (_, written, bound, _) = CALLEES[callee];
            let goal = maker.goal(Test {
                left: at,
                written,
                right: Side::Constant(bound),
            });
            let test = Test {
                left: Place::V(variable),
                written: "==",
                right: Side::Constant(mark),
            };
            body.push(Statement::If(test, vec![goal], Vec::new()));
        }
        for _ in 0..3 {
            let goal = maker.any_goal();
            body.push(goal);
        }
        let mut items = String::new();
        for (name, written, bound, elements) in CALLEES {
            // [REL-3] a postcondition is about the result, so the argument is
            // bounded through it.
            let (head, argument, body) = if elements {
                (
                    "c: &Array<u64, 4>) -> r: u64 reads(c)",
                    "forall each(q in 0_u64..4_u64): c^[q]",
                    "  let first = c^[0_u64];\n",
                )
            } else {
                ("v: u64) -> r: u64 pure", "v", "")
            };
            let _ = write!(
                items,
                "fn {name}({head} contract {{\n  ensures {argument} {written} r;\n  ensures r {written} {bound}_u64;\n}} {{\n{body}  loop {{\n    continue;\n  }}\n}}\n\n"
            );
        }
        items.push_str("fn probe(c: &Array<u64, 4>, x: u64, n0: u64, n1: u64, n2: u64, a0: u64, a1: u64) -> result: unit reads(c) contract {\n  requires x < 4_u64;\n} {\n  invariant pa0: a0 <= 9_u64;\n  invariant pa1: a1 <= 9_u64;\n  let y = c^[x];\n  let v0 = 0_u64;\n  let v1 = 0_u64;\n");
        written(&body, 1, &mut 0, &mut items);
        items.push_str("  return unit;\n}\n");
        Self { items, body }
    }

    /// What every execution finds of each goal it meets, over inputs of at
    /// most 3.
    fn executed(&self) -> Seen {
        let mut seen = Seen::new();
        for input in 0..4_u64.pow(6) {
            let digit = |place: u32| input / 4_u64.pow(place) % 4;
            let mut world = World {
                n: [digit(0), digit(1), digit(2)],
                a: [digit(3), digit(4)],
                v: [0, 0],
                element: digit(5),
            };
            let _ = run(&self.body, &mut world, &mut seen);
        }
        seen
    }
}

/// Of the first 40, the programs that take less than half a second each: the
/// others are longer and have no form of statement these lack.
const SEEDS: [u64; 19] = [
    0, 1, 2, 3, 4, 13, 16, 17, 20, 23, 26, 27, 28, 29, 32, 34, 37, 38, 39,
];

/// [STATE-4, DER-1, REL-3] over generated functions no goal is proved that an
/// execution falsifies, and none refuted that an execution meets; and most of
/// the goals about a marked path, whose facts that path's calls state, are
/// proved.
#[test]
fn no_goal_an_execution_falsifies_is_proved_where_nested_loops_are_left() {
    let (mut proved, mut falsified, mut always) = (0, 0, 0);
    for seed in SEEDS {
        let program = Program::generated(seed);
        let (kept, _) = checked(&program.items, "probe");
        let mut state = kept.state().expect("the state forms");
        let walked = walk(&kept, &mut state, Shortcuts::On);
        assert_eq!(state.validate(), Ok(()), "seed {seed}\n{}", program.items);
        let seen = program.executed();
        for (name, outcome) in &walked.invariants {
            if name.starts_with('p') {
                continue;
            }
            let [once_true, once_false] = seen.get(name).copied().unwrap_or_default();
            assert!(
                !(*outcome == Outcome::Proved && once_false
                    || *outcome == Outcome::Refuted && once_true),
                "seed {seed}: {name} is {outcome:?}, and an execution finds otherwise\n{}",
                program.items
            );
            proved += usize::from(*outcome == Outcome::Proved && once_true);
            falsified += usize::from(once_false);
            always += usize::from(once_true && !once_false);
        }
    }
    assert!(
        falsified > 20 && proved > 20 && 2 * proved > always,
        "{proved} goals proved of {always} no execution falsifies, {falsified} falsified"
    );
}
