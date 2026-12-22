//! The range walk names replaced storage by an alias to its new contents.
//! These tests replace storage more often than any fixed number of aliases
//! in every way a program can, and compare the verdict with [RANGE-2]: the
//! next read of a storage sees the last write of it, by whatever name.
//!
//! No verdict here comes from the walk itself. The shapes state what the
//! specification requires, and the generated programs are run by a small
//! model of owned values that knows nothing of aliases.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::with_semantics;
use crate::{SemanticOutcome, SemanticRule};

const DECLARATIONS: &str = "struct Inner {
  count: u8;
}

struct Outer {
  inner: Inner;
}

struct Top {
  outer: Outer;
}

struct Cells {
  cells: Array<u8, 2>;
}

struct Rack {
  kept: Cells;
}

enum Held {
  Full(inner: Inner);
  Empty();
}

struct Shelf {
  kept: Held;
}

nocopy struct Part {
  count: u8;
}

nocopy struct Pair {
  left: Part;
  right: Part;
}

fn same(v: Inner) -> result: Inner pure {
  return v;
}

fn pass(o: Outer) -> result: Outer pure {
  return o;
}

fn keep(p: Pair) -> result: Pair pure {
  return move p;
}

fn put(slot: &Inner, v: u8) -> result: unit writes(slot) {
  set slot^.count = v;
  return unit;
}

fn fit(slot: &Part, v: u8) -> result: unit writes(slot) {
  set slot^.count = v;
  return unit;
}
";

/// The rule that rejects a function with `body`, or `None` where it is
/// accepted. `x` may be any `u8`; the range requirement has the function
/// judged by the range walk.
fn verdict(body: &str) -> Option<SemanticRule> {
    std::panic::catch_unwind(|| checked(body)).unwrap_or(Some(SemanticRule::Op1))
}

fn checked(body: &str) -> Option<SemanticRule> {
    let source = format!(
        "{DECLARATIONS}
fn probe(marks: &[u64], n: u8, x: u8, y: u8, c: u64) -> result: u8 pure contract {{
  requires forall small(k in 0_u64..marks^.len): marks^[k] < 8_u64;
}} {{
{body}}}

fn main() -> status: std::process::ExitStatus pure {{
  return std::process::exit_status(code: 0_u8);
}}
"
    );
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(_) => None,
        SemanticOutcome::SourceIssue { issue, .. } => {
            assert_eq!(issue.rule(), SemanticRule::Op2, "{issue:?}\n{source}");
            Some(issue.rule())
        }
        other => panic!("neither accepted nor rejected: {other:?}\n{source}"),
    })
}

/// One way to replace a storage many times and then write it.
struct Shape {
    name: &'static str,
    /// Statements that make the storage.
    setup: &'static str,
    /// Statements that replace it once; `#` is the repetition's number.
    replace: &'static str,
    /// Statements between the replacements and the reads.
    then: &'static str,
    /// The place both reads name.
    read: &'static str,
    /// Statements that may make the read place `x`.
    write: &'static str,
}

const SHAPES: [Shape; 16] = [
    Shape {
        name: "a field updated in place [OP-12]",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n",
        replace: "  set s.inner = same(v: s.inner);\n",
        then: "",
        read: "s.inner.count",
        write: "    set s.inner.count = x;\n",
    },
    Shape {
        name: "a binding updated in place, written through an earlier reference",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n  let r = &s;\n",
        replace: "  set s = pass(o: s);\n",
        then: "",
        read: "s.inner.count",
        write: "    set r^.inner.count = x;\n",
    },
    Shape {
        name: "a whole binding replaced, written through an earlier reference",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n  let r = &s;\n",
        replace: "  set s = Outer(inner: first);\n",
        then: "",
        read: "s.inner.count",
        write: "    set r^.inner.count = x;\n",
    },
    Shape {
        name: "a field written by a callee",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n",
        replace: "  set s.inner = Inner(count: n);\n",
        then: "",
        read: "s.inner.count",
        write: "    put(slot: &s.inner, v: x);\n",
    },
    Shape {
        name: "two nested levels replaced in turn",
        setup: "  let first = Inner(count: n);\n  let middle = Outer(inner: first);\n  let t = Top(outer: middle);\n",
        replace: "  set t.outer = Outer(inner: first);\n  set t.outer.inner = Inner(count: n);\n",
        then: "",
        read: "t.outer.inner.count",
        write: "    set t.outer.inner.count = x;\n",
    },
    Shape {
        name: "a level replaced from a copy of itself",
        setup: "  let first = Inner(count: n);\n  let middle = Outer(inner: first);\n  let t = Top(outer: middle);\n",
        replace: "  set t.outer = t.outer;\n  set t.outer.inner = t.outer.inner;\n",
        then: "",
        read: "t.outer.inner.count",
        write: "    set t.outer.inner.count = x;\n",
    },
    Shape {
        name: "the content of a box",
        setup: "  let first = Inner(count: n);\n  let b = box_new::<Inner>(value: first);\n",
        replace: "  set b.inner = Inner(count: n);\n",
        then: "",
        read: "b.inner.count",
        write: "    set b.inner.count = x;\n",
    },
    Shape {
        name: "an element of a replaced array",
        setup: "  let filled = array_filled::<u8, 2>(value: n);\n  let first = Cells(cells: filled);\n  let s = Rack(kept: first);\n",
        replace: "  set s.kept = Cells(cells: filled);\n",
        then: "",
        read: "s.kept.cells[0_u64]",
        write: "    set s.kept.cells[0_u64] = x;\n",
    },
    Shape {
        name: "a payload replaced through its match binder",
        setup: "  let first = Inner(count: n);\n  let full = Held::Full(inner: first);\n  let s = Shelf(kept: full);\n  let r = &s.kept;\n",
        replace: "  match r^ {\n    Full(inner: p) => {\n      set p^ = Inner(count: n);\n    }\n    Empty() => {\n    }\n  }\n",
        then: "  let q = Inner(count: n);\n  match s.kept {\n    Full(inner: found) => {\n      set q = found;\n    }\n    Empty() => {\n    }\n  }\n",
        read: "q.count",
        write: "    match r^ {\n      Full(inner: p) => {\n        set p^.count = x;\n      }\n      Empty() => {\n      }\n    }\n    match s.kept {\n      Full(inner: found) => {\n        set q = found;\n      }\n      Empty() => {\n      }\n    }\n",
    },
    Shape {
        name: "a value moved out after the replacements",
        setup: "  let one = Part(count: n);\n  let two = Part(count: n);\n  let s = Pair(left: move one, right: move two);\n",
        replace: "  set s.left = Part(count: n);\n",
        then: "  let t = move s;\n",
        read: "t.left.count",
        write: "    set t.left.count = x;\n",
    },
    Shape {
        name: "parts taken out and put back",
        setup: "  let one = Part(count: n);\n  let two = Part(count: n);\n  let s = Pair(left: move one, right: move two);\n",
        replace: "  let Pair(left: l#, right: r#) = move s;\n  set l# = Part(count: n);\n  set s = Pair(left: move r#, right: move l#);\n",
        then: "",
        read: "s.left.count",
        write: "    set s.left.count = x;\n",
    },
    Shape {
        name: "a value exchanged by swap [OP-11]",
        setup: "  let one = Part(count: n);\n  let two = Part(count: x);\n  let s = Pair(left: move one, right: move two);\n",
        replace: "  set s.left = Part(count: n);\n  set s.right = Part(count: x);\n",
        then: "",
        read: "s.left.count",
        write: "    swap(first: &s.left, second: &s.right);\n",
    },
    Shape {
        name: "a write in one arm",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n",
        replace: "  set s.inner = Inner(count: n);\n",
        then: "",
        read: "s.inner.count",
        write: "    if c < 10_u64 {\n      set s.inner.count = x;\n    }\n",
    },
    Shape {
        name: "a write in a loop",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n",
        replace: "  set s.inner = Inner(count: n);\n",
        then: "",
        read: "s.inner.count",
        write: "    for (i in 0_u64..c) {\n      set s.inner.count = x;\n    }\n",
    },
    Shape {
        name: "replacements in a loop and a write after it",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n  for (i in 0_u64..c) {\n",
        replace: "    set s.inner = Inner(count: n);\n",
        then: "  }\n",
        read: "s.inner.count",
        write: "    set s.inner.count = x;\n",
    },
    Shape {
        name: "a write through a reference to one of two storages [REF-1]",
        setup: "  let first = Inner(count: n);\n  let s = Outer(inner: first);\n  let z = Outer(inner: first);\n  let r = if c < 10_u64 {\n    give &s.inner;\n  } else {\n    give &z.inner;\n  }\n",
        replace: "  set s.inner = Inner(count: n);\n  set z.inner = Inner(count: n);\n",
        then: "",
        read: "s.inner.count",
        write: "    set r^.count = x;\n",
    },
];

/// The verdicts of one shape, with its write or without it, where the
/// storage is replaced once and where it is replaced 70 times.
fn shape_verdicts(shape: &Shape, written: bool) -> [Option<SemanticRule>; 3] {
    [1, 70, 200].map(|times| {
        let mut body = shape.setup.to_owned();
        for turn in 0..times {
            body.push_str(&shape.replace.replace('#', &turn.to_string()));
        }
        let read = shape.read;
        let write = if written { shape.write } else { "" };
        let _ = write!(
            body,
            "{}  let seen = {read};\n  if seen <= 4_u8 {{\n{write}    let last = {read};\n    let sum = 251_u8 + last;\n    return sum;\n  }}\n  return 0_u8;\n",
            shape.then
        );
        verdict(&body)
    })
}

/// [RANGE-2, OP-2] The first read is at most 4 where the sum is made, and
/// the write may make the second one 255.
#[test]
fn a_write_after_many_replacements_is_seen_in_every_shape() {
    let wrong: Vec<_> = SHAPES
        .iter()
        .map(|shape| (shape.name, shape_verdicts(shape, true)))
        .filter(|(_, verdicts)| *verdicts != [Some(SemanticRule::Op2); 3])
        .collect();
    assert!(
        wrong.is_empty(),
        "accepted though it may overflow: {wrong:#?}"
    );
}

/// Without the write both reads give one value, however often the storage
/// was replaced before.
#[test]
fn many_replacements_alone_keep_the_value_in_every_shape() {
    let wrong: Vec<_> = SHAPES
        .iter()
        .map(|shape| (shape.name, shape_verdicts(shape, false)))
        .filter(|(_, verdicts)| *verdicts != [None; 3])
        .collect();
    assert!(wrong.is_empty(), "rejected without a write: {wrong:#?}");
}

/// The four counts of `a` and `b`, each `x` where true and 1 where not.
type Counts = [bool; 4];

const PLACES: [&str; 4] = ["a.left", "a.right", "b.left", "b.right"];

/// Writes one program and runs it on every path at once.
struct Generator {
    seed: u64,
    names: u32,
    /// The parameter a write may store, and the depth where a fork may open.
    unknown: &'static str,
    base: usize,
    body: String,
}

impl Generator {
    /// One of `0..bound`, from a fixed sequence for each seed.
    fn pick(&mut self, bound: usize) -> usize {
        self.seed = self
            .seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.seed >> 33).unwrap() % bound
    }

    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }

    fn line(&mut self, depth: usize, text: &str) {
        let _ = writeln!(self.body, "{:1$}{text}", "", 2 * depth);
    }

    /// A written value: 1 or `x`.
    fn value(&mut self) -> (bool, &'static str) {
        if self.pick(3) == 0 {
            (true, self.unknown)
        } else {
            (false, "1_u8")
        }
    }

    fn part(&mut self, depth: usize) -> (bool, String) {
        let (value, text) = self.value();
        let name = self.name();
        self.line(depth, &format!("let {name} = Part(count: {text});"));
        (value, name)
    }

    fn block(
        &mut self,
        depth: usize,
        mut paths: BTreeSet<Counts>,
        length: usize,
    ) -> BTreeSet<Counts> {
        for _ in 0..length {
            paths = self.statement(depth, paths);
        }
        paths
    }

    fn statement(&mut self, depth: usize, paths: BTreeSet<Counts>) -> BTreeSet<Counts> {
        let nested = if depth == self.base { 13 } else { 11 };
        let form = self.pick(nested);
        let at = self.pick(4);
        let place = PLACES[at];
        let write = |paths: BTreeSet<Counts>, at: usize, value: bool| -> BTreeSet<Counts> {
            paths
                .into_iter()
                .map(|mut counts| {
                    counts[at] = value;
                    counts
                })
                .collect()
        };
        let exchange = |paths: BTreeSet<Counts>, pairs: &[(usize, usize)]| -> BTreeSet<Counts> {
            paths
                .into_iter()
                .map(|mut counts| {
                    for (left, right) in pairs {
                        counts.swap(*left, *right);
                    }
                    counts
                })
                .collect()
        };
        match form {
            // Replaced by name, often or once.
            0 | 1 => {
                let times = if form == 0 { 70 } else { 1 };
                let (value, text) = self.value();
                for _ in 0..times {
                    self.line(depth, &format!("set {place} = Part(count: {text});"));
                }
                write(paths, at, value)
            }
            2 => {
                let (value, text) = self.value();
                self.line(depth, &format!("set {place}.count = {text};"));
                write(paths, at, value)
            }
            // A reference taken before many replacements writes after them.
            3 => {
                let (value, text) = self.value();
                let name = self.name();
                self.line(depth, &format!("let {name} = &{place};"));
                for turn in 0..70 {
                    let target = if turn % 2 == 0 {
                        place.to_owned()
                    } else {
                        format!("{name}^")
                    };
                    self.line(depth, &format!("set {target} = Part(count: 1_u8);"));
                }
                self.line(depth, &format!("set {name}^.count = {text};"));
                write(paths, at, value)
            }
            4 => {
                let (value, text) = self.value();
                self.line(depth, &format!("fit(slot: &{place}, v: {text});"));
                write(paths, at, value)
            }
            // The two parts of one pair change places by moves.
            5 => {
                let (root, base) = if at < 2 { ("a", 0) } else { ("b", 2) };
                let (left, right) = (self.name(), self.name());
                self.line(
                    depth,
                    &format!("let Pair(left: {left}, right: {right}) = move {root};"),
                );
                self.line(
                    depth,
                    &format!("set {root} = Pair(left: move {right}, right: move {left});"),
                );
                exchange(paths, &[(base, base + 1)])
            }
            // The two pairs change places by moves.
            6 => {
                let name = self.name();
                self.line(depth, &format!("let {name} = move a;"));
                self.line(depth, "set a = move b;");
                self.line(depth, &format!("set b = move {name};"));
                exchange(paths, &[(0, 2), (1, 3)])
            }
            7 => {
                let other = (at + 1 + self.pick(3)) % 4;
                self.line(
                    depth,
                    &format!("swap(first: &{place}, second: &{});", PLACES[other]),
                );
                exchange(paths, &[(at, other)])
            }
            8 => {
                let root = if at < 2 { "a" } else { "b" };
                self.line(depth, &format!("set {root} = keep(p: move {root});"));
                paths
            }
            // A live pair replaced whole.
            9 => {
                let (root, base) = if at < 2 { ("a", 0) } else { ("b", 2) };
                let (left_value, left) = self.part(depth);
                let (right_value, right) = self.part(depth);
                self.line(
                    depth,
                    &format!("set {root} = Pair(left: move {left}, right: move {right});"),
                );
                write(write(paths, base, left_value), base + 1, right_value)
            }
            // A read fixes what the walk holds of the place.
            10 => {
                let name = self.name();
                self.line(depth, &format!("let {name} = {place}.count;"));
                paths
            }
            11 => {
                let bound = self.names + 1;
                self.line(depth, &format!("if c < {bound}_u64 {{"));
                let mut after = self.block(depth + 1, paths.clone(), 2);
                self.line(depth, "} else {");
                after.extend(self.block(depth + 1, paths, 2));
                self.line(depth, "}");
                after
            }
            // Each run of the body starts from any state a run left, so the
            // states after the loop are the least set the body stays in.
            _ => {
                let name = self.name();
                self.line(depth, &format!("for ({name} in 0_u64..c) {{"));
                let (seed, names, start) = (self.seed, self.names, self.body.len());
                let mut reached = paths;
                loop {
                    (self.seed, self.names) = (seed, names);
                    self.body.truncate(start);
                    let mut next = self.block(depth + 1, reached.clone(), 2);
                    next.extend(reached.iter().copied());
                    if next == reached {
                        break;
                    }
                    reached = next;
                }
                self.line(depth, "}");
                reached
            }
        }
    }
}

/// Programs of `seeds` that replace, move, exchange and write the four
/// parts of two pairs: how many were accepted, and the wrong ones.
fn generated_verdicts(seeds: std::ops::Range<u64>) -> (usize, Vec<String>) {
    let mut accepted = 0;
    let mut wrong = Vec::new();
    for seed in seeds {
        let mut generator = Generator {
            seed,
            names: 0,
            unknown: "x",
            base: 1,
            body: String::new(),
        };
        let mut start = [false; 4];
        for (base, root) in [(0, "a"), (2, "b")] {
            let (left_value, left) = generator.part(1);
            let (right_value, right) = generator.part(1);
            generator.line(
                1,
                &format!("let {root} = Pair(left: move {left}, right: move {right});"),
            );
            start[base] = left_value;
            start[base + 1] = right_value;
        }
        let before = generator.block(1, BTreeSet::from([start]), 5);
        let at = generator.pick(4);
        let read = format!("{}.count", PLACES[at]);
        generator.line(1, &format!("let seen = {read};"));
        generator.line(1, "if seen <= 4_u8 {");
        // Where the place held `x`, `x` is at most 4 from here on, so what
        // may still overflow is an `x` elsewhere on a path that read 1 here,
        // and the `y` written from here on.
        let guarded = before
            .into_iter()
            .map(|counts| if counts[at] { [false; 4] } else { counts })
            .collect();
        (generator.unknown, generator.base) = ("y", 2);
        let after = generator.block(2, guarded, 3);
        generator.line(2, &format!("let last = {read};"));
        generator.line(2, "let sum = 251_u8 + last;");
        generator.line(2, "return sum;");
        generator.line(1, "}");
        generator.line(1, "return 0_u8;");
        let may_overflow = after.iter().any(|counts| counts[at]);
        let found = verdict(&generator.body);
        if found == Some(SemanticRule::Op1) {
            wrong.push(format!("PANIC seed {seed}:\n{}", generator.body));
        }
        if found.is_none() {
            accepted += 1;
            if may_overflow {
                wrong.push(format!("seed {seed}:\n{}", generator.body));
            }
        }
    }
    (accepted, wrong)
}

macro_rules! explore {
    ($($name:ident: $from:literal..$to:literal;)*) => {$(
        #[test]
        fn $name() {
            let (accepted, wrong) = generated_verdicts($from..$to);
            println!("{accepted} accepted of {}", $to - $from);
            assert!(wrong.is_empty(), "{} accepted though they may overflow, first:\n{}", wrong.len(), wrong[0]);
            assert_eq!(accepted, 0, "count only");
        }
    )*};
}

explore! {
    explore_a: 0..60;
    explore_b: 60..120;
    explore_c: 120..180;
    explore_d: 180..240;
}
