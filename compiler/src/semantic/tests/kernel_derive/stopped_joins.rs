//! exploration

use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Outcome, Shortcuts, interval, judge};
use crate::semantic::kernel::state::Trial;

use super::invariants::walk;
use super::only_value;
use super::read_values::{OVER, is_over};
use super::reads::{Posed, formed_with_work};

const FORMS: Trial = Trial { lists: false, unmerged: false, leaves_out_open: false, crosses_open: false, forms_all: true };

/// A descent of `levels` copies; `step` writes the statements of a level.
fn chain(levels: usize, ty: impl Fn(usize, &str) -> String, last: &str, step: impl Fn(usize) -> String, rest: &str) -> String {
    let mut types = String::new();
    let mut below = last.to_owned();
    for level in 1..=levels {
        let _ = write!(types, "struct T{level} {{\n{}}}\n\n", ty(level, &below));
        below = format!("T{level}");
    }
    let mut body = format!("  let v{levels} = s;\n");
    for level in (1..=levels).rev() {
        body.push_str(&step(level));
    }
    format!("{types}fn probe(s: T{levels}, n: u64, k: u64) -> result: unit pure {{\n{body}{rest}  return unit;\n}}\n")
}

fn two(_: usize, below: &str) -> String { format!("  a: {below};\n  b: {below};\n") }
fn pad(_: usize, below: &str) -> String { format!("  a: {below};\n  b: {below};\n  pad: u64;\n") }
fn arrays(_: usize, below: &str) -> String { format!("  a: Array<{below}, 2>;\n  b: Array<{below}, 2>;\n") }

fn plain(level: usize) -> String {
    let to = level - 1;
    format!("  let v{to} = v{level}.a;\n  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n  }}\n")
}

fn shapes(levels: usize) -> Vec<(&'static str, String)> {
    const END: &str = "  let x = v0;\n  invariant same: x <= 1_u64;\n";
    vec![
        ("plain", chain(levels, two, "u64", plain, END)),
        ("padded parts", chain(levels, pad, "u64", |level| {
            let to = level - 1;
            let mut text = plain(level);
            if to >= 2 { let _ = write!(text, "  set v{to}.a.pad = {to}_u64;\n  set v{to}.b.pad = {to}_u64;\n"); }
            text
        }, END)),
        ("padded in arm", chain(levels, pad, "u64", |level| {
            let to = level - 1;
            if to < 2 { return plain(level); }
            format!("  let v{to} = v{level}.a;\n  set v{to}.a.pad = {to}_u64;\n  set v{to}.b.pad = {to}_u64;\n  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n    set v{to}.a.pad = k;\n    set v{to}.b.pad = k;\n  }}\n")
        }, END)),
        ("value if", chain(levels, two, "u64", |level| {
            let to = level - 1;
            format!("  let v{to} = if n > {to}_u64 {{\n    give v{level}.b;\n  }} else {{\n    give v{level}.a;\n  }}\n")
        }, END)),
        ("by reference", chain(levels, two, "u64", |level| {
            let to = level - 1;
            format!("  let r{to} = &v{level}.a;\n  if n > {to}_u64 {{\n    set r{to} = &v{level}.b;\n  }}\n  let v{to} = r{to}^;\n")
        }, END)),
        ("in loop", chain(levels, two, "u64", |level| {
            let to = level - 1;
            format!("  let v{to} = v{level}.a;\n  for (at{to} in 0_u64..3_u64) {{\n    set v{to} = v{level}.b;\n  }}\n")
        }, END)),
        ("subscripts", {
            let mut types = String::new();
            let mut below = "u64".to_owned();
            for level in 1..=levels { let _ = write!(types, "struct T{level} {{\n{}}}\n\n", arrays(level, &below)); below = format!("T{level}"); }
            let mut body = String::new();
            for level in (1..=levels).rev() {
                let to = level - 1;
                let from = if level == levels { "s".to_owned() } else { format!("v{level}") };
                let part = |field: &str| if level == levels { format!("{from}.{field}") } else { format!("{from}[y].{field}") };
                let _ = write!(body, "  let v{to} = {};\n  let w{to} = {};\n  set v{to}[x] = w{to}[y];\n", part("a"), part("b"));
            }
            format!("{types}fn probe(s: T{levels}, x: u64, y: u64) -> result: unit pure contract {{\n  requires x < 2_u64;\n  requires y < 2_u64;\n}} {{\n{body}  let z = v0[y];\n  invariant same: z <= 1_u64;\n  return unit;\n}}\n")
        }),
    ]
}

#[test]
fn explore_work() {
    for shape in 0..shapes(3).len() {
        let mut line = String::new();
        for levels in 3..=9 {
            let (name, items) = shapes(levels).swap_remove(shape);
            let posed = Posed::of(&items, "probe");
            let mut state = posed.kept.state().expect("the state forms").tried(32, Trial::default());
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            let over = is_over(&state, only_value(&goal));
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome == OVER;
            let mut all = posed.kept.state().expect("the state forms").tried(32, FORMS);
            let (whole, _, _) = formed_with_work(&posed, &mut all, "same");
            if levels == 3 { let _ = write!(line, "{name}:"); }
            let _ = write!(line, " {levels}={work}/{whole}{}{}", if over { "v" } else { "" }, if outcome { "o" } else { "" });
        }
        eprintln!("WORK {line}");
    }
    panic!("print");
}

#[test]
fn explore_clamp() {
    for (what, step) in [("mul", "x * x"), ("wrap", "x *wrap x"), ("sat", "x *sat x"), ("divide", "100_u64 /defined x"), ("rest", "x % 7_u64"), ("add", "x + x"), ("and", "iand(x, x)")] {
        let rest = format!("  if v0 > 10_u64 {{\n    set v0 = 10_u64;\n  }}\n  let x = v0;\n  let y = {step};\n  invariant product: y <= 100_u64;\n");
        let Ok(posed) = std::panic::catch_unwind(|| Posed::of(&chain(5, two, "u64", plain, &rest), "probe")) else { eprintln!("CLAMP {what} no form"); continue; };
        for (ceiling, trial) in [(4096, Trial::default()), (16, FORMS), (16, Trial::default())] {
            let mut state = posed.kept.state().expect("the state forms").tried(ceiling, trial);
            walk(&posed.kept, &mut state, Shortcuts::On);
            let (point, goal) = posed.goal(&mut state, "product");
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            eprintln!("CLAMP {what} {ceiling} all={}: {outcome:?} interval {:?}", trial.forms_all, interval(&mut state, point, only_value(&goal)).expect("interval"));
        }
    }
    panic!("print");
}

struct Stream(u64);
impl Stream {
    fn below(&mut self, below: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % below
    }
}

const TYPES: &str = "enum Slot {\n  Empty();\n  Full(value: Cell);\n}\n\nstruct Cell {\n  f: u64;\n  g: u64;\n}\n\nstruct Pair {\n  a: Cell;\n  b: Cell;\n  s: Slot;\n}\n\nstruct Quad {\n  a: Pair;\n  b: Pair;\n}\n\n";
const KINDS: [&str; 5] = ["u64", "Cell", "Pair", "Quad", "Slot"];

struct Maker {
    random: Stream,
    vars: Vec<(String, usize)>,
    fresh: usize,
}

impl Maker {
    fn name(&mut self, start: &str) -> String { self.fresh += 1; format!("{start}{}", self.fresh) }
    /// A place of `kind` below some variable.
    fn place(&mut self, kind: usize) -> String {
        loop {
            let at = self.random.below(self.vars.len());
            let (name, mut at) = self.vars[at].clone();
            let mut text = name;
            loop {
                if at == kind { return text; }
                match at {
                    1 if kind == 0 => { text.push_str([".f", ".g"][self.random.below(2)]); at = 0; }
                    2 if kind == 4 => { text.push_str(".s"); at = 4; }
                    2 if kind < 2 => { text.push_str([".a", ".b"][self.random.below(2)]); at = 1; }
                    3 if kind != 3 => { text.push_str([".a", ".b"][self.random.below(2)]); at = 2; }
                    _ => break,
                }
            }
        }
    }
    fn operand(&mut self, kind: usize) -> String {
        if kind == 0 && self.random.below(4) == 0 { return format!("{}_u64", self.random.below(3)); }
        self.place(kind)
    }
    fn kind(&mut self) -> usize { [0, 1, 1, 2, 2, 3, 4][self.random.below(7)] }
    fn condition(&mut self) -> String { let name = self.fresh % 4; self.fresh += 1; format!("p{name} > {}_u64", self.fresh) }
    fn sets(&mut self, indent: usize, depth: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        for _ in 0..1 + self.random.below(2) {
            match self.random.below(8) {
                0 if depth > 0 => {
                    let condition = self.condition();
                    let _ = writeln!(out, "{pad}if {condition} {{");
                    self.sets(indent + 2, depth - 1, out);
                    if self.random.below(2) == 0 { let _ = writeln!(out, "{pad}}} else {{"); let to = self.place(0); let from = self.operand(0); let _ = writeln!(out, "{pad}  set {to} = {from};"); self.sets(indent + 2, 0, out); }
                    let _ = writeln!(out, "{pad}}}");
                }
                1 if depth > 0 => {
                    let name = self.name("i");
                    let _ = writeln!(out, "{pad}for ({name} in 0_u64..3_u64) {{");
                    self.sets(indent + 2, depth - 1, out);
                    let _ = writeln!(out, "{pad}}}");
                }
                2 => { let to = self.place(4); let from = self.place(1); let _ = writeln!(out, "{pad}set {to} = Slot::Full(value: {from});"); }
                3 => { let to = self.place(1); let (f, g) = (self.operand(0), self.operand(0)); let _ = writeln!(out, "{pad}set {to} = Cell(f: {f}, g: {g});"); }
                4 => { let kind = [0, 1][self.random.below(2)]; let from = self.operand(kind); let _ = writeln!(out, "{pad}set all[{}] = {from};", ["x", "y", "0_u64"][self.random.below(3)]); if kind == 0 { let at = out.trim_end().rfind("set all").expect("written"); out.truncate(at); let _ = writeln!(out, "set all[x].f = {from};"); } }
                _ => { let kind = self.kind(); let (to, from) = (self.place(kind), self.operand(kind)); if to != from { let _ = writeln!(out, "{pad}set {to} = {from};"); } }
            }
        }
    }
    fn program(&mut self) -> String {
        let mut out = String::new();
        let steps = 5 + self.random.below(6);
        for _ in 0..steps {
            match self.random.below(9) {
                0 => {
                    let (r, z, condition) = (self.name("r"), self.name("z"), self.condition());
                    let kind = self.random.below(3);
                    let (one, other) = (self.place(kind), self.place(kind));
                    let _ = write!(out, "  let {r} = &{one};\n  if {condition} {{\n    set {r} = &{other};\n  }}\n");
                    if self.random.below(2) == 0 && kind == 0 { let from = self.operand(0); let _ = writeln!(out, "  set {r}^ = {from};"); }
                    let _ = writeln!(out, "  let {z} = {r}^;");
                    self.vars.push((z, kind));
                }
                1 => {
                    let (z, condition, kind) = (self.name("z"), self.condition(), self.kind());
                    let (one, other) = (self.place(kind), self.place(kind));
                    let _ = write!(out, "  let {z} = if {condition} {{\n    give {one};\n  }} else {{\n    give {other};\n  }}\n");
                    self.vars.push((z, kind));
                }
                2 => {
                    let (z, q, of, or) = (self.name("z"), self.name("q"), self.place(4), self.place(1));
                    let _ = write!(out, "  let {z} = match {of} {{\n    Empty() => {{\n      give {or};\n    }}\n    Full(value: {q}) => {{\n      give {q};\n    }}\n  }}\n");
                    self.vars.push((z, 1));
                }
                3 => { let z = self.name("z"); let _ = writeln!(out, "  let {z} = all[{}];", ["x", "y", "0_u64"][self.random.below(3)]); self.vars.push((z, 1)); }
                4 => { let (z, a, b, s) = (self.name("z"), self.place(1), self.place(1), self.place(4)); let _ = writeln!(out, "  let {z} = Pair(a: {a}, b: {b}, s: {s});"); self.vars.push((z, 2)); }
                5 | 6 => { let (z, kind) = (self.name("z"), self.kind()); let from = self.place(kind); let _ = writeln!(out, "  let {z} = {from};"); self.vars.push((z, kind)); }
                _ => self.sets(2, 2, &mut out),
            }
        }
        for goal in 0..3 {
            let (one, other) = (self.place(0), self.place(0));
            let _ = write!(out, "  let g{goal} = {one};\n  let h{goal} = {other};\n  invariant one{goal}: g{goal} <= 2_u64;\n  invariant two{goal}: g{goal} == h{goal};\n");
        }
        format!("{TYPES}fn probe(quad: Quad, more: Quad, every: Array<Cell, 2>, p0: u64, p1: u64, p2: u64, p3: u64, x: u64, y: u64) -> result: unit pure contract {{\n  requires x < 2_u64;\n  requires y < 2_u64;\n}} {{\n  let v = quad;\n  let w = more;\n  let all = every;\n{out}  return unit;\n}}\n")
    }
}

#[test]
fn explore_random() {
    let (mut formed_programs, mut stopped, mut widened, mut wrong) = (0, 0, 0, 0);
    let from: u64 = SEEDS.0;
    for seed in from..from + SEEDS.1 {
        let mut maker = Maker { random: Stream(seed.wrapping_mul(7919) + 1), vars: vec![("v".to_owned(), 3), ("w".to_owned(), 3)], fresh: 0 };
        for _ in 0..5 { maker.random.below(2); }
        let items = maker.program();
        let Ok(posed) = std::panic::catch_unwind(|| Posed::of(&items, "probe")) else {
            eprintln!("RANDOM seed {seed} forms no state");
            continue;
        };
        formed_programs += 1;
        for walked in [false, true] {
            for ceiling in [1, 2, 3, 4, 6, 8, 11, 15, 20, 30, 45] {
                let run = |trial: Trial| {
                    let mut state = posed.kept.state().expect("the state forms").tried(ceiling, trial);
                    if walked { walk(&posed.kept, &mut state, Shortcuts::On); }
                    let found = posed.goals.iter().map(|(name, _, _)| {
                        let (point, goal) = posed.goal(&mut state, name);
                        let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
                        let over = !name.starts_with("one") || is_over(&state, only_value_or(&goal));
                        (name.clone(), outcome, over)
                    }).collect::<Vec<_>>();
                    assert_eq!(state.validate(), Ok(()), "seed {seed} under {ceiling}");
                    found
                };
                let (Ok(on), Ok(all)) = (std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(Trial::default()))), std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(FORMS)))) else {
                    eprintln!("RANDOM seed {seed} ceiling {ceiling} walked {walked} FAILED\n{items}");
                    wrong += 1;
                    continue;
                };
                for ((name, on, over), (_, all, _)) in on.iter().zip(&all) {
                    if name.starts_with("one") && *over { stopped += 1; }
                    if on == all { continue; }
                    if name.starts_with("two") && *on == OVER && *all == Outcome::Proved { widened += 1; continue; }
                    wrong += 1;
                    if wrong < 12 { eprintln!("RANDOM WRONG seed {seed} ceiling {ceiling} walked {walked} {name}: stopped {on:?}, formed {all:?}\n{}", if wrong < 5 { &items } else { "" }); }
                }
            }
        }
    }
    eprintln!("RANDOM {formed_programs} programs, {stopped} stopped goals, {widened} equalities lost, {wrong} wrong");
    panic!("print");
}

const SEEDS: (u64, u64) = (0, 300);

fn only_value_or(goal: &crate::semantic::kernel::relation::Relation<crate::semantic::kernel::state::values::ValueId>) -> crate::semantic::kernel::state::values::ValueId {
    use crate::semantic::kernel::relation::{Atom, Relation};
    let Relation::Atom(Atom::Compare(atom)) = goal else { panic!("one comparison: {goal:?}") };
    atom.terms().first().map_or(crate::semantic::kernel::state::values::ValueId(0), |(value, _)| *value)
}
