//! [STATE-3, DER-2] random programs that copy, build, choose and write parts
//! of structures, whose goals are judged with the stop at the atoms' ceiling
//! and with every input of a join formed.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, interval, judge};
use crate::semantic::kernel::state::Trial;

use super::invariants::walk;
use super::only_value;
use super::read_values::{OVER, is_over};
use super::reads::Posed;

struct Stream(u64);
impl Stream {
    fn below(&mut self, below: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % below
    }
}

const TYPES: &str = "enum Slot {\n  Empty();\n  Full(value: Cell);\n}\n\nstruct Cell {\n  f: u64;\n  g: u64;\n}\n\nstruct Pair {\n  a: Cell;\n  b: Cell;\n  s: Slot;\n}\n\nstruct Quad {\n  a: Pair;\n  b: Pair;\n}\n\n";

/// Writes one program. A kind is a type by number: `u64`, `Cell`, `Pair`,
/// `Quad` and `Slot`.
struct Maker {
    random: Stream,
    vars: Vec<(String, usize)>,
    fresh: usize,
    /// How many elements the window may still lose and gain.
    left: [usize; 2],
}

impl Maker {
    fn name(&mut self, start: &str) -> String {
        self.fresh += 1;
        format!("{start}{}", self.fresh)
    }

    /// A place of `kind` below some variable.
    fn place(&mut self, kind: usize) -> String {
        loop {
            let at = self.random.below(self.vars.len());
            let (name, mut at) = self.vars[at].clone();
            let mut text = name;
            loop {
                if at == kind {
                    return text;
                }
                match at {
                    1 if kind == 0 => {
                        text.push_str([".f", ".g"][self.random.below(2)]);
                        at = 0;
                    }
                    2 if kind == 4 => {
                        text.push_str(".s");
                        at = 4;
                    }
                    2 if kind < 2 => {
                        text.push_str([".a", ".b"][self.random.below(2)]);
                        at = 1;
                    }
                    3 if kind != 3 => {
                        text.push_str([".a", ".b"][self.random.below(2)]);
                        at = 2;
                    }
                    _ => break,
                }
            }
        }
    }
    fn operand(&mut self, kind: usize) -> String {
        if kind == 0 && self.random.below(4) == 0 {
            return format!("{}_u64", self.random.below(3));
        }
        self.place(kind)
    }
    fn kind(&mut self) -> usize {
        [0, 1, 1, 2, 2, 3, 4][self.random.below(7)]
    }
    fn condition(&mut self) -> String {
        let name = self.fresh % 4;
        self.fresh += 1;
        format!("p{name} > {}_u64", self.fresh)
    }
    fn sets(&mut self, indent: usize, depth: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        for _ in 0..1 + self.random.below(2) {
            match self.random.below(8) {
                0 if depth > 0 => {
                    let condition = self.condition();
                    let _ = writeln!(out, "{pad}if {condition} {{");
                    self.sets(indent + 2, depth - 1, out);
                    if self.random.below(2) == 0 {
                        let _ = writeln!(out, "{pad}}} else {{");
                        let to = self.place(0);
                        let from = self.operand(0);
                        let _ = writeln!(out, "{pad}  set {to} = {from};");
                        self.sets(indent + 2, 0, out);
                    }
                    let _ = writeln!(out, "{pad}}}");
                }
                1 if depth > 0 => {
                    let name = self.name("step");
                    let _ = writeln!(out, "{pad}for ({name} in 0_u64..3_u64) {{");
                    self.sets(indent + 2, depth - 1, out);
                    let _ = writeln!(out, "{pad}}}");
                }
                2 => {
                    let to = self.place(4);
                    let from = self.place(1);
                    let _ = writeln!(out, "{pad}set {to} = Slot::Full(value: {from});");
                }
                3 => {
                    let to = self.place(1);
                    let (f, g) = (self.operand(0), self.operand(0));
                    let _ = writeln!(out, "{pad}set {to} = Cell(f: {f}, g: {g});");
                }
                4 => {
                    let kind = [0, 1][self.random.below(2)];
                    let from = self.operand(kind);
                    let _ = writeln!(
                        out,
                        "{pad}set all[{}] = {from};",
                        ["x", "y", "0_u64"][self.random.below(3)]
                    );
                    if kind == 0 {
                        let at = out.trim_end().rfind("set all").expect("written");
                        out.truncate(at);
                        let _ = writeln!(out, "set all[x].f = {from};");
                    }
                }
                _ => {
                    let kind = self.kind();
                    let (to, from) = (self.place(kind), self.operand(kind));
                    if to != from {
                        let _ = writeln!(out, "{pad}set {to} = {from};");
                    }
                }
            }
        }
    }

    /// A step on the window `cells`, which has at least five elements to
    /// begin with and room for seven more.
    fn window(&mut self, out: &mut String) {
        let (condition, cell) = (self.condition(), self.place(1));
        match self.random.below(6) {
            0 | 1 if self.left[1] > 0 => {
                self.left[1] -= 1;
                let _ = writeln!(
                    out,
                    "  if {condition} {{\n    place_back(window: cells, value: {cell});\n  }}"
                );
            }
            2 | 3 if self.left[0] > 0 => {
                self.left[0] -= 1;
                let z = self.name("z");
                let take = [
                    "take_back(window: cells)",
                    "remove_at(window: cells, index: x)",
                ][self.random.below(2)];
                let _ = writeln!(out, "  let {z} = {take};");
                self.vars.push((z, 1));
            }
            4 => {
                let _ = writeln!(
                    out,
                    "  if {condition} {{\n    set cells^[x] = {cell};\n  }}"
                );
            }
            _ => {
                let z = self.name("z");
                let _ = writeln!(
                    out,
                    "  let {z} = cells^[{}];",
                    ["x", "y", "0_u64"][self.random.below(3)]
                );
                self.vars.push((z, 1));
            }
        }
    }
    fn program(&mut self) -> String {
        let mut out = String::new();
        let steps = 5 + self.random.below(6);
        for _ in 0..steps {
            match self.random.below(12) {
                9 | 10 => self.window(&mut out),
                0 => {
                    let (r, z, condition) = (self.name("r"), self.name("z"), self.condition());
                    let kind = self.random.below(3);
                    let (one, other) = (self.place(kind), self.place(kind));
                    let _ = write!(
                        out,
                        "  let {r} = &{one};\n  if {condition} {{\n    set {r} = &{other};\n  }}\n"
                    );
                    if self.random.below(2) == 0 && kind == 0 {
                        let from = self.operand(0);
                        let _ = writeln!(out, "  set {r}^ = {from};");
                    }
                    let _ = writeln!(out, "  let {z} = {r}^;");
                    self.vars.push((z, kind));
                }
                1 => {
                    let (z, condition, kind) = (self.name("z"), self.condition(), self.kind());
                    let (one, other) = (self.place(kind), self.place(kind));
                    let _ = write!(
                        out,
                        "  let {z} = if {condition} {{\n    give {one};\n  }} else {{\n    give {other};\n  }}\n"
                    );
                    self.vars.push((z, kind));
                }
                2 => {
                    let (z, q, of, or) =
                        (self.name("z"), self.name("q"), self.place(4), self.place(1));
                    let _ = write!(
                        out,
                        "  let {z} = match {of} {{\n    Empty() => {{\n      give {or};\n    }}\n    Full(value: {q}) => {{\n      give {q};\n    }}\n  }}\n"
                    );
                    self.vars.push((z, 1));
                }
                3 => {
                    let z = self.name("z");
                    let _ = writeln!(
                        out,
                        "  let {z} = all[{}];",
                        ["x", "y", "0_u64"][self.random.below(3)]
                    );
                    self.vars.push((z, 1));
                }
                4 => {
                    let (z, a, b, s) =
                        (self.name("z"), self.place(1), self.place(1), self.place(4));
                    let _ = writeln!(out, "  let {z} = Pair(a: {a}, b: {b}, s: {s});");
                    self.vars.push((z, 2));
                }
                5 | 6 => {
                    let (z, kind) = (self.name("z"), self.kind());
                    let from = self.place(kind);
                    let _ = writeln!(out, "  let {z} = {from};");
                    self.vars.push((z, kind));
                }
                _ => self.sets(2, 2, &mut out),
            }
        }
        for goal in 0..5 {
            let (one, other) = (self.place(0), self.place(0));
            let _ = write!(
                out,
                "  let g{goal} = {one};\n  let h{goal} = {other};\n  invariant one{goal}: g{goal} <= 2_u64;\n  invariant two{goal}: g{goal} == h{goal};\n"
            );
        }
        format!(
            "{TYPES}fn probe(cells: &Slots<Cell, 16>, quad: Quad, more: Quad, every: Array<Cell, 2>, p0: u64, p1: u64, p2: u64, p3: u64, x: u64, y: u64) -> result: unit writes(cells) contract {{\n  requires cells^.len >= 4_u64;\n  requires cells^.len <= 8_u64;\n  requires x < 2_u64;\n  requires y < 2_u64;\n}} {{\n  let v = quad;\n  let w = more;\n  let all = every;\n  place_back(window: cells, value: v.b.a);\n{out}  return unit;\n}}\n"
        )
    }
}

/// [DER-2, OP-18, DER-3] over random programs and ceilings, with and without
/// the facts of the walk, a goal over one value has the outcome, the interval
/// and the basis it has where every input is formed, and two reads that name
/// one value name one there. An equality of two reads may be over the ceiling
/// where it is proved there, since the two may ask a join in two ways, and
/// differs in no other way.
#[test]
fn stopping_changes_no_outcome_over_random_programs() {
    let mut stopped = 0;
    for seed in 0..30_u64 {
        let mut maker = Maker {
            random: Stream(seed.wrapping_mul(7919) + 1),
            vars: vec![("v".to_owned(), 3), ("w".to_owned(), 3)],
            fresh: 0,
            left: [3, 7],
        };
        for _ in 0..5 {
            maker.random.below(2);
        }
        let items = maker.program();
        let posed = Posed::of(&items, "probe");
        for (ceiling, walked) in [1, 2, 3, 4, 6, 8, 11, 15, 20, 30, 45]
            .into_iter()
            .flat_map(|ceiling| [(ceiling, false), (ceiling, true)])
        {
            let at = |name: &str| {
                format!(
                    "seed {seed}, {name} under a ceiling of {ceiling}, walked {walked}\n{items}"
                )
            };
            // Each goal's outcome, and of a goal over one value that value,
            // its interval and whether the basis proves the goal.
            let mut run = |forms_all| {
                let trial = Trial {
                    forms_all,
                    ..Trial::default()
                };
                let mut state = posed
                    .kept
                    .state()
                    .expect("the state forms")
                    .tried(ceiling, trial);
                if walked {
                    walk(&posed.kept, &mut state, Shortcuts::On);
                }
                let found = posed.goals.iter().map(|(name, _, _)| {
                    let (point, goal) = posed.goal(&mut state, name);
                    let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
                    let read = name.starts_with("one").then(|| {
                        let value = only_value(&goal);
                        stopped += usize::from(!forms_all && is_over(&state, value));
                        let range = interval(&mut state, point, value).expect("an interval");
                        (
                            value,
                            range,
                            basis(&mut state, point, Some(&goal)).expect("the basis"),
                        )
                    });
                    (outcome, read)
                });
                let found = found.collect::<Vec<_>>();
                assert_eq!(state.validate(), Ok(()), "{}", at("the state"));
                found
            };
            let (stops, forms) = (run(false), run(true));
            let mut reads = Vec::new();
            for (((name, _, _), (stops, stopping)), (forms, forming)) in
                posed.goals.iter().zip(stops).zip(forms)
            {
                assert!(
                    stops == forms
                        || name.starts_with("two") && stops == OVER && forms == Outcome::Proved,
                    "{stops:?}, and {forms:?} where all is formed: {}",
                    at(name)
                );
                let (Some(stopping), Some(forming)) = (stopping, forming) else {
                    continue;
                };
                assert_eq!(
                    (stopping.1, stopping.2),
                    (forming.1, forming.2),
                    "{}",
                    at(name)
                );
                for (stops, forms) in &reads {
                    assert!(
                        *stops != stopping.0 || *forms == forming.0,
                        "one name for two values: {}",
                        at(name)
                    );
                }
                reads.push((stopping.0, forming.0));
            }
        }
    }
    assert!(
        stopped >= 50,
        "{stopped} goals are over a value past the ceiling"
    );
}
