//! [STATE-3, DER-2] reads whose reference is chosen at a join that also joins
//! the content it reads, where each arm of the join may have written the place
//! it names: beside the same reads with every place read and written by itself
//! (`listed_reads`), which has the reference semantics.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::instances::ATOMS;
use crate::semantic::kernel::state::Trial;
use crate::semantic::kernel::state::values::Node;

use super::listed_reads::{Compared, Draws, judgments_compared, posed, values_compared};
use super::only_value;

const ITEMS: &str = "struct Pair {\n  a: Cell;\n  b: Cell;\n}\n\nstruct Padded {\n  x: Pair;\n  y: Pair;\n  pad: u64;\n}\n\n";

/// A loop that chooses `r` again has it name some place below `root` at its
/// header [REF-1], so a write through it ends `q` and `p` [REF-2], which this
/// forms again.
const PAIRS: &str = "set q = &root^.x;\nset p = &root^.y;";

/// A program of references to pairs, to their cells and to a cell's fields,
/// each chosen or chosen again in branches and loops that also write through
/// them or beside them, and of reads through them.
struct Choosing {
    text: String,
    draws: Draws,
    conditions: usize,
    bindings: usize,
}

impl Choosing {
    fn program(seed: u64) -> String {
        let mut program = Self {
            text: format!(
                "{ITEMS}fn probe(root: &Padded, v: Pair, w: Pair, c: Cell, n: u64, k: u64) -> result: unit writes(root) {{\n  let q = &root^.x;\n  let p = &root^.y;\n"
            ),
            draws: Draws::of(seed),
            conditions: 0,
            bindings: 0,
        };
        // The descent, each of whose choices may also write the root.
        for (level, formed, chosen) in [
            (1, "", "set q = p;"),
            (2, "let r = &q^.a;", "set r = &q^.b;"),
            (3, "let s = &r^.f;", "set s = &r^.g;"),
        ] {
            program.put(2, formed);
            let condition = program.condition();
            let beside = program.write(level);
            program.branch(2, &condition, &[chosen, &beside]);
            if level < 3 && program.draws.below(2) == 0 {
                let whole = program.write(level);
                program.put(2, &whole);
            }
        }
        program.read("s^");
        for _ in 0..2 {
            program.step();
        }
        program
            .text
            .push_str("  set root^.pad = 9_u64;\n  return unit;\n}\n");
        program.text
    }

    /// The lines of `text`, each `indent` spaces in.
    fn put(&mut self, indent: usize, text: &str) {
        for line in text.lines() {
            let _ = writeln!(self.text, "{:indent$}{line}", "");
        }
    }

    fn branch(&mut self, indent: usize, condition: &str, statements: &[&str]) {
        self.put(indent, &format!("if {condition} {{"));
        for statement in statements {
            self.put(indent + 2, statement);
        }
        self.put(indent, "}");
    }

    fn condition(&mut self) -> String {
        self.conditions += 1;
        format!("n > {}_u64", self.conditions)
    }

    /// A write beside the first `level` of the references `q`, `r` and `s`,
    /// with those it makes invalid formed again [REF-2].
    fn write(&mut self, level: usize) -> String {
        let writes = [
            ("set root^.pad = 1_u64;", 4),
            ("set root^.pad = 2_u64;", 4),
            ("set q^ = v;", 2),
            ("set q^ = w;", 2),
            ("set p^.a = c;", 2),
            ("set r^ = c;", 3),
            ("set r^.g = k;", 4),
            ("set s^ = 5_u64;", 4),
            ("set s^ = k;", 4),
        ];
        let known = [5, 7, 9][level - 1];
        let (write, first) = writes[usize::try_from(self.draws.below(known)).expect("an index")];
        let mut text = write.to_owned();
        for (at, forms) in [
            (2, ["set r = &q^.a;", "set r = &q^.b;"]),
            (3, ["set s = &r^.f;", "set s = &r^.g;"]),
        ] {
            if first <= at && at <= level {
                let _ = write!(text, "\n{}", self.draws.one(&forms));
            }
        }
        text
    }

    fn choice(&mut self) -> &'static str {
        self.draws.one(&[
            "set q = p;",
            "set q = &root^.x;",
            "set r = &q^.a;",
            "set r = &q^.b;",
            "set r = &p^.a;",
            "set s = &r^.f;",
            "set s = &r^.g;",
            "set s = &q^.b.f;",
        ])
    }

    fn step(&mut self) {
        let (first, second, chosen, other) =
            (self.write(3), self.write(3), self.choice(), self.choice());
        let form = self.draws.below(6);
        match form {
            0 => self.put(2, &first),
            1 => {
                let condition = self.condition();
                self.branch(2, &condition, &[chosen, &first]);
            }
            2..=4 => {
                let condition = self.condition();
                self.put(2, &format!("if {condition} {{"));
                let (taken, passed): ([&str; 2], &[&str]) = if form == 2 {
                    ([first.as_str(), chosen], &[second.as_str()])
                } else {
                    ([chosen, first.as_str()], &[other, second.as_str()])
                };
                for statement in taken {
                    self.put(4, statement);
                }
                self.put(2, "} else {");
                for statement in passed {
                    self.put(4, statement);
                }
                self.put(2, "}");
            }
            _ => {
                let step = self.bindings;
                self.put(2, &format!("for (t{step} in 0_u64..n) {{"));
                self.put(4, PAIRS);
                self.put(4, &first);
                self.put(4, PAIRS);
                self.branch(4, &format!("t{step} > 3_u64"), &[chosen, &second]);
                self.put(2, "}");
                self.read("s^");
                self.put(2, PAIRS);
                self.put(2, "set r = &q^.a;\nset s = &r^.f;");
            }
        }
        self.read("s^");
        let place = self
            .draws
            .one(&["r^.f", "r^.g", "q^.a.f", "q^.b.g", "root^.x.a.f"]);
        self.read(place);
    }

    fn read(&mut self, place: &str) {
        let binding = self.bindings;
        self.bindings += 1;
        let _ = write!(
            self.text,
            "  let v{binding} = {place};\n  invariant is{binding}: v{binding} == 5_u64;\n"
        );
    }
}

/// The seeds compared: of the first hundred, some that take little time, among
/// them one that reads a value back and some with values over a lower ceiling.
const SEEDS: [u64; 4] = [22, 44, 68, 92];

/// [STATE-3, DER-2] each value and answer is the one reading every place by
/// itself gives, at the ceiling of the rules; under a lower one a value is
/// over it only where that reading reaches more values.
#[test]
fn references_chosen_beside_writes_agree_with_reading_every_place_by_itself() {
    for seed in SEEDS {
        let source = Choosing::program(seed);
        let posed =
            posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
        for ceiling in [ATOMS, 6, 3] {
            let mut found = Compared::default();
            values_compared(&posed, ceiling, Trial::default(), &mut found);
            judgments_compared(&posed, ceiling, &mut found);
            assert!(
                found.differences.is_empty(),
                "seed {seed}, ceiling {ceiling}: {}\n{source}",
                found.differences.join("\n")
            );
        }
    }
}

/// [STATE-3, DER-2] one arm of a choice reads four places back, found arm by
/// arm, and the other names two places nothing wrote. Whichever arm comes
/// first, the read is no read back; it gives each arm's own value at a ceiling
/// of the ten places it may name, and it is over any lower one, also where
/// what the first arm reads back is over by itself.
#[test]
fn an_arm_that_wrote_nothing_beside_one_past_the_ceiling_decides_alike_in_either_order() {
    let written = "set z = s;";
    let unwritten = "set z = &o^.g;";
    for (first, second) in [(written, unwritten), (unwritten, written)] {
        let source = format!(
            "{ITEMS}fn probe(root: &Padded, side: &Padded, v: Pair, n: u64) -> result: unit reads(side.x.a.g), reads(side.y.a.g), writes(root) {{\n  let q = &root^.x;\n  if n > 1_u64 {{\n    set q = &root^.y;\n  }}\n  let o = &side^.x.a;\n  if n > 2_u64 {{\n    set o = &side^.y.a;\n  }}\n  set q^ = v;\n  let r = &q^.a;\n  if n > 3_u64 {{\n    set r = &q^.b;\n    set root^.pad = 1_u64;\n  }}\n  let s = &r^.f;\n  if n > 4_u64 {{\n    set s = &r^.g;\n    set root^.pad = 2_u64;\n  }}\n  let z = s;\n  if n > 5_u64 {{\n    {first}\n    set root^.pad = 3_u64;\n  }} else {{\n    {second}\n    set root^.pad = 4_u64;\n  }}\n  let x = z^;\n  invariant same: x == 5_u64;\n  return unit;\n}}\n"
        );
        let posed =
            posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
        for (ceiling, over) in [(ATOMS, false), (10, false), (9, true), (4, true), (3, true)] {
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let value = only_value(&posed.goal(&mut state, "same").1);
            let node = state.node(value);
            assert_eq!(
                matches!(node, Node::OverCeiling(_)),
                over,
                "{first} under a ceiling of {ceiling}: {node:?}"
            );
            assert!(
                !matches!(node, Node::ReadBack { .. }),
                "{first} under a ceiling of {ceiling}: {node:?}"
            );
            let mut found = Compared::default();
            values_compared(&posed, ceiling, Trial::default(), &mut found);
            judgments_compared(&posed, ceiling, &mut found);
            assert!(
                found.differences.is_empty(),
                "{first}, ceiling {ceiling}: {}",
                found.differences.join("\n")
            );
        }
    }
}
