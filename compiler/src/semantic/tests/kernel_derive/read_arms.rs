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
            text: format!("{ITEMS}fn probe(root: &Padded, v: Pair, w: Pair, c: Cell, n: u64, k: u64) -> result: unit writes(root) {{\n  let q = &root^.x;\n  let p = &root^.y;\n  let r = &q^.a;\n  let s = &r^.f;\n"),
            draws: Draws::of(seed),
            conditions: 0,
            bindings: 0,
        };
        // The descent whose choices also give the root new content.
        for (whole, chosen) in [("q^ = v", "q = p"), ("q^ = w", "r = &q^.b"), ("r^ = c", "s = &r^.g")] {
            if program.draws.below(2) == 0 {
                let _ = writeln!(program.text, "  set {whole};");
            }
            let (condition, beside) = (program.condition(), program.write());
            let _ = write!(program.text, "  if {condition} {{\n    set {chosen};\n    {beside}\n  }}\n");
        }
        program.read("s^");
        for _ in 0..3 {
            program.step();
        }
        program.text.push_str("  set root^.pad = 9_u64;\n  return unit;\n}\n");
        program.text
    }

    fn condition(&mut self) -> String {
        self.conditions += 1;
        format!("n > {}_u64", self.conditions)
    }

    fn write(&mut self) -> &'static str {
        self.draws.one(&[
            "set root^.pad = 1_u64;",
            "set root^.pad = 2_u64;",
            "set q^ = v;",
            "set q^ = w;",
            "set p^.a = c;",
            "set r^ = c;",
            "set r^.g = k;",
            "set s^ = 5_u64;",
            "set s^ = k;",
            "set root^.x.b.g = 7_u64;",
        ])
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
        let (first, second, chosen, other) = (self.write(), self.write(), self.choice(), self.choice());
        match self.draws.below(6) {
            0 => {
                let _ = writeln!(self.text, "  {first}");
            }
            1 => {
                let condition = self.condition();
                let _ = write!(self.text, "  if {condition} {{\n    {chosen}\n    {first}\n  }}\n");
            }
            2 => {
                let condition = self.condition();
                let _ = write!(self.text, "  if {condition} {{\n    {first}\n    {chosen}\n  }} else {{\n    {second}\n  }}\n");
            }
            3 | 4 => {
                let condition = self.condition();
                let _ = write!(
                    self.text,
                    "  if {condition} {{\n    {chosen}\n    {first}\n  }} else {{\n    {other}\n    {second}\n  }}\n"
                );
            }
            _ => {
                let step = self.bindings;
                let _ = write!(
                    self.text,
                    "  for (t{step} in 0_u64..n) {{\n    {first}\n    if t{step} > 3_u64 {{\n      {chosen}\n      {second}\n    }}\n  }}\n"
                );
            }
        }
        self.read("s^");
        let place = self.draws.one(&["r^.f", "r^.g", "q^.a.f", "q^.b.g", "root^.x.a.f"]);
        self.read(place);
    }

    fn read(&mut self, place: &str) {
        let binding = self.bindings;
        self.bindings += 1;
        let _ = write!(self.text, "  let v{binding} = {place};\n  invariant is{binding}: v{binding} == 5_u64;\n");
    }
}

/// The seeds compared.
const SEEDS: [u64; 4] = [0, 1, 2, 3];

/// [STATE-3, DER-2] each value and answer is the one reading every place by
/// itself gives, at the ceiling of the rules; under a lower one a value is
/// over it only where that reading reaches more values.
#[test]
fn references_chosen_beside_writes_agree_with_reading_every_place_by_itself() {
    for seed in SEEDS {
        let source = Choosing::program(seed);
        let posed = posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
        for ceiling in [ATOMS, 6, 3] {
            let mut found = Compared::default();
            values_compared(&posed, ceiling, Trial::default(), &mut found);
            judgments_compared(&posed, ceiling, &mut found);
            assert!(found.differences.is_empty(), "seed {seed}, ceiling {ceiling}: {}\n{source}", found.differences.join("\n"));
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
            "{ITEMS}fn probe(root: &Padded, side: &Padded, v: Pair, n: u64) -> result: unit writes(root) {{\n  let q = &root^.x;\n  if n > 1_u64 {{\n    set q = &root^.y;\n  }}\n  let o = &side^.x.a;\n  if n > 2_u64 {{\n    set o = &side^.y.a;\n  }}\n  set q^ = v;\n  let r = &q^.a;\n  if n > 3_u64 {{\n    set r = &q^.b;\n    set root^.pad = 1_u64;\n  }}\n  let s = &r^.f;\n  if n > 4_u64 {{\n    set s = &r^.g;\n    set root^.pad = 2_u64;\n  }}\n  let z = s;\n  if n > 5_u64 {{\n    {first}\n    set root^.pad = 3_u64;\n  }} else {{\n    {second}\n    set root^.pad = 4_u64;\n  }}\n  let x = z^;\n  invariant same: x == 5_u64;\n  return unit;\n}}\n"
        );
        let posed = posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
        for (ceiling, over) in [(ATOMS, false), (10, false), (9, true), (4, true), (3, true)] {
            let mut state = posed.kept.state().expect("the state forms").tried(ceiling, Trial::default());
            let value = only_value(&posed.goal(&mut state, "same").1);
            let node = state.node(value);
            assert_eq!(matches!(node, Node::OverCeiling(_)), over, "{first} under a ceiling of {ceiling}: {node:?}");
            assert!(!matches!(node, Node::ReadBack { .. }), "{first} under a ceiling of {ceiling}: {node:?}");
            let mut found = Compared::default();
            values_compared(&posed, ceiling, Trial::default(), &mut found);
            judgments_compared(&posed, ceiling, &mut found);
            assert!(found.differences.is_empty(), "{first}, ceiling {ceiling}: {}", found.differences.join("\n"));
        }
    }
}
