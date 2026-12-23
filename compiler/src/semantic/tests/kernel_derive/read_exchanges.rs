//! [STATE-3, DER-2, OP-11] reads after exchanges, calls of two written
//! arguments and loops that rebind a reference, beside the same reads with
//! every place read and written by itself (`listed_reads`), which has the
//! reference semantics: the generated programs there have none of these.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::instances::{ATOMS, Ceiling};
use crate::semantic::kernel::derive::{Outcome, judge};
use crate::semantic::kernel::state::Trial;
use crate::semantic::kernel::state::values::Node;

use super::listed_reads::{Compared, Draws, LISTS, judgments_compared, posed, values_compared};
use super::only_value;
use super::reads::{Posed, descents, formed_with_work};

const ITEMS: &str = "struct Pool {\n  cells: Array<Own, 4>;\n  one: Own;\n  two: Own;\n}\n\nfn renew(one: &Own, other: &Own) -> result: unit writes(one.f), writes(other.f) {\n  set one^.f = 8_u64;\n  set other^.f = 9_u64;\n  return unit;\n}\n\n";

/// The places of an owned structure the generated references may name.
const PLACES: [&str; 6] = ["root^.one", "root^.two", "root^.cells[i]", "root^.cells[j]", "root^.cells[1_u64]", "side^.one"];

/// A program of two references to owned structures, and of whole and partial
/// writes, exchanges, calls and loops through them, each followed by reads.
struct Exchanging {
    text: String,
    draws: Draws,
    conditions: usize,
    bindings: usize,
}

impl Exchanging {
    fn program(seed: u64) -> String {
        let mut program = Self {
            text: format!("{ITEMS}fn probe(root: &Pool, side: &Pool, last: &Own, n: u64, i: u64, j: u64, k: u64) -> result: unit writes(root), writes(side), writes(last) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n}} {{\n"),
            draws: Draws::of(seed),
            conditions: 0,
            bindings: 0,
        };
        for name in ["q", "r"] {
            let (one, other) = (program.draws.one(&PLACES), program.draws.one(&PLACES));
            let condition = program.condition();
            let _ = write!(program.text, "  let {name} = &{one};\n  if {condition} {{\n    set {name} = &{other};\n  }}\n");
        }
        for _ in 0..4 {
            program.step();
        }
        program.text.push_str("  set root^.one.f = 1_u64;\n  set side^.one.f = 1_u64;\n  set last^.f = 1_u64;\n  return unit;\n}\n");
        program.text
    }

    fn condition(&mut self) -> String {
        self.conditions += 1;
        format!("n > {}_u64", self.conditions)
    }

    /// One statement through a reference or at a place.
    fn statement(&mut self) -> String {
        let through = self.draws.one(&["q", "r"]);
        let value = self.draws.one(&["5_u64", "7_u64", "k"]);
        let place = self.draws.one(&PLACES);
        match self.draws.below(7) {
            0 => format!("set {through}^.f = {value};"),
            1 => format!("set {through}^ = Own(f: {value});"),
            2 => "swap(first: q, second: r);".to_owned(),
            3 => format!("swap(first: &{place}, second: {through});"),
            4 => format!("swap(first: {through}, second: last);"),
            5 => format!("renew(one: {through}, other: last);"),
            _ => format!("set {place}.f = {value};"),
        }
    }

    fn step(&mut self) {
        let (first, second) = (self.statement(), self.statement());
        let place = self.draws.one(&PLACES);
        let through = self.draws.one(&["q", "r"]);
        let step = self.bindings;
        match self.draws.below(8) {
            0..=2 => {
                let _ = writeln!(self.text, "  {first}");
            }
            3 => {
                let condition = self.condition();
                let _ = write!(self.text, "  if {condition} {{\n    {first}\n  }} else {{\n    {second}\n  }}\n");
            }
            4 => {
                let condition = self.condition();
                let _ = write!(self.text, "  if {condition} {{\n    set {through} = &{place};\n    {first}\n  }}\n");
            }
            5 => {
                let _ = write!(self.text, "  for (t{step} in 0_u64..n) {{\n    {first}\n  }}\n");
            }
            6 => {
                let _ = write!(
                    self.text,
                    "  for (t{step} in 0_u64..n) {{\n    {first}\n    if t{step} > 3_u64 {{\n      set {through} = &{place};\n    }}\n  }}\n"
                );
            }
            _ => {
                let _ = write!(
                    self.text,
                    "  for @each{step} (t{step} in 0_u64..n) {{\n    set {through} = &{place};\n    {first}\n    if t{step} > 3_u64 {{\n      break @each{step};\n    }}\n  }}\n"
                );
            }
        }
        self.read(&format!("{through}^.f"));
        let other = self.draws.one(&["q^.f", "r^.f", "root^.one.f", "root^.cells[i].f", "side^.one.f", "last^.f"]);
        self.read(other);
    }

    fn read(&mut self, place: &str) {
        let binding = self.bindings;
        self.bindings += 1;
        let _ = write!(self.text, "  let v{binding} = {place};\n  invariant is{binding}: v{binding} == 5_u64;\n");
    }
}

/// The seeds compared. Together these exchange, call, rebind a reference in
/// loops that end and that break, write in both arms of branches, read values
/// back and pass the lower ceilings, and listing decides each within a fifth
/// of a second.
const SEEDS: [u64; 6] = [4, 5, 16, 26, 35, 73];

/// [STATE-3, DER-2] each value and answer is the one reading every place by
/// itself gives, at the ceiling of the rules; under a lower one a value is
/// over it only where that reading reaches more values.
#[test]
fn exchanges_calls_and_rebinding_loops_agree_with_reading_every_place_by_itself() {
    for seed in SEEDS {
        let source = Exchanging::program(seed);
        let posed = posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
        for ceiling in [ATOMS, 8, 3] {
            let mut found = Compared::default();
            values_compared(&posed, ceiling, Trial::default(), &mut found);
            judgments_compared(&posed, ceiling, &mut found);
            assert!(found.differences.is_empty(), "seed {seed}, ceiling {ceiling}: {}\n{source}", found.differences.join("\n"));
        }
    }
}

/// [DER-2] a value read back is an atom beside the written one, so it can put
/// a goal over a ceiling that listing stays within: this program's does at a
/// ceiling of eight.
#[test]
fn a_value_read_back_is_one_more_atom() {
    let source = Exchanging::program(1821);
    let posed = posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
    let outcomes = |trial| {
        let mut state = posed.kept.state().expect("the state forms").tried(8, trial);
        let names = posed.goals.iter().map(|(name, _, _)| name.clone()).collect::<Vec<_>>();
        names
            .iter()
            .map(|name| {
                let (point, goal) = posed.goal(&mut state, name);
                judge(&mut state, point, &goal).expect("judged").outcome == Outcome::OverCeiling(Ceiling::Atoms)
            })
            .collect::<Vec<_>>()
    };
    let (listed, read) = (outcomes(LISTS), outcomes(Trial::default()));
    assert!(listed.iter().zip(&read).any(|(listed, read)| !listed && *read), "{listed:?} listed, {read:?} read");
    let mut found = Compared::default();
    values_compared(&posed, 8, Trial::default(), &mut found);
    judgments_compared(&posed, 8, &mut found);
    assert!(found.differences.is_empty(), "{}\n{source}", found.differences.join("\n"));
}

/// [DER-2, OP-11] an exchange through two descents, past a lowered ceiling:
/// the value one place holds after it is any of the other descent's, so a
/// goal over it is over the atoms' ceiling, and forming it stops there.
#[test]
fn an_exchange_through_two_descents_stops_at_the_ceiling() {
    let mut before = None;
    for levels in [6, 8] {
        let place = vec!["a"; levels].join(".");
        let body = format!("  swap(first: q0, second: p0);\n  let x = root^.{place}.f;\n  invariant same: x == 5_u64;\n");
        let items = descents(levels, false, &["q", "p"], &body)
            .replace("  a: u64;", "  a: Own;")
            .replace("  b: u64;", "  b: Own;");
        let posed = Posed::of(&format!("nocopy struct Own {{\n  f: u64;\n}}\n\n{items}"), "descents");
        let mut state = posed.kept.state().expect("the state forms").tried(32, Trial::default());
        let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
        eprintln!("{levels} levels: {work}");
        assert_eq!(judge(&mut state, point, &goal).expect("judged").outcome, Outcome::OverCeiling(Ceiling::Atoms));
        if let Some(before) = before {
            assert!(2 * work <= 5 * before, "{work} at {levels} levels, {before} at two fewer");
        }
        before = Some(work);
    }
}

/// [DER-2, EFF-5] a call that renews a place whatever it held leaves there a
/// new value, which names nothing of what the place held. Three writes on
/// branches leave three conditional values at `t^[1_u64].f`; the call's last
/// argument then renews it, named directly or by both arms of a reference, so
/// under a ceiling of two the place is within it.
#[test]
fn a_place_a_call_renews_on_every_arm_counts_nothing_it_held() {
    let own = "nocopy struct Own {\n  f: u64;\n}\n\nfn renew(one: &Own, other: &Own) -> result: unit writes(one.f), writes(other.f) {\n  set one^.f = 8_u64;\n  set other^.f = 9_u64;\n  return unit;\n}\n\n";
    let mut faults = Vec::new();
    for (what, reference) in [
        ("directly", "  let r = &t^[1_u64];\n"),
        ("by both arms", "  let r = &t^[1_u64];\n  if n > 20_u64 {\n    set r = &t^[1_u64];\n  }\n"),
    ] {
        let items = format!(
            "{own}fn probe(t: &Array<Own, 4>, n: u64, i: u64) -> result: unit writes(t) contract {{\n  requires 1_u64 < i;\n  requires i < 4_u64;\n}} {{\n  let q = &t^[0_u64];\n  if n > 1_u64 {{\n    set q = &t^[1_u64];\n  }}\n  if n > 10_u64 {{\n    set q^.f = 3_u64;\n  }}\n  if n > 11_u64 {{\n    set q^.f = 4_u64;\n  }}\n  if n > 12_u64 {{\n    set q^.f = 6_u64;\n  }}\n{reference}  renew(one: &t^[i], other: r);\n  let x = t^[1_u64].f;\n  invariant renewed: x == 5_u64;\n  return unit;\n}}\n"
        );
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms").tried(2, Trial::default());
        let value = only_value(&posed.goal(&mut state, "renewed").1);
        if matches!(state.node(value), Node::OverCeiling(_)) {
            faults.push(format!("named {what}: {:?}", state.node(value)));
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}
