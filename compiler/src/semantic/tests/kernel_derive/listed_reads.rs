//! [STATE-3, DER-1, DER-2, DER-3] what a read through references gives,
//! beside the same read with every place read and written by itself
//! ([`Trial::lists`]): over written and generated programs, each value under
//! choices of the joins' arms and of the subscripts, and what the derivation,
//! the basis and the intervals say of goals over them.
//!
//! Two differences are of the rules, and each is checked for its cause where
//! it appears. A value read back is defined as the written one, so a judgment
//! that opens no definition may miss an equality that listing finds by
//! merging equal values; the full derivation then proves it. And a value may
//! be over the ceiling where listing, which counts after merging, is not;
//! listing without merging then reaches more values than the ceiling.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{DefaultHasher, Hash, Hasher};

use crate::IrOperation;
use crate::ir::{IrConstant, IrInstruction};
use crate::semantic::kernel::derive::instances::ATOMS;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, basis, interval, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::relation::{Linear, Read, Relation, Sum, Written, compare};
use crate::semantic::kernel::sources::{ExitAnswer, Slot};
use crate::semantic::kernel::state::recording::Recording;
use crate::semantic::kernel::state::values::{Condition, Node, ValueId};
use crate::semantic::kernel::state::{Point, State, Trial};
use crate::semantic::model::CheckedType;

use super::reads::Posed;
use super::{MAIN, with_semantics};

pub(super) const LISTS: Trial = Trial {
    lists: true,
    unmerged: false,
    leaves_out_open: false,
    crosses_open: false,
    forms_all: false,
};

const UNMERGED: Trial = Trial {
    unmerged: true,
    ..LISTS
};

/// The written programs' types and callees, and those of the generated ones.
const TYPES: &str = "struct Cell {\n  f: u64;\n  g: u64;\n}\n\nstruct Mid {\n  a: Cell;\n  b: Cell;\n  run: Array<u64, 4>;\n}\n\nstruct Top {\n  l: Mid;\n  r: Mid;\n}\n\nnocopy struct Own {\n  f: u64;\n}\n\nstruct Trio {\n  a: Own;\n  b: Own;\n  c: Own;\n}\n\nenum Slot {\n  Empty();\n  Full(value: u64);\n}\n\nfn bump(value: &u64) -> result: unit writes(value) {\n  set value^ = 9_u64;\n  return unit;\n}\n\nfn first(cell: &Cell) -> result: unit writes(cell.f) {\n  set cell^.f = 9_u64;\n  return unit;\n}\n\n";

/// The function `probe` of `items` with its invariants, or why the ordinary
/// checker built no analysis phase for it.
pub(super) fn posed(items: &str) -> Result<Posed, String> {
    let source = format!("{TYPES}{items}{MAIN}");
    let states = Recording::keeping(&["probe"]);
    let relations = Relations::start();
    let outcome = with_semantics(source.as_bytes(), |outcome| format!("{outcome:?}"));
    let records = relations.finish();
    let (_, kept) = states.finish();
    match kept.into_iter().find(|form| form.function.name == "probe") {
        Some(kept) => Ok(Posed::stated(kept, &records)),
        None => Err(outcome.chars().take(2000).collect()),
    }
}

/// One choice of the joins' arms and of the integers that values with no
/// definition are.
struct Choice<'s, 'f> {
    state: &'s State<'f>,
    seed: u64,
    spelled: HashMap<ValueId, String>,
}

impl<'s, 'f> Choice<'s, 'f> {
    fn new(state: &'s State<'f>, seed: u64) -> Self {
        Self {
            state,
            seed,
            spelled: HashMap::new(),
        }
    }

    fn drawn(&self, what: impl Hash, below: u64) -> u64 {
        let mut hasher = DefaultHasher::new();
        (self.seed, what).hash(&mut hasher);
        hasher.finish() % below
    }

    /// What `value` is under the choice: every selection decided, and a value
    /// read back the written one.
    fn chosen(&mut self, mut value: ValueId) -> ValueId {
        loop {
            value = match self.state.node(value).clone() {
                Node::Cond {
                    conditions,
                    then,
                    otherwise,
                } => {
                    if conditions.iter().all(|condition| self.holds(condition)) {
                        then
                    } else {
                        otherwise
                    }
                }
                Node::Select { join, arms } => {
                    assert_eq!(arms.len(), 2, "every join of the programs is of two arms");
                    arms[usize::from(self.drawn(join.index(), 2) == 1)]
                }
                Node::ReadBack { written, .. } => written,
                _ => return value,
            };
        }
    }

    fn holds(&mut self, condition: &Condition) -> bool {
        match *condition {
            Condition::Equal(left, right) => self.number(left) == self.number(right),
            Condition::Less(left, right) => self.number(left) < self.number(right),
            Condition::Taken { join, arm } => self.drawn(join.index(), 2) == arm as u64,
            ref other => panic!("no program of the test gives {other:?}"),
        }
    }

    fn number(&mut self, value: ValueId) -> i128 {
        let value = self.chosen(value);
        match self.state.node(value).clone() {
            Node::Constant(number) => number,
            Node::Sum { terms, constant } => terms.into_iter().fold(
                constant.small().expect("a small constant"),
                |sum, (value, coefficient)| {
                    sum + self.number(value) * coefficient.small().expect("a small coefficient")
                },
            ),
            Node::Operation { row, .. }
                if let Some(IrOperation::Constant(IrConstant::Integer { bits, .. })) =
                    self.state.operation_row(row) =>
            {
                i128::from(*bits)
            }
            _ => {
                let spelled = self.spelled(value);
                i128::from(self.drawn(spelled, 3))
            }
        }
    }

    /// The value under the choice in words no state's numbering enters.
    fn spelled(&mut self, value: ValueId) -> String {
        if let Some(known) = self.spelled.get(&value) {
            return known.clone();
        }
        let chosen = self.chosen(value);
        let text = match self.state.node(chosen).clone() {
            Node::Operation { row, operands } => {
                let operands = operands
                    .into_iter()
                    .map(|operand| self.spelled(operand))
                    .collect::<Vec<_>>();
                format!("{:?} of {operands:?}", self.state.operation_row(row))
            }
            // A state orders a sum's terms by its own numbering.
            Node::Sum { terms, constant } => {
                let mut terms = terms
                    .into_iter()
                    .map(|(value, coefficient)| {
                        format!("{coefficient:?} * {}", self.spelled(value))
                    })
                    .collect::<Vec<_>>();
                terms.sort_unstable();
                format!("{constant:?} + {terms:?}")
            }
            other => {
                let node = format!("{other:?}");
                let mut parts = node.split("ValueId(");
                let mut text = parts.next().unwrap_or_default().to_owned();
                // An IR value is numbered by the function, not by the state.
                let mut ir = text.ends_with("Ir");
                for part in parts {
                    let (number, rest) = part.split_once(')').expect("a value's number ends");
                    if ir {
                        let _ = write!(text, "ValueId({number}){rest}");
                    } else {
                        let inner = ValueId(number.parse().expect("a value's number"));
                        let _ = write!(text, "{}{rest}", self.spelled(inner));
                    }
                    ir = rest.ends_with("Ir");
                }
                text
            }
        };
        self.spelled.insert(value, text.clone());
        text
    }
}

/// Every value `value` is formed of, itself included.
fn reached(state: &State<'_>, value: ValueId) -> HashSet<ValueId> {
    let mut found = HashSet::from([value]);
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        let below = match state.node(value) {
            Node::Cond {
                conditions,
                then,
                otherwise,
            } => conditions
                .iter()
                .flat_map(Condition::operands)
                .chain([*then, *otherwise])
                .collect(),
            Node::Select { arms, .. } => arms.clone(),
            Node::ReadBack { written, .. } => vec![*written],
            Node::Operation { operands, .. } => operands.clone(),
            Node::Construct { fields, .. } => fields.clone(),
            Node::Sum { terms, .. } => terms.iter().map(|(value, _)| *value).collect(),
            Node::Sub { value, .. } => vec![*value],
            _ => Vec::new(),
        };
        pending.extend(below.into_iter().filter(|value| found.insert(*value)));
    }
    found
}

fn reaches(state: &State<'_>, values: &[ValueId], wanted: impl Fn(&Node) -> bool) -> bool {
    values.iter().any(|value| {
        reached(state, *value)
            .iter()
            .any(|value| wanted(state.node(*value)))
    })
}

fn reads_back(state: &State<'_>, values: &[ValueId]) -> bool {
    reaches(state, values, |node| matches!(node, Node::ReadBack { .. }))
}

fn past_ceiling(state: &State<'_>, values: &[ValueId]) -> bool {
    reaches(state, values, |node| matches!(node, Node::OverCeiling(_)))
}

/// An outcome without the joins an open one names.
fn kind(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Open { .. } => "Open".to_owned(),
        other => format!("{other:?}"),
    }
}

/// What the function's whole judgment says of each of its obligations.
fn answers(posed: &Posed, trial: Trial) -> Vec<String> {
    let mut state = posed
        .kept
        .state()
        .expect("the state forms")
        .tried(ATOMS, trial);
    let (sources, _) = posed
        .kept
        .judged(&mut state, Shortcuts::On)
        .expect("the sources form");
    sources
        .answers
        .iter()
        .map(|slot| match slot {
            Slot::Unanswered => "unanswered".to_owned(),
            Slot::Condition(None) => "admitted".to_owned(),
            Slot::Condition(Some(decided)) => format!("decided {}", decided.truth),
            Slot::Unowed => "not owed".to_owned(),
            Slot::One(answer) => kind(&answer.outcome),
            Slot::Exits(exits) => exits
                .iter()
                .map(|exit| match exit {
                    ExitAnswer::Judged { answer, .. } => kind(&answer.outcome),
                    ExitAnswer::NotSelected { .. } => "not selected".to_owned(),
                })
                .collect::<Vec<_>>()
                .join(", "),
            Slot::Inputs(inputs) => inputs
                .iter()
                .map(|(_, answer)| kind(&answer.outcome))
                .collect::<Vec<_>>()
                .join(", "),
        })
        .collect()
}

/// What a comparison met.
#[derive(Debug, Default)]
pub(super) struct Compared {
    pub(super) differences: Vec<String>,
    reads_back: usize,
    /// The values over the ceiling, each with the count that put it there.
    over: usize,
    /// The judgments that open no definition and miss a value read back.
    missed: usize,
    outcomes: BTreeSet<String>,
}

/// The value of each read of `relation` at `point`, in the order the relation
/// states them.
fn values_read(state: &mut State<'_>, point: Point, relation: &Relation<Read>) -> Vec<ValueId> {
    let mut values = Vec::new();
    let _ = relation.map_keys(&mut |read: &Read| {
        let value = state
            .value_of(point, read)
            .expect("a read")
            .expect("the state names it");
        values.push(value);
        Linear::term(value)
    });
    values
}

fn equal(left: ValueId, right: ValueId) -> Relation<ValueId> {
    compare(&Sum::term(left), Written::Equal, &Sum::term(right))
}

fn failed(found: &mut Compared, what: String) {
    found.differences.push(what);
}

/// Compares every value the function's instructions give under `trial` and
/// `ceiling` with listing.
pub(super) fn values_compared(posed: &Posed, ceiling: usize, trial: Trial, found: &mut Compared) {
    let state = |trial| {
        posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, trial)
    };
    let (mut listed, mut read, mut unmerged) = (state(LISTS), state(trial), state(UNMERGED));
    let mut results = Vec::new();
    for body in &posed.kept.form.blocks {
        for instruction in &body.instructions {
            match instruction {
                IrInstruction::Define { result, .. } => results.push(*result),
                IrInstruction::Analysis(analysis) => results.extend(analysis.results()),
                _ => {}
            }
        }
    }
    for result in results {
        let one = listed.class(result).expect("a class");
        let other = read.class(result).expect("a class");
        found.reads_back += usize::from(matches!(read.node(other), Node::ReadBack { .. }));
        if past_ceiling(&read, &[other]) {
            found.over += 1;
            let apart = unmerged.class(result).expect("a class");
            let count = reached(&unmerged, apart).len();
            if count <= ceiling {
                failed(
                    found,
                    format!("{result:?} is over the ceiling and reaches {count} values"),
                );
            }
            continue;
        }
        for seed in 0..12 {
            let one = Choice::new(&listed, seed).spelled(one);
            let other = Choice::new(&read, seed).spelled(other);
            if one != other {
                failed(
                    found,
                    format!("{result:?} is {one} listed and {other} read"),
                );
                break;
            }
        }
    }
    for state in [&mut listed, &mut read, &mut unmerged] {
        if let Err(failure) = state.validate() {
            failed(found, format!("the state is not valid: {failure:?}"));
        }
    }
}

/// Compares what the derivation, the basis and the intervals say of the
/// goals of `posed` and of the values they read under `ceiling` with listing.
pub(super) fn judgments_compared(posed: &Posed, ceiling: usize, found: &mut Compared) {
    let state = |ceiling, trial| {
        posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, trial)
    };
    let (mut listed, mut read, mut unmerged) = (
        state(ceiling, LISTS),
        state(ceiling, Trial::default()),
        state(ceiling, UNMERGED),
    );
    // What a judgment misses is proved within the ceiling of the rules: under
    // a lower one the facts beside it can put the problem over.
    let mut whole = state(ATOMS, Trial::default());

    let mut integers: Vec<(Point, ValueId, ValueId, ValueId)> = Vec::new();
    // The values of the goals so far, which hold as facts at the later ones,
    // each formed with none merged.
    let mut apart = HashSet::new();
    for (name, point, relation) in &posed.goals {
        let (_, one) = posed.goal(&mut listed, name);
        let (_, other) = posed.goal(&mut read, name);
        let (_, full) = posed.goal(&mut whole, name);
        let values = values_read(&mut read, *point, relation);
        let fulls = values_read(&mut whole, *point, relation);
        for ((one, other), full) in values_read(&mut listed, *point, relation)
            .into_iter()
            .zip(&values)
            .zip(fulls)
        {
            if matches!(read.type_of(*other), Some(CheckedType::Integer(_))) {
                integers.push((*point, one, *other, full));
            }
        }
        for value in values_read(&mut unmerged, *point, relation) {
            apart.extend(reached(&unmerged, value));
        }
        let answer = judge(&mut listed, *point, &one).expect("judged").outcome;
        let given = judge(&mut read, *point, &other).expect("judged").outcome;
        found.outcomes.insert(kind(&given));
        let expected = kind(&answer) == kind(&given)
            || (matches!(answer, Outcome::OverCeiling(_)) && reads_back(&read, &values))
            || (matches!(given, Outcome::OverCeiling(_)) && apart.len() > ceiling);
        if !expected {
            failed(
                found,
                format!("{name} is {answer:?} listed and {given:?} read"),
            );
        }
        for (one, other, full) in [
            (one.clone(), other.clone(), full.clone()),
            (
                Relation::Not(Box::new(one)),
                Relation::Not(Box::new(other)),
                Relation::Not(Box::new(full)),
            ),
        ] {
            decides_alike(
                (&mut listed, &one),
                (&mut read, &other),
                (&mut whole, &full),
                *point,
                found,
            );
        }
    }

    for (at, (point, one, other, full)) in integers.iter().enumerate() {
        let bounds =
            |state: &mut State<'_>, value| interval(state, *point, value).expect("an interval");
        let (known, given) = (bounds(&mut listed, *one), bounds(&mut read, *other));
        if known != given {
            // The definition gives the bounds that the interval misses.
            let proved = known.clone().is_some_and(|(least, most)| {
                [(least, Written::GreaterEqual), (most, Written::LessEqual)]
                    .into_iter()
                    .filter_map(|(bound, side)| {
                        bound.map(|bound: Num| {
                            compare(&Sum::term(*full), side, &Sum::constant(bound))
                        })
                    })
                    .all(|bound| {
                        judge(&mut whole, *point, &bound).expect("judged").outcome
                            == Outcome::Proved
                    })
            });
            if reads_back(&read, &[*other]) && proved {
                found.missed += 1;
            } else if !past_ceiling(&read, &[*other]) {
                failed(
                    found,
                    format!("{other:?} lies in {known:?} listed and {given:?} read"),
                );
            }
        }
        for (_, before, beside, first) in &integers[..at] {
            let one = equal(*before, *one);
            let other = equal(*beside, *other);
            let full = equal(*first, *full);
            decides_alike(
                (&mut listed, &one),
                (&mut read, &other),
                (&mut whole, &full),
                *point,
                found,
            );
        }
    }
    for state in [&mut listed, &mut read, &mut unmerged, &mut whole] {
        if let Err(failure) = state.validate() {
            failed(found, format!("the state is not valid: {failure:?}"));
        }
    }
}

/// Compares what the basis decides of one relation in each state; `whole` has
/// the ceiling of the rules.
fn decides_alike(
    (listed, one): (&mut State<'_>, &Relation<ValueId>),
    (read, other): (&mut State<'_>, &Relation<ValueId>),
    (whole, full): (&mut State<'_>, &Relation<ValueId>),
    point: Point,
    found: &mut Compared,
) {
    let known = basis(listed, point, Some(one)).expect("a basis");
    let given = basis(read, point, Some(other)).expect("a basis");
    if known == given {
        return;
    }
    let mut values = Vec::new();
    let _ = other.map_keys(&mut |value: &ValueId| {
        values.push(*value);
        Linear::term(*value)
    });
    let missed = known
        && reads_back(read, &values)
        && judge(whole, point, full).expect("judged").outcome == Outcome::Proved;
    if missed {
        found.missed += 1;
    } else if !past_ceiling(read, &values) {
        failed(
            found,
            format!("the basis decides {other:?}: {known} listed and {given} read"),
        );
    }
}

/// A sequence of draws that a seed fixes.
pub(super) struct Draws(u64);

impl Draws {
    pub(super) const fn of(seed: u64) -> Self {
        Self(seed)
    }

    pub(super) fn below(&mut self, bound: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % bound
    }

    pub(super) fn one<'t>(&mut self, of: &[&'t str]) -> &'t str {
        of[usize::try_from(self.below(of.len() as u64)).expect("an index")]
    }
}

/// A generated program: two references that descend from one root by
/// choices of a field and a last field or element, and writes, branches,
/// loops, rebindings and calls through them, each followed by reads whose
/// values two goals ask about.
struct Generated {
    text: String,
    draws: Draws,
    /// The number of conditions, bindings and goals written so far.
    conditions: usize,
    bindings: usize,
}

impl Generated {
    fn program(seed: u64) -> String {
        let mut program = Self {
            text: "fn probe(root: &Top, n: u64, i: u64, j: u64, k: u64) -> result: unit writes(root) contract {\n  requires i < 4_u64;\n  requires j < 4_u64;\n} {\n".to_owned(),
            draws: Draws::of(seed),
            conditions: 0,
            bindings: 0,
        };
        for name in ["q", "r"] {
            program.reference(name);
        }
        for _ in 0..3 {
            program.step();
        }
        // The root is written whatever the steps were.
        program
            .text
            .push_str("  set root^.l.a.f = 1_u64;\n  return unit;\n}\n");
        program.text
    }

    fn condition(&mut self) -> String {
        self.conditions += 1;
        format!("n > {}_u64", self.conditions)
    }

    /// `name` formed below `above` at the step `one`, or, half of the time, at
    /// `other` on a branch.
    fn formed(&mut self, name: &str, one: &str, other: &str) {
        let _ = writeln!(self.text, "  let {name} = &{one};");
        if self.draws.below(4) != 0 {
            let condition = self.condition();
            let _ = write!(
                self.text,
                "  if {condition} {{\n    set {name} = &{other};\n  }}\n"
            );
        }
    }

    fn reference(&mut self, name: &str) {
        let (mid, cell) = (format!("{name}m"), format!("{name}c"));
        self.formed(&mid, "root^.l", "root^.r");
        self.formed(&cell, &format!("{mid}^.a"), &format!("{mid}^.b"));
        let last = [
            format!("{cell}^.f"),
            format!("{cell}^.g"),
            format!("{mid}^.run[i]"),
            format!("{mid}^.run[j]"),
            format!("{mid}^.run[1_u64]"),
        ];
        let last = last.each_ref().map(String::as_str);
        let (one, other) = (self.draws.one(&last), self.draws.one(&last));
        self.formed(name, one, other);
    }

    fn step(&mut self) {
        let through = self.draws.one(&["q", "r"]).to_owned();
        let value = self.draws.one(&["5_u64", "7_u64", "k", "i"]).to_owned();
        let place = self.draws.one(&[
            "root^.l.a.f",
            "root^.r.b.g",
            "root^.l.run[i]",
            "root^.r.run[1_u64]",
            "qc^.f",
            "rm^.a.g",
        ]);
        let place = place.to_owned();
        match self.draws.below(9) {
            0..=2 => {
                let _ = writeln!(self.text, "  set {through}^ = {value};");
            }
            3 => {
                let _ = writeln!(self.text, "  set {place} = {value};");
            }
            4 => {
                let condition = self.condition();
                let _ = write!(
                    self.text,
                    "  if {condition} {{\n    set {through}^ = {value};\n  }}\n"
                );
            }
            5 => {
                let condition = self.condition();
                let _ = write!(
                    self.text,
                    "  if {condition} {{\n    set {through}^ = 5_u64;\n  }} else {{\n    set {through}^ = {value};\n  }}\n"
                );
            }
            6 => {
                let condition = self.condition();
                let _ = write!(self.text, "  if {condition} {{\n    set q = r;\n  }}\n");
            }
            7 => {
                let step = self.bindings;
                let _ = write!(
                    self.text,
                    "  for (t{step} in 0_u64..n) {{\n    set {through}^ = t{step};\n  }}\n"
                );
            }
            _ => {
                let call = self.draws.one(&[
                    "bump(value: q)",
                    "bump(value: r)",
                    "first(cell: qc)",
                    "first(cell: rc)",
                ]);
                let _ = writeln!(self.text, "  {call};");
            }
        }
        self.read(&format!("{through}^"));
        if self.draws.below(2) == 0 {
            let other = self
                .draws
                .one(&["q^", "r^", "root^.l.a.f", "root^.l.run[i]", "rc^.f"])
                .to_owned();
            self.read(&other);
        }
    }

    fn read(&mut self, place: &str) {
        let binding = self.bindings;
        self.bindings += 1;
        let _ = write!(
            self.text,
            "  let v{binding} = {place};\n  invariant is{binding}: v{binding} == 5_u64;\n  invariant least{binding}: v{binding} >= 5_u64;\n"
        );
    }
}

/// The programs with the storage rows, a payload and an exchange, which the
/// generated ones do not have.
fn written() -> Vec<String> {
    let two_way = |parameters: &str, rest: &str, body: &str| {
        format!(
            "fn probe({parameters}, n: u64, k: u64) -> result: unit {rest} {{\n  let q = a;\n  if n > 1_u64 {{\n    set q = b;\n  }}\n{body}  return unit;\n}}\n"
        )
    };
    let windows = "a: &Slots<u64, 4>, b: &Slots<u64, 4>";
    let bounds = "writes(a), writes(b) contract {\n  requires 0_u64 < a^.len;\n  requires a^.len < 3_u64;\n  requires 0_u64 < b^.len;\n  requires b^.len < 3_u64;\n}";
    vec![
        // Both places hold the written value already, so listing, which merges
        // equal values, gives the written value itself.
        "fn probe(a: &Cell, b: &Cell, n: u64) -> result: unit writes(a), writes(b) {\n  set a^.f = 5_u64;\n  set b^.f = 5_u64;\n  let q = &a^.f;\n  if n > 1_u64 {\n    set q = &b^.f;\n  }\n  set q^ = 5_u64;\n  let x = q^;\n  invariant x: x == 5_u64;\n  return unit;\n}\n".to_owned(),
        // Both arms name one place, so the read is that place's.
        "fn probe(a: &Cell, n: u64) -> result: unit writes(a) {\n  let q = &a^.f;\n  if n > 1_u64 {\n    set q = &a^.f;\n  }\n  set q^ = 5_u64;\n  let x = q^;\n  invariant x: x == 5_u64;\n  return unit;\n}\n".to_owned(),
        // Exchanges within one root after one of the two places is written on
        // branches: first whole, then in part.
        "fn probe(root: &Trio, n: u64) -> result: unit writes(root) {\n  let q = &root^.a;\n  if n > 1_u64 {\n    set q = &root^.c;\n  }\n  if n > 2_u64 {\n    set q^ = Own(f: 3_u64);\n  }\n  if n > 3_u64 {\n    set q^ = Own(f: 4_u64);\n  }\n  if n > 4_u64 {\n    set q^ = Own(f: 6_u64);\n  }\n  swap(first: &root^.a, second: &root^.b);\n  let x = root^.a.f;\n  invariant x: x == 5_u64;\n  let y = root^.b.f;\n  invariant y: y == 4_u64;\n  if n > 5_u64 {\n    set q^.f = 7_u64;\n  }\n  if n > 6_u64 {\n    set q^.f = 8_u64;\n  }\n  if n > 7_u64 {\n    set q^.f = 9_u64;\n  }\n  swap(first: &root^.a, second: &root^.b);\n  let z = root^.a.f;\n  invariant z: z >= 3_u64;\n  let w = root^.b.f;\n  invariant w: w == 9_u64;\n  return unit;\n}\n".to_owned(),
        // Each later choice is made at a join that also joins the root's
        // contents, so the read back is found arm by arm.
        "struct Pair {\n  a: Cell;\n  b: Cell;\n}\n\nstruct Padded {\n  x: Pair;\n  y: Pair;\n  pad: u64;\n}\n\nfn probe(root: &Padded, v: Pair, n: u64) -> result: unit writes(root) {\n  let q = &root^.x;\n  if n > 1_u64 {\n    set q = &root^.y;\n  }\n  set q^ = v;\n  let r = &q^.a;\n  if n > 2_u64 {\n    set r = &q^.b;\n    set root^.pad = 1_u64;\n  }\n  let s = &r^.f;\n  if n > 3_u64 {\n    set s = &r^.g;\n    set root^.pad = 2_u64;\n  }\n  let x = s^;\n  invariant x: x == 5_u64;\n  return unit;\n}\n".to_owned(),
        two_way(windows, bounds, "  place_back(window: q, value: k);\n  let x = q^.len;\n  invariant x: x == 2_u64;\n  let y = a^.len;\n  invariant y: y >= 1_u64;\n  let z = q^[0_u64];\n  invariant z: z == k;\n"),
        two_way(windows, bounds, "  let x = take_back(window: q);\n  invariant x: x == k;\n  let y = q^.len;\n  invariant y: y == 1_u64;\n  let z = b^.len;\n  invariant z: z >= 0_u64;\n"),
        two_way(windows, bounds, "  let x = remove_at(window: q, index: 0_u64);\n  invariant x: x == k;\n  insert_at(window: q, index: 0_u64, value: k);\n  let y = q^[0_u64];\n  invariant y: y == k;\n  let z = a^[0_u64];\n  invariant z: z == k;\n"),
        two_way("a: &Slot, b: &Slot", "writes(a), writes(b)", "  match q^ {\n    Empty() => {\n    }\n    Full(value: inner) => {\n      set inner^ = k;\n      let x = inner^;\n      invariant x: x == k;\n    }\n  }\n  let y = k;\n  invariant y: y == 5_u64;\n"),
        "fn probe(a: &Box<Slots<u64>>, b: &Box<Slots<u64>>, c: &Box<Slots<u64>>, d: &Box<Slots<u64>>, n: u64) -> result: unit writes(a), writes(b), writes(c), writes(d) contract {\n  requires a^.inner.len == 5_u64;\n  requires b^.inner.len == 5_u64;\n} {\n  let q = a;\n  if n > 1_u64 {\n    set q = b;\n  }\n  let r = c;\n  if n > 2_u64 {\n    set r = d;\n  }\n  let before = q^.inner.len;\n  invariant before: before == 5_u64;\n  swap(first: q, second: r);\n  let x = r^.inner.len;\n  invariant x: x == before;\n  let y = a^.inner.len;\n  invariant y: y == 5_u64;\n  swap(first: q, second: r);\n  let z = q^.inner.len;\n  invariant z: z == before;\n  return unit;\n}\n".to_owned(),
    ]
}

/// The seeds of the generated programs compared. Together these write and
/// read in loops and in both arms of branches, rebind a reference, call
/// through one and select elements, their goals have every outcome, and
/// listing decides each within a fifth of a second.
const SEEDS: [u64; 8] = [6, 19, 23, 28, 31, 35, 40, 52];

/// A program of [`SEEDS`] that both broken variants read wrongly.
const EXPOSES: u64 = 31;

/// `source` and the goals it poses.
fn compared(source: String) -> (String, Posed) {
    let posed = posed(&source).unwrap_or_else(|why| panic!("no analysis phase: {why}\n{source}"));
    (source, posed)
}

/// At the ceiling of the rules nothing the programs form is over it: every
/// value and answer is listing's but where a value is read back. Under a
/// lower ceiling a value is over it only where listing without merging
/// reaches more values, and the others are still listing's.
#[test]
fn reads_agree_with_reading_every_place_by_itself() {
    let (mut full, mut lowered) = (Compared::default(), Compared::default());
    let written = written();
    let count = written.len();
    let programs = written.into_iter().chain(SEEDS.map(Generated::program));
    for (at, (source, posed)) in programs.map(compared).enumerate() {
        for ceiling in [ATOMS, 8, 2] {
            let found = if ceiling == ATOMS {
                &mut full
            } else {
                &mut lowered
            };
            values_compared(&posed, ceiling, Trial::default(), found);
            judgments_compared(&posed, ceiling, found);
            assert!(
                found.differences.is_empty(),
                "ceiling {ceiling}: {}\n{source}",
                found.differences.join("\n")
            );
        }
        // The goals are most of a generated program's obligations.
        if at < count {
            assert_eq!(
                answers(&posed, LISTS),
                answers(&posed, Trial::default()),
                "listed and read\n{source}"
            );
        }
    }
    eprintln!(
        "{} values read back, {} judgments miss one, {:?}",
        full.reads_back, full.missed, full.outcomes
    );
    eprintln!(
        "under lower ceilings {} values over, {} read back",
        lowered.over, lowered.reads_back
    );
    assert_eq!(full.over, 0);
    assert!(full.reads_back >= 20, "{}", full.reads_back);
    assert!(full.missed > 0, "no judgment misses a value read back");
    for outcome in ["Proved", "Refuted", "Open"] {
        assert!(full.outcomes.contains(outcome), "{:?}", full.outcomes);
    }
    assert!(
        lowered.over >= 20 && lowered.reads_back >= 20,
        "{} over, {} read back",
        lowered.over,
        lowered.reads_back
    );
}

/// The comparison finds both ways a read could be wrong: an arm left out of
/// a write that may meet the path, and a value read back past a write that
/// may have replaced it.
#[test]
fn the_comparison_finds_a_read_that_is_wrong() {
    let (_, posed) = compared(Generated::program(EXPOSES));
    for trial in [
        Trial {
            leaves_out_open: true,
            ..Trial::default()
        },
        Trial {
            crosses_open: true,
            ..Trial::default()
        },
    ] {
        let mut found = Compared::default();
        values_compared(&posed, ATOMS, trial, &mut found);
        assert!(
            found
                .differences
                .iter()
                .any(|difference| difference.contains("listed and")),
            "{trial:?} is not found: {:?}",
            found.differences
        );
    }
}
