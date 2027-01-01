//! [EFF-5, REF-2, OWN-7] the checker's answers about random places held to the rule read by brute
//! force: every assignment of small numbers to a program's indices that its requirements admit is
//! tried, and two places are apart where at one position, past none but index steps and identical
//! ranges, the two steps select different storage in every assignment.
//!
//! The indices are related by order alone and each array is far longer than
//! there are indices, so the small numbers show every order they can have.

use std::fmt::Write;

use super::place_questions::answers;

/// How many index parameters a program has, and how many numbers are tried
/// for each.
const INDICES: usize = 5;
const NUMBERS: usize = 6;

struct Random(u64);

impl Random {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % count as u64).expect("a small number")
    }
}

/// One step below `rows^`, its offsets the numbers of index parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    Index(usize),
    Range(usize, usize),
    Cells,
    Value,
}

/// What a place holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Held {
    Row,
    Cell,
    Value,
    Run,
}

impl Held {
    const fn name(self) -> &'static str {
        match self {
            Self::Row => "Row",
            Self::Cell => "Cell",
            Self::Value => "u64",
            Self::Run => "[Cell]",
        }
    }
}

fn place(random: &mut Random, held: Held, ranges: &[(usize, usize)]) -> Vec<Step> {
    let mut steps = vec![Step::Index(random.below(INDICES))];
    if held == Held::Row {
        return steps;
    }
    steps.push(Step::Cells);
    if held == Held::Run {
        let (start, end) = ranges[random.below(ranges.len())];
        steps.push(Step::Range(start, end));
        return steps;
    }
    steps.push(Step::Index(random.below(INDICES)));
    if held == Held::Value {
        steps.push(Step::Value);
    }
    steps
}

fn spelled(steps: &[Step]) -> String {
    let mut text = "&rows^".to_owned();
    for step in steps {
        let _ = match step {
            Step::Index(at) => write!(text, "[v{at}]"),
            Step::Range(start, end) => write!(text, "[v{start}..v{end}]"),
            Step::Cells => write!(text, ".cells"),
            Step::Value => write!(text, ".value"),
        };
    }
    text
}

/// A requirement on two indices.
#[derive(Clone, Copy, Debug)]
struct Order(usize, &'static str, usize);

impl Order {
    fn holds(self, numbers: [usize; INDICES]) -> bool {
        let (left, right) = (numbers[self.0], numbers[self.2]);
        match self.1 {
            "<" => left < right,
            "<=" => left <= right,
            _ => left != right,
        }
    }
}

/// Every assignment the requirements admit.
fn admitted(orders: &[Order]) -> Vec<[usize; INDICES]> {
    let mut found = Vec::new();
    for number in 0..NUMBERS.pow(u32::try_from(INDICES).expect("a small number")) {
        let mut rest = number;
        let numbers = std::array::from_fn(|_| {
            let digit = rest % NUMBERS;
            rest /= NUMBERS;
            digit
        });
        if orders.iter().all(|order| order.holds(numbers)) {
            found.push(numbers);
        }
    }
    found
}

/// What the rule says of two places.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Said {
    Apart,
    /// Each assignment separates them, but no one of the comparisons [OWN-7]
    /// lists for the position does in all of them.
    Either,
    Overlap,
}

fn said(left: &[Step], right: &[Step], numbers: &[[usize; INDICES]]) -> Said {
    let every = |holds: &dyn Fn(&[usize; INDICES]) -> bool| numbers.iter().all(holds);
    let one_of = |ways: &[(usize, bool, usize)]| {
        let holds = |numbers: &[usize; INDICES], (one, strict, other): (usize, bool, usize)| {
            if strict {
                numbers[one] < numbers[other]
            } else {
                numbers[one] <= numbers[other]
            }
        };
        if ways
            .iter()
            .any(|way| every(&|numbers| holds(numbers, *way)))
        {
            Said::Apart
        } else if every(&|numbers| ways.iter().any(|way| holds(numbers, *way))) {
            Said::Either
        } else {
            Said::Overlap
        }
    };
    for (left, right) in left.iter().zip(right) {
        match (*left, *right) {
            (one, other) if one == other => {}
            (Step::Index(one), Step::Index(other)) => {
                if every(&|numbers| numbers[one] != numbers[other]) {
                    return Said::Apart;
                }
            }
            (Step::Index(at), Step::Range(start, end))
            | (Step::Range(start, end), Step::Index(at)) => {
                return one_of(&[(at, true, start), (end, false, at), (end, false, start)]);
            }
            (Step::Range(start, end), Step::Range(low, high)) => {
                return one_of(&[
                    (end, false, low),
                    (high, false, start),
                    (end, false, start),
                    (high, false, low),
                ]);
            }
            _ => unreachable!("the places are of one tree"),
        }
    }
    Said::Overlap
}

const ITEMS: &str = "struct Cell {
  value: u64;
}

nocopy struct Row {
  cells: Array<Cell, 64>;
}

fn write_row(to: &Row) -> result: unit writes(to) {
  set to^.cells[0_u64] = Cell(value: 1_u64);
  return unit;
}

fn write_cell(to: &Cell) -> result: unit writes(to) {
  set to^ = Cell(value: 1_u64);
  return unit;
}

fn write_value(to: &u64) -> result: unit writes(to) {
  set to^ = 1_u64;
  return unit;
}

fn write_run(to: &[Cell]) -> result: unit writes(to) {
  if 0_u64 < to^.len {
    set to^[0_u64] = Cell(value: 1_u64);
  }
  return unit;
}
";

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Two references, each one of a few places by the flags, met by one call
/// that writes both, or with the first used after a call that writes the
/// second.
struct Program {
    source: String,
    kind: &'static str,
    said: Said,
}

fn program(random: &mut Random, reference: bool) -> Option<Program> {
    let mut orders = Vec::new();
    let mut ranges = Vec::new();
    for _ in 0..2 {
        let (start, end) = (random.below(INDICES), random.below(INDICES));
        if start != end {
            ranges.push((start, end));
            orders.push(Order(start, "<=", end));
        }
    }
    for _ in 0..4 + random.below(4) {
        let (one, other) = (random.below(INDICES), random.below(INDICES));
        if one != other {
            orders.push(Order(one, ["<", "<=", "!=", "!="][random.below(4)], other));
        }
    }
    let numbers = admitted(&orders);
    let held = [Held::Cell, Held::Run, Held::Value, Held::Row];
    let [one, other] = [
        held[random.below(4)],
        held[random.below(if reference { 1 } else { 3 })],
    ];
    if numbers.is_empty() || ranges.is_empty() {
        return None;
    }
    let mut places = |held| {
        (0..1 + random.below(5) / 3)
            .map(|_| place(random, held, &ranges))
            .collect::<Vec<_>>()
    };
    let (first, second) = (places(one), places(other));

    // [REF-2] a write of a cell ends no reference to a cell, to a run of them
    // or to a row, and ends each into it.
    let ends = !reference || one == Held::Value;
    let mut worst = Said::Apart;
    for left in &first {
        for right in &second {
            worst = match (worst, said(left, right, &numbers)) {
                (Said::Overlap, _) | (_, Said::Overlap) => Said::Overlap,
                (Said::Either, _) | (_, Said::Either) => Said::Either,
                _ => Said::Apart,
            };
        }
    }
    if !ends {
        worst = Said::Apart;
    }

    let mut source = ITEMS.to_owned();
    let _ = write!(
        source,
        "\nfn write_both(one: &{}, other: &{}) -> result: unit writes(one), writes(other) {{\n  write_{}(to: one);\n  write_{}(to: other);\n  return unit;\n}}\n",
        one.name(),
        other.name(),
        action(one),
        action(other)
    );
    source.push_str("\nfn probe(rows: &Array<Row, 64>, a1: Bool, a2: Bool, b1: Bool, b2: Bool");
    for index in 0..INDICES {
        let _ = write!(source, ", v{index}: u64");
    }
    source.push_str(") -> result: u64 writes(rows) contract {\n");
    for index in 0..INDICES {
        let _ = writeln!(source, "  requires v{index} < 64_u64;");
    }
    for Order(one, relation, other) in &orders {
        let _ = writeln!(source, "  requires v{one} {relation} v{other};");
    }
    source.push_str("} {\n");
    for (name, places) in [("a", &first), ("b", &second)] {
        for (number, place) in places.iter().enumerate() {
            let _ = if number == 0 {
                writeln!(source, "  let {name} = {};", spelled(place))
            } else {
                writeln!(
                    source,
                    "  if {name}{number} {{\n    set {name} = {};\n  }}",
                    spelled(place)
                )
            };
        }
    }
    if reference {
        source.push_str("  write_cell(to: b);\n");
        let _ = writeln!(source, "  write_{}(to: a);", action(one));
    } else {
        source.push_str("  write_both(one: a, other: b);\n");
    }
    source.push_str("  return 0_u64;\n}\n");
    source.push_str(MAIN);
    Some(Program {
        source,
        kind: if reference {
            "ReferencePreservation"
        } else {
            "CallSeparation"
        },
        said: worst,
    })
}

const fn action(held: Held) -> &'static str {
    match held {
        Held::Row => "row",
        Held::Cell => "cell",
        Held::Value => "value",
        Held::Run => "run",
    }
}

/// How many of `wanted` programs with a question were apart and were not, and those the checker
/// answers otherwise than the rule.
fn judged(random: &mut Random, reference: bool, wanted: usize) -> ([usize; 2], Vec<String>) {
    let (mut told, mut wrong) = ([0; 2], Vec::new());
    let mut tried = 0;
    while told[0] + told[1] < wanted {
        tried += 1;
        assert!(
            tried < 40 * wanted,
            "{told:?} of {wanted} programs leave a question"
        );
        let Some(program) = program(random, reference) else {
            continue;
        };
        let (answers, refusal) = answers("oracle.wf", program.source.as_bytes(), program.kind);
        // Steps that differ, or are one, whatever the indices are leave no
        // question, and the structural checker's verdict stands.
        if answers.is_empty() {
            let refused = refusal.is_some();
            if program.said != Said::Either && refused != (program.said == Said::Overlap) {
                wrong.push(format!(
                    "{:?}, and no question is left: {refusal:?}\n{}",
                    program.said, program.source
                ));
            }
            continue;
        }
        let proved = answers.iter().all(|answer| *answer == Some(true));
        told[usize::from(proved)] += 1;
        let right = match program.said {
            Said::Apart => proved,
            Said::Either => true,
            Said::Overlap => !proved && !answers.contains(&None),
        };
        if !right {
            wrong.push(format!(
                "{:?}, answered {answers:?}: {refusal:?}\n{}",
                program.said, program.source
            ));
        }
    }
    (told, wrong)
}

#[test]
fn random_places_are_apart_where_every_assignment_of_their_indices_says_so() {
    let mut random = Random(1826);
    for (reference, wanted) in [(false, 24), (true, 16)] {
        let (told, wrong) = judged(&mut random, reference, wanted);
        assert!(
            wrong.is_empty(),
            "{} programs of {told:?}:\n{}",
            wrong.len(),
            wrong.join("\n")
        );
        assert!(
            told[1] >= wanted / 5,
            "{told:?} not proved and proved is one-sided"
        );
    }
}
