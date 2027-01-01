//! [OWN-7, PAR-1, PAR-2] random programs that write through references which
//! joins gave several places, against the verdict OWN-7's own words give: the
//! test lists the places each reference may name while it writes the program,
//! and compares them subscript by subscript, reading nothing of the compiler.

use super::{concrete, function, kind, report};

/// A subscript as the source spells it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Subscript {
    Literal(u64),
    /// A parameter nothing bounds in the state the permission reads.
    Parameter {
        level: usize,
        second: bool,
    },
    /// The loop's binder, another value in each iteration.
    Binder,
}

impl Subscript {
    fn spelled(self) -> String {
        match self {
            Self::Literal(value) => format!("{value}_u64"),
            Self::Parameter { level, second } => {
                format!("{}{level}", if second { "y" } else { "x" })
            }
            Self::Binder => "k".to_owned(),
        }
    }
}

/// A root, by its number, and the subscripts below it.
type Place = (usize, Vec<Subscript>);

/// What two places come to, from the least to the most they share.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Expected {
    Granted,
    Open,
    Refuted,
}

/// [OWN-7] two places: apart where they have different roots or some position
/// has subscripts known to differ, one place where every common position has
/// one subscript, and otherwise not known.
fn beside((left_root, left): &Place, (right_root, right): &Place) -> Expected {
    if left_root != right_root {
        return Expected::Granted;
    }
    let mut found = Expected::Refuted;
    for pair in left.iter().zip(right) {
        match pair {
            (Subscript::Literal(one), Subscript::Literal(other)) if one != other => {
                return Expected::Granted;
            }
            (Subscript::Binder, Subscript::Binder) => return Expected::Granted,
            (one, other) if one == other => {}
            _ => found = Expected::Open,
        }
    }
    found
}

/// Two references: any pair of their places may be the two the program
/// reaches.
fn references(left: &[Place], right: &[Place]) -> Expected {
    left.iter()
        .flat_map(|one| right.iter().map(move |other| beside(one, other)))
        .max()
        .expect("each reference names a place")
}

struct Random(u64);

impl Random {
    fn below(&mut self, count: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % count as u64).expect("a small number")
    }

    fn arms(&mut self) -> usize {
        [1, 1, 1, 2, 2, 3][self.below(6)]
    }

    fn subscript(&mut self, level: usize, looped: bool) -> Subscript {
        match self.below(if looped { 8 } else { 5 }) {
            0..=2 => Subscript::Literal(self.below(3) as u64),
            3 | 4 => Subscript::Parameter {
                level,
                second: self.below(2) == 1,
            },
            _ => Subscript::Binder,
        }
    }
}

const ROOTS: [&str; 2] = ["a", "b"];

/// One function, and what its two statements, or its loop's iterations, come
/// to.
struct Program {
    source: String,
    expected: Expected,
    first: String,
}

/// References `u` and `v` descend three levels of subscripts, each formed at
/// each level from one to three choices of a reference above it, and two
/// statements write: one the element `u` names, the other the element `v`
/// names, the whole row above it, or one element of that row by the callee's
/// row.
fn program(random: &mut Random, name: &str, looped: bool) -> Program {
    let mut body = String::new();
    let mut choice = 0;
    let mut above: Vec<(String, Vec<Place>)> = Vec::new();
    let mut rows = Vec::new();
    for level in 0..=3 {
        let mut formed = Vec::new();
        for letter in ["u", "v"] {
            let holder = format!("{letter}{level}");
            let mut places: Vec<Place> = Vec::new();
            for arm in 0..random.arms() {
                let named = if level == 0 {
                    let root = random.below(ROOTS.len());
                    places.push((root, Vec::new()));
                    ROOTS[root].to_owned()
                } else {
                    let (from, below) = &above[random.below(above.len())];
                    let subscript = random.subscript(level, looped);
                    places.extend(below.iter().cloned().map(|(root, mut path)| {
                        path.push(subscript);
                        (root, path)
                    }));
                    format!("&{from}^[{}]", subscript.spelled())
                };
                if arm == 0 {
                    body.push_str(&format!("  let {holder} = {named};\n"));
                } else {
                    choice += 1;
                    body.push_str(&format!(
                        "  if n > {choice}_u64 {{\n    set {holder} = {named};\n  }}\n"
                    ));
                }
            }
            formed.push((holder, places));
        }
        if level == 2 {
            rows.clone_from(&formed);
        }
        above = formed;
    }
    let (first, second) = (&above[0].1, &above[1].1);
    let first_statement = if looped {
        "set u3^ = k"
    } else {
        "set u3^ = 5_u64"
    };
    let (statement, written) = match random.below(3) {
        0 => (
            if looped {
                "set v3^ = k".to_owned()
            } else {
                "set v3^ = 6_u64".to_owned()
            },
            second.clone(),
        ),
        1 => ("fill_row(row: v2)".to_owned(), rows[1].1.clone()),
        _ => {
            let at = random.subscript(3, looped);
            let places = rows[1].1.iter().cloned().map(|(root, mut path)| {
                path.push(at);
                (root, path)
            });
            (
                format!("fill_cell(row: v2, m: {})", at.spelled()),
                places.collect(),
            )
        }
    };
    body.push_str(&format!("  {first_statement};\n  {statement};\n"));
    let expected = if looped {
        [
            references(first, first),
            references(first, &written),
            references(&written, &written),
        ]
        .into_iter()
        .max()
        .expect("three pairs")
    } else {
        references(first, &written)
    };
    let used = |root: usize| first.iter().chain(&written).any(|(at, _)| *at == root);
    let effects = (0..ROOTS.len())
        .filter(|root| used(*root))
        .map(|root| format!("writes({})", ROOTS[root]))
        .collect::<Vec<_>>()
        .join(", ");
    let parameters = (1..=3)
        .map(|level| format!(", x{level}: u64, y{level}: u64"))
        .collect::<String>();
    let bounds = (1..=3)
        .map(|level| format!("  requires x{level} < 3_u64;\n  requires y{level} < 3_u64;\n"))
        .collect::<String>();
    let body = if looped {
        let body = body
            .lines()
            .map(|line| format!("  {line}\n"))
            .collect::<String>();
        format!("  for (k in 0_u64..3_u64) {{\n{body}  }}\n")
    } else {
        body
    };
    let ty = "&Array<Array<Array<u64, 3>, 3>, 3>";
    Program {
        source: format!(
            "fn {name}(a: {ty}, b: {ty}, n: u64{parameters}) -> result: unit {effects} contract {{\n{bounds}}} {{\n{body}  return unit;\n}}\n"
        ),
        expected,
        first: first_statement.to_owned(),
    }
}

/// `each` programs of every expected verdict.
fn programs(looped: bool, each: usize) -> Vec<Program> {
    let mut random = Random(if looped { 1753 } else { 1752 });
    let mut kept: Vec<Program> = Vec::new();
    for _ in 0..20_000 {
        if kept.len() == 3 * each {
            break;
        }
        let candidate = program(&mut random, &format!("judged_{}", kept.len()), looped);
        if kept
            .iter()
            .filter(|one| one.expected == candidate.expected)
            .count()
            < each
        {
            kept.push(candidate);
        }
    }
    assert_eq!(kept.len(), 3 * each, "every verdict is reached");
    kept
}

const CALLEES: &str = "fn fill_row(row: &Array<u64, 3>) -> result: unit writes(row) {\n  set row^[0_u64] = 7_u64;\n  set row^[1_u64] = 8_u64;\n  return unit;\n}\n\nfn fill_cell(row: &Array<u64, 3>, m: u64) -> result: unit writes(row[m]) contract {\n  requires m < 3_u64;\n} {\n  set row^[m] = 9_u64;\n  return unit;\n}\n\n";

fn judges(looped: bool) {
    let programs = programs(looped, 14);
    let items = programs
        .iter()
        .map(|program| program.source.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    let functions = concrete(&format!("{CALLEES}{items}"));
    let mut wrong = Vec::new();
    for (index, program) in programs.iter().enumerate() {
        let name = format!("judged_{index}");
        let (record, permissions) = function(&functions, &name);
        let verdict = if looped {
            kind(&super::only_loop(&functions, &name).verdict)
        } else {
            let pair = permissions
                .pairs
                .iter()
                .find(|pair| record.spell(&pair.first).contains(&program.first))
                .unwrap_or_else(|| {
                    panic!("the two writes are a pair: {}", report(&functions, &name))
                });
            kind(&pair.verdict)
        };
        let expected = match program.expected {
            Expected::Granted => "granted",
            Expected::Open => "Open",
            Expected::Refuted => "Refuted",
        };
        if verdict != expected {
            wrong.push(format!(
                "{verdict}, not {expected}:\n{}{}",
                program.source,
                report(&functions, &name)
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} programs:\n{}",
        wrong.len(),
        programs.len(),
        wrong.join("\n")
    );
}

/// [OWN-7, PAR-1] two adjacent statements that write through joined
/// references overlap where no position separates some pair of their places,
/// and are refuted where some pair is one place.
#[test]
fn two_statements_through_random_joined_references_get_the_verdict_of_their_listed_places() {
    judges(false);
}

/// [OWN-7, PAR-2] so do two iterations, where the binder is another value in
/// each.
#[test]
fn two_iterations_through_random_joined_references_get_the_verdict_of_their_listed_places() {
    judges(true);
}

/// [PAR-2] storage an iteration creates is its own, so a reference that names
/// it in one arm is apart in two iterations exactly where its other arm is.
#[test]
fn a_reference_to_an_iterations_own_storage_or_to_an_outer_place_is_judged_by_the_outer_one() {
    for (at, expected) in [("k", "granted"), ("x", "Refuted")] {
        let functions = concrete(&format!(
            "fn own_or_outer(out: &Array<u64, 4>, x: u64, n: u64) -> result: unit writes(out) contract {{\n  requires x < 4_u64;\n}} {{\n  for (k in 0_u64..4_u64) {{\n    let mine = box_array_filled::<u64>(count: 4_u64, value: 0_u64);\n    let q = &mine.inner[0_u64];\n    if n > k {{\n      set q = &out^[{at}];\n    }}\n    set q^ = k;\n  }}\n  return unit;\n}}\n"
        ));
        assert_eq!(
            kind(&super::only_loop(&functions, "own_or_outer").verdict),
            expected,
            "{at}: {}",
            report(&functions, "own_or_outer")
        );
    }
}
