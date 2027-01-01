//! [STATE-1, STATE-4] joins over places that shared a value at the fork, or
//! that take one joined value: what the joins record and carry against the
//! runs of the program, which an interpreter of the program's few statements
//! makes; and the state forms of a length beside its holder, of the first of
//! the two, and of three values.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::state::facts::Fact;
use crate::semantic::kernel::state::values::ValueId;

use super::adversarial::{carried_holds, fact_holds};
use super::invariants::walk;
use super::reads::Posed;
use super::{checked, only_value};

/// Each local invariant's outcome in the function `probe` of `items`.
fn judged(items: &str) -> BTreeMap<String, Outcome> {
    let (kept, _) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::On)
        .invariants
        .into_iter()
        .collect()
}

struct Stream(u64);

impl Stream {
    fn below(&mut self, below: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0 >> 33).expect("31 bits") % below
    }
}

/// Four parameters, which nothing writes, and then four bindings.
const NAMES: [&str; 8] = ["x", "y", "z", "n", "a", "b", "c", "e"];
const PARAMETERS: usize = 4;
type Values = [i64; NAMES.len()];

/// One statement of a branch, over places of `NAMES`.
enum Act {
    /// The place takes the other's value and an amount more.
    Set(usize, usize, i64),
    /// The place grows by the amount where it then is below the other.
    Raise(usize, i64, usize),
    /// The place falls by one where it is positive.
    Lower(usize),
}

impl Act {
    fn write(&self, fresh: &mut usize, out: &mut String) {
        *fresh += 1;
        let _ = match self {
            Self::Set(to, from, 0) => writeln!(out, "    set {} = {};", NAMES[*to], NAMES[*from]),
            Self::Set(to, from, by) => {
                writeln!(out, "    set {} = {} + {by}_u64;", NAMES[*to], NAMES[*from])
            }
            Self::Raise(of, by, limit) => writeln!(
                out,
                "    let t{fresh} = {of} + {by}_u64;\n    if t{fresh} < {} {{\n      set {of} = t{fresh};\n    }}",
                NAMES[*limit],
                of = NAMES[*of],
            ),
            Self::Lower(of) => writeln!(
                out,
                "    let t{fresh} = {of};\n    if t{fresh} > 0_u64 {{\n      set {of} = t{fresh} - 1_u64;\n    }}",
                of = NAMES[*of]
            ),
        };
    }

    fn run(&self, at: &mut Values) {
        match self {
            Self::Set(to, from, by) => at[*to] = at[*from] + by,
            Self::Raise(of, by, limit) => {
                if at[*of] + by < at[*limit] {
                    at[*of] += by;
                }
            }
            Self::Lower(of) => {
                if at[*of] > 0 {
                    at[*of] -= 1;
                }
            }
        }
    }
}

/// The sum of the left places less that of the right ones.
struct Difference {
    left: Vec<usize>,
    right: Vec<usize>,
}

impl Difference {
    fn at(&self, values: &Values) -> i64 {
        self.left.iter().map(|place| values[*place]).sum::<i64>()
            - self.right.iter().map(|place| values[*place]).sum::<i64>()
    }

    /// The comparison of the difference with `most`, from above.
    fn at_most(&self, most: i64) -> String {
        let sum = |places: &[usize], more: i64| {
            let mut terms = places
                .iter()
                .map(|place| NAMES[*place].to_owned())
                .collect::<Vec<_>>();
            if more > 0 {
                terms.push(format!("{more}_u64"));
            }
            terms.join(" + ")
        };
        format!("{} <= {}", sum(&self.left, -most), sum(&self.right, most))
    }
}

struct Program {
    requires: Vec<(Difference, i64)>,
    starts: [usize; 4],
    joins: Vec<[Vec<Act>; 2]>,
}

impl Program {
    fn random(random: &mut Stream) -> Self {
        let two = |random: &mut Stream| {
            let one = random.below(PARAMETERS);
            (one, (one + 1 + random.below(PARAMETERS - 1)) % PARAMETERS)
        };
        let mut requires = Vec::new();
        for _ in 0..2 + random.below(2) {
            let (left, right) = two(random);
            let rest = (0..PARAMETERS)
                .filter(|place| ![left, right].contains(place))
                .collect::<Vec<_>>();
            requires.push(match random.below(4) {
                0 => (
                    Difference {
                        left: vec![left],
                        right: vec![right],
                    },
                    -1,
                ),
                1 => (
                    Difference {
                        left: vec![left],
                        right: vec![right],
                    },
                    0,
                ),
                2 => (
                    Difference {
                        left: vec![left, rest[0]],
                        right: vec![right],
                    },
                    0,
                ),
                _ => (
                    Difference {
                        left: vec![left, rest[0]],
                        right: vec![right, rest[1]],
                    },
                    0,
                ),
            });
        }
        // Two values among the four bindings, so that some share one.
        let (one, other) = two(random);
        let starts = [
            one,
            [one, other][random.below(2)],
            other,
            [one, other][random.below(2)],
        ];
        let mut joins = Vec::new();
        for _ in 0..2 + random.below(2) {
            let mut arms = [Vec::new(), Vec::new()];
            if random.below(2) == 0 {
                // Two bindings become one value in both inputs.
                let first = PARAMETERS + random.below(3);
                let second = first + 1 + random.below(NAMES.len() - first - 1);
                let (one, other) = two(random);
                for (arm, value) in arms.iter_mut().zip([one, other]) {
                    arm.extend([Act::Set(first, value, 0), Act::Set(second, value, 0)]);
                }
            }
            for (arm, most) in arms.iter_mut().zip([3, 2]) {
                for _ in 0..random.below(most + 1) {
                    let of = PARAMETERS + random.below(4);
                    let other = (of + 1 + random.below(NAMES.len() - 1)) % NAMES.len();
                    let by = i64::try_from(1 + random.below(3)).expect("small");
                    arm.push(match random.below(5) {
                        0 => Act::Set(of, of, by),
                        1 => Act::Set(of, other, 0),
                        2 => Act::Lower(of),
                        _ => Act::Raise(of, by, other),
                    });
                }
            }
            joins.push(arms);
        }
        Self {
            requires,
            starts,
            joins,
        }
    }

    /// The values at the start and after each join, of the runs that some of
    /// the parameters of at most 4 and each choice of inputs give.
    fn runs(&self) -> Vec<Vec<Values>> {
        let mut out = Vec::new();
        for given in (0..5_i64.pow(4)).step_by(3) {
            let mut start = [0; NAMES.len()];
            for (place, value) in start.iter_mut().take(PARAMETERS).enumerate() {
                *value = given / 5_i64.pow(u32::try_from(place).expect("small")) % 5;
            }
            if self
                .requires
                .iter()
                .any(|(difference, most)| difference.at(&start) > *most)
            {
                continue;
            }
            for (binding, from) in self.starts.iter().enumerate() {
                start[PARAMETERS + binding] = start[*from];
            }
            for taken in 0..1_usize << self.joins.len() {
                let mut run = vec![start];
                for (join, arms) in self.joins.iter().enumerate() {
                    let mut values = run[join];
                    arms[taken >> join & 1]
                        .iter()
                        .for_each(|act| act.run(&mut values));
                    run.push(values);
                }
                out.push(run);
            }
        }
        out
    }

    /// The program, with an invariant at the start and after each join for
    /// each place, which names the value the place then has.
    fn text(&self) -> String {
        let named = |stage: usize| {
            let places = NAMES
                .iter()
                .enumerate()
                .skip(if stage == 0 { 0 } else { PARAMETERS });
            places
                .map(|(place, name)| {
                    format!("  invariant at{stage}_{place}: {name} <= 5000_u64;\n")
                })
                .collect::<String>()
        };
        let mut out = "fn probe(x: u64, y: u64, z: u64, n: u64, c0: Bool, c1: Bool, c2: Bool) -> result: unit pure contract {\n".to_owned();
        for name in &NAMES[..PARAMETERS] {
            let _ = writeln!(out, "  requires {name} <= 1000_u64;");
        }
        for (difference, most) in &self.requires {
            let _ = writeln!(out, "  requires {};", difference.at_most(*most));
        }
        out.push_str("} {\n");
        for (binding, from) in self.starts.iter().enumerate() {
            let _ = writeln!(
                out,
                "  let {} = {};",
                NAMES[PARAMETERS + binding],
                NAMES[*from]
            );
        }
        out.push_str(&named(0));
        let mut fresh = 0;
        for (join, [first, second]) in self.joins.iter().enumerate() {
            let _ = writeln!(out, "  if c{join} {{");
            second
                .iter()
                .for_each(|act| act.write(&mut fresh, &mut out));
            if !first.is_empty() {
                out.push_str("  } else {\n");
                first.iter().for_each(|act| act.write(&mut fresh, &mut out));
            }
            out.push_str("  }\n");
            out.push_str(&named(join + 1));
        }
        out.push_str("  return unit;\n}\n");
        out
    }
}

/// [STATE-1, STATE-4] in random programs whose bindings share values at the
/// fork and become one value, each bound a join records and each form it
/// carries is true of the values the places have in every run. What names a
/// value inside a branch is left out.
#[test]
fn what_joins_say_of_places_that_share_values_holds_in_every_run() {
    let mut random = Stream(0x1845);
    let (mut programs, mut met, mut bounds, mut forms) = (0, 0, 0, 0);
    let mut wrong = Vec::new();
    for _ in 0..80 {
        let program = Program::random(&mut random);
        let runs = program.runs();
        if runs.is_empty() {
            continue;
        }
        programs += 1;
        let items = program.text();
        let posed = Posed::of(&items, "probe");
        let mut state = posed.kept.state().expect("the state forms");
        walk(&posed.kept, &mut state, Shortcuts::On);
        // Each value, with the stage and the place that has it.
        let mut named = Vec::new();
        for stage in 0..=program.joins.len() {
            let first = if stage == 0 { 0 } else { PARAMETERS };
            for place in first..NAMES.len() {
                let (_, goal) = posed.goal(&mut state, &format!("at{stage}_{place}"));
                named.push((only_value(&goal), stage, place));
            }
        }
        met += usize::from(named.iter().any(|(value, stage, place)| {
            *stage > 0
                && named.iter().any(|(other, at, with)| {
                    let before = |place: usize| {
                        named
                            .iter()
                            .find(|(_, at, of)| (*at, *of) == (stage - 1, place))
                            .map(|(value, _, _)| *value)
                    };
                    other == value
                        && at == stage
                        && with != place
                        && before(*with) != before(*place)
                })
        }));
        let (end, _) = posed.goal(
            &mut state,
            &format!("at{}_{PARAMETERS}", program.joins.len()),
        );
        let recorded = state.facts(end).expect("the facts");
        let recorded = recorded
            .iter()
            .filter(|fact| matches!(fact, Fact::Bound { .. }))
            .collect::<Vec<_>>();
        let values = named.iter().map(|(value, _, _)| *value).collect::<Vec<_>>();
        let carried = state.carried_at(&values, Some(end.block));
        let mut failing = BTreeMap::new();
        for run in &runs {
            let mut has = HashMap::new();
            for (value, stage, place) in &named {
                let now = i128::from(run[*stage][*place]);
                assert_eq!(
                    *has.entry(*value).or_insert(now),
                    now,
                    "one value for {} of {run:?}:\n{items}",
                    NAMES[*place]
                );
            }
            let value = |of: ValueId| has.get(&of).copied();
            for fact in &recorded {
                if let Some(holds) = fact_holds(fact, &value) {
                    bounds += 1;
                    if !holds {
                        failing.entry(format!("{fact:?}")).or_insert(run);
                    }
                }
            }
            for form in &carried {
                if let Some(holds) = carried_holds(form, &value) {
                    forms += 1;
                    if !holds {
                        failing.entry(format!("{form:?}")).or_insert(run);
                    }
                }
            }
        }
        if !failing.is_empty() {
            wrong.push(format!("{failing:?}, the values {named:?} of\n{items}"));
        }
    }
    println!(
        "{programs} programs, {met} where different values become one, {bounds} bounds and {forms} carried forms checked"
    );
    assert!(
        wrong.is_empty(),
        "{} programs, the first:\n{}",
        wrong.len(),
        wrong[0]
    );
    assert!(
        met > 10 && bounds > 10_000 && forms > 10_000,
        "{met} met, {bounds} bounds, {forms} forms"
    );
}

/// Two joins, each of which does `moves` in one input.
fn twice(moves: &str) -> String {
    format!("  if c {{\n{moves}  }}\n  if d {{\n{moves}  }}\n")
}

fn raise(name: &str, by: u64, test: &str) -> String {
    format!(
        "    let next_{name} = {name} + {by}_u64;\n    if next_{name} {test} {{\n      set {name} = next_{name};\n    }}\n"
    )
}

fn proves(items: &str, names: &[&str]) {
    let outcomes = judged(items);
    let open = names
        .iter()
        .filter(|name| outcomes[**name] != Outcome::Proved)
        .collect::<Vec<_>>();
    assert!(open.is_empty(), "{open:?} open: {outcomes:?}\n{items}");
}

/// [STATE-4] a binding that holds a window's length and the length itself are
/// two bounded places with one x0, and the relation of that value gives a
/// form for each.
#[test]
fn a_length_and_a_binding_that_holds_it_keep_their_relations() {
    let moves = "    let was = cells^.len;\n    let grown = was + 1_u64;\n    if grown < m {\n      place_back(window: cells, value: 1_u64);\n    }\n".to_owned() + &raise("n", 2, "< m");
    let items = format!(
        "fn probe(cells: &Slots<u64, 64>, m: u64, c: Bool, d: Bool) -> result: unit writes(cells) contract {{\n  requires cells^.len < m;\n  requires m <= 20_u64;\n}} {{\n  let n = cells^.len;\n{}  let now = cells^.len;\n  invariant length: now < m;\n  invariant holder: n < m;\n  return unit;\n}}\n",
        twice(&moves)
    );
    proves(&items, &["length", "holder"]);
}

/// [STATE-4] of a length's holder and the length of a window declared after it,
/// the holder is the first: the form with the second binding `f` of `h` has
/// the holder in the place of the value both held.
#[test]
fn the_first_of_a_holder_and_a_length_is_the_one_declared_first() {
    let moves =
        "    set e = e + 1_u64;\n    set f = f + 2_u64;\n    let gone = take_back(window: &own);\n"
            .to_owned()
            + &raise("n", 3, "< f");
    let items = format!(
        "fn probe(given: Slots<u64, 64>, h: u64, c: Bool, d: Bool) -> result: unit pure contract {{\n  requires given.len >= 4_u64;\n  requires given.len < h;\n  requires h <= 20_u64;\n}} {{\n  let n = given.len;\n  let own = move given;\n  let e = h;\n  let f = h;\n{}  let now = own.len;\n  invariant holder: n < f;\n  invariant length: now < h;\n  return unit;\n}}\n",
        twice(&moves)
    );
    proves(&items, &["holder", "length"]);
}

/// [STATE-4] a comparison of three values gives each place that held one of
/// them a form with the first places of the two others.
#[test]
fn a_relation_of_three_values_keeps_a_form_for_each_place() {
    let raised = |name: &str, by: u64, with: &str| {
        format!(
            "    let next_{name} = {name} + {by}_u64;\n    let sum_{name} = next_{name} + {with};\n    if sum_{name} <= n {{\n      set {name} = next_{name};\n    }}\n"
        )
    };
    // `a` and `b` are the first places, `later` and `last` the second ones, and
    // all four move.
    let start = "  let a = x;\n  let b = y;\n  let later = x;\n  let last = y;\n";
    let contract = "  requires x + y <= n;\n  requires n <= 1000_u64;\n";
    let mut open = Vec::new();
    for (name, with, other) in [("later", "b", "last"), ("last", "a", "later")] {
        let items = format!(
            "fn probe(x: u64, y: u64, n: u64, c: Bool, d: Bool) -> result: unit pure contract {{\n{contract}}} {{\n{start}{}  invariant kept: {name} + {with} <= n;\n  return unit;\n}}\n",
            twice(&format!(
                "{}    if a > 0_u64 {{\n      set a = a - 1_u64;\n    }}\n    if b > 0_u64 {{\n      set b = b - 1_u64;\n    }}\n    set {other} = {other} + 5_u64;\n",
                raised(name, 3, with)
            ))
        );
        if judged(&items)["kept"] != Outcome::Proved {
            open.push(items);
        }
    }
    assert!(open.is_empty(), "open:\n{}", open.join("\n"));
}
