//! [STATE-3, DER-2] what a join of structures copied by value gives where its
//! inputs name more values than a problem holds atoms.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;

use crate::ir::{IrRegionId, IrRegionKind};
use crate::semantic::kernel::derive::instances::ATOMS;
use crate::semantic::kernel::derive::{Outcome, Shortcuts, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::relation::{Atom, Relation};
use crate::semantic::kernel::state::Trial;
use crate::semantic::kernel::state::loops::Iterations;
use crate::semantic::kernel::state::values::{Node, Unread, ValueId};

use super::invariants::walk;
use super::only_value;
use super::read_values::{OVER, is_over, judged};
use super::reads::{Posed, formed_with_work};

/// How a chain of copies takes each structure from the one above it.
#[derive(Clone, Copy, Debug)]
enum Copies {
    /// One of two fields.
    Two,
    /// One of two fields of a copy of the whole.
    Whole,
    /// One of three fields, chosen by a branch in a branch.
    Three,
}

/// A function that at each of `levels` levels copies one field of the
/// structure above it, down to one integer: of its parameter's, or of a
/// structure whose parts are all alike.
fn copies(levels: usize, how: Copies, alike: bool) -> String {
    let fields: &[&str] = if matches!(how, Copies::Three) {
        &["a", "b", "c"]
    } else {
        &["a", "b"]
    };
    let mut types = String::new();
    let mut body = String::new();
    for level in 1..=levels {
        let (ty, part) = if level == 1 {
            ("u64".to_owned(), "1_u64".to_owned())
        } else {
            (format!("T{}", level - 1), format!("s{}", level - 1))
        };
        let _ = writeln!(types, "struct T{level} {{");
        for field in fields {
            let _ = writeln!(types, "  {field}: {ty};");
        }
        types.push_str("}\n\n");
        if alike {
            let parts = fields
                .iter()
                .map(|field| format!("{field}: {part}"))
                .collect::<Vec<_>>();
            let _ = writeln!(body, "  let s{level} = T{level}({});", parts.join(", "));
        }
    }
    let source = if alike {
        format!("s{levels}")
    } else {
        "s".to_owned()
    };
    let _ = writeln!(body, "  let v{levels} = {source};");
    for below in (0..levels).rev() {
        let level = below + 1;
        let mut from = format!("v{level}");
        if matches!(how, Copies::Whole) {
            let _ = writeln!(body, "  let whole{level} = v{level};");
            from = format!("whole{level}");
        }
        let _ = write!(
            body,
            "  let v{below} = {from}.a;\n  if n > {below}_u64 {{\n    set v{below} = {from}.b;\n  }}"
        );
        if matches!(how, Copies::Three) {
            let _ = write!(
                body,
                " else if k > {below}_u64 {{\n    set v{below} = {from}.c;\n  }}"
            );
        }
        body.push('\n');
    }
    format!(
        "{types}fn probe(s: T{levels}, n: u64, k: u64) -> result: unit pure {{\n{body}  let x = v0;\n  invariant same: x <= 1_u64;\n  return unit;\n}}\n"
    )
}

/// [DER-2] the work of forming a value copied in branches stops at the
/// ceiling: each level more adds the same, though it doubles the paths to the
/// value, and a goal over the value is over the ceiling.
#[test]
fn a_value_copied_in_branches_stops_at_the_ceiling() {
    for (how, levels) in [
        (Copies::Two, [8, 9, 10, 11]),
        (Copies::Whole, [8, 9, 10, 11]),
        (Copies::Three, [5, 6, 7, 8]),
    ] {
        let formed = levels.map(|levels| {
            let posed = Posed::of(&copies(levels, how, false), "probe");
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(64, Trial::default());
            let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
            eprintln!("{how:?}, {levels} levels: {work}");
            let value = only_value(&goal);
            let over = is_over(&state, value);
            (
                work,
                over && judge(&mut state, point, &goal).expect("judged").outcome == OVER,
                state.validate(),
            )
        });
        let [first, second, third, fourth] = formed.each_ref().map(|(work, _, _)| *work);
        assert!(
            fourth - third <= 2 * (second - first),
            "{how:?}: {first}, {second}, {third}, {fourth}"
        );
        for (_, over, valid) in formed {
            assert!(over, "{how:?}");
            assert_eq!(valid, Ok(()), "{how:?}");
        }
    }
}

/// [STATE-3] equal parts are one value however many paths lead to it: a
/// value copied from them is that value under any ceiling.
#[test]
fn a_value_copied_from_equal_parts_is_that_value() {
    for (how, levels) in [(Copies::Two, 4), (Copies::Whole, 4), (Copies::Three, 3)] {
        let posed = Posed::of(&copies(levels, how, true), "probe");
        for ceiling in [ATOMS, 12] {
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let (value, outcome) = judged(&posed, &mut state, "same");
            assert!(!is_over(&state, value), "{how:?} under {ceiling}");
            assert_eq!(outcome, Outcome::Proved, "{how:?} under {ceiling}");
        }
    }
}

const TYPES: &str = "struct Cell {\n  f: u64;\n  g: u64;\n}\n\nstruct Pair {\n  a: Cell;\n  b: Cell;\n}\n\nstruct Quad {\n  a: Pair;\n  b: Pair;\n}\n\nstruct Two {\n  a: Quad;\n  b: Quad;\n}\n\nenum Slot {\n  Empty();\n  Full(value: Cell);\n}\n\n";

/// A function whose body starts with `w`, a structure that is one of four
/// parts of its parameter's, and goes on as `body`.
fn function(body: &str) -> String {
    format!(
        "{TYPES}struct Whole {{\n  a: Two;\n  b: Two;\n}}\n\nfn probe(whole: Whole, all: Array<u64, 4>, n: u64, k: u64) -> result: unit pure {{\n  let half = whole.a;\n  if n > 21_u64 {{\n    set half = whole.b;\n  }}\n  let w = half.a;\n  if n > 20_u64 {{\n    set w = half.b;\n  }}\n{body}  return unit;\n}}\n"
    )
}

/// Functions with goals that hold because two reads give one value, each of
/// them a join's: what two variables assigned alike hold, and what a branch
/// that writes beside a field leaves in it. The value alone names more than
/// thirteen others, and is what `open` bounds.
fn equalities() -> Vec<(&'static str, String)> {
    let alike = "  let v = w.a.a.f;\n  let u = w.a.a.f;\n";
    let set = |from: &str| format!("    set v = {from};\n    set u = {from};\n");
    let first = format!("  if n > 1_u64 {{\n{}  }}\n", set("w.b.a.f"));
    let same = "  invariant same: v == u;\n  invariant open: v <= 5_u64;\n";
    let parts = "  let v = w.a;\n  let u = w.a;\n  if n > 1_u64 {\n    set v = w.b;\n    set u = w.b;\n  }\n";
    // A structure that is itself a join's, a field of it read before and
    // after the branches of `rest`.
    let kept = |rest: &str| {
        function(&format!(
            "  let v = w.a;\n  if n > 9_u64 {{\n    set v = w.b;\n  }}\n  let x = v.a.f;\n{rest}  let y = v.a.f;\n  invariant same: x == y;\n  invariant open: y <= 5_u64;\n"
        ))
    };
    let looped =
        "  if n > 1_u64 {\n    for (i in 0_u64..3_u64) {\n      set v.b.f = i;\n    }\n  }\n";
    let beside = "  if n > 1_u64 {\n    set v.b.f = 1_u64;\n  }\n";
    // Two structures one of which is a copy of the other, so that a part of
    // it lies one copy further from the structure both were copied from.
    let copied = "  set w.a.b.g = 1_u64;\n  let v = w.a;\n  set v.b.f = 1_u64;\n  let t = v;\n  if n > 1_u64 {\n    set v = w.b;\n    set t = w.b;\n  }\n";
    let next = |from: [&str; 2], to: [&str; 2]| {
        let ([v, t], [p, q]) = (from, to);
        format!(
            "  set {v}.a.g = 2_u64;\n  let {p} = {v};\n  set {t}.a.g = 2_u64;\n  let {q} = {t};\n  if k > 1_u64 {{\n    set {p}.a.f = 3_u64;\n    set {q}.a.f = 3_u64;\n  }}\n"
        )
    };
    let read = |v: &str, t: &str| {
        format!(
            "  let x = {v}.a.f;\n  let y = {t}.a.f;\n  invariant same: x == y;\n  invariant open: x <= 5_u64;\n"
        )
    };
    vec![
        ("assigned alike", function(&format!("{alike}{first}{same}"))),
        (
            "assigned alike in two branches",
            function(&format!(
                "{alike}{first}  if n > 2_u64 {{\n{}  }}\n{same}",
                set("w.a.b.g")
            )),
        ),
        (
            "assigned alike in the other arm",
            function(&format!(
                "{alike}  if n > 1_u64 {{\n  }} else {{\n{}  }}\n{same}",
                set("w.b.a.f")
            )),
        ),
        (
            "assigned alike in a branch of a branch",
            function(&format!(
                "{alike}  if n > 1_u64 {{\n{}  }} else if k > 1_u64 {{\n{}  }}\n{same}",
                set("w.b.a.f"),
                set("w.b.b.f")
            )),
        ),
        (
            "a field of structures assigned alike",
            function(&format!(
                "{parts}  let x = v.a.f;\n  let y = u.a.f;\n  invariant same: x == y;\n  invariant open: x <= 5_u64;\n"
            )),
        ),
        (
            "a field of a part of structures assigned alike",
            function(&format!(
                "{parts}  let one = v.a;\n  let other = u.a;\n  let x = one.f;\n  let y = other.f;\n  invariant same: x == y;\n  invariant open: x <= 5_u64;\n"
            )),
        ),
        ("a field one arm writes beside", kept(beside)),
        (
            "a field both arms write beside",
            kept(
                "  if n > 1_u64 {\n    set v.b.f = 1_u64;\n  } else {\n    set v.a.g = 2_u64;\n  }\n",
            ),
        ),
        (
            "a field two branches write beside",
            kept(&format!(
                "{beside}  if n > 2_u64 {{\n    set v.b = w.a.a;\n  }}\n"
            )),
        ),
        (
            "read around a loop in a branch that writes beside it",
            kept(looped),
        ),
        (
            "a field one copy further",
            function(&format!("{copied}{}", read("v", "t"))),
        ),
        (
            "a field one copy further, through two more joins",
            function(&format!(
                "{copied}{}{}{}",
                next(["v", "t"], ["p", "q"]),
                next(["p", "q"], ["r", "s"]),
                read("r", "s")
            )),
        ),
    ]
}

/// [STATE-3] two reads that ask each input of a join the same are one value
/// past the ceiling as within it.
#[test]
fn equal_reads_of_joins_are_equal_past_the_ceiling() {
    for (what, items) in equalities() {
        let posed = Posed::of(&items, "probe");
        for ceiling in [ATOMS, 13, 10] {
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, Trial::default());
            let (value, _) = judged(&posed, &mut state, "open");
            assert_eq!(
                is_over(&state, value),
                ceiling < ATOMS,
                "{what} under a ceiling of {ceiling}"
            );
            let (point, goal) = posed.goal(&mut state, "same");
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            assert_eq!(
                outcome,
                Outcome::Proved,
                "{what} under a ceiling of {ceiling}"
            );
            assert_eq!(
                state.validate(),
                Ok(()),
                "{what} under a ceiling of {ceiling}"
            );
        }
    }
}

/// A function given a window with some elements, which each of `arms` arms
/// makes longer by one more than the arm before, the first by none; `rest`
/// reads it after their join.
fn longer_by_arm(arms: usize, rest: &str) -> String {
    let mut body = String::new();
    for more in 0..arms {
        let start = if more == 0 { "  " } else { " else " };
        let appends = "    place_back(window: v, value: k);\n".repeat(more);
        let _ = write!(body, "{start}if n == {more}_u64 {{\n{appends}  }}");
    }
    format!(
        "fn probe(v: &Slots<u64, 16>, n: u64, k: u64) -> result: unit writes(v) contract {{\n  requires v^.len >= 1_u64;\n  requires v^.len <= 8_u64;\n}} {{\n  let before = v^.len;\n{body}\n{rest}  return unit;\n}}\n"
    )
}

/// [DER-2] a join that stops at the ceiling changes no goal's outcome: every
/// problem that opens its value is over the ceiling where every input is
/// formed.
#[test]
fn stopping_at_the_ceiling_changes_no_outcome() {
    let mut programs = equalities();
    let branch = |arm: &str| format!("  if n > 1_u64 {{\n{arm}  }}\n");
    programs.extend([
        ("copies", copies(3, Copies::Two, false)),
        ("copies of a copy", copies(3, Copies::Whole, false)),
        ("copies in three ways", copies(2, Copies::Three, false)),
        (
            "arms equal in part",
            function(&format!(
                "  let c = Cell(f: 3_u64, g: 4_u64);\n  let v = Pair(a: c, b: w.a.a);\n{}  let x = v.a.f;\n  let y = v.b.f;\n  invariant same: x == 3_u64;\n  invariant other: y == 3_u64;\n",
                branch("    set v = Pair(a: c, b: w.a.b);\n")
            )),
        ),
        (
            "a part of a part",
            function(&format!(
                "  let v = w.a;\n{}  let part = v.b;\n  let x = part.g;\n  let y = v.b.g;\n  invariant same: x <= 5_u64;\n  invariant other: x == y;\n",
                branch("    set v = w.b;\n")
            )),
        ),
        (
            "a variant",
            function(&format!(
                "  let v = Slot::Empty();\n{}  match v {{\n    Empty() => {{\n    }}\n    Full(value: filled) => {{\n      let x = filled.f;\n      invariant same: x == 5_u64;\n    }}\n  }}\n",
                branch("    set v = Slot::Full(value: w.a.a);\n")
            )),
        ),
        (
            "a length",
            function(&format!(
                "  let v = slots_new::<u64, 4>();\n{}  let x = v.len;\n  invariant same: x <= 1_u64;\n  invariant other: x == 1_u64;\n",
                branch("    place_back(window: &v, value: k);\n")
            )),
        ),
        (
            "an element another write never meets",
            function(&format!(
                "  let v = all;\n{}  let x = v[1_u64];\n  let y = all[1_u64];\n  invariant same: x == y;\n  let z = v[0_u64];\n  invariant other: z == k;\n",
                branch("    set v[0_u64] = k;\n")
            )),
        ),
    ]);
    programs.extend([
        (
            "lengths counted from a window's",
            longer_by_arm(4, "  let x = v^.len;\n  invariant same: x >= before;\n  invariant other: x <= 11_u64;\n"),
        ),
        (
            "an element taken from the back",
            longer_by_arm(3, "  let x = take_back(window: v);\n  let y = v^.len;\n  invariant same: x == k;\n  invariant other: y <= 9_u64;\n"),
        ),
    ]);
    for (what, items) in programs {
        let posed = Posed::of(&items, "probe");
        let outcomes = |ceiling, forms_all| {
            let trial = Trial {
                forms_all,
                ..Trial::default()
            };
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, trial);
            let outcomes = posed.goals.iter().map(|(name, _, _)| {
                let (point, goal) = posed.goal(&mut state, name);
                (
                    name,
                    judge(&mut state, point, &goal).expect("judged").outcome,
                )
            });
            outcomes.collect::<Vec<_>>()
        };
        // Every ceiling up to one above the lowest at which no goal is over.
        let mut left = 2_u8;
        for ceiling in (1..=200).chain([ATOMS]) {
            if left == 0 && ceiling < ATOMS {
                continue;
            }
            let formed = outcomes(ceiling, true);
            assert_eq!(
                outcomes(ceiling, false),
                formed,
                "{what} under a ceiling of {ceiling}"
            );
            if formed.iter().all(|(_, outcome)| *outcome != OVER) {
                left = left.saturating_sub(1);
            }
        }
        assert_eq!(left, 0, "{what} is over a ceiling of 200");
    }
}

/// [DER-2] a sum is its terms and is no atom itself, so sums over one value
/// name that value alone, however many they are.
#[test]
fn sums_name_their_terms() {
    let posed = Posed::of(
        "fn probe(n: u64, k: u64) -> result: unit pure {\n  invariant same: n <= k;\n  return unit;\n}\n",
        "probe",
    );
    let mut state = posed
        .kept
        .state()
        .expect("the state forms")
        .tried(1, Trial::default());
    let (_, goal) = posed.goal(&mut state, "same");
    let Relation::Atom(Atom::Compare(atom)) = &goal else {
        panic!("one comparison: {goal:?}")
    };
    let [(n, _), (k, _)] = atom.terms() else {
        panic!("two values: {goal:?}")
    };
    let mut past = |value: ValueId, terms: &[ValueId]| {
        let terms = terms
            .iter()
            .map(|term| (*term, Num::ONE))
            .collect::<Vec<_>>();
        let mut values = vec![value];
        for by in 1..=8 {
            let sum = state.sum(&terms, &Num::from(by)).expect("the sum forms");
            values.push(sum);
            values.push(
                state
                    .in_iteration(1, sum)
                    .expect("the iteration's sum forms"),
            );
        }
        state.name_too_many(&values)
    };
    assert!(!past(*n, &[*n]));
    assert!(past(*n, &[*k]));
    assert!(past(*n, &[*n, *k]));
}

/// The structure `R3` of eight arrays, two at each of three levels.
fn rows() -> String {
    let mut types = String::new();
    let mut below = "Array<u64, 4>".to_owned();
    for level in 1..=3 {
        let _ = write!(
            types,
            "struct R{level} {{\n  a: {below};\n  b: {below};\n}}\n\n"
        );
        below = format!("R{level}");
    }
    types
}

/// Statements that make `v0` one of the arrays of `whole`, an `R3`.
fn chosen_row() -> String {
    let mut steps = "  let v3 = whole;\n".to_owned();
    for level in (0..3).rev() {
        let above = level + 1;
        let _ = write!(
            steps,
            "  let v{level} = v{above}.a;\n  if n > {level}_u64 {{\n    set v{level} = v{above}.b;\n  }}\n"
        );
    }
    steps
}

/// Two programs whose goal holds because what two reads of a join give is one
/// value, though the reads ask its inputs in two ways: a field of a structure
/// copied whole and the same field copied alone, each chosen between two
/// parts of a joined structure, and an element read through a slice and in
/// the slice's base [REF-4].
fn asked_in_two_ways() -> [(&'static str, String); 2] {
    let copied = "  let s = w.a;\n  let t = w.a.b.f;\n  if n > 1_u64 {\n    set s = w.b;\n    set t = w.b.b.f;\n  }\n  let x = s.b.f;\n  invariant same: x == t;\n";
    let (types, steps) = (rows(), chosen_row());
    let sliced = format!(
        "{types}fn probe(whole: R3, n: u64, k: u64) -> result: unit pure {{\n{steps}  if k < 4_u64 {{\n    let r = &v0[k..4_u64];\n    let x = r^[0_u64];\n    let y = v0[k];\n    invariant same: x == y;\n  }}\n  return unit;\n}}\n"
    );
    [
        ("a part copied alone and in a whole", function(copied)),
        ("an element read through a slice", sliced),
    ]
}

/// The one difference stopping makes: reads that ask a join's inputs in two
/// ways are one value within the ceiling, and where every input is formed;
/// past the ceiling they are two, each over it.
#[test]
fn reads_that_ask_in_two_ways_are_two_values_past_the_ceiling() {
    for (what, items) in asked_in_two_ways() {
        let posed = Posed::of(&items, "probe");
        for (ceiling, forms_all, expected) in [
            (ATOMS, false, Outcome::Proved),
            (ATOMS, true, Outcome::Proved),
            (10, true, Outcome::Proved),
            (10, false, OVER),
        ] {
            let trial = Trial {
                forms_all,
                ..Trial::default()
            };
            let mut state = posed
                .kept
                .state()
                .expect("the state forms")
                .tried(ceiling, trial);
            let (point, goal) = posed.goal(&mut state, "same");
            let outcome = judge(&mut state, point, &goal).expect("judged").outcome;
            assert_eq!(
                outcome, expected,
                "{what} under a ceiling of {ceiling}, every input formed: {forms_all}"
            );
        }
    }
}

/// [REL-4, DER-2] what a range clause reads at its subscript of a value past
/// the ceiling is another value at each subscript, which a problem holds only
/// where it names an element. So a goal that names none opens nothing of it,
/// and is judged by its own cases.
#[test]
fn a_clause_over_elements_past_the_ceiling_leaves_other_goals_alone() {
    let duplicate = "fn duplicate(from: &Array<u64, 4>, out: &Array<u64, 4>) -> result: unit reads(from), writes(out) contract {\n  ensures forall same(k in 0_u64..4_u64): out^[k] == from^[k];\n} {\n  for (\n    k in 0_u64..4_u64,\n    invariant forall done(q in 0_u64..k): out^[q] == from^[q]\n  ) {\n    set out^[k] = from^[k];\n  }\n  return unit;\n}\n";
    let items = format!(
        "{}{duplicate}\nfn probe(whole: R3, out: &Array<u64, 4>, n: u64) -> result: unit writes(out) {{\n  let few = 3_u64;\n  if n > 7_u64 {{\n    set few = 5_u64;\n  }}\n{}  duplicate(from: &v0, out: out);\n  if n > 7_u64 {{\n    let z = few;\n    invariant other: z == 5_u64;\n  }}\n  let x = out^[1_u64];\n  let y = v0[1_u64];\n  invariant element: x == y;\n  return unit;\n}}\n",
        rows(),
        chosen_row()
    );
    let posed = Posed::of(&items, "probe");
    let outcome = |ceiling, name| {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        walk(&posed.kept, &mut state, Shortcuts::On);
        let (point, goal) = posed.goal(&mut state, name);
        judge(&mut state, point, &goal).expect("judged").outcome
    };
    assert_eq!(outcome(ATOMS, "element"), Outcome::Proved);
    for ceiling in [ATOMS, 12, 8] {
        assert_eq!(
            outcome(ceiling, "other"),
            Outcome::Proved,
            "under a ceiling of {ceiling}"
        );
        assert_eq!(
            outcome(ceiling, "element") == OVER,
            ceiling < ATOMS,
            "under a ceiling of {ceiling}"
        );
    }
}

/// [PAR-2] a value past the ceiling differs between two iterations where a
/// join of the loop selects it or it is formed of a value the loop defines,
/// and not where it was formed before the loop, wherever it is read.
#[test]
fn a_value_past_the_ceiling_varies_where_the_loop_forms_it() {
    let read = |indent: &str, from: &str, name: &str| {
        let lines = format!(
            "  let whole_{name} = {from};\n  let {name} = whole_{name}.b.g;\n  invariant {name}: {name} <= 5_u64;\n  let {name}_part = {from}.a.f;\n  invariant {name}_part: {name}_part <= 5_u64;\n"
        );
        lines.replace("  ", indent)
    };
    let items = function(&format!(
        "  let v = Pair(a: w.a.a, b: w.a.b);\n  if n > 1_u64 {{\n    set v = Pair(a: w.b.a, b: w.b.b);\n  }}\n  let last = w.a;\n{}  for (i in 0_u64..3_u64) {{\n{}    let u = Pair(a: w.a.a, b: w.a.b);\n    if i > 1_u64 {{\n      set u = Pair(a: w.b.a, b: w.b.b);\n    }}\n{}    set last = u;\n  }}\n  if n > 2_u64 {{\n    set last = w.b;\n  }}\n{}",
        read("  ", "v", "before"),
        read("    ", "v", "within"),
        read("    ", "u", "inside"),
        read("  ", "last", "after"),
    ));
    let posed = Posed::of(&items, "probe");
    let region = (posed.kept.form.analysis.regions.iter())
        .position(|region| matches!(region.kind, IrRegionKind::CountedLoop(_)))
        .and_then(IrRegionId::from_index)
        .expect("a counted loop");
    // How often a value of each group was a part of a formed one, and a join.
    // A structure built in place is one value whatever its fields name, so
    // its part may be past the ceiling where it is not.
    let mut kinds = BTreeMap::<_, [usize; 2]>::new();
    for ceiling in 1..=24 {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        let Iterations::Counted(counted) = state.counted_loop(region).expect("the loop forms")
        else {
            panic!("the loop has a backedge");
        };
        for (name, _, _) in &posed.goals {
            let (_, goal) = posed.goal(&mut state, name);
            let value = only_value(&goal);
            let group = name.trim_end_matches("_part");
            let kind = match state.node(value) {
                Node::OverCeiling(Unread::Below { value, .. })
                    if !matches!(state.node(*value), Node::OverCeiling(Unread::Joined { .. })) =>
                {
                    0
                }
                Node::OverCeiling(Unread::Below { .. } | Unread::Joined { .. }) => 1,
                _ => continue,
            };
            kinds.entry(group).or_default()[kind] += 1;
            let varies = state.varies_in_loop(counted.header, value, &mut HashMap::new());
            assert_eq!(
                varies,
                matches!(group, "inside" | "after"),
                "{name} under a ceiling of {ceiling}"
            );
            if group != "after" {
                assert_eq!(
                    state.varies(&counted, value, &mut HashMap::new()),
                    varies,
                    "{name} under a ceiling of {ceiling}"
                );
            }
        }
    }
    assert_eq!(kinds.len(), 4, "{kinds:?}");
    for group in ["before", "within", "inside"] {
        assert!(
            kinds[group].iter().all(|met| *met > 0),
            "{group}: {kinds:?}"
        );
    }
    assert!(kinds["after"][1] > 0, "{kinds:?}");
}
