//! [DER-1, STATE-2, OP-7, OP-16] what the checker answers a call that requires a computed `Bool` to
//! be True. The expected truth is the program's meaning: over every arrival at the call the
//! argument is always True, never True, or neither, and a call no arrival reaches is proved
//! [STATE-1]. The fixtures ask through the call's own record, so each reads alike on any
//! implementation of the checker.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::derivation::One;
use super::super::obligations::{self, RecordKind};
use super::with_sources_of;

const NEED: &str = "fn need(flag: Bool) -> result: unit pure contract {\n  requires flag is True;\n} {\n  return unit;\n}\n\n";

/// The truth the checker derives for each call of `need` in `probe` of `items`, in source order;
/// `None` where it derives neither.
fn derived(items: &str) -> Vec<Option<bool>> {
    let mut found = Vec::new();
    with_sources_of(
        &format!("{NEED}{items}"),
        "probe",
        &mut One::new(Shortcuts::On),
        |kept, _, sources| {
            let function = &kept.function;
            let mut calls = function
                .obligations
                .iter()
                .zip(&sources.answers)
                .filter(|(record, _)| {
                    obligations::kind(function, record) == RecordKind::CallRequirement
                })
                .collect::<Vec<_>>();
            calls.sort_by_key(|(record, _)| record.site.components().to_vec());
            for (record, slot) in calls {
                let [answer] = slot.answers()[..] else {
                    panic!("{record:?} has one answer: {slot:?}");
                };
                found.push(match &answer.outcome {
                    Outcome::Proved => Some(true),
                    Outcome::Refuted => Some(false),
                    Outcome::Open { .. } => None,
                    Outcome::OverCeiling(ceiling) => panic!("over {ceiling:?}\n{items}"),
                });
            }
        },
    );
    found
}

fn truths(items: &str, expected: &[Option<bool>]) {
    assert_eq!(derived(items), expected, "{items}");
}

const T: Option<bool> = Some(true);
const F: Option<bool> = Some(false);

/// [STATE-2, STATE-1] the arm a literal never takes has no arrival, so its
/// obligations are proved.
#[test]
fn an_arm_a_truth_literal_never_takes_owes_nothing() {
    truths(
        "fn probe(c: Bool) -> result: unit pure {\n  let yes = True();\n  if yes {\n    need(flag: c);\n  } else {\n    need(flag: c);\n  }\n  let no = False();\n  if no {\n    need(flag: c);\n  } else {\n    need(flag: c);\n  }\n  return unit;\n}\n",
        &[None, T, T, None],
    );
}

/// [STATE-2, OP-7] the same of a truth row a literal operand decides.
#[test]
fn an_arm_a_decided_truth_row_never_takes_owes_nothing() {
    truths(
        "fn probe(c: Bool) -> result: unit pure {\n  let yes = True();\n  let no = False();\n  let either = bor(c, yes);\n  if either {\n    need(flag: c);\n  } else {\n    need(flag: c);\n  }\n  let both = band(c, no);\n  if both {\n    need(flag: no);\n  } else {\n    need(flag: c);\n  }\n  return unit;\n}\n",
        &[None, T, T, None],
    );
}

/// [STATE-2, STATE-1] the same of an equality decided by its operands, of a
/// `Bool` that is True on both sides of a join, and of a value and its
/// complement.
#[test]
fn an_arm_a_decided_value_never_takes_owes_nothing() {
    let arms = |define: &str, test: &str| {
        format!(
            "fn probe(c: Bool, d: Bool, x: u64, a: Slot, b: Array<u64, 3>) -> result: unit pure {{\n{define}  if {test} {{\n    need(flag: c);\n  }} else {{\n    need(flag: c);\n  }}\n  return unit;\n}}\n"
        )
    };
    for (define, expected) in [
        (
            "  let empty = Slot::Empty();\n  let full = Slot::Full(value: 3_u64);\n  let v = empty == full;\n",
            [T, None],
        ),
        ("  let twin = a;\n  let v = a == twin;\n", [None, T]),
        ("  let twin = b;\n  let v = b != twin;\n", [T, None]),
        (
            "  let v = True();\n  if d {\n    set v = True();\n  }\n",
            [None, T],
        ),
        ("  let off = bnot(d);\n  let v = band(d, off);\n", [T, None]),
        (
            "  let low = x < 9_u64;\n  let high = x >= 9_u64;\n  let v = bor(low, high);\n",
            [None, T],
        ),
    ] {
        truths(&arms(define, "v"), &expected);
    }
}

#[test]
fn a_truth_row_over_a_literal_is_what_the_literal_leaves() {
    truths(
        "fn probe(c: Bool) -> result: unit pure {\n  let yes = True();\n  let no = False();\n  let flipped = bxor(c, yes);\n  let both = band(c, no);\n  let either = bor(c, yes);\n  let on = bnot(no);\n  need(flag: both);\n  need(flag: either);\n  need(flag: on);\n  if c {\n    need(flag: flipped);\n  } else {\n    need(flag: flipped);\n  }\n  return unit;\n}\n",
        &[F, T, T, F, T],
    );
}

/// [OP-17] a domain query's truth is its domain atom's, through truth rows
/// and at a second query of the same operands; another row's is its own.
#[test]
fn a_domain_query_is_its_atom_wherever_it_is_read() {
    for (parameters, query, other) in [
        ("a: u8, b: u8", "a +defined b", "a -defined b"),
        (
            "a: u32, b: u32",
            "cvt.defined::<u32, u8>(a)",
            "cvt.defined::<u32, u8>(b)",
        ),
    ] {
        truths(
            &format!(
                "fn probe({parameters}, c: Bool) -> result: unit pure {{\n  let first = {query};\n  let outside = bnot(first);\n  let both = band(first, c);\n  if both {{\n    need(flag: first);\n    need(flag: outside);\n  }} else if c {{\n    need(flag: first);\n  }}\n  let again = {query};\n  let other = {other};\n  if again {{\n    need(flag: first);\n    need(flag: other);\n  }} else {{\n    need(flag: outside);\n    need(flag: both);\n  }}\n  return unit;\n}}\n"
            ),
            &[T, F, F, T, None, T, F],
        );
    }
}

/// [REL-2, STATE-3] a requirement over a float row, a float literal or a
/// reinterpretation reads the value the body's same application gives, and
/// one at another literal, operand or row is its own.
#[test]
fn a_float_row_in_a_requirement_is_the_bodys_application() {
    truths(
        "fn cap(v: f64) -> result: unit pure contract {\n  requires fle(v, 1.0_f64) is True;\n} {\n  return unit;\n}\n\nfn capped(bits: u64) -> result: unit pure contract {\n  define v = reinterpret::<u64, f64>(bits);\n  requires fle(v, 1.0_f64) is True;\n} {\n  return unit;\n}\n\nfn probe(x: f64, y: f64, bits: u64) -> result: unit pure {\n  let one = fle(x, 1.0_f64);\n  if one {\n    cap(v: x);\n    cap(v: y);\n  } else {\n    cap(v: x);\n  }\n  let two = fle(x, 2.0_f64);\n  if two {\n    cap(v: x);\n  }\n  let below = flt(y, 1.0_f64);\n  if below {\n    cap(v: y);\n  }\n  let read = reinterpret::<u64, f64>(bits);\n  let low = fle(read, 1.0_f64);\n  if low {\n    capped(bits: bits);\n  }\n  return unit;\n}\n",
        &[T, None, F, None, None, T],
    );
}

/// [OP-16] `==` of two `Bool`s relates their variants, on both edges.
#[test]
fn an_equality_of_truth_values_carries_one_to_the_other() {
    truths(
        "fn probe(flag: Bool, other: Bool, x: u64) -> result: unit pure {\n  let low = x < 9_u64;\n  let same = flag == low;\n  let differ = flag != other;\n  if x < 8_u64 {\n    if same {\n      need(flag: flag);\n    } else {\n      need(flag: flag);\n    }\n  }\n  if differ {\n    if flag {\n      need(flag: other);\n    } else {\n      need(flag: other);\n    }\n  } else if flag {\n    need(flag: other);\n  }\n  return unit;\n}\n",
        &[T, F, F, T, T],
    );
}

/// [OP-16] equality with a constructed variant: the payload is a part only
/// under its own variant.
#[test]
fn an_equality_with_a_constructed_variant_is_decided_by_the_tag_and_payload() {
    truths(
        "fn probe(a: Slot) -> result: unit pure {\n  let empty = Slot::Empty();\n  let full = Slot::Full(value: 3_u64);\n  let gone = a == empty;\n  let other = a != full;\n  let never = empty == full;\n  need(flag: never);\n  match a {\n    Full(value: p) => {\n      need(flag: gone);\n      if p == 3_u64 {\n        need(flag: other);\n      } else {\n        need(flag: other);\n      }\n    }\n    Empty() => {\n      need(flag: gone);\n      need(flag: other);\n    }\n  }\n  return unit;\n}\n",
        &[F, F, F, T, T, T],
    );
    truths(
        "fn probe(a: Option<u64>) -> result: unit pure {\n  let none = None<u64>();\n  let gone = a == none;\n  match a {\n    Some(value: p) => {\n      need(flag: gone);\n    }\n    None() => {\n      need(flag: gone);\n    }\n  }\n  return unit;\n}\n",
        &[F, T],
    );
}

/// [OP-16] a payload that is itself an enum and a `Bool` beside it.
#[test]
fn an_equality_of_nested_payloads_needs_every_part() {
    truths(
        "enum Deep {\n  Leaf();\n  Held(slot: Slot, on: Bool);\n}\n\nfn probe(a: Deep, b: Deep) -> result: unit pure {\n  let same = a == b;\n  match a {\n    Held(slot: s, on: o) => {\n      match b {\n        Held(slot: t, on: q) => {\n          let slots = s == t;\n          let ons = o == q;\n          if same {\n            need(flag: slots);\n            need(flag: ons);\n          } else {\n            need(flag: slots);\n            if slots {\n              need(flag: ons);\n            }\n          }\n          if slots {\n            if ons {\n              need(flag: same);\n            }\n          }\n        }\n        Leaf() => {\n          need(flag: same);\n        }\n      }\n    }\n    Leaf() => {\n    }\n  }\n  return unit;\n}\n",
        &[T, T, None, F, T, F],
    );
}

/// [OP-16] a value equals itself, whatever its type's parts, and a type
/// with no parts has one value.
#[test]
fn a_value_equals_itself() {
    for ty in ["u64", "Bool", "Inner", "Slot", "Array<u64, 3>", "unit"] {
        truths(
            &format!(
                "fn probe(a: {ty}) -> result: unit pure {{\n  let twin = a;\n  let same = a == twin;\n  let differ = a != twin;\n  need(flag: same);\n  need(flag: differ);\n  return unit;\n}}\n"
            ),
            &[T, F],
        );
    }
    truths(
        "fn probe(a: unit, b: unit) -> result: unit pure {\n  let same = a == b;\n  need(flag: same);\n  return unit;\n}\n",
        &[T],
    );
}

/// [OP-16, DER-1] an array's equality at an element whose subscript the
/// state only bounds, by read congruence.
#[test]
fn an_array_equality_reaches_an_element_at_a_bounded_subscript() {
    truths(
        "fn probe(a: Array<u64, 3>, b: Array<u64, 3>, i: u64) -> result: unit pure {\n  let same = a == b;\n  if i < 3_u64 {\n    let at = a[i] == b[i];\n    if same {\n      need(flag: at);\n    } else {\n      need(flag: at);\n    }\n    if at {\n      need(flag: same);\n    } else {\n      need(flag: same);\n    }\n  }\n  return unit;\n}\n",
        &[T, None, None, F],
    );
}

/// [STATE-3, OP-16] an equality compares the version written, element by
/// element, with the version before.
#[test]
fn an_equality_reads_the_version_a_write_made() {
    truths(
        "fn probe(a: Array<u64, 3>, v: u64) -> result: unit pure {\n  let now = a;\n  set now[1_u64] = v;\n  let same = now == a;\n  let kept = v == a[1_u64];\n  if kept {\n    need(flag: same);\n  } else {\n    need(flag: same);\n  }\n  return unit;\n}\n",
        &[T, F],
    );
}

const FILLED: &str =
    "  let empty = Slot::Empty();\n      let gone = cell^ == empty;\n      need(flag: gone);\n";

/// [STATE-3] after a payload write, by one statement or by each iteration
/// of a loop, the enum is still not the other variant, and after a write of
/// the whole it may be.
#[test]
fn a_payload_write_leaves_the_variant_an_equality_reads() {
    for (write, expected) in [
        ("set cell^.Full.value = 3_u64;", F),
        (
            "for (i in 0_u64..3_u64) {\n        match cell^ {\n          Full(..) => {\n            set cell^.Full.value = i;\n          }\n          Empty() => {\n          }\n        }\n      }",
            F,
        ),
        ("set cell^ = next;", None),
    ] {
        truths(
            &format!(
                "fn probe(cell: &Slot, next: Slot) -> result: unit writes(cell) {{\n  match cell^ {{\n    Full(..) => {{\n      {write}\n    {FILLED}    }}\n    Empty() => {{\n    }}\n  }}\n  return unit;\n}}\n"
            ),
            &[expected],
        );
    }
}

/// [STATE-2, STATE-5] a `Bool` a loop carries has the truth each test of it
/// gives, inside the loop and past its exit.
#[test]
fn a_loop_carried_truth_value_is_what_its_test_says() {
    truths(
        "fn probe(n: u64) -> result: unit pure {\n  let done = False();\n  let count = 0_u64;\n  loop {\n    need(flag: done);\n    if done {\n      need(flag: done);\n      break;\n    }\n    need(flag: done);\n    if count == n {\n      set done = True();\n    } else {\n      set count = count +wrap 1_u64;\n    }\n  }\n  need(flag: done);\n  return unit;\n}\n",
        &[None, T, F, T],
    );
}

/// [REL-1, STATE-2] a contract's variant atoms and the body's truth values
/// number a variant alike.
#[test]
fn a_contract_and_a_computed_truth_value_agree() {
    truths(
        "fn probe(flag: Bool, other: Bool) -> result: unit pure contract {\n  requires flag is True;\n  requires other is False;\n} {\n  let both = band(flag, other);\n  let one = bxor(flag, other);\n  need(flag: flag);\n  need(flag: other);\n  need(flag: both);\n  need(flag: one);\n  return unit;\n}\n",
        &[T, F, F, T],
    );
}

/// The arrivals a generated program is evaluated at: three `Bool`
/// parameters, and `x` at 0 to 5, where every constant is at most 4 and so
/// 5 stands for each greater value.
const ARRIVALS: usize = 8 * 6;

/// A generated program: `Bool` values with the truth each has at every
/// arrival.
struct Generated {
    seed: u64,
    text: String,
    values: Vec<(String, Vec<bool>)>,
    calls: Vec<Vec<bool>>,
}

impl Generated {
    fn new(seed: u64) -> Self {
        let parameter = |bit: usize| {
            (0..ARRIVALS)
                .map(|at| (at / 6) >> bit & 1 == 1)
                .collect::<Vec<_>>()
        };
        Self {
            seed: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5851_f42d_4c95_7f2d,
            text: String::new(),
            values: ["f", "g", "h"]
                .iter()
                .enumerate()
                .map(|(bit, name)| ((*name).to_owned(), parameter(bit)))
                .collect(),
            calls: Vec::new(),
        }
    }

    fn below(&mut self, bound: usize) -> usize {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        (self.seed >> 11) as usize % bound
    }

    fn value(&mut self) -> (String, Vec<bool>) {
        let at = self.below(self.values.len());
        self.values[at].clone()
    }

    /// One more `let`: a comparison, a truth row, a `Bool` equality, or,
    /// where `joins`, a value either arm of an `if` gives.
    fn define(&mut self, joins: bool) {
        let name = format!("v{}", self.values.len());
        let kind = self.below(if joins { 10 } else { 8 });
        let (written, truth) = if kind < 2 {
            let comparison = self.below(6);
            let spelling = ["<", "<=", ">", ">=", "==", "!="][comparison];
            let holds =
                |x: usize, k: usize| [x < k, x <= k, x > k, x >= k, x == k, x != k][comparison];
            let constant = 1 + self.below(4);
            (
                format!("x {spelling} {constant}_u64;"),
                (0..ARRIVALS).map(|at| holds(at % 6, constant)).collect(),
            )
        } else {
            let ((left, a), (right, b)) = (self.value(), self.value());
            let both = |row: fn(bool, bool) -> bool| {
                a.iter()
                    .zip(&b)
                    .map(|(a, b)| row(*a, *b))
                    .collect::<Vec<_>>()
            };
            match kind {
                2 => (format!("band({left}, {right});"), both(|a, b| a && b)),
                3 => (format!("bor({left}, {right});"), both(|a, b| a || b)),
                4 => (format!("bxor({left}, {right});"), both(|a, b| a != b)),
                5 => (format!("bnot({left});"), both(|a, _| !a)),
                6 => (format!("{left} == {right};"), both(|a, b| a == b)),
                7 => (format!("{left} != {right};"), both(|a, b| a != b)),
                _ => {
                    let (test, c) = self.value();
                    (
                        format!(
                            "if {test} {{\n    give {left};\n  }} else {{\n    give {right};\n  }}"
                        ),
                        (0..ARRIVALS)
                            .map(|at| if c[at] { a[at] } else { b[at] })
                            .collect(),
                    )
                }
            }
        };
        self.text.push_str(&format!("  let {name} = {written}\n"));
        self.values.push((name, truth));
    }

    /// A call of `need` and, `depth` deep, a test with a block on each edge,
    /// where the arrivals `reach` it.
    fn block(&mut self, reach: &[bool], depth: usize) {
        let indent = "  ".repeat(3 - depth);
        let (argument, truth) = self.value();
        self.text
            .push_str(&format!("{indent}need(flag: {argument});\n"));
        self.calls.push(
            truth
                .iter()
                .zip(reach)
                .filter(|(_, reach)| **reach)
                .map(|(truth, _)| *truth)
                .collect(),
        );
        if depth == 0 {
            return;
        }
        let (test, holds) = self.value();
        for (edge, opening) in [(true, format!("if {test}")), (false, "} else".to_owned())] {
            self.text.push_str(&format!("{indent}{opening} {{\n"));
            let reach = reach
                .iter()
                .zip(&holds)
                .map(|(reach, holds)| *reach && *holds == edge)
                .collect::<Vec<_>>();
            self.block(&reach, depth - 1);
        }
        self.text.push_str(&format!("{indent}}}\n"));
    }

    /// The program, and the truths its arguments take at each call.
    fn program(seed: u64, joins: bool) -> (String, Vec<Vec<bool>>) {
        let mut made = Self::new(seed);
        for _ in 0..6 {
            made.define(joins);
        }
        made.block(&[true; ARRIVALS], 2);
        let text = format!(
            "fn probe(f: Bool, g: Bool, h: Bool, x: u64) -> result: unit pure {{\n{}  return unit;\n}}\n",
            made.text
        );
        (text, made.calls)
    }
}

/// [DER-1] with no join, every truth value is split over, so the outcome is
/// exactly the one evaluating the program at every arrival gives.
#[test]
fn generated_truth_values_are_derived_exactly() {
    let (mut fixed, mut free) = (0, 0);
    for seed in 1..=60 {
        let (items, calls) = Generated::program(seed, false);
        let expected = calls
            .iter()
            .map(
                |truths| match (truths.contains(&true), truths.contains(&false)) {
                    (_, false) => T,
                    (false, true) => F,
                    (true, true) => None,
                },
            )
            .collect::<Vec<_>>();
        fixed += expected.iter().flatten().count();
        free += expected.iter().filter(|truth| truth.is_none()).count();
        truths(&items, &expected);
    }
    assert!(
        fixed > 50 && free > 50,
        "both kinds of call are generated: {fixed} fixed, {free} free"
    );
}

/// [DER-1, STATE-4] a join is probed and not split, so some truths stay
/// open; none is derived that some arrival contradicts.
#[test]
fn generated_joined_truth_values_are_never_derived_wrongly() {
    let mut derived_any = 0;
    for seed in 1..=60 {
        let (items, calls) = Generated::program(seed, true);
        let found = derived(&items);
        assert_eq!(found.len(), calls.len(), "{items}");
        for (call, (found, truths)) in found.iter().zip(&calls).enumerate() {
            if let Some(truth) = found {
                derived_any += 1;
                assert!(
                    !truths.contains(&!truth),
                    "call {call} is derived {truth} of\n{items}"
                );
            }
        }
    }
    assert!(derived_any > 50, "{derived_any} derived");
}
