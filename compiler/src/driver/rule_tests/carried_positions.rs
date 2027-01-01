//! Which position owes a carried invariant, judged through whole programs [REL-3, INV-2]. Each
//! verdict expected here is read from the rule its test names, never from what the checker gave.

use super::{MAIN, judge};
use crate::CompilationFailureKind;

/// What the rules say of a program.
#[derive(Clone, Copy, Debug)]
enum Want {
    Accepted,
    /// A source rejection citing this rule.
    Rejected(&'static str),
    /// A rejection of a postcondition no exit selects [REL-5].
    NoExit,
    /// The program breaks an invariant it owes: any verdict but acceptance is
    /// sound, a stop as unsupported included.
    NotAccepted,
}

const TYPES: &str = "struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

struct Outer {
  spare: u64;
  inside: Sealed;
}

struct Zeroes {
  cells: Array<u64, 2>;
  invariant(it): forall zero(k in 0_u64..2_u64): it^.cells[k] == 0_u64;
}

fn take(it: Sealed) -> result: unit pure {
  return unit;
}

fn need(it: &Sealed) -> result: unit pure {
  return unit;
}

";

/// The generic struct of the programs that name it: the others stand
/// without it.
const PAIR: &str = "struct Pair<T> {
  first: T;
  second: T;
  invariant ordered(pair): pair.first <= pair.second;
}

";

/// Judges each program, its functions after [`TYPES`], and lists every one
/// whose verdict is not the one wanted.
fn each(programs: &[(&str, &str, Want)]) {
    let mut wrong = Vec::new();
    for (name, functions, want) in programs {
        let pair = if functions.contains("Pair<") {
            PAIR
        } else {
            ""
        };
        let verdict = judge(&format!("{TYPES}{pair}{functions}{MAIN}"));
        let right = match (&verdict, want) {
            (Ok(()), Want::Accepted) => true,
            (Err(failure), Want::Rejected(rule)) => {
                // The payload names the type's invariant over a value the
                // writer can name, and a repair follows it [REL-6, DIAG-5].
                let text = failure.to_string();
                let instance = text
                    .lines()
                    .find(|line| line.trim_start().starts_with("instance: "));
                failure.rule_id() == Some(*rule)
                    && text.contains("place: TypeInvariant")
                    && instance.is_some_and(|instance| !instance.contains(['‹', '?']))
                    && text.contains("mechanical_fix: ")
            }
            (Err(failure), Want::NoExit) => {
                (failure.kind_name(), failure.rule_id())
                    == (Some("NoSelectedNormalExit"), Some("REL-5"))
            }
            (Err(failure), Want::NotAccepted) => {
                failure.kind() == CompilationFailureKind::Unsupported
                    || failure.rule_id() == Some("REL-6")
            }
            _ => false,
        };
        if !right {
            let got = verdict
                .err()
                .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
            wrong.push(format!("{name}: wanted {want:?}, got {got}"));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        programs.len(),
        wrong.join("\n")
    );
}

/// [REL-3, INV-2] Two formations of one function, or the states of two atomic
/// statements, are different obligations, whatever their types declare first:
/// one that holds answers for none beside it.
#[test]
fn a_formation_of_one_type_answers_for_no_other_type() {
    let kept =
        |body: &str| format!("fn kept() -> result: unit pure {{\n{body}  return unit;\n}}\n");
    let shared = |body: &str| {
        format!(
            "fn kept(one: Shared<Sealed>, two: Shared<Pair<u64>>) -> result: unit pure waits {{\n{body}  return unit;\n}}\n"
        )
    };
    let broken = "  let bad = Pair<u64>(first: 5_u64, second: 3_u64);\n";
    let whole = "  let good = Sealed(value: 1_u64);\n";
    let hold = "  atomic a = &one {\n    set a^.value = 1_u64;\n  }\n";
    let spoil = "  atomic b = &two {\n    set b^.second = 3_u64;\n    set b^.first = 5_u64;\n  }\n";
    each(&[
        ("a formation alone", &kept(broken), Want::Rejected("REL-6")),
        (
            "a formation after one that holds",
            &kept(&format!("{whole}{broken}")),
            Want::Rejected("REL-6"),
        ),
        (
            "a formation before one that holds",
            &kept(&format!("{broken}{whole}")),
            Want::Rejected("REL-6"),
        ),
        (
            "the formation that holds alone",
            &kept(whole),
            Want::Accepted,
        ),
        (
            "an atomic state alone",
            &shared(spoil),
            Want::Rejected("REL-6"),
        ),
        (
            "an atomic state after one that holds",
            &shared(&format!("{hold}{spoil}")),
            Want::Rejected("REL-6"),
        ),
        (
            "the atomic state that holds alone",
            &shared(hold),
            Want::Accepted,
        ),
    ]);
}

/// [REL-3] A type's invariants are owed each on its own: one that holds
/// answers for none beside it, whichever is declared first.
#[test]
fn an_invariant_that_holds_answers_for_no_other_of_its_type() {
    let small = "  invariant small(it): it.a <= 30_u64;\n";
    let wide = "  invariant wide(it): it.a + it.b <= 40_u64;\n";
    let mixed = |invariants: [&str; 2], b: u64| {
        format!(
            "struct Mixed {{
  a: u64;
  b: u64;
{}}}

fn kept() -> result: unit pure {{
  let it = Mixed(a: 20_u64, b: {b}_u64);
  return unit;
}}
",
            invariants.concat()
        )
    };
    each(&[
        (
            "the one that holds first",
            &mixed([small, wide], 21),
            Want::Rejected("REL-6"),
        ),
        (
            "the one that holds second",
            &mixed([wide, small], 21),
            Want::Rejected("REL-6"),
        ),
        ("both hold", &mixed([small, wide], 20), Want::Accepted),
        (
            "the one that holds alone",
            &mixed([small, ""], 21),
            Want::Accepted,
        ),
    ]);
}

/// [REL-3] A range invariant the type itself declares is owed at each kind of
/// position.
#[test]
fn an_own_range_invariant_is_owed_at_each_kind_of_position() {
    let spoil = "set z^.cells[0_u64] = 1_u64;";
    each(&[
        (
            "the edge of an atomic block",
            &format!(
                "fn kept(state: Shared<Zeroes>) -> result: unit pure waits {{\n  atomic z = &state {{\n    {spoil}\n  }}\n  return unit;\n}}\n"
            ),
            Want::Rejected("REL-6"),
        ),
        (
            "an exit",
            &format!(
                "fn kept(z: &Zeroes) -> result: unit writes(z) {{\n  {spoil}\n  return unit;\n}}\n"
            ),
            Want::Rejected("REL-6"),
        ),
        (
            "a formation",
            "fn kept() -> result: unit pure {\n  let cells = array_filled::<u64, 2>(value: 1_u64);\n  let z = Zeroes(cells: cells);\n  return unit;\n}\n",
            Want::Rejected("REL-6"),
        ),
    ]);
}

/// [REL-5] condition 7: a body with no exit selects no postcondition, and an
/// unrouted type invariant is one: the type's own, a generic struct's, a range
/// clause, and one a part carries alike.
#[test]
fn a_body_with_no_exit_selects_no_carried_postcondition() {
    let turn = |signature: &str, step: &str| {
        format!("fn spin({signature} {{\n  loop {{\n{step}  }}\n}}\n")
    };
    let spin = |signature: &str| turn(signature, "");
    each(&[
        (
            "an own invariant of the result",
            &spin(") -> made: Sealed pure"),
            Want::NoExit,
        ),
        (
            "a part's of the result",
            &spin(") -> made: Outer pure"),
            Want::NoExit,
        ),
        (
            "a generic struct's of the result",
            &spin(") -> made: Pair<u64> pure"),
            Want::NoExit,
        ),
        (
            "a range invariant of the result",
            &spin(") -> made: Zeroes pure"),
            Want::NoExit,
        ),
        (
            "an own invariant of a referent",
            &turn(
                "it: &Sealed) -> result: unit writes(it.value)",
                "    set it^.value = 1_u64;\n",
            ),
            Want::NoExit,
        ),
        (
            "a part's of a referent",
            &turn(
                "it: &Outer) -> result: unit writes(it.inside.value)",
                "    set it^.inside.value = 1_u64;\n",
            ),
            Want::NoExit,
        ),
        // Neither owes a postcondition: a payload's invariant is routed, and
        // an unwritten referent is no position.
        (
            "a payload's of the result",
            &spin(") -> made: Option<Sealed> pure"),
            Want::Accepted,
        ),
        (
            "a referent it does not write",
            &spin("it: &Outer) -> result: unit pure"),
            Want::Accepted,
        ),
    ]);
}

/// [REL-3] `==` over a type that is not an integer is REL-1's value equality,
/// so an equality invariant is active at a `Bool` instance; a const parameter
/// is a value of each instance.
#[test]
fn a_generic_invariant_is_judged_at_the_values_of_its_instance() {
    let same = "struct Same<T> {
  first: T;
  second: T;
  invariant same(it): it.first == it.second;
}

fn hand(it: Same<Bool>) -> result: unit pure {
  return unit;
}

";
    let ring = "struct Cup<const n: u64> {
  used: u64;
  invariant fits(ring): ring.used <= n;
}

fn four(ring: Cup<4>) -> result: unit pure {
  return unit;
}

fn eight(ring: Cup<8>) -> result: unit pure {
  return unit;
}

";
    let rings = |small: u64, large: u64| {
        format!(
            "{ring}fn both() -> result: unit pure {{
  let small = Cup<4>(used: {small}_u64);
  let large = Cup<8>(used: {large}_u64);
  four(ring: small);
  eight(ring: large);
  return unit;
}}
"
        )
    };
    // The bound of one instance is no fact about another's.
    let narrowed = format!(
        "{ring}fn narrow(large: Cup<8>) -> result: unit pure {{
  let used = large.used;
  let small = Cup<4>(used: used);
  four(ring: small);
  return unit;
}}
"
    );
    let forwarded = format!(
        "{ring}fn full<const m: u64>() -> made: Cup<m> pure {{
  let made = Cup<m>(used: m);
  return made;
}}

fn use_full() -> result: unit pure {{
  let small = full::<4>();
  four(ring: small);
  return unit;
}}
"
    );
    let pair = |second: &str| {
        format!(
            "{same}fn both() -> result: unit pure {{
  let first = True();
  let second = {second};
  let it = Same<Bool>(first: first, second: second);
  hand(it: it);
  return unit;
}}
"
        )
    };
    // The bound of a range clause and its conclusion read the parameter too.
    let rows = |small: u64, large: u64| {
        format!(
            "struct Row<const n: u64> {{
  cells: Array<u64, n>;
  invariant(it): forall low(k in 0_u64..n): it^.cells[k] <= n;
}}

fn both() -> result: unit pure {{
  let few = array_filled::<u64, 2>(value: {small}_u64);
  let small = Row<2>(cells: few);
  let many = array_filled::<u64, 4>(value: {large}_u64);
  let large = Row<4>(cells: many);
  return unit;
}}
"
        )
    };
    // A part takes its argument from the struct that holds it.
    let shelves = |held: &str| {
        format!(
            "{ring}struct Shelf<const m: u64> {{
  cup: Cup<m>;
}}

fn hand(shelf: Shelf<4>) -> result: unit pure {{
  return unit;
}}

fn both(small: Shelf<4>, large: Shelf<8>) -> result: unit pure {{
  let used = {held}.cup.used;
  set small.cup.used = used;
  hand(shelf: small);
  return unit;
}}
"
        )
    };
    each(&[
        (
            "a part of its own instance",
            &shelves("small"),
            Want::Accepted,
        ),
        (
            "a part of a larger instance",
            &shelves("large"),
            Want::Rejected("REL-6"),
        ),
        ("each row within its own bound", &rows(2, 4), Want::Accepted),
        (
            "the smaller row over its bound",
            &rows(3, 4),
            Want::Rejected("REL-6"),
        ),
        (
            "the larger row over its bound",
            &rows(2, 5),
            Want::Rejected("REL-6"),
        ),
        ("equal truth values", &pair("True()"), Want::Accepted),
        (
            "different truth values",
            &pair("False()"),
            Want::Rejected("REL-6"),
        ),
        ("each within its own bound", &rings(4, 8), Want::Accepted),
        (
            "the smaller over its bound",
            &rings(5, 8),
            Want::Rejected("REL-6"),
        ),
        (
            "the larger over its bound",
            &rings(4, 9),
            Want::Rejected("REL-6"),
        ),
        (
            "a larger instance's value in a smaller",
            &narrowed,
            Want::Rejected("REL-6"),
        ),
        (
            "a bound the function's own const gives",
            &forwarded,
            Want::Accepted,
        ),
        (
            "a template with no instance",
            "fn make<T: copy>(a: T, b: T) -> made: Pair<T> pure {
  return Pair<T>(first: a, second: b);
}
",
            Want::Rejected("REL-6"),
        ),
    ]);
}

/// [REL-6, DIAG-5] A rejection writes the instance in names the writer has: a
/// construction's operands where a value has no spelling of its own, an
/// instance's arguments, and a const parameter of the function by its name.
#[test]
fn a_formed_values_instance_is_written_over_its_operands() {
    let same = "struct Same<T> {
  first: T;
  second: T;
  invariant same(it): it.first == it.second;
}

";
    let cup = "struct Cup<const n: u64> {
  used: u64;
  invariant fits(ring): ring.used <= n;
}

";
    for (name, functions, instance) in [
        (
            "two bindings",
            format!(
                "{same}fn form() -> result: unit pure {{
  let one = True();
  let other = False();
  let it = Same<Bool>(first: one, second: other);
  return unit;
}}
"
            ),
            "one == other",
        ),
        (
            "an instance's argument",
            format!(
                "{cup}fn form(used: u64) -> result: unit pure {{
  let it = Cup<4>(used: used);
  return unit;
}}
"
            ),
            "used <= 4_u64",
        ),
        (
            "the function's own const parameter",
            format!(
                "{cup}fn form<const m: u64>(used: u64) -> made: Cup<m> pure {{
  let made = Cup<m>(used: used);
  return made;
}}
"
            ),
            "used <= m",
        ),
        (
            "the same, at an exit",
            format!(
                "{cup}fn spoil<const m: u64>(it: &Cup<m>, used: u64) -> result: unit writes(it.used) {{
  set it^.used = used;
  return unit;
}}
"
            ),
            "it^.used <= m",
        ),
    ] {
        let failure = judge(&format!("{functions}{MAIN}")).expect_err(name);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{name}: {failure}");
        assert!(failure.to_string().contains(&format!("\n  instance: {instance}\n")), "{name}: {failure}");
    }
}

/// [REL-6, DIAG-5] A run's broken element is stated of the elements between
/// the ends the call writes, and at an exit of the parameter's whole run.
#[test]
fn a_run_is_named_by_its_base_between_its_ends() {
    let look = "fn look(part: &[Sealed]) -> result: unit pure {\n  return unit;\n}\n\n";
    let pass = |ends: &str| {
        format!(
            "{look}fn pass(w: &Slots<Sealed, 4>, lo: u64) -> result: unit writes(w) contract {{
  requires lo == 1_u64;
  requires w^.len == 4_u64;
}} {{
  set w^[2_u64].value = 31_u64;
  look(part: &w^[{ends}]);
  return unit;
}}
"
        )
    };
    let leave = "fn leave(part: &[Sealed]) -> result: unit writes(part) contract {
  requires 0_u64 < part^.len;
} {
  set part^[0_u64].value = 31_u64;
  return unit;
}
";
    for (functions, site, instance) in [
        (
            pass("1_u64..3_u64"),
            "look(part: &w^[1_u64..3_u64])",
            "forall each(k in 1_u64..3_u64): w^[k].value <= 30_u64",
        ),
        (
            pass("lo..3_u64"),
            "look(part: &w^[lo..3_u64])",
            "forall each(k in lo..3_u64): w^[k].value <= 30_u64",
        ),
        // The run leaves the broken element out, so the exit is refused.
        (
            pass("0_u64..2_u64"),
            "return unit;",
            "forall each(k in 0_u64..w^.len): w^[k].value <= 30_u64",
        ),
        (
            leave.to_owned(),
            "return unit;",
            "forall each(k in 0_u64..part^.len): part^[k].value <= 30_u64",
        ),
    ] {
        let failure = judge(&format!("{TYPES}{functions}{MAIN}")).expect_err(site);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        let text = failure.to_string();
        assert!(
            text.contains(&format!("\n  instance: {instance}\n")),
            "{text}"
        );
        let repair = format!(
            "\n  mechanical_fix: change what reaches `{site}`: its operands, arguments or returned value, or the statements and requirements that fix them, so that `{instance}` holds there"
        );
        assert!(text.contains(&repair), "{text}");
    }
}

/// [CONST-2, REL-3] A constant's construction owes its type's invariant below
/// a field and an element as at the top.
#[test]
fn a_constant_owes_the_invariant_of_each_construction_it_writes() {
    each(&[
        (
            "a struct",
            "const fixed: Sealed = Sealed(value: 99_u64);\n",
            Want::NotAccepted,
        ),
        (
            "a field",
            "const fixed: Outer = Outer(spare: 0_u64, inside: Sealed(value: 99_u64));\n",
            Want::NotAccepted,
        ),
        (
            "an element",
            "const fixed: Array<Sealed, 1> =[Sealed(value: 99_u64)];\n",
            Want::NotAccepted,
        ),
        (
            "a whole element",
            "const fixed: Array<Sealed, 1> =[Sealed(value: 3_u64)];\n",
            Want::Accepted,
        ),
    ]);
}

/// [SHARE-2, STATE-2, REL-3] Only an edge that leaves the block owes the
/// state's invariants, over the content there however it was written, and the
/// guard's relation holds at the block's entry beside them.
#[test]
fn an_atomic_block_owes_its_state_where_it_is_left() {
    let poke = |ty: &str, guard: &str, block: &str| {
        format!(
            "fn poke(state: Shared<{ty}>, early: Bool) -> result: unit pure waits {{\n  atomic s = &state{guard} {{\n{block}  }}\n  return unit;\n}}\n"
        )
    };
    let inner = |after: &str| {
        poke(
            "Sealed",
            "",
            &format!(
                "    loop {{\n      set s^.value = 31_u64;\n      if early {{\n        break;\n      }}\n    }}\n{after}"
            ),
        )
    };
    let swapped = |before: &str| {
        let kept = "nocopy struct Kept {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

";
        let block = format!(
            "    let own = Kept(value: 1_u64);\n{before}    swap(first: s, second: &own);\n"
        );
        format!("{kept}{}", poke("Kept", "", &block))
    };
    let guarded = |guard: &str, step: u64| {
        poke(
            "Sealed",
            guard,
            &format!("    set s^.value = s^.value + {step}_u64;\n"),
        )
    };
    each(&[
        (
            "an inner break, repaired after",
            &inner("    set s^.value = 1_u64;\n"),
            Want::Accepted,
        ),
        (
            "an inner break, not repaired",
            &inner(""),
            Want::Rejected("REL-6"),
        ),
        (
            "a guard gives enough",
            &guarded(" when s^.value < 5_u64", 26),
            Want::Accepted,
        ),
        (
            "a guard gives too little",
            &guarded(" when s^.value < 5_u64", 27),
            Want::Rejected("REL-6"),
        ),
        (
            "the entry fact alone",
            &guarded("", 1),
            Want::Rejected("REL-6"),
        ),
        (
            "a broken value swapped in",
            &swapped("    set own.value = 31_u64;\n"),
            Want::Rejected("REL-6"),
        ),
        ("a whole value swapped in", &swapped(""), Want::Accepted),
        (
            "a write through a reference into the state",
            &poke(
                "Outer",
                "",
                "    let part = &s^.inside;\n    set part^.value = 31_u64;\n",
            ),
            Want::Rejected("REL-6"),
        ),
        (
            "a payload of the state",
            &poke(
                "Option<Sealed>",
                "",
                "    match s^ {\n      Some(value: it) => {\n        set it^.value = 31_u64;\n      }\n      None() => {\n      }\n    }\n",
            ),
            Want::Rejected("REL-6"),
        ),
        (
            "a field no invariant reads",
            &poke("Outer", "", "    set s^.spare = 99_u64;\n"),
            Want::Accepted,
        ),
        (
            "a range invariant",
            &poke("Zeroes", "", "    set s^.cells[1_u64] = 1_u64;\n"),
            Want::Rejected("REL-6"),
        ),
    ]);
}

/// [REL-3, REL-6] Calls, exits and formations that reach their value through a
/// payload, a box, a copy, a second result, a call the build supplies, a
/// starting call or a propagation's error edge.
#[test]
fn each_way_to_a_position_owes_the_value_there() {
    let payload = |after: &str| {
        format!(
            "fn poke(it: &Option<Sealed>) -> result: unit writes(it) {{
  match it^ {{
    Some(value: part) => {{
      set part^.value = 31_u64;
{after}    }}
    None() => {{
    }}
  }}
  return unit;
}}
"
        )
    };
    let boxed = |value: u64| {
        format!(
            "fn poke(it: &Box<Sealed>) -> result: unit writes(it) {{\n  set it^.inner.value = {value}_u64;\n  return unit;\n}}\n"
        )
    };
    let copied = |given: &str| {
        format!(
            "fn poke() -> result: unit pure {{
  let first = Sealed(value: 1_u64);
  set first.value = 31_u64;
  let second = first;
  set first.value = 1_u64;
  take(it: {given});
  return unit;
}}
"
        )
    };
    let results = |value: u64| {
        format!(
            "fn two() -> (one: Sealed, other: Sealed) pure {{
  let one = Sealed(value: 1_u64);
  let other = Sealed(value: 1_u64);
  set other.value = {value}_u64;
  return one, other;
}}
"
        )
    };
    let started = |value: u64| {
        format!(
            "fn slow(it: Sealed) -> result: Sealed pure waits {{
  return it;
}}

fn poke() -> result: unit pure waits {{
  let it = Sealed(value: 1_u64);
  set it.value = {value}_u64;
  let back = spawn slow(it: it);
  take(it: back);
  return unit;
}}
"
        )
    };
    let propagated = |before: u64| {
        format!(
            "fn poke(it: &Sealed, outcome: Result<u8, unit>) -> result: Result<u8, unit> writes(it) {{
  set it^.value = {before}_u64;
  let inner = propagate outcome;
  set it^.value = 1_u64;
  return Ok<u8, unit>(value: inner);
}}
"
        )
    };
    let nested = |value: u64, limit: u64| {
        format!(
            "struct Within {{
  part: Sealed;
  limit: u64;
  invariant below(it): it.part.value <= it.limit;
}}

fn make() -> made: Within pure {{
  let part = Sealed(value: {value}_u64);
  let made = Within(part: part, limit: {limit}_u64);
  return made;
}}
"
        )
    };
    let cleared = |repair: &str| {
        format!(
            "struct Buffer {{
  items: Slots<u64, 4>;
  used: u64;
  invariant fits(it): it.used <= it.items.len;
}}

fn poke(it: &Buffer) -> result: unit writes(it) {{
  clear(window: &it^.items);
{repair}  return unit;
}}
"
        )
    };
    let formal = |value: u64| {
        format!(
            "fn apply<fn op(it: Sealed) -> result: unit pure>() -> result: unit pure {{
  let it = Sealed(value: 1_u64);
  set it.value = {value}_u64;
  op(it: it);
  return unit;
}}

fn use_it() -> result: unit pure {{
  apply::<fn take>();
  return unit;
}}
"
        )
    };
    // Neither checker judges a part's invariant at a call of a formal.
    let part_to_formal = "fn hand(it: Outer) -> result: unit pure {
  return unit;
}

fn apply<fn op(it: Outer) -> result: unit pure>(it: Outer) -> result: unit pure {
  set it.inside.value = 31_u64;
  op(it: it);
  return unit;
}

fn use_it(it: Outer) -> result: unit pure {
  apply::<fn hand>(it: it);
  return unit;
}
";
    let looped = |last: u64| {
        format!(
            "fn poke(it: &Sealed, stop: Bool) -> result: unit writes(it) {{
  loop {{
    set it^.value = {last}_u64;
    if stop {{
      return unit;
    }}
    set it^.value = 31_u64;
  }}
}}
"
        )
    };
    each(&[
        ("a payload broken", &payload(""), Want::Rejected("REL-6")),
        (
            "a payload repaired",
            &payload("      set part^.value = 1_u64;\n"),
            Want::Accepted,
        ),
        ("a box broken", &boxed(31), Want::Rejected("REL-6")),
        ("a box whole", &boxed(30), Want::Accepted),
        (
            "the copy taken while broken",
            &copied("second"),
            Want::Rejected("REL-6"),
        ),
        (
            "the source repaired after the copy",
            &copied("first"),
            Want::Accepted,
        ),
        (
            "the second result broken",
            &results(31),
            Want::Rejected("REL-6"),
        ),
        ("the second result whole", &results(30), Want::Accepted),
        (
            "a starting call of a broken value",
            &started(31),
            Want::Rejected("REL-6"),
        ),
        ("a starting call's result", &started(30), Want::Accepted),
        (
            "a propagation of a broken referent",
            &propagated(31),
            Want::Rejected("REL-6"),
        ),
        (
            "a propagation of a whole referent",
            &propagated(30),
            Want::Accepted,
        ),
        (
            "nested formations, both whole",
            &nested(30, 30),
            Want::Accepted,
        ),
        (
            "nested formations, the inner broken",
            &nested(31, 40),
            Want::Rejected("REL-6"),
        ),
        (
            "nested formations, the outer broken",
            &nested(3, 2),
            Want::Rejected("REL-6"),
        ),
        (
            "a measure a supplied call changes",
            &cleared(""),
            Want::Rejected("REL-6"),
        ),
        (
            "a measure repaired",
            &cleared("  set it^.used = 0_u64;\n"),
            Want::Accepted,
        ),
        (
            "a function formal of a broken value",
            &formal(31),
            Want::NotAccepted,
        ),
        (
            "a function formal of a whole value",
            &formal(30),
            Want::Accepted,
        ),
        (
            "a function formal of a broken part",
            part_to_formal,
            Want::NotAccepted,
        ),
        (
            "a loop's exit where the value is whole",
            &looped(30),
            Want::Accepted,
        ),
        (
            "a loop's exit where it is broken",
            &looped(32),
            Want::Rejected("REL-6"),
        ),
        (
            "a second call after a broken argument's repair",
            "fn poke(it: &Sealed) -> result: unit writes(it) {
  set it^.value = 31_u64;
  set it^.value = 2_u64;
  need(it: it);
  set it^.value = 31_u64;
  need(it: it);
  set it^.value = 2_u64;
  return unit;
}
",
            Want::Rejected("REL-6"),
        ),
    ]);
}
