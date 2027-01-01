//! What `==` between two values of one type states [REL-1]: the equality of
//! each part, an array of more than 512 parts, or of a number its instance
//! does not fix, being one part that only its two values read whole state.
//! Each accepted program stands beside one that breaks the one fact it rests
//! on.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use super::{MAIN, judge};
use crate::semantic::kernel::tallies::{Counting, Tally};

/// An array's length, with the parameter list that declares it.
const LISTED: (&str, &str) = ("", "512");
/// A listed length of few parts, where a program is about the form alone:
/// a rejection judges each part again for its payload.
const SHORT: (&str, &str) = ("", "4");
const WHOLE: [(&str, &str); 5] = [
    ("", "513"),
    ("", "2048"),
    ("", "2049"),
    ("", "4097"),
    ("<const n: u64>", "n"),
];

fn assert_programs(programs: Vec<(String, String, Expected)>) {
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// `probe` over two arrays of `length` and an index, after `items`.
fn probe((generic, length): (&str, &str), items: &str, requires: &str, body: &str) -> String {
    let contract = if requires.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n  requires {requires};\n}}")
    };
    format!(
        "{items}fn probe{generic}(a: Array<u8, {length}>, b: Array<u8, {length}>, i: u64) -> r: u64 pure{contract} {{\n{body}  return 0_u64;\n}}\n"
    )
}

/// `same`, which requires that two arrays of `length` are equal.
fn same((generic, length): (&str, &str)) -> String {
    format!(
        "fn same{generic}(a: Array<u8, {length}>, b: Array<u8, {length}>) -> r: unit pure contract {{\n  requires a == b;\n}} {{\n  return unit;\n}}\n\n"
    )
}

const ALIKE: &str = "fn alike(x: u8, y: u8) -> r: unit pure contract {
  requires x == y;
} {
  return unit;
}

";

/// `probe` with the call of `same` under each of three tests: the equality,
/// none, and the difference.
fn calls(length: (&str, &str)) -> [(String, String, Expected); 3] {
    let call = if length.0.is_empty() {
        "same(a: a, b: b)"
    } else {
        "same::<n>(a: a, b: b)"
    };
    let of = |body: &str| probe(length, &same(length), "", body);
    [
        (
            format!("{length:?} tested"),
            of(&format!("  if a == b {{\n    {call};\n  }}\n")),
            Accepted,
        ),
        (
            format!("{length:?} untested"),
            of(&format!("  {call};\n")),
            Rejected("REL-6", call),
        ),
        (
            format!("{length:?} tested to differ"),
            of(&format!("  if a != b {{\n    {call};\n  }}\n")),
            Rejected("REL-6", call),
        ),
    ]
}

/// [REL-1, REL-6] the equality a test found is what a call requires, however
/// long the array, and nothing else gives it.
#[test]
fn an_equality_of_arrays_is_proved_by_the_same_equality() {
    assert_programs(
        std::iter::once(SHORT)
            .chain(WHOLE)
            .flat_map(calls)
            .collect(),
    );
}

/// [REL-1, REL-6] the same of the longest array an equality lists.
#[test]
fn an_equality_of_the_longest_listed_arrays_is_proved_by_the_same_equality() {
    let [tested, untested, _] = calls(LISTED);
    assert_programs(vec![tested, untested]);
}

/// [DER-2, OP-17] an equality of two arrays leaves the obligations beside it
/// within the ceiling of the atoms.
#[test]
fn an_equality_of_arrays_leaves_other_obligations_alone() {
    let mut programs = Vec::new();
    for length in std::iter::once(LISTED).chain(WHOLE) {
        for (arm, before) in [
            ("equal", "  if a == b {\n"),
            ("different", "  if a != b {\n"),
        ] {
            let body = format!("{before}    let next = i + 2_u64;\n    return next;\n  }}\n");
            programs.push((
                format!("{length:?} {arm}, bounded"),
                probe(length, "", "i <= 10_u64", &body),
                Accepted,
            ));
            programs.push((
                format!("{length:?} {arm}, unbounded"),
                probe(length, "", "", &body),
                Rejected("OP-17", "i + 2_u64"),
            ));
        }
    }
    assert_programs(programs);
}

/// [REL-1] an array's equality gives its elements' where it is listed, and
/// states the two arrays read whole where it is not.
#[test]
fn an_equality_gives_the_elements_of_a_listed_array_alone() {
    let body = "  if a == b {\n    alike(x: a[3_u64], y: b[3_u64]);\n  }\n";
    let mut programs = vec![(
        "listed".to_owned(),
        probe(LISTED, ALIKE, "", body),
        Accepted,
    )];
    for length in &WHOLE[..4] {
        programs.push((
            format!("{length:?}"),
            probe(*length, ALIKE, "", body),
            Rejected("REL-6", "alike(x: a[3_u64], y: b[3_u64])"),
        ));
    }
    assert_programs(programs);
}

/// [REL-1, STATE-3] a value equals itself, two equal values are equal in
/// either order, and a write to one of them ends the equality.
#[test]
fn an_equality_of_whole_arrays_is_of_the_values_compared() {
    let mut programs = Vec::new();
    for length in WHOLE {
        let call = |a: &str, b: &str| {
            let instance = if length.0.is_empty() { "" } else { "::<n>" };
            format!("same{instance}(a: {a}, b: {b})")
        };
        let of = |body: String| probe(length, &same(length), "", &body);
        programs.extend([
            (
                format!("{length:?} one value twice"),
                of(format!("  {};\n", call("a", "a"))),
                Accepted,
            ),
            (
                format!("{length:?} the sides exchanged"),
                of(format!("  if a == b {{\n    {};\n  }}\n", call("b", "a"))),
                Accepted,
            ),
            (
                format!("{length:?} a copy"),
                of(format!(
                    "  let c = a;\n  if c == b {{\n    {};\n  }}\n",
                    call("a", "b")
                )),
                Accepted,
            ),
        ]);
        for written in ["a", "b"] {
            // The value of the other side stays as it was.
            let changed = format!(
                "  let c = {written};\n  if a == b {{\n    if i < c.len {{\n      set c[i] = 1_u8;\n    }}\n    {};\n  }}\n",
                if written == "a" {
                    call("c", "b")
                } else {
                    call("a", "c")
                }
            );
            let kept = changed.replacen("      set c[i] = 1_u8;\n", "      return 1_u64;\n", 1);
            programs.push((
                format!("{length:?} {written} written"),
                of(changed),
                Rejected("REL-6", ""),
            ));
            programs.push((
                format!("{length:?} {written} not written"),
                of(kept),
                Accepted,
            ));
        }
    }
    assert_programs(programs);
}

/// The name `same` is called by at `length`.
fn named(length: (&str, &str)) -> &'static str {
    if length.0.is_empty() {
        "same"
    } else {
        "same::<n>"
    }
}

/// [REL-1, REL-6] no equality of two arrays compared whole follows from two
/// others, and one of two listed arrays does, element by element.
#[test]
fn an_equality_of_whole_arrays_does_not_follow_from_two_others() {
    let mut programs = Vec::new();
    for (length, chained) in [
        (SHORT, true),
        (("", "4097"), false),
        (("<const n: u64>", "n"), false),
    ] {
        let (generic, size) = length;
        let call = if generic.is_empty() {
            "same(a: a, b: c)"
        } else {
            "same::<n>(a: a, b: c)"
        };
        let of = |second: &str| {
            format!(
                "{}fn probe{generic}(a: Array<u8, {size}>, b: Array<u8, {size}>, c: Array<u8, {size}>) -> r: unit pure {{\n  if a == b {{\n    if {second} {{\n      {call};\n    }}\n  }}\n  return unit;\n}}\n",
                same(length)
            )
        };
        programs.push((
            format!("{length:?} through b"),
            of("b == c"),
            if chained {
                Accepted
            } else {
                Rejected("REL-6", call)
            },
        ));
        programs.push((format!("{length:?} tested"), of("a == c"), Accepted));
    }
    assert_programs(programs);
}

/// [REL-1, STATE-4, DER-1] a joined array is the one its input passes, so what
/// is known of each input's gives the equality of the joined one, whichever
/// side each stands on, and one that is its own value again needs nothing.
#[test]
fn an_equality_of_a_joined_array_rests_on_each_input_s() {
    let mut programs = Vec::new();
    for length in [("", "4097"), ("<const n: u64>", "n")] {
        let (generic, size) = length;
        let array = format!("Array<u8, {size}>");
        for order in ["x, a, b", "a, b, x", "a, x, b"] {
            let parameters = order
                .split(", ")
                .map(|name| format!("{name}: {array}"))
                .collect::<Vec<_>>()
                .join(", ");
            let of = |second: &str, left: &str, right: &str| {
                format!(
                    "{}fn probe{generic}({parameters}, c: Bool, i: u64) -> r: unit pure {{\n  let m = a;\n  if c {{\n    set m = b;\n  }}\n  if a == x {{\n    if {second} {{\n      {}(a: {left}, b: {right});\n    }}\n  }}\n  return unit;\n}}\n",
                    same(length),
                    named(length)
                )
            };
            programs.push((
                format!("{length:?} {order}: both"),
                of("x == b", "m", "x"),
                Accepted,
            ));
            programs.push((
                format!("{length:?} {order}: both, exchanged"),
                of("b == x", "x", "m"),
                Accepted,
            ));
            programs.push((
                format!("{length:?} {order}: one"),
                of("i <= 5_u64", "m", "x"),
                Rejected("REL-6", ""),
            ));
        }
        let again = |test: &str| {
            format!(
                "{}fn probe{generic}(a: {array}, b: {array}, i: u64) -> r: unit pure {{\n  let m = a;\n  if {test} {{\n    set m = b;\n  }}\n  {}(a: m, b: a);\n  return unit;\n}}\n",
                same(length),
                named(length)
            )
        };
        programs.push((
            format!("{length:?} its own value or an equal one"),
            again("b == a"),
            Accepted,
        ));
        programs.push((
            format!("{length:?} its own value or another"),
            again("i <= 5_u64"),
            Rejected("REL-6", ""),
        ));
    }
    assert_programs(programs);
}

/// [REL-1] a struct's equality gives, and is given by, its fields' equalities,
/// whatever stands beside a field.
#[test]
fn a_struct_s_equality_is_its_fields_whatever_their_length() {
    let mut programs = Vec::new();
    for (generic, length) in [("", "4097"), ("<const n: u64>", "n")] {
        let of = |requires: &str, ty: &str, body: &str| {
            let argument = if generic.is_empty() { "" } else { "<n>" };
            let need = format!(
                "fn need{generic}(a: {ty}, b: {ty}) -> r: unit pure contract {{\n  requires {requires};\n}} {{\n  return unit;\n}}\n\n"
            );
            format!(
                "struct Mixed{generic} {{\n  tag: u64;\n  short: Array<u8, 4>;\n  long: Array<u8, {length}>;\n}}\n\n{ALIKE}{need}fn probe{generic}(a: Mixed{argument}, b: Mixed{argument}) -> r: unit pure {{\n{body}  return unit;\n}}\n"
            )
        };
        let mixed = if generic.is_empty() {
            "Mixed"
        } else {
            "Mixed<n>"
        };
        let need = if generic.is_empty() {
            "need"
        } else {
            "need::<n>"
        };
        let whole = |body: &str| format!("  if a == b {{\n    {body}\n  }}\n");
        for (field, ty) in [
            ("tag", "u64"),
            ("short", "Array<u8, 4>"),
            ("long", &*format!("Array<u8, {length}>")),
        ] {
            let call = format!("{need}(a: a.{field}, b: b.{field})");
            programs.push((
                format!("{length}: {field} of the whole"),
                of("a == b", ty, &whole(&format!("{call};"))),
                Accepted,
            ));
            programs.push((
                format!("{length}: {field} of nothing"),
                of("a == b", ty, &format!("  {call};\n")),
                Rejected("REL-6", ""),
            ));
        }
        programs.push((
            format!("{length}: an element of the short array"),
            of(
                "a == b",
                mixed,
                &whole("alike(x: a.short[2_u64], y: b.short[2_u64]);"),
            ),
            Accepted,
        ));
        let given = |tests: &[&str]| {
            tests
                .iter()
                .rev()
                .fold(format!("  {need}(a: a, b: b);\n"), |inner, field| {
                    let inner = inner
                        .lines()
                        .map(|line| format!("  {line}\n"))
                        .collect::<String>();
                    format!("  if a.{field} == b.{field} {{\n{inner}  }}\n")
                })
        };
        programs.push((
            format!("{length}: every field"),
            of("a == b", mixed, &given(&["tag", "short", "long"])),
            Accepted,
        ));
        for missing in [["short", "long"], ["tag", "long"], ["tag", "short"]] {
            programs.push((
                format!("{length}: only {missing:?}"),
                of("a == b", mixed, &given(&missing)),
                Rejected(
                    "REL-6",
                    if generic.is_empty() {
                        "need(a: a, b: b)"
                    } else {
                        "need::<n>(a: a, b: b)"
                    },
                ),
            ));
        }
    }
    assert_programs(programs);
}

/// `Wide`, a struct of 4097 parts, all but one in arrays of 512, each short
/// enough to be listed [REL-1].
fn wide() -> String {
    let runs = ('a'..='h')
        .map(|name| format!("  run{name}: Array<u8, 512>;\n"))
        .collect::<String>();
    format!("struct Wide {{\n{runs}  last: u64;\n}}\n\n")
}

/// `need`, whose requirement over two values of `ty` is `relation`.
fn need(parameters: &str, ty: &str, relation: &str) -> String {
    format!(
        "fn need{parameters}(a: {ty}, b: {ty}) -> r: unit pure contract {{\n  requires {relation};\n}} {{\n  return unit;\n}}\n\n"
    )
}

/// `probe` over two values of `Wide`, `body` under `test`.
fn guarded(test: &str, body: &str) -> String {
    format!(
        "fn probe(a: Wide, b: Wide, i: u64) -> r: u64 pure contract {{\n  requires i <= 10_u64;\n}} {{\n  if {test} {{\n    {body}\n  }}\n  return 0_u64;\n}}\n"
    )
}

fn assert_wide(programs: Vec<(&str, String, Expected)>) {
    assert_programs(
        programs
            .into_iter()
            .map(|(name, items, expected)| {
                (name.to_owned(), format!("{}{items}", wide()), expected)
            })
            .collect(),
    );
}

const PART: &str = "a.last == b.last";

/// [DER-2] an equality of more parts than a problem holds atoms takes every
/// problem it enters over the ceiling and stops nothing else: comparing is
/// accepted, and so is an obligation the comparison does not reach.
#[test]
fn an_equality_past_the_ceiling_is_over_it_where_it_is_read() {
    let compared = |name: &str| {
        format!("fn {name}(a: Wide, b: Wide) -> r: Bool pure {{\n  return a == b;\n}}\n")
    };
    let add = "let next = i + 2_u64;\n    return next;";
    assert_wide(vec![
        ("compared alone", compared("probe"), Accepted),
        (
            "another obligation beside it",
            guarded("a == b", add),
            Rejected("OP-17", "i + 2_u64"),
        ),
        (
            "the comparison in a function",
            format!("{}\n{}", compared("same"), guarded("same(a: a, b: b)", add)),
            Accepted,
        ),
    ]);
}

/// [DER-2, REL-6] such an equality is proved of no call, one a type parameter
/// stands for included, and a part of it is.
#[test]
fn a_requirement_past_the_ceiling_is_stated_by_its_parts() {
    let call = "need(a: a, b: b);";
    assert_wide(vec![
        (
            "required",
            need("", "Wide", "a == b") + &guarded("a == b", call),
            Rejected("REL-6", "need(a: a, b: b)"),
        ),
        (
            "a part required",
            need("", "Wide", PART) + &guarded(PART, call),
            Accepted,
        ),
        (
            "a part required, untested",
            need("", "Wide", PART) + &guarded("i <= 5_u64", call),
            Rejected("REL-6", ""),
        ),
        (
            "required over a type parameter",
            need("<T: copy>", "T", "a == b") + &guarded("a == b", "need::<Wide>(a: a, b: b);"),
            Rejected("REL-6", "need::<Wide>(a: a, b: b)"),
        ),
    ]);
}

/// [DER-2, REL-6] it is over the ceiling whichever values its parts hold, so
/// of one value twice too, as a requirement and as a range's conclusion.
#[test]
fn an_equality_past_the_ceiling_is_over_it_of_one_value_twice() {
    let twice = "fn probe(a: Wide) -> r: unit pure {\n  need(a: a, b: a);\n  return unit;\n}\n";
    let run = |relation: &str| {
        let range = format!("forall alike(k in 0_u64..2_u64): {relation}");
        need("", "Array<Wide, 2>", &range) + &twice.replace("a: Wide", "a: Array<Wide, 2>")
    };
    assert_wide(vec![
        (
            "required",
            need("", "Wide", "a == b") + twice,
            Rejected("REL-6", "need(a: a, b: a)"),
        ),
        ("a part required", need("", "Wide", PART) + twice, Accepted),
        (
            "concluded by a range",
            run("a[k] == b[k]"),
            Rejected("REL-6", "need(a: a, b: a)"),
        ),
        (
            "a part concluded by a range",
            run("a[k].last == b[k].last"),
            Accepted,
        ),
    ]);
}

/// [DER-2, REL-6] the same of a postcondition.
#[test]
fn a_postcondition_past_the_ceiling_is_stated_by_its_parts() {
    let ensured = |relation: &str, test: &str| {
        format!(
            "fn probe(a: Wide, b: Wide) -> r: Wide pure contract {{\n  ensures {relation};\n}} {{\n  if {test} {{\n    return b;\n  }}\n  return a;\n}}\n"
        )
    };
    assert_wide(vec![
        (
            "ensured",
            ensured("r == a", "a == b"),
            Rejected("REL-6", ""),
        ),
        (
            "a part ensured",
            ensured("r.last == a.last", PART),
            Accepted,
        ),
    ]);
}

/// [DER-2] listed arrays that together have more elements than a problem holds
/// atoms are over the ceiling, and a range clause over the elements of each
/// states them within it.
#[test]
fn several_listed_arrays_are_stated_by_ranges() {
    let names = |side: &str| {
        (0..5)
            .map(|index| format!("{side}{index}"))
            .collect::<Vec<_>>()
    };
    let (left, right) = (names("a"), names("b"));
    let parameters = left
        .iter()
        .chain(&right)
        .map(|name| format!("{name}: Array<u8, 512>"))
        .collect::<Vec<_>>()
        .join(", ");
    // One goal beside all the facts: each goal owed takes the same time.
    let program = |of: &dyn Fn(&str, &str) -> String| {
        let given = left
            .iter()
            .zip(&right)
            .map(|(a, b)| format!("  requires {};\n", of(a, b)))
            .collect::<String>();
        let owed = of("a", "b");
        format!(
            "fn need(a: Array<u8, 512>, b: Array<u8, 512>) -> r: unit pure contract {{\n  requires {owed};\n}} {{\n  return unit;\n}}\n\nfn probe({parameters}) -> r: unit pure contract {{\n{given}}} {{\n  need(a: a4, b: b4);\n  return unit;\n}}\n"
        )
    };
    assert_programs(vec![
        (
            "equalities".to_owned(),
            program(&|a, b| format!("{a} == {b}")),
            Rejected("REL-6", ""),
        ),
        (
            "ranges".to_owned(),
            program(&|a, b| format!("forall same_{a}(k in 0_u64..512_u64): {a}[k] == {b}[k]")),
            Accepted,
        ),
    ]);
}

/// The work of a function grows with the array equalities it states, listed
/// or not, and not with their pairs.
#[test]
fn twice_the_equalities_take_about_twice_the_work() {
    for length in [("", "64"), ("", "4097")] {
        let work = |count: usize| {
            let calls = "  if a == b {\n    same(a: a, b: b);\n  }\n".repeat(count);
            let source = format!("{}{MAIN}", probe(length, &same(length), "", &calls));
            let counting = Counting::start();
            let verdict = judge(&source);
            assert!(verdict.is_ok(), "{verdict:?}");
            counting.of(Tally::Term)
        };
        let counts = [4, 8, 16].map(work);
        assert!(
            counts[0] > 0 && counts[1] <= 3 * counts[0] && counts[2] <= 3 * counts[1],
            "{length:?}: {counts:?}"
        );
    }
}
