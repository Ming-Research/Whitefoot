//! What `==` between two values of one type states [REL-1]: the equality of
//! each part, an array of more than 512 parts, or of a number its instance
//! does not fix, being one part that only its two values read whole state.
//! Each accepted program stands beside one that breaks the one fact it rests
//! on.

use super::contract_subscript_corners::Expected::{self, Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;

/// An array's length, with the parameter list that declares it.
const LISTED: (&str, &str) = ("", "512");
const WHOLE: [(&str, &str); 5] = [("", "513"), ("", "2048"), ("", "2049"), ("", "4097"), ("<const n: u64>", "n")];

fn assert_programs(programs: Vec<(String, String, Expected)>) {
    let programs = programs.iter().map(|(name, items, expected)| (name.as_str(), items.clone(), *expected)).collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// `probe` over two arrays of `length` and an index, after `items`.
fn probe((generic, length): (&str, &str), items: &str, requires: &str, body: &str) -> String {
    let contract = if requires.is_empty() { String::new() } else { format!(" contract {{\n  requires {requires};\n}}") };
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

/// [REL-1, REL-6] the equality a test found is what a call requires, however
/// long the array, and nothing else gives it.
#[test]
fn an_equality_of_arrays_is_proved_by_the_same_equality() {
    let mut programs = Vec::new();
    for length in std::iter::once(LISTED).chain(WHOLE) {
        let call = if length.0.is_empty() { "same(a: a, b: b)" } else { "same::<n>(a: a, b: b)" };
        let of = |body: &str| probe(length, &same(length), "", body);
        programs.push((format!("{length:?} tested"), of(&format!("  if a == b {{\n    {call};\n  }}\n")), Accepted));
        programs.push((format!("{length:?} untested"), of(&format!("  {call};\n")), Rejected("REL-6", call)));
        programs.push((
            format!("{length:?} tested to differ"),
            of(&format!("  if a != b {{\n    {call};\n  }}\n")),
            Rejected("REL-6", call),
        ));
    }
    assert_programs(programs);
}

/// [DER-2, OP-17] an equality of two arrays leaves the obligations beside it
/// within the ceiling of the atoms.
#[test]
fn an_equality_of_arrays_leaves_other_obligations_alone() {
    let mut programs = Vec::new();
    for length in std::iter::once(LISTED).chain(WHOLE) {
        for (arm, before) in [("equal", "  if a == b {\n"), ("different", "  if a != b {\n")] {
            let body = format!("{before}    let next = i + 2_u64;\n    return next;\n  }}\n");
            programs.push((format!("{length:?} {arm}, bounded"), probe(length, "", "i <= 10_u64", &body), Accepted));
            programs.push((format!("{length:?} {arm}, unbounded"), probe(length, "", "", &body), Rejected("OP-17", "i + 2_u64")));
        }
    }
    assert_programs(programs);
}

/// [REL-1] an array's equality gives its elements' where it is listed, and
/// states the two arrays read whole where it is not.
#[test]
fn an_equality_gives_the_elements_of_a_listed_array_alone() {
    let body = "  if a == b {\n    alike(x: a[3_u64], y: b[3_u64]);\n  }\n";
    let mut programs = vec![("listed".to_owned(), probe(LISTED, ALIKE, "", body), Accepted)];
    for length in &WHOLE[..4] {
        programs.push((format!("{length:?}"), probe(*length, ALIKE, "", body), Rejected("REL-6", "alike(x: a[3_u64], y: b[3_u64])")));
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
            (format!("{length:?} one value twice"), of(format!("  {};\n", call("a", "a"))), Accepted),
            (format!("{length:?} the sides exchanged"), of(format!("  if a == b {{\n    {};\n  }}\n", call("b", "a"))), Accepted),
            (
                format!("{length:?} a copy"),
                of(format!("  let c = a;\n  if c == b {{\n    {};\n  }}\n", call("a", "b"))),
                Accepted,
            ),
        ]);
        for written in ["a", "b"] {
            // The value of the other side stays as it was.
            let changed = format!(
                "  let c = {written};\n  if a == b {{\n    if i < c.len {{\n      set c[i] = 1_u8;\n    }}\n    {};\n  }}\n",
                if written == "a" { call("c", "b") } else { call("a", "c") }
            );
            let kept = changed.replacen("      set c[i] = 1_u8;\n", "      return 1_u64;\n", 1);
            programs.push((format!("{length:?} {written} written"), of(changed), Rejected("REL-6", "")));
            programs.push((format!("{length:?} {written} not written"), of(kept), Accepted));
        }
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
        let mixed = if generic.is_empty() { "Mixed" } else { "Mixed<n>" };
        let need = if generic.is_empty() { "need" } else { "need::<n>" };
        let whole = |body: &str| format!("  if a == b {{\n    {body}\n  }}\n");
        for (field, ty) in [("tag", "u64"), ("short", "Array<u8, 4>"), ("long", &*format!("Array<u8, {length}>"))] {
            let call = format!("{need}(a: a.{field}, b: b.{field})");
            programs.push((format!("{length}: {field} of the whole"), of("a == b", ty, &whole(&format!("{call};"))), Accepted));
            programs.push((format!("{length}: {field} of nothing"), of("a == b", ty, &format!("  {call};\n")), Rejected("REL-6", "")));
        }
        programs.push((
            format!("{length}: an element of the short array"),
            of("a == b", mixed, &whole("alike(x: a.short[2_u64], y: b.short[2_u64]);")),
            Accepted,
        ));
        let given = |tests: &[&str]| {
            let open = tests.iter().map(|field| format!("  if a.{field} == b.{field} {{\n")).collect::<String>();
            format!("{open}    {need}(a: a, b: b);\n{}", "  }\n".repeat(tests.len()))
        };
        programs.push((format!("{length}: every field"), of("a == b", mixed, &given(&["tag", "short", "long"])), Accepted));
        for missing in [["short", "long"], ["tag", "long"], ["tag", "short"]] {
            programs.push((
                format!("{length}: only {missing:?}"),
                of("a == b", mixed, &given(&missing)),
                Rejected("REL-6", if generic.is_empty() { "need(a: a, b: b)" } else { "need::<n>(a: a, b: b)" }),
            ));
        }
    }
    assert_programs(programs);
}

/// `Wide`, a struct of 4097 integers in nested structs.
fn wide() -> String {
    let mut text = "struct Manya {\n  left: u64;\n  right: u64;\n}\n\n".to_owned();
    for (below, level) in ('a'..='k').zip('b'..='l') {
        text.push_str(&format!("struct Many{level} {{\n  left: Many{below};\n  right: Many{below};\n}}\n\n"));
    }
    text + "struct Wide {\n  many: Manyl;\n  last: u64;\n}\n\n"
}

/// [DER-2] an equality of more parts than a problem holds atoms takes every
/// problem it enters over the ceiling and stops nothing else: comparing is
/// accepted, and an obligation is proved once only the parts it relies on, or
/// none, reach it.
#[test]
fn an_equality_past_the_ceiling_is_over_it_where_it_is_read() {
    let need = |parameters: &str, ty: &str, relation: &str| {
        format!("fn need{parameters}(a: {ty}, b: {ty}) -> r: unit pure contract {{\n  requires {relation};\n}} {{\n  return unit;\n}}\n\n")
    };
    let probe = |body: &str| format!("fn probe(a: Wide, b: Wide, i: u64) -> r: u64 pure contract {{\n  requires i <= 10_u64;\n}} {{\n{body}  return 0_u64;\n}}\n");
    let guarded = |test: &str, body: &str| probe(&format!("  if {test} {{\n    {body}\n  }}\n"));
    let add = "let next = i + 2_u64;\n    return next;";
    let ensured = |relation: &str, test: &str| {
        format!(
            "fn probe(a: Wide, b: Wide) -> r: Wide pure contract {{\n  ensures {relation};\n}} {{\n  if {test} {{\n    return b;\n  }}\n  return a;\n}}\n"
        )
    };
    let compared = "fn same(a: Wide, b: Wide) -> r: Bool pure {\n  return a == b;\n}\n\n";
    let part = "a.last == b.last";
    let programs = [
        ("compared alone", "fn probe(a: Wide, b: Wide) -> r: Bool pure {\n  return a == b;\n}\n".to_owned(), Accepted),
        ("another obligation beside it", guarded("a == b", add), Rejected("OP-17", "i + 2_u64")),
        ("the comparison in a function", format!("{compared}{}", guarded("same(a: a, b: b)", add)), Accepted),
        (
            "required",
            format!("{}{}", need("", "Wide", "a == b"), guarded("a == b", "need(a: a, b: b);")),
            Rejected("REL-6", "need(a: a, b: b)"),
        ),
        ("a part required", format!("{}{}", need("", "Wide", part), guarded(part, "need(a: a, b: b);")), Accepted),
        ("a part required, untested", format!("{}{}", need("", "Wide", part), probe("  need(a: a, b: b);\n")), Rejected("REL-6", "")),
        ("ensured", ensured("r == a", "a == b"), Rejected("REL-6", "")),
        ("a part ensured", ensured("r.last == a.last", part), Accepted),
        (
            "required over a type parameter",
            format!("{}{}", need("<T: copy>", "T", "a == b"), guarded("a == b", "need::<Wide>(a: a, b: b);")),
            Rejected("REL-6", "need::<Wide>(a: a, b: b)"),
        ),
    ]
    .map(|(name, items, expected)| (name.to_owned(), format!("{}{items}", wide()), expected));
    assert_programs(programs.to_vec());
}

/// [DER-2] listed arrays that together have more elements than a problem holds
/// atoms are over the ceiling, and a range clause over the elements of each
/// states them within it.
#[test]
fn several_listed_arrays_are_stated_by_ranges() {
    let names = |side: &str| (0..5).map(|index| format!("{side}{index}")).collect::<Vec<_>>();
    let (left, right) = (names("a"), names("b"));
    let parameters = left.iter().chain(&right).map(|name| format!("{name}: Array<u8, 512>")).collect::<Vec<_>>().join(", ");
    let arguments = left.iter().chain(&right).map(|name| format!("{name}: {name}")).collect::<Vec<_>>().join(", ");
    let clauses = |of: &dyn Fn(&str, &str) -> String| {
        left.iter().zip(&right).map(|(a, b)| format!("  requires {};\n", of(a, b))).collect::<String>()
    };
    let program = |of: &dyn Fn(&str, &str) -> String| {
        let contract = clauses(of);
        format!(
            "fn need({parameters}) -> r: unit pure contract {{\n{contract}}} {{\n  return unit;\n}}\n\nfn probe({parameters}) -> r: unit pure contract {{\n{contract}}} {{\n  need({arguments});\n  return unit;\n}}\n"
        )
    };
    assert_programs(vec![
        ("equalities".to_owned(), program(&|a, b| format!("{a} == {b}")), Rejected("REL-6", "")),
        (
            "ranges".to_owned(),
            program(&|a, b| format!("forall same_{a}(k in 0_u64..512_u64): {a}[k] == {b}[k]")),
            Accepted,
        ),
    ]);
}
