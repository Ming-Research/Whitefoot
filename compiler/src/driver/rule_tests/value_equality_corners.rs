//! Corners of `==` and `!=` between values with an array compared whole. The reference is the
//! specification: [REL-1] counts a type's parts, tags and payloads included, compares an array of
//! more than 512 whole and gives an array of elements without parts none; [OP-16] says what
//! equality is. Each accepted program stands beside one that breaks the one fact it rests on.

use super::{MAIN, judge, span};
use crate::semantic::decisions::{Decision, decisions};

#[derive(Clone, Copy, Debug)]
enum Expect {
    /// Accepted, every instance of `probe` by the checker.
    Accept,
    /// Rejected under the rule, at the text where one is given.
    Reject(&'static str, &'static str),
}
use Expect::{Accept, Reject};

/// Judges each `(name, items, expected)`, `items` in any layout.
#[track_caller]
fn hold(programs: Vec<(&str, String, Expect)>) {
    let mut wrong = Vec::new();
    for (name, items, expected) in programs {
        let laid = crate::canonical_format(
            &[crate::SourceInput::new("probe.wf", items.as_bytes())],
            crate::FormatGrammar::Program,
            crate::CompilerLimits::default(),
        )
        .unwrap_or_else(|failure| panic!("{name}: {failure}\n{items}"));
        let source = format!(
            "{}{MAIN}",
            std::str::from_utf8(&laid[0].bytes).expect("text")
        );
        let (verdict, mut made) = decisions(|| judge(&source));
        made.retain(|(function, _)| function.starts_with("probe"));
        let right = match (expected, &verdict) {
            (Accept, Ok(())) => {
                !made.is_empty()
                    && made
                        .iter()
                        .all(|(_, decision)| *decision == Decision::Decided { accepted: true })
            }
            (Reject(rule, cited), Err(failure)) => {
                failure.rule_id() == Some(rule)
                    && (cited.is_empty() || &source[span(failure)] == cited)
            }
            _ => false,
        };
        if !right {
            let text = verdict
                .err()
                .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
            wrong.push(format!(
                "== {name}: expected {expected:?}, {made:?}\n{text}\n{source}"
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} wrong:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// `same` and `differ`, which require it of two values of `ty`.
fn relate(ty: &str) -> String {
    format!(
        "fn same(x: {ty}, y: {ty}) -> r: unit pure contract {{ requires x == y; }} {{ return unit; }}\n\nfn differ(x: {ty}, y: {ty}) -> r: unit pure contract {{ requires x != y; }} {{ return unit; }}\n\n"
    )
}

/// `probe` over `parameters`, with `requires` and `body`.
fn probe(parameters: &str, requires: &str, body: &str) -> String {
    let contract = if requires.is_empty() {
        String::new()
    } else {
        format!(" contract {{ {requires} }}")
    };
    format!("fn probe({parameters}) -> r: unit pure{contract} {{ {body} return unit; }}\n")
}

/// [REL-1] the parts counted are the elements' tags and payloads as well, and
/// those of the whole nest, so an element's equality follows exactly from an
/// array of at most 512 of them.
#[test]
fn an_array_is_listed_by_the_parts_of_its_elements() {
    let element = |ty: &str, length: &str| {
        relate(ty)
            + &probe(
                &format!("a: Array<{ty}, {length}>, b: Array<{ty}, {length}>"),
                "requires a == b;",
                "same(x: a[1_u64], y: b[1_u64]);",
            )
    };
    let call = "same(x: a[1_u64], y: b[1_u64])";
    hold(vec![
        (
            "512 tags and payloads",
            element("Option<u8>", "256"),
            Accept,
        ),
        (
            "514 tags and payloads",
            element("Option<u8>", "257"),
            Reject("REL-6", call),
        ),
        ("a nest of 512", element("Array<u8, 32>", "16"), Accept),
        (
            "a nest of 544",
            element("Array<u8, 32>", "17"),
            Reject("REL-6", call),
        ),
        (
            "long elements",
            element("Array<u8, 600>", "2"),
            Reject("REL-6", call),
        ),
    ]);
}

/// [REL-1, OP-16] an array whose elements have no parts, of any length, equals
/// every other, and never differs.
#[test]
fn arrays_of_elements_without_parts_are_equal() {
    let program = |generic: &str, length: &str, call: &str| {
        let ty = format!("Array<unit, {length}>");
        let instance = if generic.is_empty() { "" } else { "::<n>" };
        format!(
            "fn same{generic}(x: {ty}, y: {ty}) -> r: unit pure contract {{ requires x == y; }} {{ return unit; }}\n\nfn differ{generic}(x: {ty}, y: {ty}) -> r: unit pure contract {{ requires x != y; }} {{ return unit; }}\n\nfn probe{generic}(a: {ty}, b: {ty}) -> r: unit pure {{ {call}{instance}(x: a, y: b); return unit; }}\n"
        )
    };
    hold(vec![
        ("600 equal", program("", "600", "same"), Accept),
        (
            "600 differ",
            program("", "600", "differ"),
            Reject("REL-6", "differ(x: a, y: b)"),
        ),
        ("n equal", program("<const n: u64>", "n", "same"), Accept),
        (
            "n differ",
            program("<const n: u64>", "n", "differ"),
            Reject("REL-6", "differ::<n>(x: a, y: b)"),
        ),
    ]);
}

/// [REL-1, OP-16] a long array in a payload is compared where both values hold
/// the variant, and two values of different variants differ.
#[test]
fn a_long_payload_is_compared_under_its_variant() {
    let array = "Array<u8, 4097>";
    let ty = format!("Option<{array}>");
    let program = |requires: &str, body: &str| {
        relate(&ty) + &probe(&format!("p: {array}, q: {array}"), requires, body)
    };
    let some = |name: &str| format!("Some<{array}>(value: {name})");
    let two = |left: &str, right: &str, call: &str| {
        format!("let a = {left}; let b = {right}; {call}(x: a, y: b);")
    };
    let none = format!("None<{array}>()");
    let (same, differ) = ("same(x: a, y: b)", "differ(x: a, y: b)");
    hold(vec![
        (
            "equal payloads",
            program("requires q == p;", &two(&some("p"), &some("q"), "same")),
            Accept,
        ),
        (
            "payloads not known",
            program("", &two(&some("p"), &some("q"), "same")),
            Reject("REL-6", same),
        ),
        (
            "unequal payloads",
            program("requires q != p;", &two(&some("p"), &some("q"), "differ")),
            Accept,
        ),
        (
            "payloads not known to differ",
            program("", &two(&some("p"), &some("q"), "differ")),
            Reject("REL-6", differ),
        ),
        (
            "two variants",
            program("", &two(&some("p"), &none, "differ")),
            Accept,
        ),
        (
            "two variants, equal",
            program("requires q == p;", &two(&some("p"), &none, "same")),
            Reject("REL-6", same),
        ),
        (
            "no payload",
            program("", &two(&none, &none, "same")),
            Accept,
        ),
    ]);
}

/// [REL-1, OP-16] that two long arrays differ is the negation of their
/// equality, in either order, and false of one value twice.
#[test]
fn a_difference_of_long_arrays_is_the_negation() {
    let ty = "Array<u8, 4097>";
    let program = |requires: &str, body: &str| {
        relate(ty) + &probe(&format!("a: {ty}, b: {ty}"), requires, body)
    };
    let calls = "if a == b { same(x: b, y: a); } else { differ(x: b, y: a); }";
    hold(vec![
        ("both arms", program("", calls), Accept),
        (
            "the equality where they differ",
            program("", "if a != b { same(x: b, y: a); }"),
            Reject("REL-6", "same(x: b, y: a)"),
        ),
        (
            "the difference where they are equal",
            program("", "if a == b { differ(x: b, y: a); }"),
            Reject("REL-6", "differ(x: b, y: a)"),
        ),
        (
            "required in the other order",
            program("requires b != a;", "differ(x: a, y: b);"),
            Accept,
        ),
        (
            "one value twice",
            program("", "let c = a; differ(x: a, y: c);"),
            Reject("REL-6", "differ(x: a, y: c)"),
        ),
        (
            "a named test",
            program("", "let known = a == b; if known { same(x: a, y: b); }"),
            Accept,
        ),
        (
            "a local invariant",
            program(
                "requires a == b;",
                "let c = a; invariant kept: c == b; same(x: c, y: b);",
            ),
            Accept,
        ),
        (
            "a local invariant not known",
            program("", "let c = a; invariant kept: c == b;"),
            Reject("REL-6", ""),
        ),
    ]);
}

/// [STATE-3, REL-1] an equality of two long arrays behind references ends at a
/// write of an element of one, and at no write of another array.
#[test]
fn an_equality_behind_references_ends_at_a_write_of_either() {
    let ty = "Array<u8, 4097>";
    let program = |body: &str| {
        relate(ty)
            + &format!(
                "fn probe(a: &{ty}, b: &{ty}, c: &{ty}) -> r: unit reads(b), writes(a), writes(c) contract {{ requires a^ == b^; }} {{ {body} set a^[1_u64] = 0_u8; set c^[1_u64] = 0_u8; return unit; }}\n"
            )
    };
    let call = "same(x: a^, y: b^)";
    hold(vec![
        ("nothing written", program(&format!("{call};")), Accept),
        (
            "another array written",
            program(&format!("set c^[5_u64] = 1_u8; {call};")),
            Accept,
        ),
        (
            "an element written",
            program(&format!("set a^[5_u64] = 1_u8; {call};")),
            Reject("REL-6", call),
        ),
    ]);
}

/// [REL-1, REL-3] a type's invariant and a postcondition state such an
/// equality.
#[test]
fn a_type_and_a_result_state_a_long_equality() {
    let ty = "Array<u8, 4097>";
    let twin = format!(
        "struct Twin {{ left: {ty}; right: {ty}; invariant alike(t): t.left == t.right; }}\n\n"
    );
    let result = |requires: &str, value: &str| {
        format!(
            "fn probe(a: {ty}, b: {ty}) -> r: {ty} pure contract {{ {requires} ensures r == a; }} {{ return {value}; }}\n"
        )
    };
    hold(vec![
        (
            "made of one value",
            format!(
                "{twin}fn probe(a: {ty}) -> r: Twin pure {{ return Twin(left: a, right: a); }}\n"
            ),
            Accept,
        ),
        (
            "made of two",
            format!(
                "{twin}fn probe(a: {ty}, b: {ty}) -> r: Twin pure {{ return Twin(left: a, right: b); }}\n"
            ),
            Reject("REL-6", ""),
        ),
        (
            "made of two equal ones",
            format!(
                "{twin}fn probe(a: {ty}, b: {ty}) -> r: Twin pure contract {{ requires b == a; }} {{ return Twin(left: a, right: b); }}\n"
            ),
            Accept,
        ),
        (
            "used",
            twin.clone() + &relate(ty) + &probe("t: Twin", "", "same(x: t.right, y: t.left);"),
            Accept,
        ),
        ("the value itself", result("", "a"), Accept),
        ("another", result("", "b"), Reject("REL-6", "")),
        ("an equal one", result("requires a == b;", "b"), Accept),
    ]);
}

/// [REL-1] a range clause relates long elements whole, by `==`, by
/// `!=` and in a guard, at the elements of its range alone.
#[test]
fn a_range_clause_relates_long_elements() {
    let ty = "Array<u8, 600>";
    let owed = |given: &str| {
        let over = |name: &str, clause: &str, body: &str| {
            format!(
                "fn {name}<const n: u64>(a: Array<Array<u8, n>, 4>, b: Array<Array<u8, n>, 4>) -> r: unit pure contract {{ {clause} }} {{ {body} return unit; }}\n\n"
            )
        };
        over(
            "each",
            "requires forall alike(k in 0_u64..3_u64): a[k] == b[k];",
            "",
        ) + &over("probe", given, "each::<n>(a: a, b: b);")
    };
    let program = |requires: &str, body: &str| {
        relate(ty)
            + &probe(
                &format!("a: Array<{ty}, 4>, b: Array<{ty}, 4>, c: Array<u64, 4>"),
                requires,
                body,
            )
    };
    let alike = "requires forall alike(k in 0_u64..3_u64): b[k] == a[k];";
    let unlike = "requires forall unlike(k in 0_u64..3_u64): a[k] != b[k];";
    let guarded = "requires forall low(k in 0_u64..3_u64) when a[k] != b[k]: c[k] <= 3_u64;";
    hold(vec![
        (
            "used",
            program(alike, "same(x: a[2_u64], y: b[2_u64]);"),
            Accept,
        ),
        (
            "used outside its range",
            program(alike, "same(x: a[3_u64], y: b[3_u64]);"),
            Reject("REL-6", "same(x: a[3_u64], y: b[3_u64])"),
        ),
        ("owed", owed(alike), Accept),
        (
            "owed over more",
            owed(&alike.replace("3_u64", "2_u64")),
            Reject("REL-6", "each::<n>(a: a, b: b)"),
        ),
        (
            "different",
            program(unlike, "differ(x: b[1_u64], y: a[1_u64]);"),
            Accept,
        ),
        (
            "different, the equality owed",
            program(unlike, "same(x: a[1_u64], y: b[1_u64]);"),
            Reject("REL-6", "same(x: a[1_u64], y: b[1_u64])"),
        ),
        (
            "a guard that holds",
            program(
                guarded,
                "if a[1_u64] != b[1_u64] { invariant kept: c[1_u64] <= 3_u64; }",
            ),
            Accept,
        ),
        (
            "a guard not known",
            program(guarded, "invariant kept: c[1_u64] <= 3_u64;"),
            Reject("REL-6", ""),
        ),
        (
            "a guard that fails",
            program(
                guarded,
                "if a[1_u64] == b[1_u64] { invariant kept: c[1_u64] <= 3_u64; }",
            ),
            Reject("REL-6", ""),
        ),
    ]);
}

/// [REL-1] the same of a guard over values with payloads, which says
/// of neither which variant it holds.
#[test]
fn a_range_clause_is_guarded_by_a_difference_of_payloads() {
    let program = |test: &str| {
        probe(
            "a: Array<Option<u32>, 4>, b: Array<Option<u32>, 4>, c: Array<u64, 4>",
            "requires forall low(k in 0_u64..4_u64) when a[k] != b[k]: c[k] <= 3_u64;",
            &format!("if {test} {{ invariant kept: c[1_u64] <= 3_u64; }}"),
        )
    };
    hold(vec![
        ("they differ", program("a[1_u64] != b[1_u64]"), Accept),
        (
            "they are equal",
            program("a[1_u64] == b[1_u64]"),
            Reject("REL-6", ""),
        ),
        (
            "two others differ",
            program("a[2_u64] != b[2_u64]"),
            Reject("REL-6", ""),
        ),
    ]);
}
