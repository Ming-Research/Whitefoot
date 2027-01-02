//! Values a contract or a loop header computes: the sums a contract's
//! subscripts and operands name [REL-2], and the endpoints of a counted loop
//! [GRAM-13, STATE-5]. A sum in a contract is an integer: it assumes nothing
//! of the operation a body computes it with, which still owes its domain
//! [OP-17].

use super::contract_subscript_corners::Expected::{Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use super::refusals::module_verdict_of;
use super::requirement_subscripts::{decided, field};
use super::{MAIN, judge};

const ROWS: &str = "rows: &[Slots<u8, 8>], i: u64";

/// `probe` over [`ROWS`] with `contract`, returning 0 after `body`.
fn probe(contract: &str, body: &str) -> String {
    format!(
        "fn probe({ROWS}) -> r: u64 pure contract {{\n{contract}}} {{\n{body}  return 0_u64;\n}}\n"
    )
}

/// Each sum is one value wherever a contract writes it, so the subscript it
/// is has the length of one element, and it is owed below its base's length
/// and no less than zero. A row a contract applies is no step, so it
/// publishes none of its result facts [STATE-1] and a mask's bound is
/// written.
#[test]
fn a_contract_reads_the_element_at_a_multiple_and_at_a_difference() {
    let twice = "  define at = i * 2_u64;\n";
    let left = "  define at = 10_u64 - i;\n";
    let read = "  requires rows^[at].len == 1_u64;\n  requires 1_u64 <= rows^[at].len;\n";
    let masked = "  define at = iand(sum, 7_u64);\n";
    let clause = "  requires forall small(k in 0_u64..rows^[at].len): k < 9_u64;\n";
    let few = "  requires i < 4_u64;\n  requires 7_u64 <= rows^.len;\n";
    let eleven = "  requires 11_u64 <= rows^.len;\n";
    let mut programs = Vec::new();
    for (name, define, bounds, unbounded) in [
        (
            "twice",
            twice,
            few.to_owned(),
            "  requires 7_u64 <= rows^.len;\n".to_owned(),
        ),
        (
            "a difference",
            left,
            format!("  requires i <= 10_u64;\n{eleven}"),
            eleven.to_owned(),
        ),
        (
            "a difference with no length",
            left,
            format!("  requires i <= 10_u64;\n{eleven}"),
            "  requires i <= 10_u64;\n".to_owned(),
        ),
    ] {
        for (place, uses, cited) in [("a subscript", read, "[at]"), ("a range's end", clause, "")] {
            programs.push((
                format!("{name} in {place}"),
                probe(&format!("{define}{bounds}{uses}"), ""),
                Accepted,
            ));
            programs.push((
                format!("{name} in {place}, unbounded"),
                probe(&format!("{define}{unbounded}{uses}"), ""),
                Rejected("REL-6", cited),
            ));
        }
    }
    for (name, sum) in [
        ("twice", "i * 2_u64"),
        ("a difference", "10_u64 - i"),
        ("two and one", "i * 2_u64 + 1_u64"),
    ] {
        let define = if name == "two and one" {
            "  define even = i * 2_u64;\n  define sum = even + 1_u64;\n".to_owned()
        } else {
            format!("  define sum = {sum};\n")
        };
        programs.push((
            format!("{name} masked"),
            probe(
                &format!("{define}{masked}  requires at < rows^.len;\n{read}"),
                "",
            ),
            Accepted,
        ));
        programs.push((
            format!("{name} masked, unbounded"),
            probe(
                &format!("{define}{masked}  requires 8_u64 <= rows^.len;\n{read}"),
                "",
            ),
            Rejected("REL-6", "[at]"),
        ));
    }
    // A sum of a narrower type, converted to the subscript's: the conversion
    // stands for the sum, so a difference still owes that it is no less than
    // zero.
    let wide = "  define at = cvt::<u8, u64>(sum);\n";
    let within = "  requires i <= 10_u8;\n";
    for (name, sum, bounds, expected) in [
        (
            "twice",
            "i * 2_u8",
            "  requires at < rows^.len;\n".to_owned(),
            Accepted,
        ),
        (
            "twice, unbounded",
            "i * 2_u8",
            "  requires 8_u64 < rows^.len;\n".to_owned(),
            Rejected("REL-6", "[at]"),
        ),
        (
            "a difference",
            "10_u8 - i",
            format!("{within}  requires at < rows^.len;\n"),
            Accepted,
        ),
        (
            "a difference, unbounded",
            "10_u8 - i",
            format!("{within}  requires 8_u64 < rows^.len;\n"),
            Rejected("REL-6", "[at]"),
        ),
        (
            "a difference below zero",
            "10_u8 - i",
            "  requires at < rows^.len;\n".to_owned(),
            Rejected("REL-6", "[at]"),
        ),
    ] {
        let contract = format!("  define sum = {sum};\n{wide}{bounds}{read}");
        programs.push((
            format!("{name}, converted"),
            probe(&contract, "").replace("i: u64", "i: u8"),
            expected,
        ));
    }
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [OP-17] a contract that reads the element at a sum says nothing of the
/// sum's domain: the body that computes it owes it, whether the sum is a
/// subscript or a row's operand, and computes the contract's value where the
/// domain holds.
#[test]
fn a_body_owes_the_sum_its_contract_reads() {
    let compute = |sum: &str| format!("  let n = {sum};\n");
    let mut programs = Vec::new();
    for sum in ["i * 2_u64", "10_u64 - i"] {
        let masked = |bound: &str| {
            format!(
                "  define sum = {sum};\n  define at = iand(sum, 7_u64);\n{bound}  requires at < rows^.len;\n  requires rows^[at].len == 1_u64;\n"
            )
        };
        programs.push((
            format!("{sum} masked"),
            probe(&masked(""), &compute(sum)),
            Rejected("OP-17", ""),
        ));
        programs.push((
            format!("{sum} masked, its domain required"),
            probe(&masked("  requires i <= 10_u64;\n"), &compute(sum)),
            Accepted,
        ));
    }
    let same = |sum: &str, bound: &str, at: &str| {
        format!(
            "fn need(length: u64) -> r: u64 pure contract {{\n  requires length == 1_u64;\n}} {{\n  return length;\n}}\n\nfn probe({ROWS}) -> r: u64 reads(rows) contract {{\n  define at = {sum};\n  requires i <= {bound};\n  requires 21_u64 <= rows^.len;\n  requires rows^[at].len == 1_u64;\n}} {{\n  let spot = {at};\n  return need(length: rows^[spot].len);\n}}\n"
        )
    };
    for (sum, other) in [("i * 2_u64", "i * 1_u64"), ("10_u64 - i", "9_u64 +wrap i")] {
        programs.push((
            format!("{sum} is the body's"),
            same(sum, "10_u64", sum),
            Accepted,
        ));
        programs.push((
            format!("{sum} is not {other}"),
            same(sum, "10_u64", other),
            Rejected("REL-6", ""),
        ));
    }
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [REL-2] a subscript is the integer its sum is, whatever the types of the
/// values below it: a conversion of `i: u8` before the sum or after it, and
/// constants no `u8` holds. The body that computes the integer reads the
/// element its contract does, however it converts.
#[test]
fn a_converted_sum_reads_the_element_the_body_computes() {
    let need = "fn need(length: u64) -> r: u64 pure contract {\n  requires length == 1_u64;\n} {\n  return length;\n}\n\n";
    let rows = ROWS.replace("i: u64", "i: u8");
    let none = "  return 0_u64;\n";
    let probe = |define: &str, bounds: &str, body: &str| {
        let row = if body == none { "pure" } else { "reads(rows)" };
        format!(
            "{need}fn probe({rows}) -> r: u64 {row} contract {{\n{define}{bounds}  requires rows^[at].len == 1_u64;\n}} {{\n{body}}}\n"
        )
    };
    let long = "  requires i <= 10_u8;\n  requires 80000_u64 <= rows^.len;\n";
    let first = |sum: &str| {
        (
            format!("  define wide = cvt::<u8, u64>(i);\n  define at = {sum};\n"),
            format!("  let wide = cvt::<u8, u64>(i);\n  let spot = {sum};\n"),
        )
    };
    let last = |sum: &str| {
        (
            format!("  define sum = {sum};\n  define at = cvt::<u8, u64>(sum);\n"),
            format!("  let sum = {sum};\n  let spot = cvt::<u8, u64>(sum);\n"),
        )
    };
    let mut programs = Vec::new();
    for (name, (define, compute), unbounded) in [
        (
            "wide * 300",
            first("wide * 300_u64"),
            "  requires i <= 10_u8;\n",
        ),
        (
            "1000 - wide",
            first("1000_u64 - wide"),
            "  requires i <= 10_u8;\n",
        ),
        (
            "wide + 1000",
            first("wide + 1000_u64"),
            "  requires i <= 10_u8;\n",
        ),
        (
            "wide * 2",
            first("wide * 2_u64"),
            "  requires i <= 10_u8;\n",
        ),
        (
            "10 - wide",
            first("10_u64 - wide"),
            "  requires 80000_u64 <= rows^.len;\n",
        ),
        ("i * 2", last("i * 2_u8"), "  requires i <= 10_u8;\n"),
        (
            "10 - i",
            last("10_u8 - i"),
            "  requires 80000_u64 <= rows^.len;\n",
        ),
    ] {
        let need = |at: &str| format!("{compute}{at}  return need(length: rows^[spot].len);\n");
        programs.push((
            format!("{name}, bounded"),
            probe(&define, long, none),
            Accepted,
        ));
        programs.push((
            format!("{name}, unbounded"),
            probe(&define, unbounded, none),
            Rejected("REL-6", "[at]"),
        ));
        programs.push((
            format!("{name}, computed"),
            probe(&define, long, &need("")),
            Accepted,
        ));
        programs.push((
            format!("{name}, computed and moved"),
            probe(&define, long, &need("  set spot = spot + 1_u64;\n")),
            Rejected("REL-6", ""),
        ));
    }
    let (wide, compute) = first("wide * 300_u64");
    let (narrow, _) = last("i * 2_u8");
    let twice = "  let wide = cvt::<u8, u64>(i);\n  let spot = wide * 2_u64;\n  return need(length: rows^[spot].len);\n";
    programs.push((
        "converted last, computed first".to_owned(),
        probe(&narrow, long, twice),
        Accepted,
    ));
    // The operand of a row is a program's value: the one the body has where
    // it converts each value and then computes.
    let masked = |define: &str| {
        format!(
            "{}  define at = iand(whole, 7_u64);\n",
            define.replace("define at", "define whole")
        )
    };
    let body = |compute: &str, mask: &str| {
        format!(
            "{}  let spot = iand(whole, {mask});\n  return need(length: rows^[spot].len);\n",
            compute.replace("let spot", "let whole")
        )
    };
    let (plain, copy) = (
        "  define at = cvt::<u8, u64>(i);\n",
        "  let spot = cvt::<u8, u64>(i);\n",
    );
    for (name, define, compute) in [
        ("wide * 300", wide.as_str(), compute.as_str()),
        ("wide", plain, copy),
    ] {
        let bounds = format!("{long}  requires at < rows^.len;\n");
        programs.push((
            format!("{name}, masked"),
            probe(&masked(define), &bounds, &body(compute, "7_u64")),
            Accepted,
        ));
        programs.push((
            format!("{name}, masked otherwise"),
            probe(&masked(define), &bounds, &body(compute, "3_u64")),
            Rejected("REL-6", ""),
        ));
    }
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [STATE-3] two applications of a row are one value where their operands
/// are one, so a contract's operand is the value the body has where it
/// computes what the contract writes: an element read at a computed
/// subscript, a conversion of a sum, and a sum of a sum.
#[test]
fn a_row_s_operand_is_the_value_the_body_computes() {
    let need = "fn need(length: u64) -> r: u64 pure contract {\n  requires length == 1_u64;\n} {\n  return length;\n}\n\n";
    // Each definition of a contract is a `let` of the same name in the body.
    let probe = |ty: &str,
                 defines: &[(&str, &str)],
                 bounds: &str,
                 computed: &[(&str, &str)],
                 result: &str| {
        let write = |word: &str, lines: &[(&str, &str)]| {
            lines
                .iter()
                .map(|(name, value)| format!("  {word} {name} = {value};\n"))
                .collect::<String>()
        };
        format!(
            "{need}fn probe(rows: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: {ty}) -> r: u64 reads(rows), reads(b) contract {{\n{}  requires i <= 10_{ty};\n  requires 21_u64 <= rows^.len;\n  requires 21_u64 <= b^.len;\n{bounds}}} {{\n  let first = b^[0_u64].len;\n  let second = rows^[0_u64].len;\n{}  return need(length: {result});\n}}\n",
            write("define", defines),
            write("let", computed)
        )
    };
    let mut programs = Vec::new();
    for (name, ty, sum, other) in [
        ("i + 1", "u64", vec![("at", "i + 1_u64")], "i + 2_u64"),
        ("i * 2", "u64", vec![("at", "i * 2_u64")], "i * 1_u64"),
        (
            "wide * 2",
            "u8",
            vec![("wide", "cvt::<u8, u64>(i)"), ("at", "wide * 2_u64")],
            "wide * 1_u64",
        ),
        (
            "a sum converted",
            "u8",
            vec![("sum", "i * 2_u8"), ("at", "cvt::<u8, u64>(sum)")],
            "cvt::<u8, u64>(i)",
        ),
    ] {
        let with = |more: (&'static str, &'static str)| {
            sum.iter().copied().chain([more]).collect::<Vec<_>>()
        };
        let moved = |more: (&'static str, &'static str)| {
            let mut lines = with(more);
            lines[sum.len() - 1].1 = other;
            lines
        };
        // The same subscript is read in an operand and outside every one.
        let low = ("low", "iand(rows^[at].len, 7_u64)");
        let bounds = "  requires rows^[at].len <= 8_u64;\n  requires low == 1_u64;\n";
        let read = |computed: Vec<(&str, &str)>| probe(ty, &with(low), bounds, &computed, "low");
        programs.push((
            format!("{name}, read in an operand"),
            read(with(low)),
            Accepted,
        ));
        programs.push((
            format!("{name}, another element"),
            read(moved(low)),
            Rejected("REL-6", ""),
        ));
        programs.push((
            format!("{name}, another mask"),
            read(with(("low", "iand(rows^[at].len, 3_u64)"))),
            Rejected("REL-6", ""),
        ));
        let inner = ("low", "iand(b^[at].len, 7_u64)");
        let bounds = "  requires low < rows^.len;\n  requires rows^[low].len == 1_u64;\n";
        let below = |computed: Vec<(&str, &str)>| {
            probe(ty, &with(inner), bounds, &computed, "rows^[low].len")
        };
        programs.push((
            format!("{name}, below a subscript"),
            below(with(inner)),
            Accepted,
        ));
        programs.push((
            format!("{name}, below a subscript, another mask"),
            below(with(("low", "iand(b^[at].len, 3_u64)"))),
            Rejected("REL-6", ""),
        ));
    }
    for (name, ty, sum) in [
        (
            "a sum converted",
            "u8",
            [("sum", "i * 2_u8"), ("whole", "cvt::<u8, u64>(sum)")],
        ),
        (
            "a sum of a sum",
            "u64",
            [("sum", "i + 1_u64"), ("whole", "sum + 1_u64")],
        ),
        (
            "a difference of a multiple",
            "u64",
            [("sum", "i * 2_u64"), ("whole", "30_u64 - sum")],
        ),
        (
            "a product by a computed constant",
            "u64",
            [("sum", "1_u64 + 1_u64"), ("whole", "i * sum")],
        ),
        (
            "a sum converted within its type",
            "u64",
            [("sum", "i + 1_u64"), ("whole", "cvt::<u64, u64>(sum)")],
        ),
    ] {
        let with = |mask: &'static str| {
            sum.iter()
                .copied()
                .chain([("at", mask)])
                .collect::<Vec<_>>()
        };
        let bounds = "  requires at < rows^.len;\n  requires rows^[at].len == 1_u64;\n";
        let masked = |mask: &'static str| {
            probe(
                ty,
                &with("iand(whole, 7_u64)"),
                bounds,
                &with(mask),
                "rows^[at].len",
            )
        };
        programs.push((
            format!("{name}, masked"),
            masked("iand(whole, 7_u64)"),
            Accepted,
        ));
        programs.push((
            format!("{name}, masked otherwise"),
            masked("iand(whole, 3_u64)"),
            Rejected("REL-6", ""),
        ));
    }
    // A conversion within one type is a row too, so the mask of its operand
    // is another value.
    let same = [
        ("whole", "cvt::<u64, u64>(i)"),
        ("at", "iand(whole, 7_u64)"),
    ];
    let bounds = "  requires at < rows^.len;\n  requires rows^[at].len == 1_u64;\n";
    let masked = |computed: &[(&str, &str)]| probe("u64", &same, bounds, computed, "rows^[at].len");
    programs.push((
        "a value converted within its type, masked".to_owned(),
        masked(&same),
        Accepted,
    ));
    programs.push((
        "its operand masked".to_owned(),
        masked(&[("at", "iand(i, 7_u64)")]),
        Rejected("REL-6", ""),
    ));
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [OP-17, STATE-3] a conversion within a float type has no result fact, so a
/// contract's is the value of the body's conversion and not of its operand,
/// under a domain query and in a row's operand alike.
#[test]
fn a_float_converted_within_its_type_is_the_body_s_conversion() {
    let source = |ty: &str, defines: &[(&str, &str)], computed: &[(&str, &str)], last: &str| {
        let write = |word: &str, lines: &[(&str, &str)]| {
            lines
                .iter()
                .map(|(name, value)| format!("  {word} {name} = {value};\n"))
                .collect::<String>()
        };
        let named = defines.last().map_or("v", |(name, _)| *name);
        format!(
            "fn probe(v: f64) -> r: u8 pure contract {{\n{}  requires cvt.defined::<{ty}, u8>({named});\n}} {{\n{}  let n = cvt::<{ty}, u8>({last});\n  return n;\n}}\n",
            write("define", defines),
            write("let", computed)
        )
    };
    let same = ("same", "cvt::<f64, f64>(v)");
    let near = [same, ("near", "cvt.nearest::<f64, f32>(same)")];
    assert_verdicts(&[
        (
            "the conversion",
            source("f64", &[same], &[same], "same"),
            Accepted,
        ),
        (
            "its operand",
            source("f64", &[same], &[], "v"),
            Rejected("OP-17", ""),
        ),
        (
            "the conversion in an operand",
            source("f32", &near, &near, "near"),
            Accepted,
        ),
        (
            "its operand in an operand",
            source(
                "f32",
                &near,
                &[("near", "cvt.nearest::<f64, f32>(v)")],
                "near",
            ),
            Rejected("OP-17", ""),
        ),
    ]);
}

/// [DER-1] two domain atoms are one where their operands agree at every
/// solution: a contract's domain of the element at a sum, and of a sum, is
/// the domain of the operation a body applies to the values it computes, and
/// a caller's of the ones it passes. Another element's is another atom.
#[test]
fn a_contract_s_domain_of_a_computed_operand_is_the_body_s() {
    let bounds = "  requires i < 4_u64;\n  requires 9_u64 <= rows^.len;\n";
    let element = |at: &str, body: &str| {
        format!(
            "fn probe({ROWS}, x: u64) -> r: u64 reads(rows) contract {{\n  define at = {at};\n{bounds}  requires at < rows^.len;\n  requires rows^[at].len +defined x;\n}} {{\n{body}  let n = rows^[at].len;\n  return n + x;\n}}\n"
        )
    };
    let sum = |body: &str| {
        format!(
            "fn probe(i: u64, x: u64) -> r: u64 pure contract {{\n  define next = i + 1_u64;\n  requires i < 4_u64;\n  requires next +defined x;\n}} {{\n{body}  return next + x;\n}}\n"
        )
    };
    let called = |index: &str| {
        format!(
            "{}\nfn outer(rows: &[Slots<u8, 8>], x: u64) -> r: u64 reads(rows) contract {{\n  requires 9_u64 <= rows^.len;\n  requires rows^[4_u64].len +defined x;\n}} {{\n  return probe(rows: rows, i: {index}, x: x);\n}}\n",
            element("i + 1_u64", "  let at = i + 1_u64;\n")
        )
    };
    let mut programs = Vec::new();
    for at in ["i + 1_u64", "i * 2_u64", "4_u64 - i", "iand(i, 3_u64)"] {
        let same = format!("  let at = {at};\n");
        programs.push((format!("the element at {at}"), element(at, &same), Accepted));
        let other = format!("  let one = {at};\n  let at = one + 1_u64;\n");
        programs.push((
            format!("the element after {at}"),
            element(at, &other),
            Rejected("OP-17", "n + x"),
        ));
    }
    programs.push((
        "a sum".to_owned(),
        sum("  let next = i + 1_u64;\n"),
        Accepted,
    ));
    programs.push((
        "another sum".to_owned(),
        sum("  let next = i + 2_u64;\n"),
        Rejected("OP-17", "next + x"),
    ));
    programs.push(("a caller's element".to_owned(), called("3_u64"), Accepted));
    programs.push((
        "another of a caller's".to_owned(),
        called("2_u64"),
        Rejected("REL-6", ""),
    ));
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [OP-17] a contract that reads the element at a sum of converted values
/// says nothing of the domain the body computes it in.
#[test]
fn a_body_owes_the_converted_sum_its_contract_reads() {
    let source = |bound: &str, body: &str| {
        probe(&format!("  define sum = i * 2_u8;\n  define at = cvt::<u8, u64>(sum);\n{bound}  requires 600_u64 <= rows^.len;\n  requires rows^[at].len == 1_u64;\n"), body).replace("i: u64", "i: u8")
    };
    let narrow = "  let n = i * 2_u8;\n";
    assert_verdicts(&[
        ("in u8", source("", narrow), Rejected("OP-17", "")),
        (
            "in u8, its domain required",
            source("  requires i <= 10_u8;\n", narrow),
            Accepted,
        ),
        (
            "in u64",
            source(
                "",
                "  let wide = cvt::<u8, u64>(i);\n  let n = wide * 2_u64;\n",
            ),
            Accepted,
        ),
    ]);
}

/// A bound a rejection states is one that can be written: a constant the
/// values' own type does not hold is a literal of a wider one.
#[test]
fn a_bound_beyond_a_narrow_value_s_type_is_a_literal() {
    let source = probe("  define wide = cvt::<u8, u64>(i);\n  define at = 1000_u64 - wide;\n  requires rows^[at].len == 1_u64;\n", "").replace("i: u64", "i: u8") + MAIN;
    let failure = decided(&source).expect_err(&source);
    let text = failure.to_string();
    assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
    assert_eq!(
        field(&text, "instance"),
        "band(i <= 1000_u64, 1001_u64 <= rows^.len + i)",
        "{text}"
    );
}

/// A range fact over the elements below a computed subscript reaches a call
/// that owes the same clause at the same sum.
#[test]
fn a_range_fact_at_a_computed_subscript_reaches_a_call() {
    let need = "fn need(source: &[Slots<u64, 8>], at: u64) -> r: u64 pure contract {\n  requires at < source^.len;\n  requires forall small(k in 0_u64..source^[at].len): source^[at][k] <= 3_u64;\n} {\n  return 0_u64;\n}\n\n";
    let clause = "  requires forall small(k in 0_u64..source^[at].len): source^[at][k] <= 3_u64;\n";
    // It names the element and bounds none of its values.
    let named = "  requires forall held(k in 0_u64..0_u64): source^[at][k] <= 3_u64;\n";
    let call = |sum: &str, clause: &str| {
        format!(
            "{need}fn probe(source: &[Slots<u64, 8>], i: u64) -> r: u64 pure contract {{\n  define at = {sum};\n  requires i < 3_u64;\n  requires at < source^.len;\n{clause}}} {{\n  let spot = {sum};\n  return need(source: source, at: spot);\n}}\n"
        )
    };
    let mut programs = Vec::new();
    for sum in ["i + 0_u64", "i + 1_u64", "i * 2_u64", "10_u64 - i"] {
        programs.push((sum, call(sum, clause), Accepted));
        programs.push((sum, call(sum, named), Rejected("REL-6", "")));
    }
    assert_verdicts(&programs);
}

/// [EFF-5] a function names a place at a computed index where the index it
/// passes on is that value, however the body computes it: an index the body
/// gives another value later, or computes otherwise, selects a place the
/// function does not name.
#[test]
fn a_function_names_the_place_it_passes_on_at_a_computed_index() {
    let source = |row: &str, named: &str, body: &str| {
        format!(
            "fn need(v: &Array<u64, 8>, at: u64) -> r: u64 pure contract {{\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn probe(v: &Array<u64, 8>, w: &Slots<u64, 7>, i: u64) -> r: u64 {row} contract {{\n  define at = {named};\n  requires i < 3_u64;\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n{body}  return need(v: v, at: spot);\n}}\n"
        )
    };
    let refused = Rejected("EFF-5", "");
    let programs = [
        ("i + 0_u64", "  let spot = i;\n", Accepted),
        ("i + 1_u64", "  let one = 1_u64;\n  let spot = one + i;\n", Accepted),
        ("i + 1_u64", "  let spot = i + 2_u64;\n", refused),
        ("i * 2_u64", "  let more = i * 3_u64;\n  let spot = more - i;\n", Accepted),
        ("i * 2_u64", "  let spot = i;\n", refused),
        ("i + 1_u64", "  let spot = i + 1_u64;\n  set i = 0_u64;\n", Accepted),
        ("i + 0_u64", "  set i = 0_u64;\n  let spot = i + 1_u64;\n", refused),
        ("i + 0_u64", "  let spot = i;\n  set spot = 2_u64;\n", refused),
        (
            "i + 0_u64",
            "  let spot = i;\n  for (k in 0_u64..2_u64) {\n    let seen = need(v: v, at: spot);\n    set spot = 0_u64;\n  }\n",
            refused,
        ),
    ]
    .into_iter()
    .map(|(named, body, expected)| (body, source("pure", named, body), expected))
    .chain([(
        "a length",
        source("reads(w.len)", "w^.len", "  let spot = w^.len;\n"),
        Accepted,
    )])
    .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [EFF-5, REF-1] what a reference parameter reads is the value the contract
/// names only until a `set` rebinds the parameter, on any path to the read and
/// in an earlier iteration too. A value read before keeps its name.
#[test]
fn a_read_through_a_rebound_parameter_is_not_the_value_its_contract_names() {
    let source = |named: &str, body: &str| {
        format!(
            "fn need(v: &Array<u64, 8>, at: u64) -> r: u64 pure contract {{\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn probe(v: &Array<u64, 8>, p: &u64, w: &Slots<u64, 7>, f: Bool) -> r: u64 reads(p), reads(w.len) contract {{\n  define at = {named};\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  let first = p^;\n  let second = w^.len;\n  let zero = 0_u64;\n  let other = slots_new::<u64, 7>();\n{body}}}\n"
        )
    };
    let (referent, length) = ("p^", "w^.len");
    let refused = Rejected("EFF-5", "");
    let programs = [
        (
            "a referent read before",
            referent,
            "  let spot = p^;\n  set p = &zero;\n  return need(v: v, at: spot);\n",
            Accepted,
        ),
        (
            "a length read before",
            length,
            "  let spot = w^.len;\n  set w = &other;\n  return need(v: v, at: spot);\n",
            Accepted,
        ),
        (
            "a referent read after",
            referent,
            "  set p = &zero;\n  let spot = p^;\n  return need(v: v, at: spot);\n",
            refused,
        ),
        (
            "a length read after",
            length,
            "  set w = &other;\n  let spot = w^.len;\n  return need(v: v, at: spot);\n",
            refused,
        ),
        (
            "a referent passed after",
            referent,
            "  set p = &zero;\n  return need(v: v, at: p^);\n",
            refused,
        ),
        (
            "a length passed after",
            length,
            "  set w = &other;\n  return need(v: v, at: w^.len);\n",
            refused,
        ),
        (
            "rebound on one path",
            referent,
            "  if f {\n    set p = &zero;\n  }\n  let spot = p^;\n  return need(v: v, at: spot);\n",
            refused,
        ),
        (
            "rebound in an earlier iteration",
            referent,
            "  for (k in 0_u64..2_u64) {\n    let spot = p^;\n    if spot < 8_u64 {\n      let seen = need(v: v, at: spot);\n    }\n    set p = &zero;\n  }\n  return 0_u64;\n",
            refused,
        ),
    ]
    .map(|(name, named, body, expected)| (name, source(named, body), expected));
    assert_verdicts(&programs);
}

/// [EFF-5, OWN-7] a position names a place by the value it holds: the one a
/// join gives where every path gives it the same, and the result of an
/// operation that is no sum, in a clause, in the body, or in both.
#[test]
fn a_position_names_a_place_by_its_value_however_it_was_computed() {
    let source = |named: &str, body: &str| {
        format!(
            "fn need(v: &Array<u64, 8>, at: u64) -> r: u64 pure contract {{\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn low(v: &Array<u64, 8>, small: u8) -> r: u64 pure contract {{\n  define wide = cvt::<u8, u64>(small);\n  define at = iand(wide, 3_u64);\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn probe(v: &Array<u64, 8>, i: u64, small: u8, f: Bool) -> r: u64 pure contract {{\n  define wide = cvt::<u8, u64>(small);\n  define sum = i + 1_u64;\n  define at = {named};\n  requires i < 8_u64;\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n{body}}}\n"
        )
    };
    let refused = Rejected("EFF-5", "");
    let joined = |other: &str| {
        format!(
            "  let spot = 0_u64;\n  if f {{\n    set spot = i;\n  }} else {{\n    set spot = {other};\n  }}\n  return need(v: v, at: spot);\n"
        )
    };
    let masked =
        |mask: &str| format!("  let spot = iand(i, {mask});\n  return need(v: v, at: spot);\n");
    let summed = |by: &str| {
        format!(
            "  let other = {by} + i;\n  let spot = iand(other, 3_u64);\n  return need(v: v, at: spot);\n"
        )
    };
    let given = "  return low(v: v, small: small);\n";
    let programs = [
        (
            "one value on both paths",
            "i + 0_u64",
            joined("i"),
            Accepted,
        ),
        (
            "one value computed in two ways",
            "i + 0_u64",
            joined("0_u64 + i"),
            Accepted,
        ),
        ("two values", "i + 0_u64", joined("1_u64"), refused),
        (
            "a mask in the body",
            "iand(i, 3_u64)",
            masked("3_u64"),
            Accepted,
        ),
        ("another mask", "iand(i, 3_u64)", masked("1_u64"), refused),
        (
            "a mask of one sum",
            "iand(sum, 3_u64)",
            summed("1_u64"),
            Accepted,
        ),
        (
            "a mask of another sum",
            "iand(sum, 3_u64)",
            summed("2_u64"),
            refused,
        ),
        (
            "a mask in both clauses",
            "iand(wide, 3_u64)",
            given.to_owned(),
            Accepted,
        ),
        (
            "another mask in the clause",
            "iand(wide, 1_u64)",
            given.to_owned(),
            refused,
        ),
    ]
    .map(|(name, named, body, expected)| (name, source(named, &body), expected));
    assert_verdicts(&programs);
}

/// [EFF-5] a contract read at a position an operation computes is compared
/// with what another argument writes as any read is.
#[test]
fn a_read_at_a_computed_position_meets_another_argument_s_write() {
    let source = |target: &str| {
        format!(
            "fn put(v: &Array<u64, 8>, i: u64, x: &u64) -> r: unit writes(x) contract {{\n  define at = iand(i, 3_u64);\n  requires at < 8_u64;\n  requires v^[at] <= 18446744073709551615_u64;\n}} {{\n  set x^ = 0_u64;\n  return unit;\n}}\n\nfn probe(i: u64) -> r: unit pure {{\n  let v = array_filled::<u64, 8>(value: 1_u64);\n  let other = 0_u64;\n  let at = iand(i, 3_u64);\n  put(v: &v, i: i, x: &{target});\n  return unit;\n}}\n"
        )
    };
    assert_verdicts(&[
        ("another root", source("other"), Accepted),
        ("the run read", source("v[5_u64]"), Rejected("EFF-5", "")),
    ]);
}

/// [REL-6] a requirement a call does not prove names the subscript as its
/// clause computes it from the arguments.
#[test]
fn an_unproved_computed_subscript_is_spelled_as_written() {
    for (define, instance) in [
        ("i * 2_u64", "rows^[i * 2_u64].len == 1_u64"),
        ("10_u64 - i", "rows^[10_u64 - i].len == 1_u64"),
    ] {
        let source = format!(
            "fn need({ROWS}) -> r: u64 pure contract {{\n  define at = {define};\n  requires i <= 10_u64;\n  requires at < rows^.len;\n  requires rows^[at].len == 1_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn probe({ROWS}) -> r: u64 pure contract {{\n  requires i <= 10_u64;\n  requires 21_u64 <= rows^.len;\n  requires forall held(k in 0_u64..0_u64): rows^[k].len == 1_u64;\n}} {{\n  return need(rows: rows, i: i);\n}}\n{MAIN}"
        );
        let failure = decided(&source).expect_err(&source);
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-6"), "{text}");
        assert_eq!(field(&text, "instance"), instance, "{text}");
    }
}

/// [REL-6, DIAG-1] an operation a requirement applies is spelled as its
/// clause writes it over the arguments, in the instance and in the guard the
/// repair offers, alone and below a subscript.
#[test]
fn an_unproved_operation_is_spelled_as_written() {
    let mut wrong = Vec::new();
    for sum in ["i", "i + 1_u64", "i * 2_u64", "10_u64 - i"] {
        for (clause, instance) in [
            ("low == 1_u64", format!("iand({sum}, 7_u64) == 1_u64")),
            (
                "rows^[low].len == 1_u64",
                format!("rows^[iand({sum}, 7_u64)].len == 1_u64"),
            ),
        ] {
            let contract = format!(
                "  define sum = {sum};\n  define low = iand(sum, 7_u64);\n  requires i <= 10_u64;\n  requires low < rows^.len;\n"
            );
            let source = format!(
                "fn need({ROWS}) -> r: u64 pure contract {{\n{contract}  requires {clause};\n}} {{\n  return 0_u64;\n}}\n\nfn probe({ROWS}) -> r: u64 pure contract {{\n{contract}  requires forall held(k in 0_u64..0_u64): rows^[k].len == 1_u64;\n}} {{\n  return need(rows: rows, i: i);\n}}\n{MAIN}"
            );
            let text = decided(&source).expect_err(&source).to_string();
            if field(&text, "instance") != instance
                || !text.contains(&format!("with `if {instance} {{"))
            {
                wrong.push(format!("{instance}: {text}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-2, CONST-2, STATE-3] a named constant's integer, a field of one
/// included, is the literal it holds where a row is applied to it, so a
/// contract and a body that write the one and the other compute one value.
#[test]
fn a_named_constant_in_an_operand_is_the_integer_it_holds() {
    let source = |contract: &str, body: &str| {
        format!(
            "struct Masks {{\n  low: u64;\n  high: u64;\n}}\n\nconst two: u64 = 2_u64;\n\nconst three: u64 = 3_u64;\n\nconst masks: Masks = Masks(low: 2_u64, high: 3_u64);\n\nconst table: Array<u64, 2> =[2_u64, 3_u64];\n\nfn need(left: u64) -> r: u64 pure contract {{\n  requires left == 1_u64;\n}} {{\n  return left;\n}}\n\nfn probe(i: u64) -> r: u64 pure contract {{\n  define low = iand(i, {contract});\n  requires low == 1_u64;\n}} {{\n  let low = iand(i, {body});\n  return need(left: low);\n}}\n"
        )
    };
    let mut programs = Vec::new();
    let twos = ["2_u64", "two", "masks.low", "table[0_u64]"];
    for (contract, other) in [
        ("2_u64", "table[1_u64]"),
        ("two", "masks.high"),
        ("masks.low", "three"),
    ] {
        for body in twos {
            programs.push((contract, source(contract, body), Accepted));
        }
        programs.push((contract, source(contract, other), Rejected("REL-6", "")));
    }
    assert_verdicts(&programs);
}

const NODES: &str =
    "public struct Node {\n  public readonly count: u64;\n  public tag: u64;\n}\n\n";

/// A loop to `end` whose body is `body`, in a function of the row `row`.
fn looped(row: &str, bounds: &str, end: &str, body: &str) -> String {
    format!(
        "fn probe(nodes: &[Node], b: &[u8], a: &[Slots<u8, 8>], c: &[Slots<u8, 8>], d: &[u64], i: u64) -> r: u64 {row} contract {{\n{bounds}}} {{\n  let n = 0_u64;\n  for (k in 0_u64..{end}) {{\n{body}    set n = n +wrap 1_u64;\n  }}\n  return n;\n}}\n"
    )
}

/// [GRAM-13, STATE-5] under the specification a counted loop's endpoint is any `u64` atom, whose
/// places' subscripts owe their bounds, and its value bounds the binder.
#[test]
fn a_counted_endpoint_is_any_value() {
    let bounds = "  requires b^.len < nodes^.len;\n  requires b^.len < a^.len;\n  requires i < c^.len;\n  requires i < nodes^.len;\n  requires c^[i].len < a^.len;\n";
    let below = "    let byte = a^[b^.len][k];\n";
    let mut found = Vec::new();
    for (row, bounds, end, body, accepted) in [
        (
            "reads(nodes), reads(b.len)",
            bounds,
            "nodes^[b^.len].count",
            "",
            true,
        ),
        (
            "reads(nodes), reads(b.len)",
            bounds,
            "nodes^[b^.len].tag",
            "",
            true,
        ),
        ("reads(nodes[i].tag)", bounds, "nodes^[i].tag", "", true),
        (
            "reads(b.len), reads(a)",
            bounds,
            "a^[b^.len].len",
            below,
            true,
        ),
        (
            "reads(a), reads(c[i].len)",
            bounds,
            "a^[c^[i].len].len",
            "",
            true,
        ),
        ("reads(d[i])", "  requires i < d^.len;\n", "d^[i]", "", true),
        (
            "reads(b.len), reads(d)",
            "  requires b^.len < d^.len;\n",
            "d^[b^.len]",
            "",
            true,
        ),
        (
            "reads(nodes), reads(b.len)",
            "  requires i < c^.len;\n",
            "nodes^[b^.len].count",
            "",
            false,
        ),
        (
            "reads(d[i])",
            "  requires i < c^.len;\n",
            "d^[i]",
            "",
            false,
        ),
        (
            "reads(b.len), reads(d)",
            "  requires i < d^.len;\n",
            "d^[b^.len]",
            "",
            false,
        ),
        (
            "reads(a), reads(c[i].len)",
            "  requires i < c^.len;\n",
            "a^[c^[i].len].len",
            "",
            false,
        ),
        (
            "reads(b.len), reads(a), reads(c[i].len)",
            bounds,
            "a^[c^[i].len].len",
            below,
            false,
        ),
    ] {
        let (verdict, text) = module_verdict_of(NODES, &looped(row, bounds, end, body));
        let right = verdict == accepted
            && (accepted
                || (text.starts_with("rejected")
                    && text.contains("Decided")
                    && text.contains("OP-4")));
        if !right {
            found.push(format!("{end} {body} should be {accepted}: {text}"));
        }
    }
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// A counted loop's endpoint may measure a place below a nested subscript
/// [GRAM-13, STATE-5].
#[test]
fn an_endpoint_below_a_nested_subscript_is_accepted() {
    let source = format!(
        "fn probe(a: &[Slots<u8, 8>], c: &[Slots<u8, 8>], i: u64) -> r: u64 reads(a), reads(c) contract {{\n  requires i < c^.len;\n  requires c^[i].len < a^.len;\n}} {{\n  let n = 0_u64;\n  for (k in 0_u64..a^[c^[i].len].len) {{\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n}}\n{MAIN}"
    );
    let verdict = judge(&source);
    assert!(verdict.is_ok(), "{verdict:?}");
}
