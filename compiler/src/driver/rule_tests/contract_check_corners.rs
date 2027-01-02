//! Corners of the contract judgments, each verdict read from the specification's own rules: nested
//! subscripts in local invariants [REL-3, REL-6], definitions of one [REL-1], contradictory
//! contracts [CALL-6], a contract's operands [REL-2, STATE-3], a counted loop's endpoints [STATE-5]
//! and result names [TYPE-6].

use super::contract_subscript_corners::Expected::{Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use super::{MAIN, assert_accepted, judge, rejected, span};

const SPAN: &str = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";
/// `rows` are at most 8 long by their type, so `a`'s 9 elements bound every
/// length of `b`'s.
const HEAD: &str = "a: &Array<Slots<u8, 8>, 9>, b: &[Slots<u8, 8>], i: u64, j: u64";
const READ: &str = "a^[b^[i].len].len";

fn probe(head: &str, row: &str, contract: &str, body: &str) -> String {
    format!(
        "fn probe({head}) -> r: u64 {row} contract {{\n{contract}}} {{\n{body}  return 0_u64;\n}}\n"
    )
}

/// [REL-3, STATE-3] a local invariant reads the current values: a write of
/// the inner element makes the nested read another element's, and one of
/// another element leaves it.
#[test]
fn a_nested_local_invariant_reads_the_current_elements() {
    let contract = format!(
        "  requires i < b^.len;\n  requires j < b^.len;\n  requires i != j;\n  requires b^[i].len < 8_u64;\n  requires b^[j].len < 8_u64;\n  requires {READ} <= 3_u64;\n"
    );
    let around = |at: &str, most: &str| {
        probe(
            HEAD,
            "writes(b)",
            &contract,
            &format!(
                "  invariant before: {READ} <= 3_u64;\n  place_back(window: &b^[{at}], value: 1_u8);\n  invariant after: {READ} <= {most};\n"
            ),
        )
    };
    assert_verdicts(&[
        (
            "the inner element written",
            around("i", "3_u64"),
            Rejected("REL-6", ""),
        ),
        (
            "the inner element written, the type's bound",
            around("i", "8_u64"),
            Accepted,
        ),
        ("another element written", around("j", "3_u64"), Accepted),
    ]);
}

/// [REL-3, REL-6] the invariant in a loop over the inner run, and in each
/// instance of a generic function.
#[test]
fn a_nested_local_invariant_in_a_loop_and_in_a_generic_function() {
    let looped = |outer: &str| {
        format!(
            "fn probe(a: {outer}, b: &[Slots<u8, 8>]) -> r: u64 reads(b.len) {{\n  let n = 0_u64;\n  for (k in 0_u64..b^.len) {{\n    invariant low: 0_u64 <= a^[b^[k].len].len;\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n}}\n"
        )
    };
    let generic = |bound: &str, most: &str| {
        format!(
            "fn probe<const n: u64>(a: &Array<Slots<u8, 8>, n>, b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n{bound}}} {{\n  invariant low: {READ} <= {most};\n  return 0_u64;\n}}\n\nfn user(a: &Array<Slots<u8, 8>, 9>, c: &Array<Slots<u8, 8>, 12>, b: &[Slots<u8, 8>]) -> r: u64 reads(b.len) {{\n  if 0_u64 < b^.len {{\n    let first = probe::<9>(a: a, b: b, i: 0_u64);\n    return probe::<12>(a: c, b: b, i: 0_u64);\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    let wide = "  requires 9_u64 <= n;\n";
    assert_verdicts(&[
        ("in a loop", looped("&Array<Slots<u8, 8>, 9>"), Accepted),
        (
            "in a loop, unbounded",
            looped("&[Slots<u8, 8>]"),
            Rejected("REL-6", "[b^[k].len]"),
        ),
        ("generic", generic(wide, "8_u64"), Accepted),
        (
            "generic, underived",
            generic(wide, "3_u64"),
            Rejected("REL-6", ""),
        ),
        (
            "generic, unbounded",
            generic("", "8_u64"),
            Rejected("REL-6", "[b^[i].len]"),
        ),
    ]);
}

/// [REL-1] a definition's name stands for what it states, so a clause that
/// names it has the verdict of the clause written out: a relation, a value, a
/// routed clause, and the paths a call holds apart [EFF-5].
#[test]
fn a_nested_definition_has_the_verdict_of_the_clause_written_out() {
    let bounds = "  requires i < b^.len;\n";
    let mut programs = Vec::new();
    for (name, define, clause, written) in [
        (
            "a relation",
            "  define small = a^[b^[i].len].len <= 3_u64;\n",
            "  requires small;\n",
            "  requires a^[b^[i].len].len <= 3_u64;\n",
        ),
        (
            "a value",
            "  define width = a^[b^[i].len].len;\n",
            "  requires width <= 3_u64;\n",
            "  requires a^[b^[i].len].len <= 3_u64;\n",
        ),
    ] {
        programs.push((
            format!("{name}, defined"),
            probe(HEAD, "pure", &format!("{define}{bounds}{clause}"), ""),
            Accepted,
        ));
        programs.push((
            format!("{name}, written out"),
            probe(HEAD, "pure", &format!("{bounds}{written}"), ""),
            Accepted,
        ));
    }
    let routed = |define: &str, clause: &str, value: &str| {
        format!(
            "fn probe({HEAD}) -> r: Option<u64> pure contract {{\n{define}{bounds}  ensures when Some(value: v): v <= {clause};\n}} {{\n  return Some<u64>(value: {value});\n}}\n"
        )
    };
    let width = "  define width = a^[b^[i].len].len;\n";
    programs.push((
        "a route, defined".to_owned(),
        routed(width, "width", "0_u64"),
        Accepted,
    ));
    programs.push((
        "a route, written out".to_owned(),
        routed("", READ, "0_u64"),
        Accepted,
    ));
    programs.push((
        "a route, defined, underived".to_owned(),
        routed(width, "width", "1_u64"),
        Rejected("REL-6", ""),
    ));
    let run = "&[Slots<u8, 8>]";
    let called = |define: &str, clause: &str, b: &str| {
        format!(
            "fn push(a: {run}, b: {run}, i: u64) -> r: u64 writes(b) contract {{\n{define}  requires i < b^.len;\n  requires b^[i].len < 8_u64;\n  requires 8_u64 < a^.len;\n  ensures r <= {clause};\n}} {{\n  place_back(window: &b^[i], value: 1_u8);\n  return 0_u64;\n}}\n\nfn probe(a: {run}, b: {run}) -> r: u64 writes(a), writes(b) contract {{\n  requires 8_u64 < a^.len;\n  requires 0_u64 < b^.len;\n  requires b^[0_u64].len < 8_u64;\n  requires a^[0_u64].len < 8_u64;\n}} {{\n  place_back(window: &a^[0_u64], value: 1_u8);\n  return push(a: a, b: {b}, i: 0_u64);\n}}\n"
        )
    };
    programs.push((
        "two runs, defined".to_owned(),
        called(width, "width", "b"),
        Accepted,
    ));
    programs.push((
        "two runs, written out".to_owned(),
        called("", READ, "b"),
        Accepted,
    ));
    let one = |define: &str, clause: &str| {
        called(define, clause, "a")
            .replace("  place_back(window: &a^[0_u64], value: 1_u8);\n", "")
            .replace("writes(a), writes(b) contract", "writes(a) contract")
    };
    programs.push((
        "one run twice, defined".to_owned(),
        one(width, "width"),
        Rejected("EFF-5", ""),
    ));
    programs.push((
        "one run twice, written out".to_owned(),
        one("", READ),
        Rejected("EFF-5", ""),
    ));
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

const LEAST: &str = "requires 5_u64 <= x;";
const PAIR: [&str; 2] = ["ensures r <= 3_u64;", "ensures x <= r;"];

/// The verdicts of `programs`, `true` where CALL-6 rejects at `op`'s
/// declaration and `false` where the program is accepted.
fn assert_contradictory(programs: &[(String, String, bool)]) {
    let wrong = programs
        .iter()
        .filter_map(|(name, source, contradictory)| {
            let source = format!("{source}{MAIN}");
            let verdict = judge(&source);
            let right = match &verdict {
                Ok(()) => !contradictory,
                Err(failure) => {
                    *contradictory
                        && failure.rule_id() == Some("CALL-6")
                        && source[span(failure)].contains("op(")
                }
            };
            (!right).then(|| {
                format!("== {name}: contradictory should be {contradictory}: {verdict:?}\n{source}")
            })
        })
        .collect::<Vec<_>>();
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        programs.len(),
        wrong.join("\n")
    );
}

/// The member `op` of `interface Step{parameters}` with `clauses`.
fn member(parameters: &str, head: &str, result: &str, row: &str, clauses: &[&str]) -> String {
    let clauses = clauses
        .iter()
        .map(|clause| format!("    {clause}\n"))
        .collect::<String>();
    format!(
        "{SPAN}interface Step{parameters} {{\n  fn op({head}) -> {result} {row} contract {{\n{clauses}  }};\n}}\n"
    )
}

/// [CALL-6] a declaration's verdict does not depend on the other parameters
/// it has, their types or what its row writes.
#[test]
fn a_contradictory_contract_is_found_whatever_its_signature() {
    let mut programs = Vec::new();
    for (parameters, more, row) in [
        ("", "w: &Slots<u8, 8>", "writes(w)"),
        ("", "w: Slots<u8, 8>", "pure"),
        ("", "w: Box<u64>", "pure"),
        ("", "w: Array<u64, 4>", "pure"),
        ("", "w: Option<u64>", "pure"),
        ("", "w: Option<Box<u64>>", "pure"),
        ("", "w: &[Slots<u8, 8>], k: u64", "writes(w[k])"),
        ("", "w: &Span", "writes(w)"),
        ("", "w: Span", "pure"),
        ("", "w: &Ring<u64>", "writes(w)"),
        ("", "w: &Paged<u64>", "writes(w)"),
        ("<T: drop>", "w: T", "pure"),
        ("<T: drop>", "w: &[T]", "writes(w)"),
        ("<T>", "w: &T", "reads(w)"),
    ] {
        let head = format!("x: u64, {more}");
        let name = format!("{parameters} {more} {row}");
        programs.push((
            name.clone(),
            member(parameters, &head, "r: u64", row, &[LEAST, PAIR[0], PAIR[1]]),
            true,
        ));
        programs.push((
            format!("{name}, consistent"),
            member(parameters, &head, "r: u64", row, &[LEAST, PAIR[1]]),
            false,
        ));
    }
    assert_contradictory(&programs);
}

/// [CALL-6, REL-3] the invariant of a payload's type holds where the result
/// holds the payload's variant, so it counts for that route alone; a second
/// result's counts for a contract with no route.
#[test]
fn a_payload_type_s_invariant_counts_for_its_own_route() {
    let result = "r: Result<Span, u64>";
    let programs = [
        (
            "the payload's route",
            member(
                "",
                "x: u64",
                result,
                "pure",
                &["ensures when Ok(value: s): s.end < s.start;"],
            ),
            true,
        ),
        (
            "the other route",
            member(
                "",
                "x: u64",
                result,
                "pure",
                &["ensures when Err(error: e): x <= e;"],
            ),
            false,
        ),
        (
            "an option's payload",
            member(
                "",
                "x: u64",
                "r: Option<Span>",
                "pure",
                &["ensures when Some(value: s): s.end < s.start;"],
            ),
            true,
        ),
        (
            "the second result",
            member(
                "",
                "x: u64",
                "(r: u64, s: Span)",
                "pure",
                &["ensures s.end < s.start;"],
            ),
            true,
        ),
        (
            "the second result, consistent",
            member(
                "",
                "x: u64",
                "(r: u64, s: Span)",
                "pure",
                &["ensures s.start <= r;"],
            ),
            false,
        ),
    ];
    assert_contradictory(
        &programs.map(|(name, source, expected)| (name.to_owned(), source, expected)),
    );
}

/// [CALL-6, DER-1] what the problem holds beside the clauses' comparisons: a
/// result type's range, and a second version of an element the row writes.
#[test]
fn a_result_type_s_range_and_a_written_element_s_version_count() {
    let lengths = [
        "requires 0_u64 < v^.len;",
        "requires 5_u64 <= v^[0_u64].len;",
        "ensures v^[0_u64].len <= 3_u64;",
    ];
    let head = "v: &[Slots<u8, 8>]";
    let programs = [
        (
            "above the result type's range",
            member(
                "",
                "x: u64",
                "r: u64",
                "pure",
                &["ensures 18446744073709551615_u64 < r;"],
            ),
            true,
        ),
        (
            "the result type's greatest value",
            member(
                "",
                "x: u64",
                "r: u64",
                "pure",
                &["ensures 18446744073709551615_u64 <= r;"],
            ),
            false,
        ),
        (
            "a changed element",
            member("", head, "r: u64", "writes(v)", &lengths),
            false,
        ),
    ];
    assert_contradictory(
        &programs.map(|(name, source, expected)| (name.to_owned(), source, expected)),
    );
}

/// [CALL-6] a function parameter's signature declares a contract as a
/// function does.
#[test]
fn a_function_parameter_s_contract_is_judged() {
    let formal = |clauses: &[&str]| {
        let clauses = clauses
            .iter()
            .map(|clause| format!("  {clause}\n"))
            .collect::<String>();
        format!(
            "fn take<fn op(x: u64) -> r: u64 pure contract {{\n{clauses}}}>(y: u64) -> z: u64 pure {{\n  return y;\n}}\n"
        )
    };
    let programs = [
        (
            "with a requirement",
            formal(&[LEAST, PAIR[0], PAIR[1]]),
            true,
        ),
        (
            "the postconditions alone",
            formal(&["ensures r < x;", "ensures x <= r;"]),
            true,
        ),
        ("consistent", formal(&[LEAST, PAIR[1]]), false),
        (
            "its requirements alone",
            formal(&[
                LEAST,
                "requires x <= 3_u64;",
                PAIR[0],
                "ensures 5_u64 <= r;",
            ]),
            false,
        ),
    ];
    assert_contradictory(
        &programs.map(|(name, source, expected)| (name.to_owned(), source, expected)),
    );
}

/// [REL-2, STATE-2] a sum written in an operand is no step of the program: a
/// contract that applies a row to one states nothing of the sum's domain, so
/// requirements under which it has no value of its type are not
/// contradictory, neither for CALL-6 nor for what the body owes.
#[test]
fn an_operand_out_of_its_type_contradicts_nothing() {
    let mut contracts = Vec::new();
    let mut bodies = Vec::new();
    for (sum, bound) in [
        ("10_u64 - x", "requires 11_u64 <= x;"),
        ("x * 2_u64", "requires 9223372036854775808_u64 <= x;"),
        ("x + 1_u64", "requires 18446744073709551615_u64 <= x;"),
        ("3_u64 * x", "requires 9223372036854775808_u64 <= x;"),
    ] {
        let define = format!("define sum = {sum};");
        let clauses = [
            define.as_str(),
            "define low = iand(sum, 7_u64);",
            bound,
            "requires low <= 3_u64;",
        ];
        let with = |more: &[&'static str]| {
            member(
                "",
                "x: u64",
                "r: u64",
                "pure",
                &[&clauses[..], more].concat(),
            )
        };
        contracts.push((
            format!("{sum}, contradictory postconditions"),
            with(&["ensures r <= 3_u64;", "ensures 4_u64 <= r;"]),
            true,
        ));
        contracts.push((
            format!("{sum}, one postcondition"),
            with(&["ensures r <= 3_u64;"]),
            false,
        ));
        let lines = clauses
            .iter()
            .map(|clause| format!("  {clause}\n"))
            .collect::<String>();
        bodies.push((sum, format!("{NEED}fn probe(x: u64) -> r: u64 pure contract {{\n{lines}}} {{\n  return need(left: 0_u64, right: 1_u64);\n}}\n"), Rejected("REL-6", "")));
    }
    assert_contradictory(&contracts);
    assert_verdicts(&bodies);
}

const NEED: &str = "fn need(left: u64, right: u64) -> r: u64 pure contract {\n  requires left == right;\n} {\n  return left;\n}\n\n";

/// [STATE-3] sums at other rows, in either order, over two values and over a
/// named const, whose root holds one version everywhere: the body that
/// computes what the contract writes has the contract's value, and one that
/// uses another mask has not.
#[test]
fn an_operand_is_the_body_s_value_whatever_row_and_constant_it_has() {
    let mut programs = Vec::new();
    for (name, lines) in [
        (
            "an exclusive or",
            vec![("sum", "i * 2_u64"), ("low", "ixor(sum, 7_u64)")],
        ),
        (
            "the constant first",
            vec![("sum", "2_u64 * i"), ("low", "iand(sum, 7_u64)")],
        ),
        (
            "two values",
            vec![("sum", "i + j"), ("low", "iand(sum, 7_u64)")],
        ),
        (
            "a named const",
            vec![("sum", "i * two"), ("low", "iand(sum, 7_u64)")],
        ),
        (
            "the second operand",
            vec![("sum", "i * 2_u64"), ("low", "iand(7_u64, sum)")],
        ),
        (
            "a row of a row",
            vec![
                ("sum", "i * 2_u64"),
                ("mid", "iand(sum, 15_u64)"),
                ("next", "mid + 1_u64"),
                ("low", "iand(next, 7_u64)"),
            ],
        ),
        (
            "a named const alone",
            vec![("sum", "i + 0_u64"), ("low", "iand(i, two)")],
        ),
        (
            "a literal alone",
            vec![("sum", "i + 0_u64"), ("low", "iand(i, 2_u64)")],
        ),
        (
            "a sum used twice",
            vec![("sum", "i + 1_u64"), ("low", "ixor(sum, sum)")],
        ),
    ] {
        let write = |word: &str, lines: &[(&str, &str)]| {
            lines
                .iter()
                .map(|(name, value)| format!("  {word} {name} = {value};\n"))
                .collect::<String>()
        };
        let mut other = lines.clone();
        if let Some(last) = other.last_mut() {
            last.1 = "iand(i, 3_u64)";
        }
        let source = |computed: &[(&str, &str)]| {
            let unused = if computed == other {
                "  let kept = iand(sum, 1_u64);\n"
            } else {
                ""
            };
            format!(
                "const two: u64 = 2_u64;\n\n{NEED}fn probe(i: u64, j: u64) -> r: u64 pure contract {{\n{}  requires i <= 10_u64;\n  requires j <= 10_u64;\n  requires low == 1_u64;\n}} {{\n{}{unused}  return need(left: low, right: 1_u64);\n}}\n",
                write("define", &lines),
                write("let", computed)
            )
        };
        programs.push((name.to_owned(), source(&lines), Accepted));
        programs.push((
            format!("{name}, another row"),
            source(&other),
            Rejected("REL-6", ""),
        ));
    }
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [MSR-6, STATE-3] a const generic is one constant of its instance, in a
/// row's operand and in the sum below one.
#[test]
fn an_operand_over_a_const_generic_is_the_body_s_value() {
    let source = |sum: &str, mask: &str, computed: &str| {
        format!(
            "{NEED}fn probe<const n: u64>(i: u64) -> r: u64 pure contract {{\n  define sum = {sum};\n  define low = iand(sum, {mask});\n  requires n <= 10_u64;\n  requires i <= 10_u64;\n  requires low == 1_u64;\n}} {{\n  let sum = {sum};\n  let low = iand(sum, {computed});\n  return need(left: low, right: 1_u64);\n}}\n\nfn user(i: u64) -> r: u64 pure contract {{\n  define sum = i + 5_u64;\n  define low = iand(sum, 5_u64);\n  requires i <= 10_u64;\n  requires low == 1_u64;\n}} {{\n  let same = i + 5_u64;\n  return same;\n}}\n"
        )
    };
    assert_verdicts(&[
        ("the mask", source("i + 1_u64", "n", "n"), Accepted),
        ("the sum", source("i + n", "7_u64", "7_u64"), Accepted),
        (
            "another mask",
            source("i + n", "7_u64", "3_u64"),
            Rejected("REL-6", ""),
        ),
    ]);
}

/// [OP-7, OP-17, REL-2] a definition over a nested subscript is typed as one over
/// a plain subscript is, whether a clause names it or none does: a row's two
/// operands have one type, and a function call is no value of a relation.
#[test]
fn a_definition_above_a_nested_one_is_still_judged() {
    let mut wrong = Vec::new();
    for (value, accepted) in [
        ("iand(width, 1_u64)", true),
        ("iand(width, 1_u8)", false),
        ("least(x: width)", false),
    ] {
        for clause in ["", "  requires bad <= 3_u64;\n"] {
            for width in ["a^[i].len", READ] {
                let source = "fn least(x: u64) -> r: u64 pure {\n  return 0_u64;\n}\n\n".to_owned()
                    + &probe(
                        HEAD,
                        "pure",
                        &format!(
                            "  define width = {width};\n  define bad = {value};\n  requires i < b^.len;\n  requires i < 9_u64;\n{clause}"
                        ),
                        "",
                    )
                    + MAIN;
                let verdict = judge(&source);
                if verdict.is_ok() != accepted {
                    wrong.push(format!("{source}{verdict:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [STATE-3, CONST-2] a constant's root holds one version everywhere, so a
/// row applied to one is the same value in a contract and in the body,
/// whatever its type, its position, what is computed from it first and the
/// name it reaches the row by; an element that may be another integer is not.
#[test]
fn a_named_constant_is_one_value_wherever_an_operand_reads_it() {
    let constants = "const two: u64 = 2_u64;\n\nconst one: u32 = 1_u32;\n\nconst small: u8 = 6_u8;\n\nconst minus: i64 = -2_i64;\n\nconst table: Array<u64, 2> =[2_u64, 3_u64];\n\n";
    let source = |ty: &str, defines: &str, body: &str| {
        let (need, suffix) = (NEED.replace("u64", ty), format!("1_{ty}"));
        format!(
            "{constants}{need}fn probe(i: {ty}, k: u64) -> r: {ty} pure contract {{\n{defines}  requires k < 2_u64;\n  requires low == {suffix};\n}} {{\n{body}  return need(left: low, right: {suffix});\n}}\n"
        )
    };
    let mut programs = Vec::new();
    for (name, ty, lines, other) in [
        (
            "signed",
            "i64",
            vec![("low", "iand(i, minus)")],
            "iand(i, -3_i64)",
        ),
        (
            "the first operand",
            "u64",
            vec![("low", "iand(two, i)")],
            "iand(3_u64, i)",
        ),
        (
            "a shift's count",
            "u64",
            vec![("low", "ishl.wrap(i, one)")],
            "ishl.wrap(i, 2_u32)",
        ),
        (
            "converted first",
            "u64",
            vec![("wide", "cvt::<u8, u64>(small)"), ("low", "iand(i, wide)")],
            "iand(i, 3_u64)",
        ),
        (
            "complemented first",
            "u64",
            vec![("flip", "inot(two)"), ("low", "iand(i, flip)")],
            "iand(i, 3_u64)",
        ),
    ] {
        let write = |word: &str, lines: &[(&str, &str)]| {
            lines
                .iter()
                .map(|(name, value)| format!("  {word} {name} = {value};\n"))
                .collect::<String>()
        };
        let defines = write("define", &lines);
        programs.push((
            name.to_owned(),
            source(ty, &defines, &write("let", &lines)),
            Accepted,
        ));
        programs.push((
            format!("{name}, another"),
            source(ty, &defines, &format!("  let low = {other};\n")),
            Rejected("REL-6", ""),
        ));
    }
    let masked = "  define low = iand(i, two);\n";
    for (name, mask, expected) in [
        ("through a local", "two", Accepted),
        (
            "an element at a variable index",
            "table[k]",
            Rejected("REL-6", ""),
        ),
    ] {
        programs.push((
            name.to_owned(),
            source(
                "u64",
                masked,
                &format!("  let mask = {mask};\n  let low = iand(i, mask);\n"),
            ),
            expected,
        ));
    }
    for (name, argument, expected) in [
        ("an argument", "two", Accepted),
        ("another argument", "table[1_u64]", Rejected("REL-6", "")),
    ] {
        let callee = "fn take(i: u64, m: u64) -> r: u64 pure contract {\n  define low = iand(i, m);\n  requires low == 1_u64;\n} {\n  return i;\n}\n\n";
        let caller = format!(
            "fn probe(i: u64) -> r: u64 pure contract {{\n{masked}  requires low == 1_u64;\n}} {{\n  let mask = {argument};\n  return take(i: i, m: mask);\n}}\n"
        );
        programs.push((
            name.to_owned(),
            format!("{constants}{callee}{caller}"),
            expected,
        ));
    }
    let programs = programs
        .iter()
        .map(|(name, items, expected)| (name.as_str(), items.clone(), *expected))
        .collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [OP-7, OP-17, REL-2] each operand has the type its own expression has: a
/// conversion's result the written destination, a sum that of its operands,
/// a constant and a const generic the declared one. The verdict over a
/// nested read is the one over a plain read.
#[test]
fn a_computed_operand_over_a_nested_definition_has_its_own_type() {
    let mut wrong = Vec::new();
    for (value, cited) in [
        ("iand(narrow, 1_u8)", None),
        ("iand(narrow, 1_u64)", Some("1_u64")),
        ("iand(wide, 1_u64)", None),
        ("iand(wide, 1_u8)", Some("1_u8")),
        ("iand(sum, 1_u64)", None),
        ("iand(sum, 1_u8)", Some("1_u8")),
        ("iand(twice, 1_u8)", None),
        ("iand(twice, wide)", Some("wide")),
        ("iand(width, two)", None),
        ("iand(two, width)", None),
        ("iand(width, small)", Some("small")),
        ("iand(small, width)", Some("width")),
        ("iand(width, n)", None),
        ("iand(narrow, n)", Some("n")),
        ("ishl.wrap(narrow, count)", None),
        ("ishl.wrap(narrow, small)", Some("small")),
    ] {
        for clause in ["", "  requires low <= low;\n"] {
            for width in ["a^[i].len", READ] {
                let contract = format!(
                    "  define width = {width};\n  define narrow = cvt.wrap::<u64, u8>(width);\n  define wide = cvt::<u8, u64>(narrow);\n  define sum = width + 1_u64;\n  define twice = narrow * 2_u8;\n  define low = {value};\n  requires i < b^.len;\n  requires i < 9_u64;\n{clause}"
                );
                let source = "const two: u64 = 2_u64;\n\nconst small: u8 = 6_u8;\n\nconst count: u32 = 1_u32;\n\n".to_owned()
                    + &probe(HEAD, "pure", &contract, "").replace("fn probe(", "fn probe<const n: u64>(")
                    + MAIN;
                let verdict = judge(&source);
                let right = match (&verdict, cited) {
                    (Ok(()), None) => true,
                    (Err(failure), Some(cited)) => {
                        failure.rule_id() == Some("TYPE-5") && &source[span(failure)] == cited
                    }
                    _ => false,
                };
                if !right {
                    wrong.push(format!(
                        "{value} over {width}, expected {cited:?}: {verdict:?}\n{source}"
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}:\n{}", wrong.len(), wrong.join("\n"));
}

/// [CALL-6, REL-6, STATE-2] a postcondition over such an operand reaches the
/// caller as the value the caller computes, and gives it nothing of the
/// sum's domain [OP-17].
#[test]
fn a_postcondition_s_operand_is_the_caller_s_value_and_no_domain() {
    let head = "rows: &[Slots<u8, 8>], i: u64";
    let defines = "  define sum = i * 2_u64;\n  define low = iand(sum, 7_u64);\n";
    let bound = "  requires i <= 10_u64;\n";
    let computed =
        |mask: &str| format!("  let twice = i * 2_u64;\n  let spot = iand(twice, {mask});\n");
    let pick = |mask: &str| {
        format!(
            "{NEED}fn pick({head}) -> r: u64 reads(rows) contract {{\n{defines}{bound}  requires 8_u64 <= rows^.len;\n  requires low < rows^.len;\n  ensures r == rows^[low].len;\n}} {{\n{}  return rows^[spot].len;\n}}\n\n",
            computed(mask)
        )
    };
    let caller = |mask: &str| {
        format!(
            "fn probe({head}) -> r: u64 reads(rows) contract {{\n{defines}{bound}  requires 8_u64 <= rows^.len;\n  requires low < rows^.len;\n}} {{\n  let got = pick(rows: rows, i: i);\n{}  return need(left: got, right: rows^[spot].len);\n}}\n",
            computed(mask)
        )
    };
    let open = |bound: &str| {
        let contract = format!(
            "{defines}{bound}  requires low < rows^.len;\n  requires forall held(k in 0_u64..0_u64): rows^[k].len == 0_u64;\n"
        );
        format!(
            "fn low_of({head}) -> r: u64 pure contract {{\n{defines}  requires low < rows^.len;\n  ensures r <= rows^[low].len;\n}} {{\n  return 0_u64;\n}}\n\nfn probe({head}) -> r: u64 pure contract {{\n{contract}}} {{\n  let got = low_of(rows: rows, i: i);\n  let twice = i * 2_u64;\n  return got;\n}}\n"
        )
    };
    assert_verdicts(&[
        (
            "the caller's value",
            pick("7_u64") + &caller("7_u64"),
            Accepted,
        ),
        (
            "another mask at the caller",
            pick("7_u64") + &caller("3_u64"),
            Rejected("REL-6", ""),
        ),
        (
            "another mask in the callee",
            pick("3_u64") + &caller("7_u64"),
            Rejected("REL-6", ""),
        ),
        ("no domain", open(""), Rejected("OP-17", "")),
        ("its domain required", open(bound), Accepted),
    ]);
}

/// [REL-2, REL-3] a range's end at a computed subscript is the length of the
/// element the body reads there.
#[test]
fn a_range_s_end_at_a_sum_is_the_body_s_element() {
    let source = |spot: &str| {
        format!(
            "fn small(value: u64) -> r: u64 pure contract {{\n  requires value <= 3_u64;\n}} {{\n  return value;\n}}\n\nfn probe(rows: &[Slots<u8, 8>], v: &[u64], i: u64) -> r: u64 reads(rows), reads(v) contract {{\n  define at = i * 2_u64;\n  requires i <= 10_u64;\n  requires 21_u64 <= rows^.len;\n  requires 0_u64 < v^.len;\n  requires forall few(k in 0_u64..rows^[at].len): v^[k] <= 3_u64;\n}} {{\n  let spot = {spot};\n  if 0_u64 < rows^[spot].len {{\n    return small(value: v^[0_u64]);\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    assert_verdicts(&[
        ("the same element", source("i * 2_u64"), Accepted),
        (
            "another element",
            source("i + 1_u64"),
            Rejected("REL-6", ""),
        ),
    ]);
}

/// [STATE-5] an endpoint is evaluated once, before the loop: the element it
/// read bounds the binder only while no step of the loop writes it. A lower
/// endpoint bounds it from below, and a loop after such a loop is judged as
/// it is alone.
#[test]
fn an_element_endpoint_bounds_the_binder_until_it_is_written() {
    let head = "d: &[u64], b: &[u8], i: u64";
    let looped = |row: &str, range: &str, (left, right): (&str, &str), body: &str| {
        "fn less(left: u64, right: u64) -> r: u64 pure contract {\n  requires left < right;\n} {\n  return left;\n}\n\n".to_owned()
            + &probe(head, row, "  requires i < d^.len;\n", &format!("  let n = 0_u64;\n  for (k in {range}) {{\n{body}    let now = d^[i];\n    let next = k + 1_u64;\n    let kept = less(left: {left}, right: {right});\n    set n = n +wrap 1_u64;\n  }}\n"))
    };
    let write = "    set d^[i] = 0_u64;\n";
    let twice = |second: &str| {
        probe(
            head,
            "reads(d), reads(b)",
            "  requires i < d^.len;\n",
            &format!(
                "  let n = 0_u64;\n  for (k in 0_u64..d^[i]) {{\n    set n = n +wrap 1_u64;\n  }}\n  for (k in 0_u64..{second}) {{\n    let byte = b^[k];\n    set n = n +wrap 1_u64;\n  }}\n"
            ),
        )
    };
    assert_verdicts(&[
        (
            "the upper endpoint",
            looped("reads(d)", "0_u64..d^[i]", ("k", "now"), ""),
            Accepted,
        ),
        (
            "the upper endpoint, written",
            looped("writes(d)", "0_u64..d^[i]", ("k", "now"), write),
            Rejected("REL-6", ""),
        ),
        (
            "the lower endpoint",
            looped("reads(d)", "d^[i]..9_u64", ("now", "next"), ""),
            Accepted,
        ),
        (
            "the lower endpoint is not above",
            looped("reads(d)", "d^[i]..9_u64", ("now", "k"), ""),
            Rejected("REL-6", ""),
        ),
        ("a loop after it", twice("b^.len"), Accepted),
        (
            "a loop after it, unbounded",
            twice("d^[i]"),
            Rejected("OP-4", ""),
        ),
    ]);
}

/// [TYPE-6] a function parameter's signature is a scope of its own inside
/// the receiving declaration: its result competes with its own parameters
/// and with the const parameters before it, not with a sibling's names or
/// the receiving function's later parameters.
#[test]
fn a_function_parameter_s_result_name_is_judged_in_its_own_scope() {
    let body = "{\n  return 0_u64;\n}\n";
    for source in [
        format!("fn take<fn op(total: u64) -> total: u64 pure>(y: u64) -> z: u64 pure {body}"),
        format!(
            "fn take<fn op(y: u64) -> (total: u64, total: u64) pure>(y: u64) -> z: u64 pure {body}"
        ),
        format!(
            "fn take<const total: u64, fn op(x: u64) -> total: u64 pure>(y: u64) -> z: u64 pure {body}"
        ),
    ] {
        let source = source + MAIN;
        let (failure, cited) = rejected(&source);
        assert_eq!(
            (failure.rule_id(), cited),
            (Some("TYPE-6"), "total"),
            "{source}{failure}"
        );
    }
    for source in [
        format!(
            "fn take<fn op(total: u64) -> x: u64 pure, fn other(x: u64) -> total: u64 pure>(y: u64) -> z: u64 pure {body}"
        ),
        format!("fn take<fn op(x: u64) -> total: u64 pure>(total: u64) -> z: u64 pure {body}"),
        format!("fn take<fn op(x: u64) -> total: u64 pure>(y: u64) -> total: u64 pure {body}"),
    ] {
        let source = source + MAIN;
        assert_accepted(&source);
    }
}
