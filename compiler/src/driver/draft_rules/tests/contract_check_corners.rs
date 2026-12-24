//! Corners of the contract judgments, each verdict read from the draft's own
//! rules: nested subscripts in local invariants [REL-3, REL-6], definitions
//! of one [REL-1], contradictory contracts [CALL-6], a contract's operands
//! [REL-2, STATE-3], a counted loop's endpoints [STATE-5] and result names
//! [TYPE-6].

use super::contract_subscript_corners::Expected::{Accepted, Rejected};
use super::contract_subscript_corners::assert_verdicts;
use super::requirement_subscripts::{decided, field};
use super::{MAIN, assert_accepted, judge, rejected, span};
use crate::RuleSet;

const SPAN: &str = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";
/// `rows` are at most 8 long by their type, so `a`'s 9 elements bound every
/// length of `b`'s.
const HEAD: &str = "a: &Array<Slots<u8, 8>, 9>, b: &[Slots<u8, 8>], i: u64, j: u64";
const READ: &str = "a^[b^[i].len].len";

fn probe(head: &str, row: &str, contract: &str, body: &str) -> String {
    format!("fn probe({head}) -> r: u64 {row} contract {{\n{contract}}} {{\n{body}  return 0_u64;\n}}\n")
}

/// [REL-3, STATE-3] a local invariant reads the current values: a write of
/// the inner element makes the nested read another element's, and one of
/// another element leaves it.
#[test]
fn a_nested_local_invariant_reads_the_current_elements() {
    let contract = format!("  requires i < b^.len;\n  requires j < b^.len;\n  requires i != j;\n  requires b^[i].len < 8_u64;\n  requires b^[j].len < 8_u64;\n  requires {READ} <= 3_u64;\n");
    let around = |at: &str, most: &str| {
        probe(
            HEAD,
            "writes(b)",
            &contract,
            &format!("  invariant before: {READ} <= 3_u64;\n  place_back(window: &b^[{at}], value: 1_u8);\n  invariant after: {READ} <= {most};\n"),
        )
    };
    assert_verdicts(&[
        ("the inner element written", around("i", "3_u64"), Rejected("REL-6", "")),
        ("the inner element written, the type's bound", around("i", "8_u64"), Accepted),
        ("another element written", around("j", "3_u64"), Accepted),
    ]);
}

/// [REL-3, REL-6] the invariant in a loop over the inner run, and in each
/// instance of a generic function.
#[test]
fn a_nested_local_invariant_in_a_loop_and_in_a_generic_function() {
    let looped = |outer: &str| {
        format!("fn probe(a: {outer}, b: &[Slots<u8, 8>]) -> r: u64 reads(b.len) {{\n  let n = 0_u64;\n  for (k in 0_u64..b^.len) {{\n    invariant low: 0_u64 <= a^[b^[k].len].len;\n    set n = n +wrap 1_u64;\n  }}\n  return n;\n}}\n")
    };
    let generic = |bound: &str, most: &str| {
        format!("fn probe<const n: u64>(a: &Array<Slots<u8, 8>, n>, b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n{bound}}} {{\n  invariant low: {READ} <= {most};\n  return 0_u64;\n}}\n\nfn user(a: &Array<Slots<u8, 8>, 9>, c: &Array<Slots<u8, 8>, 12>, b: &[Slots<u8, 8>]) -> r: u64 reads(b.len) {{\n  if 0_u64 < b^.len {{\n    let first = probe::<9>(a: a, b: b, i: 0_u64);\n    return probe::<12>(a: c, b: b, i: 0_u64);\n  }}\n  return 0_u64;\n}}\n")
    };
    let wide = "  requires 9_u64 <= n;\n";
    assert_verdicts(&[
        ("in a loop", looped("&Array<Slots<u8, 8>, 9>"), Accepted),
        ("in a loop, unbounded", looped("&[Slots<u8, 8>]"), Rejected("REL-6", "[b^[k].len]")),
        ("generic", generic(wide, "8_u64"), Accepted),
        ("generic, underived", generic(wide, "3_u64"), Rejected("REL-6", "")),
        ("generic, unbounded", generic("", "8_u64"), Rejected("REL-6", "[b^[i].len]")),
    ]);
}

/// [REL-1] a definition's name stands for what it states, so a clause that
/// names it has the verdict of the clause written out: a relation, a routed
/// clause, an entry read, and the paths a call holds apart [EFF-5].
#[test]
fn a_nested_definition_has_the_verdict_of_the_clause_written_out() {
    let bounds = "  requires i < b^.len;\n";
    let mut programs = Vec::new();
    for (name, define, clause, written) in [
        ("a relation", "  define small = a^[b^[i].len].len <= 3_u64;\n", "  requires small;\n", "  requires a^[b^[i].len].len <= 3_u64;\n"),
        ("a combination", "  define width = a^[b^[i].len].len;\n", "  requires bor(width <= 3_u64, i < 2_u64);\n", "  requires bor(a^[b^[i].len].len <= 3_u64, i < 2_u64);\n"),
    ] {
        programs.push((format!("{name}, defined"), probe(HEAD, "pure", &format!("{define}{bounds}{clause}"), ""), Accepted));
        programs.push((format!("{name}, written out"), probe(HEAD, "pure", &format!("{bounds}{written}"), ""), Accepted));
    }
    let routed = |define: &str, clause: &str, value: &str| {
        format!("fn probe({HEAD}) -> r: Option<u64> pure contract {{\n{define}{bounds}  ensures when Some(value: v): v <= {clause};\n}} {{\n  return Some<u64>(value: {value});\n}}\n")
    };
    let width = "  define width = a^[b^[i].len].len;\n";
    programs.push(("a route, defined".to_owned(), routed(width, "width", "0_u64"), Accepted));
    programs.push(("a route, written out".to_owned(), routed("", READ, "0_u64"), Accepted));
    programs.push(("a route, defined, underived".to_owned(), routed(width, "width", "1_u64"), Rejected("REL-6", "")));
    let entry = |define: &str, clause: &str| {
        probe(HEAD, "writes(b)", &format!("{define}{bounds}  requires b^[i].len < 8_u64;\n  ensures {clause} <= 8_u64;\n"), "  place_back(window: &b^[i], value: 1_u8);\n")
    };
    programs.push(("an entry read, defined".to_owned(), entry("  define was = a^[entry(b)^[i].len].len;\n", "was"), Accepted));
    programs.push(("an entry read, written out".to_owned(), entry("", "a^[entry(b)^[i].len].len"), Accepted));
    let run = "&[Slots<u8, 8>]";
    let called = |define: &str, clause: &str, b: &str| {
        format!(
            "fn push(a: {run}, b: {run}, i: u64) -> r: u64 writes(b) contract {{\n{define}  requires i < b^.len;\n  requires b^[i].len < 8_u64;\n  requires 8_u64 < a^.len;\n  ensures r <= {clause};\n}} {{\n  place_back(window: &b^[i], value: 1_u8);\n  return 0_u64;\n}}\n\nfn probe(a: {run}, b: {run}) -> r: u64 writes(a), writes(b) contract {{\n  requires 8_u64 < a^.len;\n  requires 0_u64 < b^.len;\n  requires b^[0_u64].len < 8_u64;\n  requires a^[0_u64].len < 8_u64;\n}} {{\n  place_back(window: &a^[0_u64], value: 1_u8);\n  return push(a: a, b: {b}, i: 0_u64);\n}}\n"
        )
    };
    programs.push(("two runs, defined".to_owned(), called(width, "width", "b"), Accepted));
    programs.push(("two runs, written out".to_owned(), called("", READ, "b"), Accepted));
    let one = |define: &str, clause: &str| called(define, clause, "a").replace("  place_back(window: &a^[0_u64], value: 1_u8);\n", "").replace("writes(a), writes(b) contract", "writes(a) contract");
    programs.push(("one run twice, defined".to_owned(), one(width, "width"), Rejected("EFF-5", "")));
    programs.push(("one run twice, written out".to_owned(), one("", READ), Rejected("EFF-5", "")));
    let programs = programs.iter().map(|(name, items, expected)| (name.as_str(), items.clone(), *expected)).collect::<Vec<_>>();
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
            let verdict = judge(&source, RuleSet::Draft);
            let right = match &verdict {
                Ok(()) => !contradictory,
                Err(failure) => *contradictory && failure.rule_id() == Some("CALL-6") && source[span(failure)].contains("op("),
            };
            (!right).then(|| format!("== {name}: contradictory should be {contradictory}: {verdict:?}\n{source}"))
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{} of {}:\n{}", wrong.len(), programs.len(), wrong.join("\n"));
}

/// The member `op` of `interface Step{parameters}` with `clauses`.
fn member(parameters: &str, head: &str, result: &str, row: &str, clauses: &[&str]) -> String {
    let clauses = clauses.iter().map(|clause| format!("    {clause}\n")).collect::<String>();
    format!("{SPAN}interface Step{parameters} {{\n  fn op({head}) -> {result} {row} contract {{\n{clauses}  }};\n}}\n")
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
        programs.push((name.clone(), member(parameters, &head, "r: u64", row, &[LEAST, PAIR[0], PAIR[1]]), true));
        programs.push((format!("{name}, consistent"), member(parameters, &head, "r: u64", row, &[LEAST, PAIR[1]]), false));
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
        ("the payload's route", member("", "x: u64", result, "pure", &["ensures when Ok(value: s): s.end < s.start;"]), true),
        ("the other route", member("", "x: u64", result, "pure", &["ensures when Err(error: e): x <= e;"]), false),
        ("an option's payload", member("", "x: u64", "r: Option<Span>", "pure", &["ensures when Some(value: s): s.end < s.start;"]), true),
        ("the second result", member("", "x: u64", "(r: u64, s: Span)", "pure", &["ensures s.end < s.start;"]), true),
        ("the second result, consistent", member("", "x: u64", "(r: u64, s: Span)", "pure", &["ensures s.start <= r;"]), false),
    ];
    assert_contradictory(&programs.map(|(name, source, expected)| (name.to_owned(), source, expected)));
}

/// [CALL-6, DER-1] what the problem holds beside the clauses' comparisons: a
/// result type's range, a variant atom, an `unchanged` atom and the entry
/// version of what the row writes.
#[test]
fn a_contradiction_through_a_range_a_variant_or_a_version_is_found() {
    let route = "r: Result<u64, u64>";
    let programs = [
        ("the result type's range", member("", "x: u64", "r: u8", "pure", &["ensures 256_u64 <= r;"]), true),
        ("the result type's greatest value", member("", "x: u64", "r: u8", "pure", &["ensures 255_u64 <= r;"]), false),
        ("another variant", member("", "x: u64", route, "pure", &["ensures when Ok(value: v): v <= x;", "ensures r is Err;"]), true),
        ("the route's variant", member("", "x: u64", route, "pure", &["ensures when Ok(value: v): v <= x;", "ensures r is Ok;"]), false),
        ("an unchanged referent", member("", "x: &u64", "r: u64", "writes(x)", &["requires 5_u64 <= x^;", "ensures x^ unchanged;", "ensures x^ <= 3_u64;"]), true),
        ("a changed referent", member("", "x: &u64", "r: u64", "writes(x)", &["requires 5_u64 <= x^;", "ensures x^ <= 3_u64;"]), false),
    ];
    assert_contradictory(&programs.map(|(name, source, expected)| (name.to_owned(), source, expected)));
}

/// [CALL-6] a function parameter's signature declares a contract as a
/// function does.
#[test]
fn a_function_parameter_s_contract_is_judged() {
    let formal = |clauses: &[&str]| {
        let clauses = clauses.iter().map(|clause| format!("  {clause}\n")).collect::<String>();
        format!("fn take<fn op(x: u64) -> r: u64 pure contract {{\n{clauses}}}>(y: u64) -> z: u64 pure {{\n  return y;\n}}\n")
    };
    let programs = [
        ("with a requirement", formal(&[LEAST, PAIR[0], PAIR[1]]), true),
        ("the postconditions alone", formal(&["ensures r < x;", "ensures x <= r;"]), true),
        ("consistent", formal(&[LEAST, PAIR[1]]), false),
        ("its requirements alone", formal(&[LEAST, "requires x <= 3_u64;", PAIR[0], "ensures 5_u64 <= r;"]), false),
    ];
    assert_contradictory(&programs.map(|(name, source, expected)| (name.to_owned(), source, expected)));
}

/// [REL-2, STATE-2] a sum written in an operand is no step of the program: a
/// contract that applies a row to one states nothing of the sum's domain, so
/// no contract is contradictory because the sum has no value of its type.
#[test]
fn an_operand_out_of_its_type_makes_no_contract_contradictory() {
    let mut programs = Vec::new();
    for (sum, bound) in [
        ("10_u64 - x", "requires 11_u64 <= x;"),
        ("x * 2_u64", "requires 9223372036854775808_u64 <= x;"),
        ("x + 1_u64", "requires 18446744073709551615_u64 <= x;"),
        ("3_u64 * x", "requires 9223372036854775808_u64 <= x;"),
    ] {
        let define = format!("define sum = {sum};");
        programs.push((sum.to_owned(), member("", "x: u64", "r: u64", "pure", &[&define, "define low = iand(sum, 7_u64);", bound, "ensures r <= low;"]), false));
        programs.push((format!("{sum}, contradictory"), member("", "x: u64", "r: u64", "pure", &[&define, "define low = iand(sum, 7_u64);", bound, "ensures low < r;", "ensures r <= low;"]), true));
    }
    assert_contradictory(&programs);
}

const NEED: &str = "fn need(left: u64, right: u64) -> r: u64 pure contract {\n  requires left == right;\n} {\n  return left;\n}\n\n";

/// [STATE-3] the same sums at other rows, in either order, over two values,
/// a const generic and a named const: the body that computes what the
/// contract writes has the contract's value, and one that uses another mask
/// has not.
#[test]
fn an_operand_is_the_body_s_value_whatever_row_and_constant_it_has() {
    let mut programs = Vec::new();
    for (name, generic, lines) in [
        ("a wrapping sum", "", vec![("sum", "i * 2_u64"), ("low", "sum +wrap 7_u64")]),
        ("the constant first", "", vec![("sum", "2_u64 * i"), ("low", "iand(sum, 7_u64)")]),
        ("two values", "", vec![("sum", "i + j"), ("low", "iand(sum, 7_u64)")]),
        ("a const generic", "<const n: u64>", vec![("sum", "i * n"), ("low", "iand(sum, 7_u64)")]),
        ("a named const", "", vec![("sum", "i * two"), ("low", "iand(sum, 7_u64)")]),
        ("the second operand", "", vec![("sum", "i * 2_u64"), ("low", "iand(7_u64, sum)")]),
        ("a row of a row", "", vec![("sum", "i * 2_u64"), ("mid", "iand(sum, 15_u64)"), ("next", "mid + 1_u64"), ("low", "iand(next, 7_u64)")]),
        ("a sum used twice", "", vec![("sum", "i + 1_u64"), ("low", "ixor(sum, sum)")]),
    ] {
        let write = |word: &str, lines: &[(&str, &str)]| lines.iter().map(|(name, value)| format!("  {word} {name} = {value};\n")).collect::<String>();
        let mut other = lines.clone();
        if let Some(last) = other.last_mut() {
            last.1 = "iand(i, 3_u64)";
        }
        let bound = if generic.is_empty() { "" } else { "  requires n <= 10_u64;\n" };
        let source = |computed: &[(&str, &str)]| {
            let unused = if computed == other { "  let kept = iand(sum, 1_u64);\n" } else { "" };
            format!(
                "const two: u64 = 2_u64;\n\n{NEED}fn probe{generic}(i: u64, j: u64) -> r: u64 pure contract {{\n{}  requires i <= 10_u64;\n  requires j <= 10_u64;\n{bound}  requires low == 1_u64;\n}} {{\n{}{unused}  return need(left: low, right: 1_u64);\n}}\n{}",
                write("define", &lines),
                write("let", computed),
                if generic.is_empty() { "" } else { "\nfn user() -> r: u64 pure {\n  return 0_u64;\n}\n" }
            )
        };
        programs.push((name.to_owned(), source(&lines), Accepted));
        programs.push((format!("{name}, another row"), source(&other), Rejected("REL-6", "")));
    }
    let programs = programs.iter().map(|(name, items, expected)| (name.as_str(), items.clone(), *expected)).collect::<Vec<_>>();
    assert_verdicts(&programs);
}

/// [CALL-6, REL-6, STATE-2] a postcondition over such an operand reaches the
/// caller as the value the caller computes, and gives it nothing of the
/// sum's domain [OP-17].
#[test]
fn a_postcondition_s_operand_is_the_caller_s_value_and_no_domain() {
    let straight = |mask: &str| format!("{NEED}fn give(i: u64) -> r: u64 pure contract {{\n  define sum = i * 2_u64;\n  define low = iand(sum, 7_u64);\n  requires i <= 10_u64;\n  ensures r == low;\n}} {{\n  let sum = i * 2_u64;\n  let low = iand(sum, {mask});\n  return low;\n}}\n\n");
    let open = "fn give(i: u64) -> r: u64 pure contract {\n  define sum = i * 2_u64;\n  define low = iand(sum, 7_u64);\n  ensures 0_u64 <= low;\n} {\n  return 0_u64;\n}\n\n";
    let caller = |bound: &str, mask: &str| format!("fn probe(i: u64) -> r: u64 pure contract {{\n{bound}}} {{\n  let got = give(i: i);\n  let twice = i * 2_u64;\n  let low = iand(twice, {mask});\n  return need(left: got, right: low);\n}}\n");
    let bound = "  requires i <= 10_u64;\n";
    assert_verdicts(&[
        ("the caller's value", straight("7_u64") + &caller(bound, "7_u64"), Accepted),
        ("another mask at the caller", straight("7_u64") + &caller(bound, "3_u64"), Rejected("REL-6", "")),
        ("another mask in the callee", straight("3_u64") + &caller(bound, "7_u64"), Rejected("REL-6", "")),
        (
            "no domain",
            format!("{open}fn probe(i: u64) -> r: u64 pure {{\n  let got = give(i: i);\n  let twice = i * 2_u64;\n  return got;\n}}\n"),
            Rejected("OP-17", ""),
        ),
    ]);
}

/// [REL-2, REL-3] the operand in a range clause's conclusion is the value the
/// clause names, at each index.
#[test]
fn a_range_clause_s_conclusion_reads_the_body_s_operand() {
    let source = |mask: &str| {
        format!("{NEED}fn probe(v: &[u64], i: u64) -> r: u64 reads(v) contract {{\n  define sum = i * 2_u64;\n  define low = iand(sum, 7_u64);\n  requires i <= 10_u64;\n  requires 0_u64 < v^.len;\n  requires forall same(k in 0_u64..v^.len): v^[k] == low;\n}} {{\n  let sum = i * 2_u64;\n  let low = iand(sum, {mask});\n  return need(left: v^[0_u64], right: low);\n}}\n")
    };
    assert_verdicts(&[("the same mask", source("7_u64"), Accepted), ("another mask", source("3_u64"), Rejected("REL-6", ""))]);
}

/// [REL-6, DIAG-1] an unproved requirement names its operand as the clause
/// writes it from the arguments.
#[test]
fn an_unproved_operand_is_spelled_as_written() {
    let mut wrong = Vec::new();
    for (ty, defines, instance) in [
        ("u64", "  define sum = i * 2_u64;\n", "iand(i * 2_u64, 7_u64) == 1_u64"),
        ("u64", "  define sum = 10_u64 - i;\n", "iand(10_u64 - i, 7_u64) == 1_u64"),
        ("u8", "  define part = i * 2_u8;\n  define sum = cvt::<u8, u64>(part);\n", "iand(cvt::<u8, u64>(i * 2_u8), 7_u64) == 1_u64"),
    ] {
        let source = format!(
            "fn need(i: {ty}) -> r: u64 pure contract {{\n{defines}  define low = iand(sum, 7_u64);\n  requires low == 1_u64;\n}} {{\n  return 0_u64;\n}}\n\nfn probe(i: {ty}) -> r: u64 pure {{\n  return need(i: i);\n}}\n{MAIN}"
        );
        let failure = decided(&source).expect_err(&source);
        let text = failure.to_string();
        if failure.rule_id() != Some("REL-6") || field(&text, "instance") != instance {
            wrong.push(format!("{instance}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [STATE-5] an endpoint is evaluated once, before the loop: the element it
/// read bounds the binder only while no step of the loop writes it. A lower
/// endpoint bounds it from below, and a loop after such a loop is judged as
/// it is alone.
#[test]
fn an_element_endpoint_bounds_the_binder_until_it_is_written() {
    let head = "d: &[u64], b: &[u8], i: u64";
    let looped = |row: &str, range: &str, invariant: &str, body: &str| {
        probe(head, row, "  requires i < d^.len;\n", &format!("  let n = 0_u64;\n  for (k in {range}) {{\n    invariant bound: {invariant};\n{body}    set n = n +wrap 1_u64;\n  }}\n"))
    };
    let write = "    set d^[i] = 0_u64;\n";
    let twice = |second: &str| {
        probe(head, "reads(d), reads(b)", "  requires i < d^.len;\n", &format!("  let n = 0_u64;\n  for (k in 0_u64..d^[i]) {{\n    set n = n +wrap 1_u64;\n  }}\n  for (k in 0_u64..{second}) {{\n    let byte = b^[k];\n    set n = n +wrap 1_u64;\n  }}\n"))
    };
    assert_verdicts(&[
        ("the upper endpoint", looped("reads(d)", "0_u64..d^[i]", "k < d^[i]", ""), Accepted),
        ("the upper endpoint, written", looped("writes(d)", "0_u64..d^[i]", "k < d^[i]", write), Rejected("REL-6", "")),
        ("the lower endpoint", looped("reads(d)", "d^[i]..9_u64", "d^[i] <= k", ""), Accepted),
        ("the lower endpoint is not above", looped("reads(d)", "d^[i]..9_u64", "d^[i] < k", ""), Rejected("REL-6", "")),
        ("a loop after it", twice("b^.len"), Accepted),
        ("a loop after it, unbounded", twice("d^[i]"), Rejected("OP-4", "")),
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
        format!("fn take<fn op(y: u64) -> (total: u64, total: u64) pure>(y: u64) -> z: u64 pure {body}"),
        format!("fn take<const total: u64, fn op(x: u64) -> total: u64 pure>(y: u64) -> z: u64 pure {body}"),
    ] {
        let source = source + MAIN;
        for (rules, rule) in [(RuleSet::Active, "FN-9"), (RuleSet::Draft, "TYPE-6")] {
            let (failure, cited) = rejected(&source, rules);
            assert_eq!((failure.rule_id(), cited), (Some(rule), "total"), "{source}{failure}");
        }
    }
    for source in [
        format!("fn take<fn op(total: u64) -> x: u64 pure, fn other(x: u64) -> total: u64 pure>(y: u64) -> z: u64 pure {body}"),
        format!("fn take<fn op(x: u64) -> total: u64 pure>(total: u64) -> z: u64 pure {body}"),
        format!("fn take<fn op(x: u64) -> total: u64 pure>(y: u64) -> total: u64 pure {body}"),
    ] {
        let source = source + MAIN;
        for rules in [RuleSet::Active, RuleSet::Draft] {
            assert_accepted(&source, rules);
        }
    }
}
