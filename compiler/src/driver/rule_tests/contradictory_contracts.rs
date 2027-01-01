//! [CALL-6] the judgment of a contract at its declaration: rejected where
//! the postconditions of one route and the requirements are contradictory
//! and the requirements alone are not. The invariants of the parameters' and
//! the results' types count as the clauses they are [REL-3].

use super::refusals::module_judge;
use super::{MAIN, judge};
use crate::CompilationFailure;
use crate::semantic::contract_questions::asked;

/// What the judgment of one declaration gives.
#[derive(Clone, Copy, Debug)]
enum Expected {
    Accepted,
    /// Rejected under CALL-6 at the declaration.
    Contradictory,
}
use Expected::{Accepted, Contradictory};

const SPAN: &str = "struct Span {\n  start: u64;\n  end: u64;\n  invariant ordered(span): span.start <= span.end;\n}\n\n";

/// Whether `verdict` of `source` is the `expected` one.
fn met(expected: Expected, source: &str, verdict: &Result<(), CompilationFailure>) -> bool {
    match (expected, verdict) {
        (Accepted, Ok(())) => true,
        (Contradictory, Err(failure)) => {
            failure.rule_id() == Some("CALL-6")
                && failure.source_coordinate().is_some()
                && source[super::span(failure)].contains("fn apply(")
        }
        _ => false,
    }
}

fn assert_verdicts(programs: &[(&str, String, Expected)]) {
    let wrong = programs
        .iter()
        .filter_map(|(name, source, expected)| {
            let verdict = judge(source);
            (!met(*expected, source, &verdict))
                .then(|| format!("== {name}: expected {expected:?}, {verdict:?}\n{source}"))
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

/// The interface member `apply`, which has no body, with `clauses`.
fn member(head: &str, result: &str, row: &str, clauses: &[&str]) -> String {
    let clauses = clauses
        .iter()
        .map(|clause| format!("    {clause}\n"))
        .collect::<String>();
    format!(
        "{SPAN}interface Step {{\n  fn apply({head}) -> {result} {row} contract {{\n{clauses}  }};\n}}\n{MAIN}"
    )
}

/// The function `apply` with `clauses` and `body`.
fn function(head: &str, result: &str, row: &str, clauses: &[&str], body: &str) -> String {
    let clauses = clauses
        .iter()
        .map(|clause| format!("  {clause}\n"))
        .collect::<String>();
    format!(
        "{SPAN}fn apply({head}) -> {result} {row} contract {{\n{clauses}}} {{\n  {body}\n}}\n{MAIN}"
    )
}

const LEAST: &str = "requires 5_u64 <= x;";
const MOST: &str = "ensures r <= 3_u64;";
const ABOVE: &str = "ensures x <= r;";
/// An equality of two arrays too long to list, one atom of its contract.
const WHOLE: &str = "requires left == right;";
const PAIR: &str = "left: Array<u8, 5000>, right: Array<u8, 5000>, x: u64";

#[test]
fn postconditions_contradictory_with_a_requirement_reject_at_the_declaration() {
    let clauses = [LEAST, MOST, ABOVE];
    assert_verdicts(&[
        (
            "a member",
            member("x: u64", "r: u64", "pure", &clauses),
            Contradictory,
        ),
        (
            "a function",
            function("x: u64", "r: u64", "pure", &clauses, "return x;"),
            Contradictory,
        ),
        (
            "a consistent member",
            member("x: u64", "r: u64", "pure", &clauses[1..]),
            Accepted,
        ),
        (
            "a member of one bound",
            member("x: u64", "r: u64", "pure", &[LEAST, ABOVE]),
            Accepted,
        ),
        (
            "a consistent function",
            function("x: u64", "r: u64", "pure", &[LEAST, ABOVE], "return x;"),
            Accepted,
        ),
    ]);
}

/// A module's interface declares the contract and its body the definition.
#[test]
fn a_module_interface_function_is_judged_at_its_declaration() {
    let judged = |clauses: &[&str]| {
        let clauses = clauses
            .iter()
            .map(|clause| format!("  {clause}\n"))
            .collect::<String>();
        let head = format!("fn apply(x: u64) -> r: u64 pure contract {{\n{clauses}}}");
        let interface = format!("public {head} doc \"Gives a bound.\";\n\n");
        module_judge(&interface, &format!("{head} {{\n  return x;\n}}\n"))
    };
    let failure = judged(&[LEAST, MOST, ABOVE]).expect_err("contradictory");
    assert_eq!(failure.rule_id(), Some("CALL-6"), "{failure}");
    let verdict = judged(&[LEAST, ABOVE]);
    assert!(verdict.is_ok(), "{verdict:?}");
}

/// Requirements that no call meets make the instance uninhabited, so its
/// postconditions are promised to no caller [STATE-1].
#[test]
fn requirements_contradictory_alone_reject_no_contract() {
    let requirements = [LEAST, "requires x <= 3_u64;", MOST, "ensures 5_u64 <= r;"];
    let span = ["requires s.end < s.start;", MOST, "ensures 5_u64 <= r;"];
    assert_verdicts(&[
        (
            "a member",
            member("x: u64", "r: u64", "pure", &requirements),
            Accepted,
        ),
        (
            "a function",
            function("x: u64", "r: u64", "pure", &requirements, "return x;"),
            Accepted,
        ),
        (
            "a parameter's invariant",
            member("s: Span", "r: u64", "pure", &span),
            Accepted,
        ),
        (
            "a referent's invariant",
            member(
                "s: &Span",
                "r: u64",
                "pure",
                &["requires s^.end < s^.start;", span[1], span[2]],
            ),
            Accepted,
        ),
        (
            "the pair without them",
            member("s: Span", "r: u64", "pure", &span[1..]),
            Contradictory,
        ),
    ]);
}

/// A range clause holds at each index another clause reads.
#[test]
fn range_clauses_count() {
    let head = "v: &[Slots<u8, 8>]";
    let clauses = [
        "requires 0_u64 < v^.len;",
        "requires v^[0_u64].len <= 7_u64;",
        "ensures forall high(k in 0_u64..v^.len): 5_u64 <= v^[k].len;",
        "ensures forall low(k in 0_u64..v^.len): v^[k].len <= 3_u64;",
    ];
    let required = [
        "requires 0_u64 < v^.len;",
        "requires forall high(k in 0_u64..v^.len): 5_u64 <= v^[k].len;",
        "ensures v^[0_u64].len <= r;",
        "ensures r <= 3_u64;",
    ];
    assert_verdicts(&[
        (
            "two postconditions",
            function(head, "r: u64", "pure", &clauses, "return 0_u64;"),
            Contradictory,
        ),
        (
            "a requirement and two bounds",
            function(
                head,
                "r: u64",
                "reads(v)",
                &required,
                "return v^[0_u64].len;",
            ),
            Contradictory,
        ),
        (
            "with the upper bound left out",
            function(
                head,
                "r: u64",
                "reads(v)",
                &required[..3],
                "return v^[0_u64].len;",
            ),
            Accepted,
        ),
    ]);
}

/// Each route is judged with the unrouted clauses and no other route's.
#[test]
fn each_route_is_judged_by_itself() {
    let result = "r: Result<u64, u64>";
    let low = "ensures when Ok(value: v): x <= v;";
    let small = "ensures when Ok(value: v): v <= 3_u64;";
    let below = "ensures when Err(error: e): e <= x;";
    let large = "ensures when Err(error: e): 5_u64 <= e;";
    assert_verdicts(&[
        (
            "one route",
            member("x: u64", result, "pure", &[LEAST, low, small]),
            Contradictory,
        ),
        (
            "the second route",
            member(
                "x: u64",
                result,
                "pure",
                &["requires x <= 3_u64;", low, below, large],
            ),
            Contradictory,
        ),
        (
            "split across two",
            member("x: u64", result, "pure", &[low, small, below, large]),
            Accepted,
        ),
        (
            "one ordinal of two",
            member(
                "x: u64",
                "(n: u64, r: Result<u64, u64>)",
                "pure",
                &[
                    LEAST,
                    "ensures n <= x;",
                    "ensures when r is Ok(value: v): x <= v;",
                    "ensures when r is Ok(value: v): v <= 3_u64;",
                ],
            ),
            Contradictory,
        ),
    ]);
}

/// [REL-3] the invariants of a result's type, and of the type a written
/// reference names, are postconditions.
#[test]
fn a_type_s_invariant_counts_as_a_postcondition() {
    let result = ["ensures s.end < s.start;"];
    let written = ["ensures s^.end < s^.start;"];
    assert_verdicts(&[
        (
            "a member's result",
            member("x: u64", "s: Span", "pure", &result),
            Contradictory,
        ),
        (
            "a function's result",
            function(
                "x: u64",
                "s: Span",
                "pure",
                &result,
                "return Span(start: x, end: x);",
            ),
            Contradictory,
        ),
        (
            "a member's written referent",
            member("s: &Span", "r: u64", "writes(s)", &written),
            Contradictory,
        ),
        (
            "a consistent result",
            member("x: u64", "s: Span", "pure", &["ensures s.end <= s.start;"]),
            Accepted,
        ),
    ]);
}

/// A written reference has a new value after the call, so what its
/// requirement says of the old one contradicts no postcondition.
#[test]
fn a_written_reference_is_read_after_the_call() {
    let small = "requires x^ <= 3_u64;";
    let large = "ensures 5_u64 <= x^;";
    let head = "x: &u64";
    assert_verdicts(&[
        (
            "written",
            member(head, "r: u64", "writes(x)", &[small, large, MOST]),
            Accepted,
        ),
        (
            "not written",
            member(
                head,
                "r: u64",
                "reads(x)",
                &[small, "ensures r <= x^;", "ensures 5_u64 <= r;"],
            ),
            Contradictory,
        ),
        (
            "its entry value",
            member(
                head,
                "r: u64",
                "writes(x)",
                &[small, "ensures r <= entry(x)^;", "ensures 5_u64 <= r;"],
            ),
            Contradictory,
        ),
    ]);
}

/// [REL-1, CALL-6] an equality of two long arrays is one requirement beside
/// the others: it neither hides their contradiction nor makes one.
#[test]
fn a_long_array_s_equality_hides_no_contradiction() {
    let all = [WHOLE, LEAST, MOST, ABOVE];
    let alone = [
        WHOLE,
        LEAST,
        "requires x <= 3_u64;",
        MOST,
        "ensures 5_u64 <= r;",
    ];
    let kept = [WHOLE, LEAST, ABOVE];
    assert_verdicts(&[
        (
            "a contradiction",
            member(PAIR, "r: u64", "pure", &all),
            Contradictory,
        ),
        (
            "a contradiction of a function",
            function(PAIR, "r: u64", "pure", &all, "return x;"),
            Contradictory,
        ),
        (
            "no contradiction",
            member(PAIR, "r: u64", "pure", &kept),
            Accepted,
        ),
        (
            "no contradiction of a function",
            function(PAIR, "r: u64", "pure", &kept, "return x;"),
            Accepted,
        ),
        (
            "requirements no call meets",
            member(PAIR, "r: u64", "pure", &alone),
            Accepted,
        ),
        (
            "the equality and its negation",
            member(PAIR, "r: u64", "pure", &[WHOLE, "ensures left != right;"]),
            Contradictory,
        ),
    ]);
}

/// A postcondition guarded by such an equality leaves the others'
/// contradiction standing.
#[test]
fn a_postcondition_guarded_by_a_long_array_s_equality_hides_no_contradiction() {
    let head = "rows: &[Array<u32, 5000>], marks: &[u64], row: Array<u32, 5000>, x: u64";
    let guarded =
        "ensures forall wrong(k in 0_u64..marks^.len) when rows^[k] == row: marks^[k] == 0_u64;";
    let clauses = [
        "requires rows^.len == marks^.len;",
        LEAST,
        guarded,
        MOST,
        ABOVE,
    ];
    assert_verdicts(&[(
        "a function",
        function(head, "r: u64", "pure", &clauses, "return x;"),
        Contradictory,
    )]);
}

/// A contract asks one question for each route it writes, or for the one set
/// of a contract that routes nothing, and one more where one is
/// contradictory; a contract with no postcondition asks none.
#[test]
fn a_contract_asks_at_most_one_question_more_than_its_routes() {
    let routed = "r: Result<u64, u64>";
    let routes = [
        "ensures when Ok(value: v): x <= v;",
        "ensures when Err(error: e): e <= x;",
        "ensures when Err(error: e): 5_u64 <= e;",
    ];
    let with_most = |bound: &'static str| [&[bound][..], &routes[..]].concat();
    for (source, expected) in [
        (member("x: u64", "r: u64", "pure", &[LEAST, ABOVE]), 1),
        (member("x: u64", "r: u64", "pure", &[LEAST, MOST, ABOVE]), 2),
        (
            function(
                "x: u64",
                "r: u64",
                "pure",
                &[LEAST, "requires x <= 3_u64;", MOST, "ensures 5_u64 <= r;"],
                "return x;",
            ),
            2,
        ),
        (member("x: u64", routed, "pure", &with_most(LEAST)), 2),
        (
            member("x: u64", routed, "pure", &with_most("requires x <= 3_u64;")),
            3,
        ),
    ] {
        let (_, counts) = asked(|| judge(&source));
        let own = counts
            .iter()
            .filter(|(name, _)| name.ends_with("apply"))
            .map(|(_, count)| *count)
            .collect::<Vec<_>>();
        assert_eq!(own, [expected], "{counts:?}\n{source}");
    }
    let silent = function("s: Span, x: u64", "t: Span", "pure", &[LEAST], "return s;");
    let (verdict, counts) = asked(|| judge(&silent));
    assert!(verdict.is_ok(), "{verdict:?}");
    assert!(
        counts.iter().all(|(name, _)| !name.ends_with("apply")),
        "{counts:?}"
    );
}
