//! Calls through function parameters and the functions supplied for them.
//! A call uses the contract the parameter states and nothing of the supplied
//! function's [FN-5]; a supplied function meets that contract where one call
//! of it does [REL-6]: the parameter's requirements hold before it, the
//! function's own are owed at it, and the parameter's postconditions, each
//! with the bounds of what it reads, are owed after it. Each accepted program
//! stands beside one that breaks the one fact it rests on.

use super::contract_subscript_corners::Expected::{Accepted, Rejected};
use super::contract_subscript_corners::{assert_programs, laid_out};
use super::nested_subscripts::Kept;
use super::{MAIN, judge, span};
use crate::semantic::judged_bindings::bindings;

/// `{ clauses }` as a contract, and nothing for no clause [REL-3].
fn contract(clauses: &str) -> String {
    if clauses.is_empty() {
        String::new()
    } else {
        format!(" contract {{ {clauses} }}")
    }
}

/// A `probe` that takes `build` over one integer and returns what it gives,
/// the function `twice` supplied for it, and a caller of the two.
fn over_one(formal: &str, probe: &str, twice: &str) -> String {
    format!(
        "fn probe<fn build(n: u64) -> r: u64 pure{}>(n: u64) -> r: u64 pure{} {{ let built = build(n: n); return built; }}\n\nfn twice(n: u64) -> r: u64 pure{} {{ return n; }}\n\nfn instance() -> r: u64 pure {{ let got = probe::<fn twice>(n: 3_u64); return got; }}\n",
        contract(formal),
        contract(probe),
        contract(twice)
    )
}

/// [FN-5] the parameter's requirement is owed at the call, its postcondition
/// is what the caller learns, and a stronger one of the supplied function is
/// not.
#[test]
fn a_call_uses_the_contract_the_parameter_states() {
    let both = "requires n <= 10_u64; ensures r <= 20_u64;";
    assert_programs(vec![
        ("the requirement held", over_one(both, both, both), Accepted),
        (
            "the requirement open",
            over_one(both, "ensures r <= 20_u64;", both),
            Rejected("REL-6", "build(n: n)"),
        ),
        (
            "only the supplied function promises",
            over_one("requires n <= 10_u64;", both, both),
            Rejected("REL-6", ""),
        ),
        (
            "only the supplied function requires less",
            over_one(
                both,
                "ensures r <= 20_u64;",
                "requires n <= 20_u64; ensures r <= 20_u64;",
            ),
            Rejected("REL-6", "build(n: n)"),
        ),
    ]);
}

/// Two places, each with a value.
const TWO: &str = "struct Two { low: u64; high: u64; }\n\n";

/// [FN-5, EFF-5] a call through the parameter keeps what lies outside the
/// parameter's row and nothing inside it, though the supplied function writes
/// neither.
#[test]
fn a_call_keeps_what_the_parameters_row_does_not_write() {
    let program = |row: &str| {
        format!(
            "{TWO}fn probe<fn build(a: &Two) -> r: unit writes({row})>(a: &Two) -> r: unit writes(a) contract {{ requires a^.low <= 9_u64; }} {{ build(a: a); invariant kept: a^.low <= 9_u64; return unit; }}\n\nfn rest(a: &Two) -> r: unit pure {{ return unit; }}\n\nfn instance(a: &Two) -> r: unit writes(a) contract {{ requires a^.low <= 9_u64; }} {{ probe::<fn rest>(a: a); return unit; }}\n"
        )
    };
    assert_programs(vec![
        ("the other field", program("a.high"), Accepted),
        ("the whole value", program("a"), Rejected("REL-6", "")),
    ]);
}

/// A member with `contract`, bound to the function `actual` declares.
fn bound(member: &str, name: &str, actual: &str) -> String {
    format!(
        "interface Make {{ fn make{member}; }}\n\n{actual}\n\nbinding Bound : Make {{ make = {name}; }}\n\nfn probe<interface Make>() -> r: unit pure {{ return unit; }}\n\nfn instance() -> r: unit pure {{ return probe::<Bound>(); }}\n"
    )
}

/// [REL-6] what the supplied function requires is owed under the member's
/// requirements, and what the member promises where the function has
/// returned, its requirements still known.
#[test]
fn a_supplied_function_meets_the_contract_where_one_call_does() {
    let member = |clauses: &str| format!("(n: u64) -> r: u64 pure{}", contract(clauses));
    let same = |clauses: &str| {
        format!(
            "fn same(n: u64) -> r: u64 pure{} {{ return n; }}",
            contract(clauses)
        )
    };
    let entry = "make = same;";
    let program = |formal: &str, actual: &str| bound(&member(formal), "same", &same(actual));
    assert_programs(vec![
        (
            "a weaker requirement",
            program("requires n <= 10_u64;", "requires n <= 11_u64;"),
            Accepted,
        ),
        (
            "a stronger requirement",
            program("requires n <= 11_u64;", "requires n <= 10_u64;"),
            Rejected("REL-6", entry),
        ),
        (
            "a stronger promise",
            program("ensures r <= n + 1_u64;", "ensures r == n;"),
            Accepted,
        ),
        (
            "a weaker promise",
            program("ensures r == n;", "ensures r <= n;"),
            Rejected("REL-6", entry),
        ),
        (
            "a promise under the requirement",
            program(
                "requires n <= 10_u64; ensures r <= 10_u64;",
                "ensures r == n;",
            ),
            Accepted,
        ),
        (
            "that promise without it",
            program("ensures r <= 10_u64;", "ensures r == n;"),
            Rejected("REL-6", entry),
        ),
    ]);
    // A written argument is judged as an entry is.
    assert_programs(vec![
        (
            "a written argument that requires more",
            over_one("", "", "requires n <= 10_u64;"),
            Rejected("REL-6", "fn twice"),
        ),
        (
            "a written argument that promises less",
            over_one("ensures r <= 5_u64;", "", "ensures r <= 6_u64;"),
            Rejected("REL-6", "fn twice"),
        ),
    ]);
}

/// [REL-3, REL-6] a promise on a route is owed on that route.
#[test]
fn a_routed_promise_is_owed_on_its_route() {
    let member =
        "(n: u64) -> r: Option<u64> pure contract { ensures when Some(value: v): v <= 7_u64; }";
    let actual = |clauses: &str| {
        format!(
            "fn some(n: u64) -> r: Option<u64> pure{} {{ if n <= 7_u64 {{ return Some<u64>(value: n); }} return None<u64>(); }}",
            contract(clauses)
        )
    };
    assert_programs(vec![
        (
            "on the route",
            bound(
                member,
                "some",
                &actual(
                    "ensures when Some(value: v): v == n; ensures when Some(value: v): n <= 7_u64;",
                ),
            ),
            Accepted,
        ),
        (
            "not on the route",
            bound(
                member,
                "some",
                &actual("ensures when Some(value: v): v == n;"),
            ),
            Rejected("REL-6", "make = some;"),
        ),
    ]);
}

/// [EFF-5, STATE-3] a place the supplied function does not write has its
/// entry value where it returns, whatever the place's type and the relation;
/// one it may write has what its contract gives.
#[test]
fn a_promise_about_a_place_the_function_does_not_write_holds() {
    let program = |promise: &str, row: &str, clauses: &str, body: &str| {
        TWO.to_owned()
            + &bound(
                &format!("(a: &Two) -> r: unit writes(a) contract {{ ensures {promise}; }}"),
                "keep",
                &format!(
                    "fn keep(a: &Two) -> r: unit {row}{} {{ {body}return unit; }}",
                    contract(clauses)
                ),
            )
    };
    let (none, high) = (
        ("pure", "", ""),
        ("writes(a.high)", "", "set a^.high = 1_u64; "),
    );
    let entry = "make = keep;";
    let case = |promise: &str, (row, clauses, body): (&str, &str, &str)| {
        program(promise, row, clauses, body)
    };
    assert_programs(vec![
        (
            "an integer",
            case("a^.high == entry(a)^.high", none),
            Accepted,
        ),
        (
            "an integer it writes",
            case("a^.high == entry(a)^.high", high),
            Rejected("REL-6", entry),
        ),
        (
            "an integer beside the one it writes",
            case("a^.low == entry(a)^.low", high),
            Accepted,
        ),
        (
            "an order",
            case("a^.high >= entry(a)^.high", none),
            Accepted,
        ),
        (
            "an order it may break",
            case("a^.high >= entry(a)^.high", high),
            Rejected("REL-6", entry),
        ),
        ("a struct", case("a^ == entry(a)^", none), Accepted),
        (
            "a struct it writes",
            case("a^ == entry(a)^", high),
            Rejected("REL-6", entry),
        ),
        (
            "a place it writes and promises",
            case(
                "a^.high <= 1_u64",
                (
                    "writes(a.high)",
                    "ensures a^.high == 1_u64;",
                    "set a^.high = 1_u64; ",
                ),
            ),
            Accepted,
        ),
    ]);
}

/// [REL-4, REL-6] what a member's postcondition reads is defined where the
/// supplied function has returned: by the member's requirements, by the
/// route, or by what the function gives.
#[test]
fn a_promise_that_reads_an_element_owes_its_bound_at_the_binding() {
    let runs = "(rows: &[Slots<u8, 8>], i: u64)";
    let zero = |clauses: &str| {
        format!(
            "fn zero{runs} -> r: u64 pure{} {{ return 0_u64; }}",
            contract(clauses)
        )
    };
    let program = |formal: &str, actual: &str| {
        bound(
            &format!("{runs} -> r: u64 reads(rows) contract {{ {formal} }}"),
            "zero",
            &zero(actual),
        )
    };
    let entry = "make = zero;";
    let below = "ensures r <= rows^[i].len;";
    let given = "ensures r <= rows^[r].len;";
    let first = "ensures r == 0_u64;";
    let option = |formal: &str, actual: &str| {
        bound(
            &format!("{runs} -> r: Option<u64> reads(rows) contract {{ {formal} }}"),
            "find",
            &format!(
                "fn find{runs} -> r: Option<u64> reads(rows.len) contract {{ {actual} }} {{ if i < rows^.len {{ return Some<u64>(value: 0_u64); }} return None<u64>(); }}"
            ),
        )
    };
    let on_route =
        "ensures when Some(value: v): v == 0_u64; ensures when Some(value: v): i < rows^.len;";
    assert_programs(vec![
        ("no bound", program(below, first), Rejected("REL-6", entry)),
        (
            "a bound the member requires",
            program(&format!("requires i < rows^.len; {below}"), first),
            Accepted,
        ),
        (
            "a bound the function gives",
            program(&format!("requires 1_u64 <= rows^.len; {given}"), first),
            Accepted,
        ),
        (
            "the same with an empty run",
            program(given, first),
            Rejected("REL-6", entry),
        ),
        (
            "a bound the route gives",
            option("ensures when Some(value: v): v <= rows^[i].len;", on_route),
            Accepted,
        ),
        (
            "a bound another route lacks",
            option("ensures rows^[i].len <= 8_u64;", on_route),
            Rejected("REL-6", "make = find;"),
        ),
    ]);
    let raw = |requires: &str| {
        format!(
            "fn probe<fn width{runs} -> r: u64 reads(rows) contract {{ {requires}{below} }}>(rows: &[Slots<u8, 8>]) -> r: unit pure {{ return unit; }}\n\n{}\n\nfn instance(rows: &[Slots<u8, 8>]) -> r: unit pure {{ return probe::<fn zero>(rows: rows); }}\n",
            zero(first)
        )
    };
    assert_programs(vec![
        (
            "a written argument, no bound",
            raw(""),
            Rejected("REL-6", "fn zero"),
        ),
        (
            "a written argument, bounded",
            raw("requires i < rows^.len; "),
            Accepted,
        ),
    ]);
}

/// [REL-4, REL-6] what the ranges of a member's range clause read is owed
/// defined as well, before the clause's conclusions, and what a conclusion
/// reads owes nothing. The function returns 0, so each conclusion holds and
/// only a read can fail.
#[test]
fn a_promise_over_a_range_owes_the_reads_of_its_ends_at_the_binding() {
    let runs = "(rows: &[Slots<u8, 8>], i: u64)";
    let zero = format!(
        "fn zero{runs} -> r: u64 pure contract {{ ensures r == 0_u64; }} {{ return 0_u64; }}"
    );
    let program = |formal: &str| {
        bound(
            &format!("{runs} -> r: u64 reads(rows) contract {{ {formal} }}"),
            "zero",
            &zero,
        )
    };
    let entry = "make = zero;";
    let end = "ensures forall low(k in 0_u64..rows^[i].len): r <= k;";
    let given = "ensures forall low(k in 0_u64..rows^[r].len): r <= k;";
    let nested = "ensures forall low(j in 0_u64..i, k in 0_u64..rows^[j].len): r <= k;";
    assert_programs(vec![
        ("no bound", program(end), Rejected("REL-6", entry)),
        (
            "a bound the member requires",
            program(&format!("requires i < rows^.len; {end}")),
            Accepted,
        ),
        (
            "a bound that is one too weak",
            program(&format!("requires i <= rows^.len; {end}")),
            Rejected("REL-6", entry),
        ),
        (
            "a bound the function gives",
            program(&format!("requires 1_u64 <= rows^.len; {given}")),
            Accepted,
        ),
        (
            "the same with an empty run",
            program(given),
            Rejected("REL-6", entry),
        ),
        (
            "under a binder, no bound",
            program(nested),
            Rejected("REL-6", entry),
        ),
        (
            "under a binder, its range bounded",
            program(&format!("requires i <= rows^.len; {nested}")),
            Accepted,
        ),
        (
            "a conclusion's read",
            program("ensures forall low(k in 0_u64..i): r <= rows^[k].len;"),
            Accepted,
        ),
    ]);
    let raw = |requires: &str| {
        format!(
            "fn probe<fn width{runs} -> r: u64 reads(rows) contract {{ {requires}{end} }}>(rows: &[Slots<u8, 8>]) -> r: unit pure {{ return unit; }}\n\n{zero}\n\nfn instance(rows: &[Slots<u8, 8>]) -> r: unit pure {{ return probe::<fn zero>(rows: rows); }}\n"
        )
    };
    assert_programs(vec![
        (
            "a written argument, no bound",
            raw(""),
            Rejected("REL-6", "fn zero"),
        ),
        (
            "a written argument, bounded",
            raw("requires i < rows^.len; "),
            Accepted,
        ),
    ]);
}

/// [FN-5, REL-1, REL-6] A range clause that concludes a domain query, a row
/// of an element or a disjunction is judged on either side of a binding, and
/// an interface member's that no binding uses stops nothing.
#[test]
fn a_binding_over_any_range_conclusion_is_judged() {
    let cells = "(a: &Array<u64, 2>) -> r: unit";
    let clause = |conclusion: &str| format!("forall room(k in 0_u64..2_u64): {conclusion};");
    let known = "a^[k] <= 6_u64";
    let given = format!("requires forall low(k in 0_u64..2_u64): {known};");
    let promised = |conclusion: &str| {
        let promise = format!("ensures {}", clause(conclusion));
        bound(
            &format!("{cells} reads(a) contract {{ {given} {promise} }}"),
            "keep",
            &format!("fn keep{cells} pure contract {{ {given} }} {{ return unit; }}"),
        )
    };
    let required = |conclusion: &str| {
        let requirement = format!("requires {}", clause(conclusion));
        bound(
            &format!("{cells} reads(a) contract {{ {given} }}"),
            "keep",
            &format!("fn keep{cells} pure contract {{ {requirement} }} {{ return unit; }}"),
        )
    };
    let unbound = |conclusion: &str| {
        let member = format!(
            "interface Make {{ fn make{cells} reads(a) contract {{ ensures {} }}; }}",
            clause(conclusion)
        );
        format!("{member}\nfn probe() -> r: unit pure {{ return unit; }}\n")
    };
    let place = "a^[k] <= 7_u64";
    let mut wrong = Vec::new();
    // A row only a contract applies has no result fact [OP-17], so what is
    // known of it is given.
    for (known_of, holds, fails) in [
        (
            "a^[k] <= 9_u64",
            "a^[k] +defined 1_u64",
            "a^[k] -defined 1_u64",
        ),
        (
            "a^[k] <= 9_u64",
            "cvt.defined::<u64, u8>(a^[k])",
            "bnot(cvt.defined::<u64, u8>(a^[k]))",
        ),
        (
            "imin(a^[k], 4_u64) <= 3_u64",
            "imin(a^[k], 4_u64) <= 4_u64",
            "imin(a^[k], 4_u64) <= 2_u64",
        ),
        (
            "a^[k] <= 9_u64",
            "bor(a^[k] <= 9_u64, a^[k] >= 9_u64)",
            "bor(a^[k] <= 4_u64, a^[k] >= 9_u64)",
        ),
        ("a^[k] <= 9_u64", "a^[k] <= 10_u64", "a^[k] <= 8_u64"),
    ] {
        for (name, items, conclusion, rule) in [
            ("promised", promised(place), holds, None),
            ("promised", promised(place), fails, Some("REL-6")),
            ("required", required(place), holds, None),
            ("required", required(place), fails, Some("REL-6")),
            ("unbound", unbound(place), fails, None),
        ] {
            let source = format!(
                "{}{MAIN}",
                laid_out(&items)
                    .replace(known, known_of)
                    .replace(place, conclusion)
            );
            let failure = judge(&source).err();
            // The rejection is at the entry that binds the function.
            let found = failure
                .as_ref()
                .map(|failure| (failure.rule_id(), &source[span(failure)]));
            if found != rule.map(|rule| (Some(rule), "make = keep;")) {
                wrong.push(format!(
                    "{conclusion} {name}: expected {rule:?}, {}",
                    failure.map_or_else(|| "accepted".to_owned(), |failure| failure.to_string())
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [WAIT-1, FN-5] a waiting call through a parameter, made in place or
/// started, owes the parameter's requirement and gives its promise.
#[test]
fn a_waiting_call_uses_the_contract_the_parameter_states() {
    let both = "requires n <= 10_u64; ensures r <= 20_u64;";
    let program = |formal: &str, probe: &str, call: &str| {
        format!(
            "fn probe<fn build(n: u64) -> r: u64 pure waits{}>(n: u64) -> r: u64 pure waits{} {{ {call} return built; }}\n\nfn twice(n: u64) -> r: u64 pure waits{} {{ return n; }}\n\nfn instance() -> r: u64 pure waits {{ let got = probe::<fn twice>(n: 3_u64); return got; }}\n",
            contract(formal),
            contract(probe),
            contract(both)
        )
    };
    let direct = "let built = build(n: n);";
    let started = "let begun = spawn build(n: n); let built = begun;";
    let mut programs = Vec::new();
    for (call, site) in [(direct, "build(n: n)"), (started, "spawn build(n: n)")] {
        programs.extend([
            ("both", program(both, both, call), Accepted),
            (
                "the requirement open",
                program(both, "ensures r <= 20_u64;", call),
                Rejected("REL-6", site),
            ),
            (
                "only the supplied function promises",
                program("requires n <= 10_u64;", both, call),
                Rejected("REL-6", ""),
            ),
        ]);
    }
    assert_programs(programs);
}

/// [REL-3, FN-5] a clause of the parameter that an instance's type does not
/// admit states nothing there: the binding does not owe it, the call neither
/// owes nor gives it, and it is no rejection. At an integer it is judged.
#[test]
fn a_parameter_s_clause_an_instance_does_not_admit_states_nothing_there() {
    let program = |formal: &str, given: &str, actual: &str, values: &str| {
        let (instance, low, high) = if values.is_empty() {
            ("Bool", "yes", "no")
        } else {
            ("u64", "1_u64", values)
        };
        format!(
            "fn probe<T: copy, fn build(a: T, b: T) -> r: unit pure{}>(a: T, b: T) -> r: unit pure{} {{ return build(a: a, b: b); }}\n\nfn meet(a: {instance}, b: {instance}) -> r: unit pure{} {{ return unit; }}\n\nfn instance(yes: Bool, no: Bool) -> r: unit pure {{ return probe::<{instance}, fn meet>(a: {low}, b: {high}); }}\n",
            contract(formal),
            contract(given),
            contract(actual)
        )
    };
    let requires = "requires a <= b;";
    let ensures = "ensures a <= b;";
    assert_programs(vec![
        (
            "a requirement at Bool",
            program(requires, requires, "", ""),
            Accepted,
        ),
        (
            "a requirement at an integer",
            program(requires, requires, requires, "3_u64"),
            Accepted,
        ),
        (
            "a requirement at an integer, not held",
            program(requires, requires, requires, "0_u64"),
            Rejected("REL-6", ""),
        ),
        ("a promise at Bool", program(ensures, "", "", ""), Accepted),
        (
            "a promise at an integer, not given",
            program(ensures, "", "", "3_u64"),
            Rejected("REL-6", "fn meet"),
        ),
        (
            "a promise at an integer, given",
            program(&format!("{requires} {ensures}"), requires, "", "3_u64"),
            Accepted,
        ),
    ]);
}

/// [MOD-8] a receipt stands only for the contracts it was proved with: with
/// the receipts of other versions of a program kept, each version has the
/// verdict it has with none.
#[test]
fn an_edit_of_a_parameter_s_or_a_supplied_contract_judges_its_uses_again() {
    let both = "requires n <= 10_u64; ensures r <= 20_u64;";
    let kept = Kept::default();
    let source =
        |formal: &str, twice: &str| format!("{}{MAIN}", laid_out(&over_one(formal, both, twice)));
    let first = source(both, both);
    let (cold, _) = kept.check(&first);
    assert!(cold.is_ok(), "{cold:?}");
    let (warm, reused) = kept.check(&first);
    assert!(warm.is_ok() && reused > 0, "{warm:?}, {reused} reused");
    for (name, formal, twice, rule) in [
        (
            "the parameter promises less",
            "requires n <= 10_u64; ensures r <= 21_u64;",
            both,
            Some("REL-6"),
        ),
        (
            "the parameter requires more",
            "requires n <= 9_u64; ensures r <= 20_u64;",
            both,
            Some("REL-6"),
        ),
        (
            "the function promises less",
            both,
            "requires n <= 10_u64; ensures r <= 21_u64;",
            Some("REL-6"),
        ),
        (
            "the function requires more",
            both,
            "requires n <= 9_u64; ensures r <= 20_u64;",
            Some("REL-6"),
        ),
        (
            "the function promises more",
            both,
            "requires n <= 10_u64; ensures r <= 19_u64;",
            None,
        ),
        ("the first again", both, both, None),
    ] {
        let source = source(formal, twice);
        let text = |verdict: Result<(), crate::CompilationFailure>| {
            verdict.map_err(|failure| (failure.rule_id(), failure.to_string()))
        };
        let (alone, again) = (
            text(Kept::default().check(&source).0),
            text(kept.check(&source).0),
        );
        assert_eq!(
            alone.as_ref().err().and_then(|(rule, _)| *rule),
            rule,
            "{name}: {alone:?}"
        );
        assert_eq!(alone, again, "{name}");
        assert_eq!(text(kept.check(&source).0), again, "{name}, a second time");
    }
}

/// [FN-5] a body may use a promise whose bound no binding has shown, since
/// each binding owes it, and no subscript the body writes is bounded by it. A
/// parameter supplied for a parameter is a binding.
#[test]
fn an_unbound_promise_is_used_and_bounds_nothing() {
    let width = "fn width(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) contract { ensures r <= rows^[i].len; }";
    let probe = |rest: &str| {
        format!(
            "fn probe<{width}>(rows: &[Slots<u8, 8>], i: u64) -> r: u64 reads(rows) {{ let got = width(rows: rows, i: i); {rest} }}\n"
        )
    };
    let forwarded = |requires: &str| {
        let width = width.replace("contract { ", &format!("contract {{ {requires}"));
        format!(
            "fn probe<{width}>() -> r: unit pure {{ return unit; }}\n\nfn outer<{width}>() -> r: unit pure {{ return probe::<fn width>(); }}\n"
        )
    };
    assert_programs(vec![
        (
            "used under its bound",
            probe("if i < rows^.len { invariant within: got <= rows^[i].len; } return got;"),
            Accepted,
        ),
        (
            "read by the body",
            probe("let one = rows^[i].len; return one;"),
            Rejected("OP-4", ""),
        ),
        (
            "supplied for the same parameter",
            forwarded(""),
            Rejected("REL-6", "fn width"),
        ),
        (
            "supplied with its bound",
            forwarded("requires i < rows^.len; "),
            Accepted,
        ),
    ]);
}

/// [REL-6, OP-10] a prelude function supplied for a parameter gives what its
/// row in the operation table states, and a call through the parameter only
/// what the parameter's contract does.
#[test]
fn a_prelude_function_gives_its_rows_result() {
    let join = |promise: &str| {
        format!(
            "fn join(to: &Slots<u64, 8>, from: &Slots<u64, 8>) -> r: unit writes(to), writes(from) contract {{ requires from^.len <= to^.cap - to^.len; {promise} }}"
        )
    };
    let sum = "ensures to^.len == entry(to)^.len + entry(from)^.len;";
    let one_more = "ensures to^.len == entry(to)^.len + entry(from)^.len + 1_u64;";
    let bounds = "ensures to^.len >= entry(to)^.len; ensures to^.len >= entry(from)^.len;";
    let program = |promise: &str| {
        format!(
            "fn probe<{}>(to: &Slots<u64, 8>, from: &Slots<u64, 8>) -> r: unit writes(to), writes(from) contract {{ requires from^.len <= to^.cap - to^.len; }} {{ let left = to^.len; let right = from^.len; join(to: to, from: from); invariant exact: to^.len == left + right; return unit; }}\n\nfn instance(to: &Slots<u64, 8>, from: &Slots<u64, 8>) -> r: unit writes(to), writes(from) contract {{ requires from^.len <= to^.cap - to^.len; }} {{ probe::<fn append::<Slots<u64, 8>, Slots<u64, 8>>>(to: to, from: from); return unit; }}\n",
            join(promise)
        )
    };
    let idle =
        |promise: &str| program(promise).replace("invariant exact: to^.len == left + right; ", "");
    assert_programs(vec![
        ("the exact sum", program(sum), Accepted),
        (
            "one more",
            idle(one_more),
            Rejected("REL-6", "fn append::<Slots<u64, 8>, Slots<u64, 8>>"),
        ),
        ("the declared bounds", idle(bounds), Accepted),
        (
            "the exact sum from the declared bounds",
            program(bounds),
            Rejected("REL-6", ""),
        ),
    ]);
}

/// [EFF-5] the places one call names are compared at each call through the
/// parameter and not at the binding.
#[test]
fn two_places_of_one_argument_are_compared_at_each_call() {
    let program = |second: &str| {
        format!(
            "fn copy_one(v: &Array<u64, 4>, i: u64, j: u64) -> r: unit reads(v[i]), writes(v[j]) contract {{ requires i < 4_u64; requires j < 4_u64; }} {{ let one = v^[i]; set v^[j] = one; return unit; }}\n\nfn probe<fn move_one(v: &Array<u64, 4>, i: u64, j: u64) -> r: unit reads(v[i]), writes(v[j]) contract {{ requires i < 4_u64; requires j < 4_u64; }}>(v: &Array<u64, 4>) -> r: unit writes(v) {{ move_one(v: v, i: 0_u64, j: {second}); return unit; }}\n\nfn instance(v: &Array<u64, 4>) -> r: unit writes(v) {{ probe::<fn copy_one>(v: v); return unit; }}\n"
        )
    };
    assert_programs(vec![
        ("two elements", program("1_u64"), Accepted),
        ("one element twice", program("0_u64"), Rejected("EFF-5", "")),
    ]);
}

/// [INV-2, FN-5] a call through a parameter owes and gives the invariants of
/// the types it passes.
#[test]
fn a_bound_call_owes_and_gives_type_invariants() {
    let program = |before: &str| {
        format!(
            "struct Span {{ start: u64; end: u64; invariant ordered(span): span.start <= span.end; }}\n\nfn probe<fn fix(s: &Span) -> r: unit writes(s)>(s: &Span) -> r: u64 writes(s) {{ {before}fix(s: s); return s^.end - s^.start; }}\n\nfn reset(s: &Span) -> r: unit writes(s) {{ set s^.start = 0_u64; return unit; }}\n\nfn instance(s: &Span) -> r: u64 writes(s) {{ return probe::<fn reset>(s: s); }}\n"
        )
    };
    assert_programs(vec![
        ("the invariant held", program(""), Accepted),
        (
            "the invariant broken before the call",
            program("set s^.start = 9_u64; "),
            Rejected("REL-6", ""),
        ),
    ]);
}

/// [FN-5] each instance of a parameter has the contract its arguments give,
/// and is judged and formed once, however many calls go through it.
#[test]
fn a_binding_is_judged_once_for_each_instance() {
    let program = |calls: usize, limits: &[u64]| {
        let instances = limits
            .iter()
            .map(|limit| format!("let got{limit} = probe::<{limit}, fn twice>(n: 3_u64); "))
            .collect::<String>();
        let calls = (0..calls)
            .map(|call| format!("let built{call} = build(n: n); "))
            .collect::<String>();
        laid_out(&format!(
            "fn probe<const m: u64, fn build(n: u64) -> r: u64 pure contract {{ requires n <= m; }}>(n: u64) -> r: u64 pure contract {{ requires n <= m; }} {{ {calls}return n; }}\n\nfn twice(n: u64) -> r: u64 pure contract {{ requires n <= 10_u64; }} {{ return n; }}\n\nfn instance() -> r: unit pure {{ {instances}return unit; }}\n"
        ))
    };
    let judged = |items: String| {
        let (verdict, judged) = bindings(|| judge(&format!("{items}{MAIN}")));
        (
            verdict.map_err(|failure| failure.to_string()),
            judged
                .iter()
                .filter(|(_, supplied)| supplied.contains("twice"))
                .count(),
        )
    };
    let (one, two) = (judged(program(1, &[4])), judged(program(2, &[4])));
    assert_eq!((&one, one.1 > 0), (&two, true), "a call adds no judgment");
    assert_eq!(
        judged(program(1, &[4, 9])),
        (Ok(()), 2 * one.1),
        "each bound is an instance of its own"
    );
    let (verdict, _) = judged(program(1, &[4, 11]));
    assert!(
        verdict.is_err_and(|text| text.contains("REL-6")),
        "the second bound is judged apart"
    );
}

/// [REL-6, EFF-5] two parameters and the functions supplied for them with the
/// rows and contracts of Firn's `ScriptCommands` and its binding
/// `FirnCommands`: no write of another place reaches the lengths the promises
/// relate, and each promise needs the supplied function's own.
#[test]
fn a_function_that_writes_many_places_keeps_the_lengths_it_promises() {
    let call = |name: &str, clauses: &str| {
        format!(
            "fn {name}(hub: &Part, stage: &Part, sequence: &Part, memory: &Part, journal: &Option<Part>, keys: &ConcurrentHashMap<u8>, meta: &Meta, effects: &Box<Slots<u8>>, logged: Bool, input: &[u8], args: &Box<Slots<Part>>, client: &Part, env: &Part, time: &Part) -> appended: u64 reads(input), reads(args), reads(env), reads(time), writes(hub), writes(stage), writes(sequence), writes(memory), writes(journal), writes(keys), writes(meta), writes(effects), writes(client){}",
            contract(clauses)
        )
    };
    let entries = |name: &str, clauses: &str| {
        format!(
            "fn {name}(sequence: &Part, memory: &Part, journal: &Option<Part>, slots: &Entries<u8>, declared: &KeySet, undo: &Option<Part>, due: &Part, meta: &Meta, effects: &Box<Slots<u8>>, logged: Bool, input: &[u8], args: &Box<Slots<Part>>, client: &Part, env: &Part, time: &Part) -> result: Answer reads(declared), reads(meta.append_error), reads(meta.append_partial), reads(meta.sync_error), reads(input), reads(args), reads(env), reads(time), writes(sequence), writes(memory), writes(journal), writes(slots), writes(undo), writes(due), writes(effects), writes(client){}",
            contract(clauses)
        )
    };
    let log = "ensures meta^.log.inner.len >= entry(meta)^.log.inner.len;";
    let declared = "requires slots^.len == declared^.len;";
    let kept = "requires slots^.len == declared^.len; ensures slots^.len == entry(slots)^.len;";
    let program = |supplied: &str, supplied_entries: &str| {
        format!(
            "struct Part {{ n: u64; }}\n\nstruct Meta {{ log: Box<Slots<u8>>; append_error: u64; append_partial: u64; sync_error: u64; }}\n\nenum Answer {{ Completed(appended: u64); NeedWholeMap(); }}\n\nfn drive<{}, {}>() -> r: unit pure {{ return unit; }}\n\nfn probe<{}, {}>() -> r: unit pure {{ return drive::<fn command, fn command_entries>(); }}\n",
            call("call", log),
            entries("call_entries", kept),
            call("command", supplied),
            entries("command_entries", supplied_entries)
        )
    };
    assert_programs(vec![
        ("both", program(log, kept), Accepted),
        (
            "no promise of the log",
            program("", kept),
            Rejected("REL-6", "fn command"),
        ),
        (
            "no promise of the slots",
            program(log, declared),
            Rejected("REL-6", "fn command_entries"),
        ),
    ]);
}
