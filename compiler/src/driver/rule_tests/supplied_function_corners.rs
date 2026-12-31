//! Corners of the functions supplied for a function parameter or an interface member. The reference
//! is the specification: [REL-6] judges a binding as one call of the supplied function, by its own
//! row and contract, on the formal's parameters; [FN-4] judges it at the entry or the written
//! argument, used or not; [STATE-3, OWN-7] say which element a row's write leaves. Each accepted
//! program stands beside one that breaks the one fact it rests on.

use super::expansion::Modules;
use super::{MAIN, judge, span};
use crate::CompilerLimits;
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

/// `clauses` as a contract, and nothing for none.
fn contract(clauses: &str) -> String {
    if clauses.is_empty() {
        String::new()
    } else {
        format!(" contract {{ {clauses} }}")
    }
}

const IDLE: &str = "fn probe() -> r: unit pure { return unit; }";

/// A member with `head` and `formal`, and the binding of `keep`, with the same
/// parameters and result, `row`, `actual` and `body`, which nothing uses.
fn unused(head: &str, formal: (&str, &str), actual: (&str, &str), body: &str) -> String {
    format!(
        "interface Make {{ fn make{head} {}{}; }}\n\nfn keep{head} {}{} {{ {body} }}\n\nbinding Bound : Make {{ make = keep; }}\n\n{IDLE}\n",
        formal.0,
        contract(formal.1),
        actual.0,
        contract(actual.1)
    )
}

/// [FN-4, REL-6] a binding no program uses is judged, and so is an argument
/// written in a template no program instantiates.
#[test]
fn a_binding_nothing_uses_is_judged() {
    let head = "(n: u64) -> r: u64";
    let entry =
        |formal: &str, actual: &str| unused(head, ("pure", formal), ("pure", actual), "return n;");
    let template = |actual: &str| {
        format!(
            "fn inner<fn build(n: u64) -> r: u64 pure contract {{ requires n <= 10_u64; }}>() -> r: unit pure {{ return unit; }}\n\nfn twice(n: u64) -> r: u64 pure contract {{ requires n <= {actual}; }} {{ return n; }}\n\nfn outer<T: copy>(t: T) -> r: unit pure {{ return inner::<fn twice>(); }}\n\n{IDLE}\n"
        )
    };
    hold(vec![
        (
            "an entry that holds",
            entry("ensures r <= n;", "ensures r == n;"),
            Accept,
        ),
        (
            "an entry that promises less",
            entry("ensures r == n;", "ensures r <= n;"),
            Reject("REL-6", "make = keep;"),
        ),
        (
            "an entry that requires more",
            entry("", "requires n <= 3_u64;"),
            Reject("REL-6", "make = keep;"),
        ),
        ("a template that holds", template("10_u64"), Accept),
        (
            "a template that requires more",
            template("9_u64"),
            Reject("REL-6", "fn twice"),
        ),
    ]);
}

/// [REL-6] the parameters are matched by position, whatever each side names
/// them, and of two results each has its own promise.
#[test]
fn parameters_and_results_are_matched_by_position() {
    let program = |actual: &str| {
        format!(
            "interface Make {{ fn make(n: u64, m: u64) -> r: u64 pure contract {{ requires n < m; ensures r < m; }}; }}\n\nfn keep(m: u64, n: u64) -> out: u64 pure contract {{ {actual} }} {{ return m; }}\n\nbinding Bound : Make {{ make = keep; }}\n\n{IDLE}\n"
        )
    };
    let pair = |second: &str| {
        format!(
            "interface Make {{ fn make(n: u64) -> (low: u64, high: u64) pure contract {{ ensures low <= n; ensures n <= high; }}; }}\n\nfn keep(n: u64) -> (a: u64, b: u64) pure contract {{ ensures a <= n; {second} }} {{ return n, n; }}\n\nbinding Bound : Make {{ make = keep; }}\n\n{IDLE}\n"
        )
    };
    let entry = "make = keep;";
    hold(vec![
        (
            "by position",
            program("requires m < n; ensures out == m;"),
            Accept,
        ),
        (
            "by name",
            program("requires n < m; ensures out == m;"),
            Reject("REL-6", entry),
        ),
        (
            "the other parameter's value",
            program("requires m < n; ensures out <= n;"),
            Reject("REL-6", entry),
        ),
        ("each result", pair("ensures b == n;"), Accept),
        (
            "one result twice",
            pair("ensures a == n;"),
            Reject("REL-6", entry),
        ),
    ]);
}

/// [REL-3, REL-6] a promise on the error route is owed there though the
/// function promises on the other.
#[test]
fn each_route_is_owed_its_own_promise() {
    let head = "(n: u64) -> r: Result<u64, u64>";
    let body =
        "if n <= 4_u64 { return Ok<u64, u64>(value: n); } return Err<u64, u64>(error: 4_u64);";
    let both = "ensures when Ok(value: v): v <= 4_u64; ensures when Err(error: e): e < n;";
    let program = |actual: &str| unused(head, ("pure", both), ("pure", actual), body);
    let entry = "make = keep;";
    hold(vec![
        (
            "both",
            program(
                "ensures when Ok(value: v): v <= 3_u64 + 1_u64; ensures when Err(error: e): e + 1_u64 <= n;",
            ),
            Accept,
        ),
        (
            "no error route",
            program("ensures when Ok(value: v): v <= 4_u64;"),
            Reject("REL-6", entry),
        ),
        (
            "a weaker error route",
            program("ensures when Ok(value: v): v <= 4_u64; ensures when Err(error: e): e <= n;"),
            Reject("REL-6", entry),
        ),
        (
            "no value route",
            program("ensures when Err(error: e): e < n;"),
            Reject("REL-6", entry),
        ),
    ]);
}

/// [STATE-3, OWN-7, REL-6] a write of one element leaves the others their
/// entry values, where the formal's requirements tell the two apart, in a
/// plain promise and over a range.
#[test]
fn an_element_the_function_does_not_write_keeps_its_value() {
    let head = "(v: &Array<u64, 4>, j: u64) -> r: unit";
    let program = |formal: &str| {
        unused(
            head,
            ("writes(v)", formal),
            ("writes(v[j])", "requires j < 4_u64;"),
            "set v^[j] = 7_u64; return unit;",
        )
    };
    let one = "ensures v^[0_u64] == entry(v)^[0_u64];";
    let run = "ensures forall same(k in 1_u64..4_u64): v^[k] == entry(v)^[k];";
    let entry = "make = keep;";
    hold(vec![
        (
            "another element",
            program(&format!("requires 1_u64 <= j; requires j < 4_u64; {one}")),
            Accept,
        ),
        (
            "an element that may be it",
            program(&format!("requires j < 4_u64; {one}")),
            Reject("REL-6", entry),
        ),
        (
            "the run beside it",
            program(&format!("requires j == 0_u64; {run}")),
            Accept,
        ),
        (
            "a run that may hold it",
            program(&format!("requires j <= 1_u64; {run}")),
            Reject("REL-6", entry),
        ),
        (
            "its index too large",
            program("requires j <= 4_u64;"),
            Reject("REL-6", entry),
        ),
    ]);
}

/// [REL-6, STATE-6] two parameters of one type are apart in the judgment, and
/// a write of one says nothing for the other's promise.
#[test]
fn a_write_of_one_parameter_leaves_the_other() {
    let head = "(p: &u64, q: &u64) -> r: unit";
    let program = |promise: &str| {
        unused(
            head,
            ("writes(p), writes(q)", promise),
            ("writes(p)", "ensures p^ == 7_u64;"),
            "set p^ = 7_u64; return unit;",
        )
    };
    let entry = "make = keep;";
    hold(vec![
        ("the other", program("ensures q^ == entry(q)^;"), Accept),
        (
            "the two related",
            program("ensures p^ + q^ == 7_u64 + entry(q)^;"),
            Accept,
        ),
        (
            "the one written",
            program("ensures p^ == entry(p)^;"),
            Reject("REL-6", entry),
        ),
    ]);
}

/// [REL-6, FN-5] a formal over const and type parameters is judged at each
/// symbolic instance, where a const generic is any number.
#[test]
fn a_formal_over_const_generics_is_judged_at_the_template() {
    let program = |formal: &str, actual: &str| {
        format!(
            "fn inner<const m: u64, fn build(n: u64) -> r: u64 pure contract {{ requires n <= m; ensures r <= m; }}>() -> r: unit pure {{ return unit; }}\n\nfn cap<const k: u64>(n: u64) -> r: u64 pure contract {{ requires n <= {actual}; ensures r == n; }} {{ return n; }}\n\nfn outer<const k: u64>() -> r: unit pure {{ return inner::<{formal}, fn cap::<k>>(); }}\n\n{IDLE}\n"
        )
    };
    let generic = |entry: &str| {
        format!(
            "interface Pick<T: copy> {{ fn pick(a: T, b: T) -> r: T pure contract {{ ensures r == a; }}; }}\n\nfn first(a: u64, b: u64) -> r: u64 pure contract {{ ensures r == a; }} {{ return a; }}\n\nfn second(a: u64, b: u64) -> r: u64 pure contract {{ ensures r == b; }} {{ return b; }}\n\nbinding Bound : Pick<u64> {{ pick = {entry}; }}\n\n{IDLE}\n"
        )
    };
    hold(vec![
        ("the same bound", program("k", "k"), Accept),
        ("a wider requirement", program("k", "k + 1_u64"), Accept),
        (
            "a narrower requirement",
            program("k", "4_u64"),
            Reject("REL-6", "fn cap::<k>"),
        ),
        ("a type parameter's member", generic("first"), Accept),
        (
            "the other argument",
            generic("second"),
            Reject("REL-6", "pick = second;"),
        ),
    ]);
}

/// [INV-2, REL-6] what the types of the parameters and the result carry is
/// known in the judgment and needs no clause.
#[test]
fn a_binding_has_the_invariants_of_its_types() {
    let span = "struct Span { start: u64; end: u64; invariant ordered(s): s.start <= s.end; }\n\n";
    let program = |head: &str, promise: &str, body: &str| {
        format!(
            "{span}{}",
            unused(head, ("pure", promise), ("pure", ""), body)
        )
    };
    let made = "(n: u64) -> r: Span";
    let make = "return Span(start: n, end: n);";
    let entry = "make = keep;";
    hold(vec![
        (
            "the result",
            program(made, "ensures r.start <= r.end;", make),
            Accept,
        ),
        (
            "more than the result's",
            program(made, "ensures r.end <= r.start;", make),
            Reject("REL-6", entry),
        ),
        (
            "a parameter",
            program(
                "(s: Span) -> r: u64",
                "ensures s.start <= s.end;",
                "return s.end;",
            ),
            Accept,
        ),
        (
            "an element",
            program(
                "(s: Array<Span, 2>) -> r: u64",
                "ensures s[1_u64].start <= s[1_u64].end;",
                "return 0_u64;",
            ),
            Accept,
        ),
    ]);
}

/// [INV-2, REL-6, DER-2] a carried invariant a binding owes and does not derive
/// rejects it, here one whose problem is over the atoms' ceiling: its two sides
/// have 4500 numbers each.
#[test]
fn a_binding_that_leaves_a_type_invariant_unproved_is_rejected() {
    let fields = (0..9)
        .map(|at| format!("p{at}: Array<u64, 500>; "))
        .collect::<String>();
    let program = |invariant: &str| {
        format!(
            "struct Part {{ {fields}}}\n\nstruct Twin {{ x: Part; y: Part; {invariant}}}\n\ninterface Take {{ fn take(window: &Slots<Twin, 4>) -> value: Twin writes(window) contract {{ requires window^.len > 0_u64; }}; }}\n\nbinding Bound : Take {{ take = take_back::<Slots<Twin, 4>, Twin>; }}\n\n{IDLE}\n"
        )
    };
    hold(vec![
        (
            "the invariant over the ceiling",
            program("invariant same(t): t.x == t.y; "),
            Reject("REL-6", "take = take_back::<Slots<Twin, 4>, Twin>;"),
        ),
        ("no invariant", program(""), Accept),
        (
            "one within it",
            program("invariant first(t): t.x.p0[0_u64] <= t.y.p0[0_u64]; "),
            Accept,
        ),
    ]);
}

/// [REL-6] a member bound to another binding's member is judged by the
/// function that one names.
#[test]
fn a_member_bound_through_another_binding_is_judged() {
    let program = |promise: &str| {
        format!(
            "interface Low {{ fn low(n: u64) -> r: u64 pure; }}\n\ninterface High {{ fn high(n: u64) -> r: u64 pure contract {{ ensures {promise}; }}; }}\n\nfn keep(n: u64) -> r: u64 pure contract {{ ensures r <= n; }} {{ return n; }}\n\nbinding First : Low {{ low = keep; }}\n\nbinding Second : High {{ high = First::low; }}\n\n{IDLE}\n"
        )
    };
    hold(vec![
        ("what the function gives", program("r <= n + 1_u64"), Accept),
        (
            "more than it gives",
            program("r == n"),
            Reject("REL-6", "high = First::low;"),
        ),
    ]);
}

/// [FN-4, REL-6, MOD-8] an interface of another module is judged at the entry
/// that binds it, a read of its promise without a bound too, whose subscript
/// stands in the other module.
#[test]
fn an_interface_of_another_module_is_judged_at_the_entry() {
    let judged = |formal: &str, actual: &str| {
        let parameters = "(rows: &Array<Slots<u8, 8>, 4>, i: u64) -> r: u64";
        let interface = format!(
            "public interface Make {{\n  fn make{parameters} reads(rows) contract {{\n{formal}  }};\n}}\n"
        );
        let main = format!(
            "fn keep{parameters} pure contract {{\n  ensures {actual};\n}} {{\n  return 0_u64;\n}}\n\nbinding Bound : pkg::data::Make {{\n  make = keep;\n}}\n{MAIN}"
        );
        Modules::new(
            "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
            &[("data/module.wfm", &interface), ("main.wf", &main)],
        )
        .with(|graph, inputs| crate::check_module_program(graph, inputs, CompilerLimits::default()))
    };
    let (bound, promise) = (
        "    requires i < 4_u64;\n",
        "    ensures r <= rows^[i].len;\n",
    );
    let holds = judged(&format!("{bound}{promise}"), "r == 0_u64");
    assert!(holds.is_ok(), "{holds:?}");
    for (name, formal, actual) in [
        ("no bound of the read", promise.to_owned(), "r == 0_u64"),
        (
            "a weaker promise",
            format!("{bound}{promise}"),
            "r <= 1_u64",
        ),
    ] {
        let failure = judged(&formal, actual).expect_err(name);
        let text = failure.to_string();
        assert_eq!(failure.rule_id(), Some("REL-6"), "{name}: {text}");
        assert!(
            text.starts_with("main.wf:") && text.contains("make = keep;"),
            "{name}: {text}"
        );
    }
}
