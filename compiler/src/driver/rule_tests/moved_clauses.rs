//! Clauses over an element of a named constant, an element of a reference and
//! an operation applied to a read, and range clauses in the contracts of
//! members and function formals.

use super::expansion::Modules;
use super::{MAIN, assert_accepted, judge, rejected};
use crate::semantic::decisions::{Decision, decisions};
use crate::semantic::take_reads_met;
use crate::semantic::withheld::unjudging;
use crate::{CompilationFailure, CompilationFailureKind, CompilerLimits};

const TABLE: &str = "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\n";

/// A function that returns `unit`.
fn unit_fn(name: &str, parameters: &str, clauses: &str, body: &str) -> String {
    let contract = if clauses.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{clauses}}}")
    };
    format!("fn {name}({parameters}) -> r: unit pure{contract} {{\n{body}  return unit;\n}}\n\n")
}

fn program(items: &str) -> String {
    format!("{}\n{MAIN}", items.trim_end())
}

/// A name, a program's items, and the rule and the bytes of its rejection.
type Case<'a> = (&'a str, String, Option<(&'a str, &'a str)>);

/// Holds each `(name, items, expected)` to the verdict the specification's rules give: accepted, or
/// rejected at a rule and at the bytes it cites.
#[track_caller]
fn hold(cases: &[Case<'_>]) {
    let mut wrong = Vec::new();
    for (name, items, expected) in cases {
        let source = program(items);
        let verdict = judge(&source);
        let right = match (&verdict, expected) {
            (Ok(()), None) => true,
            (Err(failure), Some((rule, at))) => {
                failure.rule_id() == Some(*rule) && &source[super::span(failure)] == *at
            }
            _ => false,
        };
        if !right {
            wrong.push(format!(
                "== {name}: expected {expected:?}, got {:?}",
                verdict.map_err(|failure| failure.to_string())
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The check stops at `items` as unsupported, at a clause or a binding the
/// compiler does not judge yet: neither accepted nor rejected.
#[track_caller]
fn stops(name: &str, items: &str) {
    let source = program(items);
    let failure = judge(&source).expect_err(name);
    assert_eq!(
        failure.kind(),
        CompilationFailureKind::Unsupported,
        "{name}: {failure}"
    );
    assert_eq!(
        failure.kind_name(),
        Some("UnjudgedClause"),
        "{name}: {failure}"
    );
}

/// [REL-2, REL-3, CONST-2] an element of a named constant is a value of a
/// relation in every place a relation stands, and is the value the constant's
/// declaration gives.
#[test]
fn an_element_of_a_named_constant_is_read_in_every_place() {
    let of = |items: String| format!("{TABLE}{items}");
    let need = |clauses: &str| unit_fn("need", "n: u64", clauses, "");
    let calls = |n: u8| unit_fn("probe", "", "", &format!("  need(n: {n}_u64);\n"));
    let returns = |n: u8| {
        format!(
            "fn probe() -> r: u64 pure contract {{\n  ensures r <= table[0_u64];\n}} {{\n  return {n}_u64;\n}}\n"
        )
    };
    let local = |n: u8| {
        unit_fn(
            "probe",
            "",
            "",
            &format!("  let x = {n}_u64;\n  invariant low: x <= table[1_u64];\n"),
        )
    };
    let header = |n: u8| {
        unit_fn(
            "probe",
            "",
            "",
            &format!(
                "  let x = 5_u64;\n  for (\n    i in 0_u64..3_u64,\n    invariant low: x <= table[1_u64]\n  ) {{\n    set x = {n}_u64;\n  }}\n"
            ),
        )
    };
    let low = |n: u8| {
        format!(
            "struct Low {{\n  value: u64;\n  invariant low(v): v.value <= table[1_u64];\n}}\n\nfn probe() -> r: Low pure {{\n  return Low(value: {n}_u64);\n}}\n"
        )
    };
    let under = |most: u8| {
        unit_fn(
            "probe",
            "rows: &Array<u64, 4>",
            "  requires forall low(j in 0_u64..4_u64): rows^[j] <= table[j];\n",
            &format!("  invariant last: rows^[3_u64] <= {most}_u64;\n"),
        )
    };
    let ended = |end: u8| {
        unit_fn(
            "probe",
            "rows: &Array<u64, 4>",
            "  requires forall low(j in 0_u64..table[2_u64]): rows^[j] <= 3_u64;\n",
            &format!("  invariant first: rows^[{end}_u64] <= 3_u64;\n"),
        )
    };
    let bounded = "  requires n <= table[1_u64];\n";
    let defined = "  define top = table[1_u64];\n  requires n <= top;\n";
    hold(&[
        ("requirement", of(need(bounded) + &calls(5)), None),
        (
            "requirement fails",
            of(need(bounded) + &calls(6)),
            Some(("REL-6", "need(n: 6_u64)")),
        ),
        ("define", of(need(defined) + &calls(5)), None),
        (
            "define fails",
            of(need(defined) + &calls(6)),
            Some(("REL-6", "need(n: 6_u64)")),
        ),
        ("postcondition", of(returns(9)), None),
        (
            "postcondition fails",
            of(returns(10)),
            Some(("REL-6", "return 10_u64;")),
        ),
        ("local invariant", of(local(5)), None),
        (
            "local invariant fails",
            of(local(6)),
            Some(("REL-6", "invariant low: x <= table[1_u64];")),
        ),
        ("header invariant", of(header(4)), None),
        (
            "header invariant fails",
            of(header(6)),
            Some(("REL-6", "invariant low: x <= table[1_u64]")),
        ),
        ("type invariant", of(low(5)), None),
        (
            "type invariant fails",
            of(low(6)),
            Some(("REL-6", "Low(value: 6_u64)")),
        ),
        ("range conclusion", of(under(7)), None),
        (
            "range conclusion fails",
            of(under(6)),
            Some(("REL-6", "invariant last: rows^[3_u64] <= 6_u64;")),
        ),
        ("range end", of(ended(1)), None),
        (
            "range end fails",
            of(ended(2)),
            Some(("REL-6", "invariant first: rows^[2_u64] <= 3_u64;")),
        ),
        (
            "subscript past the constant's end",
            of(need("  requires n <= table[4_u64];\n")),
            Some(("REL-6", "[4_u64]")),
        ),
    ]);
}

/// [REL-2, REL-3, MSR-3] an element of a reference and an operation applied to
/// a read, in a requirement, a postcondition and a definition.
#[test]
fn a_read_below_a_reference_and_an_operation_on_a_read_are_values() {
    let source = "source: &Array<u64, 4>, i: u64";
    let need = |bound: &str| {
        unit_fn(
            "need",
            source,
            &format!("{bound}  requires source^[i] == 1_u64;\n"),
            "",
        )
    };
    let odd = |value: &str| {
        format!(
            "fn probe(a: &[Slots<u64, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < a^.len;\n  ensures r <= iand(a^[i].len, 1_u64);\n}} {{\n  return {value};\n}}\n"
        )
    };
    let masked = |given: &str| {
        format!(
            "{TABLE}{}{}",
            unit_fn(
                "need",
                "i: u64",
                "  define low = iand(i, table[0_u64]);\n  requires low <= 1_u64;\n",
                ""
            ),
            unit_fn(
                "probe",
                "i: u64",
                &format!("  requires iand(i, table[0_u64]) <= {given}_u64;\n"),
                "  need(i: i);\n"
            )
        )
    };
    hold(&[
        ("element bounded", need("  requires i < 4_u64;\n"), None),
        ("element without a bound", need(""), Some(("REL-6", "[i]"))),
        ("operation on a read", odd("0_u64"), None),
        (
            "operation on a read fails",
            odd("1_u64"),
            Some(("REL-6", "return 1_u64;")),
        ),
        ("operation in a definition", masked("1"), None),
        (
            "operation in a definition fails",
            masked("2"),
            Some(("REL-6", "need(i: i)")),
        ),
    ]);
}

/// [REL-3, REL-4, CALL-6] the contract of an interface member and of a
/// function formal is judged at its declaration: its requirements' reads in
/// written order, and whether it can hold at all.
#[test]
fn a_member_s_contract_is_judged_at_its_declaration() {
    let member = |clauses: &str| {
        format!(
            "{TABLE}interface Scan<T: copy> {{\n  fn run(a: &Array<u64, 10>, i: u64, seed: T) -> r: u64 pure contract {{\n{clauses}  }};\n}}\n"
        )
    };
    let formal = |clauses: &str| {
        format!(
            "{TABLE}fn drive<fn build(n: u64) -> r: u64 pure contract {{\n{clauses}}}>(n: u64) -> r: u64 pure {{\n  return n;\n}}\n"
        )
    };
    let contradictory = "    requires i <= table[2_u64];\n    ensures table[1_u64] <= i;\n";
    hold(&[
        (
            "range clause, constant and operation",
            member(
                "    requires forall small(j in 0_u64..10_u64): a^[j] <= 9_u64;\n    requires i <= table[1_u64];\n    ensures r <= iand(i, 1_u64);\n",
            ),
            None,
        ),
        (
            "subscript without a bound",
            member("    requires table[i] <= 3_u64;\n"),
            Some(("REL-6", "[i]")),
        ),
        (
            "subscript an earlier new form bounds",
            member("    requires i <= table[0_u64];\n    requires a^[i] <= 3_u64;\n"),
            None,
        ),
        (
            "subscript a later new form bounds",
            member("    requires a^[i] <= 3_u64;\n    requires i <= table[0_u64];\n"),
            Some(("REL-6", "[i]")),
        ),
        (
            "contradictory",
            member(contradictory),
            Some((
                "CALL-6",
                "fn run(a: &Array<u64, 10>, i: u64, seed: T) -> r: u64 pure contract {\n    requires i <= table[2_u64];\n    ensures table[1_u64] <= i;\n  }",
            )),
        ),
        (
            "function formal",
            formal("  requires n <= table[1_u64];\n"),
            None,
        ),
        (
            "function formal without a bound",
            formal("  requires table[n] <= 3_u64;\n"),
            Some(("REL-6", "[n]")),
        ),
    ]);
}

/// [CALL-6] an ordinary function whose contract contradicts itself only in
/// the new forms.
#[test]
fn a_contradictory_contract_of_the_new_forms_is_rejected() {
    let of = |low: u8| {
        format!(
            "{TABLE}fn probe(i: u64) -> r: u64 pure contract {{\n  requires i <= table[2_u64];\n  ensures table[{low}_u64] <= i;\n}} {{\n  return i;\n}}\n"
        )
    };
    let source = program(&of(1));
    let (failure, _) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("CALL-6"), "{failure}");
    // `i` may be 2 exactly, so this one is unproved and not contradictory.
    let source = program(&of(2));
    let (failure, at) = rejected(&source);
    assert_eq!(
        (failure.rule_id(), at),
        (Some("REL-6"), "return i;"),
        "{failure}"
    );
}

/// [OWN-17, REF-2] a clause only the formation forms may read only what
/// its place lets it read: a moved binding and an ended reference are
/// rejected, alone and after a constant's element, in a local invariant and in
/// a certificate's step.
#[test]
fn a_moved_clause_reads_only_live_values_and_valid_references() {
    let moved = |statement: &str| {
        unit_fn(
            "probe",
            "b: Box<u64>, n: u64",
            "",
            &format!("  let c = move b;\n{statement}"),
        )
    };
    let ended = |statement: &str| {
        format!(
            "{}{}",
            TABLE,
            unit_fn(
                "probe",
                "n: u64",
                "",
                &format!(
                    "  let rows = slots_new::<u64, 4>();\n  place_back(window: &rows, value: 1_u64);\n  let at = &rows[0_u64];\n  clear(window: &rows);\n{statement}"
                )
            )
        )
    };
    let step = |read: &str| format!("  invariant low: n <= n {{\n    use ({read});\n  }}\n");
    let mut wrong = Vec::new();
    for (rule, read, items) in [
        ("OWN-17", "b.inner", &moved as &dyn Fn(&str) -> String),
        ("REF-2", "at^", &ended),
    ] {
        for clause in [
            format!("{read} <= n"),
            format!("{read} <= table[1_u64]"),
            format!("table[1_u64] <= {read}"),
        ] {
            for statement in [format!("  invariant low: {clause};\n"), step(&clause)] {
                let items = items(&statement);
                let items = if items.starts_with(TABLE) {
                    items
                } else {
                    format!("{TABLE}{items}")
                };
                let source = program(&items);
                let verdict = judge(&source);
                let cited = verdict.as_ref().err().and_then(CompilationFailure::rule_id);
                if cited != Some(rule) {
                    wrong.push(format!(
                        "== {statement}{:?}",
                        verdict.map_err(|failure| failure.to_string())
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [MOD-5] a clause only the formation forms reads no private field of
/// another module's struct, alone and after a constant's element, wherever a
/// clause stands.
#[test]
fn a_moved_clause_reads_no_private_field() {
    let interface = "public struct Pair {\n  public left: u64;\n  right: u64;\n}\n";
    let judged = |items: &str| {
        let main = format!(
            "alias Pair = pkg::data::Pair;\n\n{}",
            program(&format!("{TABLE}{items}"))
        );
        Modules::new(
            "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
            &[("data/module.wfm", interface), ("main.wf", &main)],
        )
        .with(|graph, inputs| crate::check_module_program(graph, inputs, CompilerLimits::default()))
    };
    let sites = |clause: &str| {
        [
            (
                "requirement",
                unit_fn("probe", "p: Pair", &format!("  requires {clause};\n"), ""),
            ),
            (
                "define",
                unit_fn(
                    "probe",
                    "p: Pair",
                    &format!(
                        "  define low = iand({}, table[1_u64]);\n  requires low <= 1_u64;\n",
                        if clause.contains("right") {
                            "p.right"
                        } else {
                            "p.left"
                        }
                    ),
                    "",
                ),
            ),
            (
                "local invariant",
                unit_fn(
                    "probe",
                    "p: Pair",
                    &format!(
                        "  requires p.left <= 1_u64;\n  requires {};\n",
                        "p.left <= table[1_u64]"
                    ),
                    &format!("  invariant low: {clause};\n"),
                ),
            ),
            (
                "range clause",
                unit_fn(
                    "probe",
                    "p: Pair, rows: &Array<u64, 4>",
                    &format!(
                        "  requires forall low(j in 0_u64..4_u64) when rows^[j] == 1_u64: {clause};\n"
                    ),
                    "",
                ),
            ),
            (
                "member",
                format!(
                    "interface Scan<T: copy> {{\n  fn run(p: Pair, seed: T) -> r: u64 pure contract {{\n    requires {clause};\n  }};\n}}\n"
                ),
            ),
        ]
    };
    let mut wrong = Vec::new();
    for clause in ["p.right <= table[1_u64]", "table[1_u64] <= p.right"] {
        for (site, items) in sites(clause) {
            let verdict = judged(&items);
            let kind = verdict
                .as_ref()
                .err()
                .map(|failure| (failure.rule_id(), failure.kind_name()));
            if kind != Some((Some("MOD-5"), Some("InaccessibleField"))) {
                wrong.push(format!(
                    "== {site}: {clause}: {:?}",
                    verdict.map_err(|failure| failure.to_string())
                ));
            }
        }
    }
    // The published field is read in each of the same places.
    for (site, items) in sites("p.left <= table[1_u64]") {
        if let Err(failure) = judged(&items) {
            wrong.push(format!("== {site}: published: {failure}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Decision `unimplemented-source-stops-as-unsupported`: a function stops at a moved clause it
/// owes, its own or its callee's, that the checker does not judge. No source has such a clause, so
/// the answers are taken away.
#[test]
fn a_moved_clause_that_is_not_judged_stops() {
    let bounded = "  requires n <= table[1_u64];\n";
    let own = format!("{TABLE}{}", unit_fn("probe", "n: u64", bounded, ""));
    let need = unit_fn("need", "n: u64", bounded, "");
    let calls = format!(
        "{TABLE}{need}{}",
        unit_fn("probe", "", "", "  need(n: 5_u64);\n")
    );
    for (name, items) in [("own clause", own), ("callee's clause", calls)] {
        assert_accepted(&program(&items));
        unjudging("n <= table", || stops(name, &items));
    }
}

/// [REL-3, REL-4, REL-6] a type's invariant over a product with a const generic,
/// or over the equality of long arrays, bounds no subscript of a later one,
/// whose read is owed at the declaration; an earlier invariant that bounds it
/// does, beside either.
#[test]
fn a_type_s_invariant_over_a_product_or_a_long_equality_bounds_no_later_read() {
    let product = |bound: &str| {
        format!(
            "struct Row<const n: u64> {{\n  cells: Array<u64, n>;\n  at: u64;\n{bound}  invariant scaled(v): n * v.at < n;\n  invariant low(v): v.cells[v.at] <= 9_u64;\n}}\n\n{}",
            unit_fn("keep", "row: Row<4>", "", "")
        )
    };
    let equality = |bound: &str| {
        format!(
            "struct Held {{\n  rows: Array<Array<u32, 5000>, 4>;\n  cells: Array<u64, 4>;\n  at: u64;\n{bound}  invariant(v): forall zero(k in 0_u64..4_u64) when v^.rows[k] == v^.rows[0_u64]: v^.cells[k] == 0_u64;\n  invariant low(v): v.cells[v.at] <= 9_u64;\n}}\n"
        )
    };
    let unbounded = Some(("REL-6", "[v.at]"));
    hold(&[
        ("product", product(""), unbounded),
        (
            "product, bounded",
            product("  invariant inside(v): v.at < n;\n"),
            None,
        ),
        ("equality", equality(""), unbounded),
        (
            "equality, bounded",
            equality("  invariant inside(v): v.at < 4_u64;\n"),
            None,
        ),
    ]);
}

/// [REL-2] a product with a const generic is a value of a local invariant and
/// of a contract's definition, whether or not a clause reads the definition.
#[test]
fn a_product_with_a_const_generic_is_a_value() {
    let generic = |clauses: &str, body: &str, x: u8| {
        let use_it = unit_fn("use_it", "", "", &format!("  probe::<2>(x: {x}_u64);\n"));
        format!(
            "{TABLE}{}{use_it}",
            unit_fn("probe<const n: u64>", "x: u64", clauses, body)
        )
    };
    let same = "  invariant low: n * x <= n * x;\n";
    let more = "  invariant low: n * x + 1_u64 <= n * x;\n";
    let product = "  define p = n * table[0_u64];\n";
    let read = format!("{product}  requires x <= p;\n");
    let unread = format!("{product}  requires x <= 9_u64;\n");
    hold(&[
        ("local invariant", generic("", same, 1), None),
        (
            "local invariant fails",
            generic("", more, 1),
            Some(("REL-6", more.trim())),
        ),
        (
            "definition a requirement reads",
            generic(&read, "", 18),
            None,
        ),
        (
            "definition a requirement reads, fails",
            generic(&read, "", 19),
            Some(("REL-6", "probe::<2>(x: 19_u64)")),
        ),
        ("definition no clause reads", generic(&unread, "", 9), None),
    ]);
}

/// [FN-4, REL-6] a binding whose formal or actual states a constant's element
/// or a range clause is judged as one call: the formal's requirements hold and
/// the actual's are owed.
#[test]
fn a_binding_of_a_new_form_is_judged_as_a_call() {
    let bind = |formal: &str, actual: &str| {
        let actual = if actual.is_empty() {
            String::new()
        } else {
            format!(" contract {{\n{actual}}}")
        };
        format!(
            "{TABLE}fn drive<fn build(a: &Array<u64, 4>, n: u64) -> r: u64 pure contract {{\n{formal}}}>(n: u64) -> r: u64 pure {{\n  return n;\n}}\n\nfn twice(a: &Array<u64, 4>, n: u64) -> r: u64 pure{actual} {{\n  return n;\n}}\n\nfn probe() -> r: u64 pure {{\n  let got = drive::<fn twice>(n: 3_u64);\n  return got;\n}}\n"
        )
    };
    let constant = "  requires n <= table[1_u64];\n";
    let less = "  requires n <= table[2_u64];\n";
    let range = "  requires forall low(j in 0_u64..4_u64): a^[j] <= 9_u64;\n";
    let wider = "  requires forall low(j in 0_u64..4_u64): a^[j] <= 10_u64;\n";
    let plain = "  requires n <= 5_u64;\n";
    let owed = Some(("REL-6", "fn twice"));
    hold(&[
        ("no new form", bind(plain, plain), None),
        ("formal's range clause", bind(range, ""), None),
        ("formal's constant", bind(constant, plain), None),
        (
            "formal's constant, which allows more",
            bind(constant, less),
            owed,
        ),
        ("actual's constant", bind(plain, constant), None),
        (
            "actual's constant, which allows less",
            bind(plain, less),
            owed,
        ),
        ("both range clauses", bind(range, wider), None),
        (
            "both range clauses, the actual's stronger",
            bind(wider, range),
            owed,
        ),
        // The formal names no place of `a`, which FN-4 judges first.
        (
            "actual's range clause alone",
            bind(plain, range),
            Some(("FN-4", "fn twice")),
        ),
    ]);
}

/// [REF-4, REL-5] a range step over a base with no range kind is REF-4's
/// rejection at the step, with the base's type; an array has one, and a
/// relation reads no run of it. Each repair is carried out as written.
#[test]
fn a_range_step_in_a_relation_is_judged_by_its_base() {
    let row = "struct Row {\n  small: u64;\n}\n\n";
    let of = |parameter: &str, clauses: &str| {
        format!("{row}{}", unit_fn("probe", parameter, clauses, ""))
    };
    let step = "[0_u64..1_u64]";
    for (parameter, base) in [
        ("a: u64", "u64"),
        ("a: Row", "Row"),
        ("a: Ring<u64, 4>", "Ring<u64, 4>"),
    ] {
        for clauses in [
            format!("  requires a{step}.len == 1_u64;\n"),
            format!("  define width = a{step}.len;\n  requires width == 1_u64;\n"),
        ] {
            let source = program(&of(parameter, &clauses));
            let (failure, at) = rejected(&source);
            assert_eq!(
                (failure.rule_id(), at),
                (Some("REF-4"), step),
                "{clauses}{failure}"
            );
            assert_eq!(failure.kind_name(), Some("RangeStepOverNoRun"), "{failure}");
            let said = failure.to_string();
            assert!(said.contains(&format!("base: {base}")), "{said}");
            assert!(
                said.contains("delete the range step: a relation reads the value itself, or a field, an element or a measure its type has"),
                "{said}"
            );
        }
    }
    let array = program(&of(
        "a: Array<u64, 4>",
        &format!("  requires a{step}.len == 1_u64;\n"),
    ));
    let (failure, at) = rejected(&array);
    assert_eq!((failure.rule_id(), at), (Some("REL-5"), step), "{failure}");
    for (parameter, clause) in [
        ("a: u64", "a == 1_u64"),
        ("a: Row", "a.small == 1_u64"),
        ("a: Array<u64, 4>", "a[0_u64] == 1_u64"),
        ("a: Array<u64, 4>", "a.len == 4_u64"),
    ] {
        assert_accepted(&program(&of(parameter, &format!("  requires {clause};\n"))));
    }
}

/// [PRF-1, REL-4] a certificate step's subscript that nothing bounds rejects
/// the certificate at the step, and one the function bounds does not. The
/// multiplied step keeps the certificate from being redundant.
#[test]
fn an_unproved_subscript_of_a_step_is_the_certificate_s_rejection() {
    let of = |clause: &str| {
        format!(
            "fn probe(a: &[Slots<u8, 8>], i: u64, p: u64, k: u64, j: u64, n: u64, most: u64) -> r: u64 pure contract {{\n{clause}  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base + j < span {{\n    use n times (p < k);\n    use (j < n);\n    use (a^[i].len <= 8_u64);\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    let without = |clause: &str| of(clause).replace("    use (a^[i].len <= 8_u64);\n", "");
    let step = "use (a^[i].len <= 8_u64);";
    let source = program(&of(""));
    let (failure, at) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{failure}");
    assert!(
        step.contains(at) && failure.to_string().contains("[i]"),
        "{at}: {failure}"
    );
    assert_accepted(&program(&without("")));
}

/// [REL-3] a clause a generic declaration writes is judged at the
/// declaration: a malformed one is reported there and once, whatever its
/// instances, and one an instance's type does not admit states nothing there.
#[test]
fn a_generic_declaration_s_malformed_clause_is_reported_once() {
    let bound = |invariant: &str| {
        format!(
            "struct Bound<T: copy> {{\n  low: T;\n  high: T;\n  size: u64;\n  invariant {invariant};\n}}\n\nfn probe(a: Bound<Bool>) -> r: unit pure {{\n  return unit;\n}}\n\nfn other(a: Bound<u8>) -> r: unit pure {{\n  return unit;\n}}\n"
        )
    };
    let source = program(&bound("sized(v): v.size[0_u64] <= 1_u64"));
    let failure = judge(&source).expect_err("the invariant is malformed");
    let said = failure.to_string();
    assert_eq!(said.matches("error[").count(), 1, "{said}");
    assert!(source[super::span(&failure)].contains("[0_u64]"), "{said}");
    let most = |clause: &str| {
        format!(
            "fn many<T: copy>(a: T, b: T) -> r: unit pure contract {{\n  requires {clause};\n}} {{\n  return unit;\n}}\n\nfn probe(yes: Bool, no: Bool) -> r: unit pure {{\n  many::<Bool>(a: yes, b: no);\n  return unit;\n}}\n"
        )
    };
    hold(&[
        (
            "ordering of a type parameter's values",
            bound("ordered(v): v.low <= v.high"),
            None,
        ),
        ("ordering at Bool", most("a <= b"), None),
        (
            "ordering at Bool in a range clause",
            most("forall low(j in 0_u64..1_u64): a <= b"),
            None,
        ),
    ]);
}

/// [REL-3, PRF-1] an ordering of a type parameter's values forms at the
/// template, and an instance at `Bool` leaves it inactive wherever it stands:
/// an invariant owes nothing and states nothing there, a step states nothing,
/// and a definition without a value is no failure. An integer instance is
/// judged as usual.
#[test]
fn a_relation_a_concrete_instance_does_not_admit_states_nothing_there() {
    let keep = |clauses: &str, body: &str| {
        format!(
            "fn keep<T: copy>(a: T, b: T) -> r: unit pure contract {{\n{}}} {{\n{body}  return unit;\n}}\n\n",
            clauses.replace("ORDERED", "  requires a <= b;\n")
        )
    };
    let looped = |invariant: &str| {
        keep(
            "ORDERED",
            &format!(
                "  for (\n    i in 0_u64..3_u64,\n    invariant {invariant}\n  ) {{\n    invariant still: a <= b;\n  }}\n"
            ),
        )
    };
    let sum = "  define sum = a + b;\n";
    let bools = unit_fn(
        "probe",
        "yes: Bool, no: Bool",
        "",
        "  keep::<Bool>(a: yes, b: no);\n",
    );
    let words = |a: u8, b: u8| {
        unit_fn(
            "probe",
            "",
            "",
            &format!("  keep::<u64>(a: {a}_u64, b: {b}_u64);\n"),
        )
    };
    let mut cases = Vec::new();
    for (name, kept) in [
        (
            "local invariant",
            keep("ORDERED", "  invariant still: a <= b;\n"),
        ),
        ("header invariant", looped("still_so: a <= b")),
        (
            "header range invariant",
            looped("forall low(j in 0_u64..1_u64): a <= b"),
        ),
        (
            "definition",
            keep(&format!("{sum}ORDERED  requires sum <= a;\n"), ""),
        ),
        (
            "definition of a definition",
            keep(
                &format!("{sum}  define more = sum + a;\nORDERED  requires more <= a;\n"),
                "",
            ),
        ),
        (
            "definition in a range clause",
            keep(
                &format!("{sum}ORDERED  requires forall low(j in 0_u64..1_u64): sum <= a;\n"),
                "",
            ),
        ),
        (
            "definition in a postcondition",
            keep(&format!("{sum}ORDERED  ensures sum <= sum;\n"), ""),
        ),
        (
            "definition no clause reads",
            keep(&format!("{sum}ORDERED"), ""),
        ),
    ] {
        cases.push((name, format!("{kept}{bools}"), None));
        cases.push((name, format!("{kept}{}", words(0, 0)), None));
        cases.push((
            name,
            format!("{kept}{}", words(3, 1)),
            Some(("REL-6", "keep::<u64>(a: 3_u64, b: 1_u64)")),
        ));
    }
    let read = |clauses: &str| {
        format!(
            "fn keep<T: copy>(xs: &Array<T, 4>, a: T) -> r: unit pure contract {{\n{clauses}}} {{\n  return unit;\n}}\n\n{}",
            unit_fn(
                "probe",
                "xs: &Array<Bool, 4>, a: Bool",
                "",
                "  keep::<Bool>(xs: xs, a: a);\n"
            )
        )
    };
    cases.push((
        "definition of an element's sum",
        read("  define sum = xs^[0_u64] + a;\n  requires sum <= a;\n"),
        None,
    ));
    cases.push((
        "an element's sum",
        read("  requires xs^[0_u64] + a <= a;\n"),
        None,
    ));
    // The two steps bound `n` by `count` through the element, which the target
    // does not read.
    let bounded = |instance: &str, element: &str, given: &str| {
        format!(
            "fn keep<T: copy, const n: u64>(values: &Array<T, 1>, count: u64) -> r: unit pure contract {{\n  requires forall between(q in 0_u64..1_u64): n <= values^[q], values^[q] <= count;\n}} {{\n  invariant enough: n <= count {{\n    use (n <= values^[0_u64]);\n    use (values^[0_u64] <= count);\n  }}\n  return unit;\n}}\n\n{}",
            unit_fn(
                "probe",
                &format!("values: &Array<{element}, 1>, count: u64"),
                given,
                &format!("  keep::<{instance}>(values: values, count: count);\n")
            )
        )
    };
    let within =
        "  requires forall within(q in 0_u64..1_u64): 5_u64 <= values^[q], values^[q] <= count;\n";
    cases.push((
        "steps at an integer",
        bounded("u64, 5", "u64", within),
        None,
    ));
    cases.push((
        "steps not needed at Bool",
        bounded("Bool, 0", "Bool", ""),
        None,
    ));
    let needed = "invariant enough: n <= count {\n    use (n <= values^[0_u64]);\n    use (values^[0_u64] <= count);\n  }";
    cases.push((
        "steps needed at Bool",
        bounded("Bool, 5", "Bool", ""),
        Some(("REL-6", needed)),
    ));
    hold(&cases);
}

/// [MOD-5, OWN-17, REF-2] a step that names a range clause only the
/// formation forms reads in its values only what its place lets it read, in
/// a local invariant and in a separation certificate, whose comparisons are
/// judged alike.
#[test]
fn a_step_naming_a_moved_range_clause_reads_only_what_it_may() {
    let below = "forall low(j in 0_u64..4_u64): rows^[j] <= table[j]";
    let small = |value: &str| {
        format!("  invariant small: rows^[i] <= 9_u64 {{\n    use low({value});\n  }}\n")
    };
    let apart = |step: &str| {
        format!(
            "  for (\n    k in 0_u64..4_u64,\n    apart(x, y) {{\n      use {step};\n    }}\n  ) {{\n  }}\n"
        )
    };
    let probe = |parameters: &str, before: &str, value: &str| {
        let one = |clauses: &str, body: &str| {
            unit_fn(
                "probe",
                &format!("{parameters}, rows: &Array<u64, 4>, i: u64"),
                &format!("{clauses}  requires i < 4_u64;\n"),
                &format!("{before}{body}"),
            )
        };
        let required = format!("  requires {below};\n");
        let headed = format!(
            "  for (\n    k in 0_u64..4_u64,\n    invariant {below}\n  ) {{\n{}  }}\n",
            small(value)
                .lines()
                .map(|line| format!("  {line}\n"))
                .collect::<String>()
        );
        [
            ("requirement", one(&required, &small(value))),
            (
                "header invariant",
                one(
                    "  requires forall given(j in 0_u64..4_u64): rows^[j] <= table[j];\n",
                    &headed,
                ),
            ),
            ("apart", one(&required, &apart(&format!("low({value})")))),
            (
                "apart comparison",
                one(&required, &apart(&format!("({value} <= 3_u64)"))),
            ),
        ]
    };
    let mut wrong = Vec::new();
    let mut expect =
        |site: &str, value: &str, rule: Option<&str>, verdict: Result<(), CompilationFailure>| {
            let cited = verdict.as_ref().err().and_then(CompilationFailure::rule_id);
            let right = match rule {
                Some(rule) => cited == Some(rule),
                // The certificate may still be redundant or fall short.
                None => verdict.is_ok() || matches!(cited, Some("PRF-1" | "REL-6")),
            };
            if !right {
                wrong.push(format!(
                    "== {site}: {value}: {:?}",
                    verdict.map_err(|failure| failure.to_string())
                ));
            }
        };
    let interface = "public struct Pair {\n  public left: u64;\n  right: u64;\n}\n";
    for (value, rule) in [("p.right", Some("MOD-5")), ("p.left", None)] {
        for (site, items) in probe("p: Pair", "", value) {
            let main = format!(
                "alias Pair = pkg::data::Pair;\n\n{}",
                program(&format!("{TABLE}{items}"))
            );
            let verdict = Modules::new(
                "pkg::data: [];\npkg: [pkg::data, std::process];\n\nentry main = pkg::main;\n",
                &[("data/module.wfm", interface), ("main.wf", &main)],
            )
            .with(|graph, inputs| {
                crate::check_module_program(graph, inputs, CompilerLimits::default())
            });
            expect(site, value, rule, verdict);
        }
    }
    let ended = "  let spare = slots_new::<u64, 4>();\n  place_back(window: &spare, value: 1_u64);\n  let at = &spare[0_u64];\n  clear(window: &spare);\n";
    for (parameters, before, value, rule) in [
        (
            "b: Box<u64>",
            "  let c = move b;\n",
            "b.inner",
            Some("OWN-17"),
        ),
        ("n: u64", ended, "at^", Some("REF-2")),
        ("n: u64", "", "n", None),
    ] {
        for (site, items) in probe(parameters, before, value) {
            expect(
                site,
                value,
                rule,
                judge(&program(&format!("{TABLE}{items}"))),
            );
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-3, REL-4] the subscripts a requirement reads are judged at the
/// function that declares it, whether or not anything calls it.
#[test]
fn a_requirement_s_unproved_read_is_rejected_at_its_declaration() {
    let need = unit_fn(
        "need",
        "rows: &Array<u64, 4>, i: u64",
        "  requires rows^[i] <= 3_u64;\n",
        "",
    );
    let called = format!(
        "{need}{}",
        unit_fn(
            "probe",
            "rows: &Array<u64, 4>",
            "  requires rows^[1_u64] <= 3_u64;\n",
            "  need(rows: rows, i: 1_u64);\n"
        )
    );
    hold(&[
        ("uncalled", need, Some(("REL-6", "[i]"))),
        ("called", called, Some(("REL-6", "[i]"))),
    ]);
}

/// [REL-4] a read of a payload is defined where the value holds the variant
/// it selects, and a relation owes that in each place it stands, before its
/// own instance: each comparison here is true of every `u64`, so nothing but
/// the selection can fail.
#[test]
fn a_payload_a_relation_reads_owes_its_variant() {
    let pick =
        |items: String| format!("enum Pick {{\n  Low(v: u64);\n  High(v: u64);\n}}\n\n{items}");
    let returned = |variant: &str| {
        pick(format!(
            "fn probe(n: u64) -> r: Pick pure contract {{\n  ensures r.Low.v >= 0_u64;\n}} {{\n  return Pick::{variant}(v: n);\n}}\n"
        ))
    };
    // `body` in the arm of one variant, whose value `s` holds there.
    let arm = |variant: &str, body: &str| {
        let other = if variant == "Low" { "High" } else { "Low" };
        let body = body
            .lines()
            .map(|line| format!("    {line}\n"))
            .collect::<String>();
        pick(unit_fn(
            "probe",
            "s: Pick",
            "",
            &format!(
                "  match s {{\n    {variant}(v: x) => {{\n{body}    }}\n    {other}(v: y) => {{\n    }}\n  }}\n"
            ),
        ))
    };
    let local = "  invariant any: s.Low.v >= 0_u64;\n";
    let header = "  let at = 0_u64;\n  for (\n    i in 0_u64..3_u64,\n    invariant any: s.Low.v >= 0_u64\n  ) {\n    set at = i;\n  }\n";
    let read = Some(("REL-6", ".Low.v"));
    hold(&[
        (
            "requirement",
            pick(unit_fn(
                "need",
                "s: Pick",
                "  requires s.Low.v >= 0_u64;\n",
                "",
            )),
            read,
        ),
        ("postcondition of a held variant", returned("Low"), None),
        ("postcondition", returned("High"), read),
        ("local invariant of a held variant", arm("Low", local), None),
        (
            "local invariant of the other variant",
            arm("High", local),
            read,
        ),
        (
            "header invariant of a held variant",
            arm("Low", header),
            None,
        ),
        (
            "header invariant of the other variant",
            arm("High", header),
            read,
        ),
    ]);
    // A certificate's step owes the same [PRF-1]; the multiplied step keeps
    // the certificate from being redundant.
    let step = "use (s.Low.v <= 8_u64);";
    let source = program(&pick(format!(
        "fn probe(s: Pick, p: u64, k: u64, j: u64, n: u64) -> r: u64 pure contract {{\n  requires n <= 1000_u64;\n  requires k <= 1000_u64;\n  requires p < k;\n  requires j < n;\n}} {{\n  let span = n * k;\n  let base = n * p;\n  invariant fits: base + j < span {{\n    use n times (p < k);\n    use (j < n);\n    {step}\n  }}\n  return 0_u64;\n}}\n"
    )));
    let (failure, at) = rejected(&source);
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{failure}");
    assert!(
        step.contains(at) && failure.to_string().contains("s is Low"),
        "{at}: {failure}"
    );
}

/// [REL-3, REL-4] what a type's invariant reads is owed at the type's
/// declaration, where the type's earlier invariants hold and nothing else
/// does, at a generic struct's symbolic instance and at each concrete one.
#[test]
fn a_type_invariant_s_reads_are_judged_at_its_declaration() {
    let made = "fn make(i: u64) -> r: Low pure {\n  return Low(value: 1_u64, at: i);\n}\n";
    let low = |invariants: &str| {
        format!("{TABLE}struct Low {{\n  value: u64;\n  at: u64;\n{invariants}}}\n\n")
    };
    let generic = |invariants: &str| {
        format!(
            "{TABLE}struct Low<T: copy> {{\n  tag: T;\n  value: u64;\n  at: u64;\n{invariants}}}\n\nfn keep(low: Low<u8>) -> r: unit pure {{\n  return unit;\n}}\n"
        )
    };
    let sized = |invariants: &str| {
        format!(
            "struct Row<const n: u64> {{\n  cells: Array<u64, n>;\n  at: u64;\n{invariants}}}\n\nfn keep(row: Row<4>) -> r: unit pure {{\n  return unit;\n}}\n"
        )
    };
    let rows = |invariants: &str| {
        format!(
            "struct Rows {{\n  rows: Slots<Slots<u8, 8>, 4>;\n  cells: Array<u8, 8>;\n  at: u64;\n{invariants}}}\n"
        )
    };
    let slot = |clause: &str| {
        format!(
            "struct Held {{\n  slot: Option<u64>;\n  invariant low(v): v.slot.Some.value <= {clause};\n}}\n"
        )
    };
    let read = "  invariant low(v): v.value <= table[v.at];\n";
    let inside = "  invariant inside(it): it.at < 4_u64;\n";
    let first =
        "  invariant(f): forall small(k in 0_u64..f^.rows[f^.at].len): f^.cells[k] <= 3_u8;\n";
    let bound = "  invariant inside(it): it.at < it.rows.len;\n";
    let at = Some(("REL-6", "[v.at]"));
    hold(&[
        ("no bound", low(read), at),
        (
            "no bound, with a construction",
            format!("{}{made}", low(read)),
            at,
        ),
        ("an earlier bound", low(&format!("{inside}{read}")), None),
        ("a later bound", low(&format!("{read}{inside}")), at),
        (
            "an earlier bound that is too weak",
            low(&format!("  invariant inside(it): it.at <= 4_u64;\n{read}")),
            at,
        ),
        ("no bound, generic", generic(read), at),
        (
            "an earlier bound, generic",
            generic(&format!("{inside}{read}")),
            None,
        ),
        (
            "a const parameter's bound",
            sized(
                "  invariant inside(it): it.at < n;\n  invariant low(v): v.cells[v.at] <= 9_u64;\n",
            ),
            None,
        ),
        (
            "no bound under a const parameter",
            sized("  invariant low(v): v.cells[v.at] <= 9_u64;\n"),
            at,
        ),
        (
            "a payload",
            slot("table[1_u64]").replace("struct", &format!("{TABLE}struct")),
            Some(("REL-6", ".Some.value")),
        ),
        (
            "a payload in a relation every value satisfies",
            slot("18446744073709551615_u64"),
            Some(("REL-6", ".Some.value")),
        ),
        (
            "a range's end, bounded",
            rows(&format!("{bound}{first}")),
            None,
        ),
        (
            "a subscript in a conclusion",
            low("  invariant(v): forall low(k in 0_u64..v^.at): v^.value <= table[k];\n"),
            None,
        ),
    ]);
    // A range clause's reads are located at the clause.
    let (failure, _) = rejected(&program(&rows(first)));
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    // Each invariant's text names the value by its own binder.
    let two =
        "  invariant inside(it): it.at < 9_u64;\n  invariant low(v): v.value <= table[v.at];\n";
    let (failure, _) = rejected(&program(&low(two)));
    let text = failure.to_string();
    assert!(
        text.contains("v.at < table.len") && !text.contains("it.at <"),
        "{text}"
    );
}

/// [REL-1, MSR-3] an entry former around a definition's name reads at entry
/// what the definition stands for, a reference or a place; one around the name
/// of anything else is refused at the former.
#[test]
fn an_entry_former_reads_what_a_definition_stands_for_at_entry() {
    let bump = |defined: &str, relation: &str| {
        format!(
            "fn bump(n: &u64, m: &u64) -> r: unit writes(n) contract {{\n{defined}  requires n^ < 9_u64;\n  ensures {relation};\n}} {{\n  set n^ = n^ + 1_u64;\n  return unit;\n}}\n"
        )
    };
    let reference = "  define t = n;\n";
    let chained = "  define s = n;\n  define t = s;\n";
    let content = "  define t = n^;\n";
    let missed = Some(("REL-6", "return unit;"));
    let refused = Some(("REL-5", "entry(t)"));
    hold(&[
        (
            "a reference",
            bump(reference, "n^ == entry(t)^ + 1_u64"),
            None,
        ),
        (
            "a reference, false",
            bump(reference, "n^ == entry(t)^"),
            missed,
        ),
        (
            "a reference through another name",
            bump(chained, "n^ == entry(t)^ + 1_u64"),
            None,
        ),
        (
            "a reference through another name, false",
            bump(chained, "n^ == entry(t)^"),
            missed,
        ),
        ("a content", bump(content, "t == entry(t) + 1_u64"), None),
        ("a content, false", bump(content, "t == entry(t)"), missed),
        (
            "a sum",
            bump("  define t = n^ + 1_u64;\n", "n^ == entry(t)"),
            refused,
        ),
        (
            "a read at entry",
            bump("  define t = entry(n)^;\n", "n^ == entry(t) + 1_u64"),
            refused,
        ),
        (
            "a parameter with one version",
            bump("  define t = m;\n", "n^ == entry(t)^"),
            refused,
        ),
    ]);
}

/// [REL-1, MSR-3] `unchanged` outside a range clause says that the place
/// holds at the exit the value it held at entry, whatever its type, and its
/// caller has that fact.
#[test]
fn an_unchanged_place_of_an_ordinary_postcondition_holds_its_entry_value() {
    let cells = |ty: &str, value: &str, at: u8| {
        format!(
            "struct Two {{\n  low: u64;\n  high: u64;\n}}\n\nfn keep(cells: &Array<{ty}, 2>) -> r: unit writes(cells) contract {{\n  ensures cells^[0_u64] unchanged;\n}} {{\n  set cells^[{at}_u64] = {value};\n  return unit;\n}}\n"
        )
    };
    let two = "Two(low: 1_u64, high: 2_u64)";
    let called = |at: u8| {
        format!(
            "{}\n{}",
            cells("u64", "9_u64", 1),
            unit_fn(
                "probe",
                "",
                "",
                &format!(
                    "  let row = array_filled::<u64, 2>(value: 5_u64);\n  keep(cells: &row);\n  invariant same: row[{at}_u64] == 5_u64;\n"
                )
            )
        )
    };
    let missed = Some(("REL-6", "return unit;"));
    hold(&[
        ("an integer", cells("u64", "9_u64", 1), None),
        ("an integer, written", cells("u64", "9_u64", 0), missed),
        ("a struct", cells("Two", two, 1), None),
        ("a struct, written", cells("Two", two, 0), missed),
        ("its caller", called(0), None),
        (
            "its caller, of the other element",
            called(1),
            Some(("REL-6", "invariant same: row[1_u64] == 5_u64;")),
        ),
    ]);
}

/// [PRF-1] a step over a box's content forms, and the certificate is rejected
/// as redundant rather than for its form.
#[test]
fn a_certificate_over_a_box_s_content_is_rejected_as_redundant() {
    let source =
        include_str!("../../../../tests/conformance/cases/prf1-neg-box-content-field-factor.wf");
    let (verdict, made) = decisions(|| judge(source));
    let failure = verdict.expect_err("the certificate is redundant");
    assert_eq!(
        (failure.rule_id(), failure.kind_name()),
        (Some("PRF-1"), Some("RejectedCertificate")),
        "{failure}"
    );
    assert!(failure.to_string().contains("Redundant"), "{failure}");
    assert!(
        made.iter()
            .any(|(_, decision)| *decision == Decision::Decided { accepted: false }),
        "{made:?}"
    );
}

/// Each definition of a chain over a constant's element adds the same work to
/// each formation that reads it, so a chain of twice the length takes about
/// four times the work in all, and not twice as much again for each level.
#[test]
fn a_longer_chain_of_definitions_does_not_multiply_the_work_per_level() {
    let work = |form: &str, length: usize| {
        let chain = (1..=length)
            .map(|level| {
                format!(
                    "  define d{level} = {};\n",
                    form.replace("D", &format!("d{}", level - 1))
                )
            })
            .collect::<String>();
        let clauses = format!("  define d0 = table[0_u64];\n{chain}  requires n <= d{length};\n");
        let source = program(&format!(
            "{TABLE}{}",
            unit_fn("probe", "n: u64", &clauses, "")
        ));
        take_reads_met();
        assert_accepted(&source);
        take_reads_met()
    };
    for form in ["D + table[1_u64]", "iand(D, table[1_u64])"] {
        let counts = [4, 8, 16].map(|length| work(form, length));
        assert!(counts[0] > 0, "{form}: {counts:?}");
        assert!(
            counts[1] <= 5 * counts[0] && counts[2] <= 5 * counts[1],
            "{form}: {counts:?}"
        );
    }
}

/// [PROG-4] A heap declaration that is not the first item of a source bundle,
/// and a second one, cite the rule that admits it, at the declaration.
#[test]
fn a_misplaced_heap_declaration_cites_the_rule_that_admits_it() {
    let declaration = "program no_heap;";
    let later = format!("{}\n{declaration}\n", MAIN.trim_start());
    let second = format!("{declaration}\n\n{declaration}\n{MAIN}");
    for source in [later, second] {
        let at = source.rfind(declaration).expect("the source declares it");
        let failure = judge(&source).expect_err("a misplaced declaration rejects");
        assert_eq!(failure.rule_id(), Some("PROG-4"), "{failure}");
        assert_eq!(
            super::span(&failure),
            at..at + declaration.len(),
            "{failure}"
        );
    }
}

/// [TYPE-5, FN-2] An argument whose count or kind differs from its parameter's
/// is FN-2's at the type or the call that writes the list, and TYPE-5's at a
/// construction; one its parameter's built-in bound does not admit is FN-2's,
/// and an operation row's absent type arguments are OP-7's.
#[test]
fn a_mismatched_argument_list_is_cited_by_what_writes_it() {
    const ROW: &str = "struct Row<const n: u64> {\n  width: u64;\n}\n\n";
    const CELL: &str = "struct Cell<T: Int> {\n  value: T;\n}\n\n";
    const TAKE: &str = "fn take<T: Int>(value: T) -> r: unit pure {\n  return unit;\n}\n\n";
    let typed = |items: &str, ty: &str| {
        format!("{items}{}", unit_fn("probe", &format!("p: &{ty}"), "", ""))
    };
    let built = |items: &str, made: &str| {
        format!(
            "{items}{}",
            unit_fn(
                "probe",
                "",
                "",
                &format!("  let flag = True();\n  let kept = {made};\n")
            )
        )
    };
    let cases = [
        ("a type's const argument is a type", ROW, "Row<u8>", "FN-2"),
        (
            "a prelude enum has one argument too many",
            "",
            "Option<u8, u8>",
            "FN-2",
        ),
        ("an array's capacity is a type", "", "Array<u8, u8>", "FN-2"),
        (
            "a type's argument is outside its bound",
            CELL,
            "Cell<Bool>",
            "FN-2",
        ),
    ]
    .map(|(name, items, ty, rule)| (name, typed(items, ty), Some((rule, ty))));
    let made = [
        (
            "a construction's const argument is a type",
            ROW,
            "Row<u8>(width: 1_u64)",
            "TYPE-5",
        ),
        (
            "a variant has one argument too many",
            "",
            "Some<u8, u8>(value: 1_u8)",
            "TYPE-5",
        ),
        (
            "a call's type argument is a const",
            TAKE,
            "take::<3>(value: 1_u64)",
            "FN-2",
        ),
        (
            "a call's argument is outside its bound",
            TAKE,
            "take::<Bool>(value: flag)",
            "FN-2",
        ),
        (
            "a conversion without its types",
            "",
            "cvt.wrap(1_u64)",
            "OP-7",
        ),
        ("a retained type argument left out", "", "finf()", "OP-7"),
    ]
    .map(|(name, items, form, rule)| (name, built(items, form), Some((rule, form))));
    hold(&[cases.as_slice(), made.as_slice()].concat());
}

/// [TYPE-7] A reference written where a value of its referent type is required
/// is condition 1's rejection at the reference, as an operand of each family
/// and as the operand of a destructuring, whether or not its type has copy.
#[test]
fn a_reference_operand_is_an_implicit_read() {
    const PAIR: &str = "struct Pair {\n  left: u64;\n}\n\n";
    let probe = |items: &str, ty: &str, statement: &str| {
        format!(
            "{items}{}",
            unit_fn(
                "probe",
                &format!("p: &{ty}"),
                "",
                &format!("  {statement}\n")
            )
        )
    };
    let expected = Some(("TYPE-7", "p"));
    hold(&[
        (
            "integer",
            probe("", "u64", "let kept = p +wrap 1_u64;"),
            expected,
        ),
        (
            "integer, second operand",
            probe("", "u64", "let kept = 1_u64 +wrap p;"),
            expected,
        ),
        (
            "equality",
            probe("", "u64", "let kept = p == 1_u64;"),
            expected,
        ),
        (
            "equality, second operand",
            probe("", "Bool", "let flag = True();\n  let kept = flag == p;"),
            expected,
        ),
        (
            "Boolean",
            probe("", "Bool", "let kept = bnot(p);"),
            expected,
        ),
        (
            "float",
            probe("", "f64", "let kept = fadd.strict(p, 1.0_f64);"),
            expected,
        ),
        (
            "conversion",
            probe("", "u64", "let kept = cvt.wrap::<u64, u8>(p);"),
            expected,
        ),
        (
            "reinterpretation",
            probe("", "u64", "let kept = reinterpret::<u64, f64>(p);"),
            expected,
        ),
        (
            "destructuring",
            probe(PAIR, "Pair", "let Pair(left: kept) = p;"),
            expected,
        ),
        (
            "affine destructuring",
            probe(
                &format!("nocopy {PAIR}"),
                "Pair",
                "let Pair(left: kept) = p;",
            ),
            expected,
        ),
        (
            "another type",
            probe("", "u32", "let kept = 1_u64 +wrap p;"),
            Some(("TYPE-5", "p")),
        ),
        (
            "a run",
            probe("", "[u64]", "let kept = p +wrap 1_u64;"),
            Some(("TYPE-5", "p")),
        ),
    ]);
    // A borrow formed there is no reference binding: the operand's own rule.
    let borrowed = |statement: &str| {
        unit_fn(
            "probe",
            "",
            "",
            &format!("  let total = 7_u64;\n  let flag = True();\n  {statement}\n"),
        )
    };
    let field = "nocopy struct Pair {\n  left: u64;\n}\n\nfn take(value: u64) -> r: unit pure {\n  return unit;\n}\n\n";
    hold(&[
        (
            "a borrowed operand",
            borrowed("let kept = &total +wrap 1_u64;"),
            Some(("TYPE-5", "&total")),
        ),
        (
            "a borrowed Boolean",
            borrowed("let kept = bnot(&flag);"),
            Some(("TYPE-5", "&flag")),
        ),
        (
            "a borrowed conversion",
            borrowed("let kept = cvt.wrap::<u64, u8>(&total);"),
            Some(("TYPE-5", "&total")),
        ),
        (
            "a borrowed argument",
            format!("{field}{}", borrowed("take(value: &total);")),
            Some(("TYPE-5", "&total")),
        ),
        (
            "a borrowed field",
            format!("{field}{}", borrowed("let kept = Pair(left: &total);")),
            Some(("TYPE-5", "&total")),
        ),
        (
            "a borrowed new value",
            borrowed("let kept = 1_u64;\n  set kept = &total;"),
            Some(("TYPE-5", "&total")),
        ),
        (
            "a borrowed condition",
            borrowed("if &flag {\n  }"),
            Some(("GRAM-6", "&flag")),
        ),
        (
            "a borrowed endpoint",
            borrowed("for (i in 0_u64..&total) {\n  }"),
            Some(("TYPE-5", "&total")),
        ),
    ]);
    // Each repair names the variable as the source writes it.
    let repaired = |items: &str, ty: &str, statement: &str, repair: &str| {
        let source = program(&format!(
            "{items}{}",
            unit_fn(
                "probe",
                &format!("total: &{ty}"),
                "",
                &format!("  {statement}\n")
            )
        ));
        let (failure, _) = rejected(&source);
        assert!(
            failure.to_string().contains(repair),
            "{statement}: {failure}"
        );
    };
    repaired("", "u64", "let kept = total +wrap 1_u64;", "write `total^`");
    repaired("", "Bool", "let kept = bnot(total);", "write `total^`");
    repaired(
        PAIR,
        "Pair",
        "let Pair(left: kept) = total;",
        "write `total^`",
    );
    let through = "read the fields the program needs through `total^`, each as `total^.field`, in place of this statement";
    repaired(
        &format!("nocopy {PAIR}"),
        "Pair",
        "let Pair(left: kept) = total;",
        through,
    );
    // Each repair, written out.
    assert_accepted(&program(
        "fn probe(total: &u64) -> r: unit reads(total) {\n  let kept = total^ +wrap 1_u64;\n  return unit;\n}\n",
    ));
    let read =
        |statement: &str| probe(PAIR, "Pair", statement).replace("unit pure", "unit reads(p)");
    let affine = |statement: &str| {
        format!("nocopy {}", read(statement)).replace("reads(p)", "reads(p.left)")
    };
    assert_accepted(&program(&read("let Pair(left: kept) = p^;")));
    assert_accepted(&program(&affine("let kept = p^.left;")));
}

/// [TYPE-5, TYPE-6, FN-2, OP-7] The same fault is cited by the role it is
/// written in: a name that is a type argument or a type name, a list that is
/// absent or too long on a type, a call or a construction, and the arguments
/// of an operation, whose row judges their count, kind and types itself.
#[test]
fn a_failed_name_and_a_wrong_list_are_cited_by_the_role_they_are_written_in() {
    const PAIR: &str = "struct Pair {\n  left: u64;\n}\n\n";
    const CELL: &str = "struct Cell<T: copy> {\n  value: T;\n}\n\n";
    const SAME: &str = "fn same<T: copy>(value: T) -> r: unit pure {\n  return unit;\n}\n\n";
    let typed = |items: &str, ty: &str| {
        format!("{items}{}", unit_fn("probe", &format!("p: &{ty}"), "", ""))
    };
    let body =
        |items: &str, statements: &str| format!("{items}{}", unit_fn("probe", "", "", statements));
    let made = |items: &str, form: &str| {
        body(
            items,
            &format!("  let flag = True();\n  let kept = {form};\n"),
        )
    };
    let whole =
        |name, items: &str, form: &'static str, rule| (name, made(items, form), Some((rule, form)));
    hold(&[
        (
            "a type name",
            typed("", "Missing"),
            Some(("TYPE-5", "Missing")),
        ),
        (
            "a type's argument",
            typed("", "Option<Missing>"),
            Some(("TYPE-6", "Missing")),
        ),
        (
            "an argument's argument",
            typed("", "Option<Option<Missing>>"),
            Some(("TYPE-6", "Missing")),
        ),
        (
            "a construction's argument",
            made(CELL, "Cell<Missing>(value: 1_u64)"),
            Some(("TYPE-6", "Missing")),
        ),
        (
            "a conversion's argument",
            made("", "cvt.wrap::<Missing, u8>(1_u64)"),
            Some(("TYPE-6", "Missing")),
        ),
        (
            "a field of a target",
            body("", "  set missing.left = 1_u64;\n"),
            Some(("TYPE-5", "missing")),
        ),
        (
            "a target out of scope",
            body(
                "",
                "  if True() {\n    let inner = 1_u64;\n  }\n  set inner = 2_u64;\n",
            ),
            Some(("TYPE-5", "inner")),
        ),
        (
            "a type without its list",
            typed(CELL, "Cell"),
            Some(("FN-2", "Cell")),
        ),
        (
            "a list on a plain type",
            typed(PAIR, "Pair<u64>"),
            Some(("FN-2", "Pair<u64>")),
        ),
        whole(
            "a call without its list",
            SAME,
            "same(value: 1_u64)",
            "FN-2",
        ),
        whole(
            "a call's list too long",
            SAME,
            "same::<u64, u64>(value: 1_u64)",
            "FN-2",
        ),
        whole(
            "a construction without its list",
            CELL,
            "Cell(value: 1_u64)",
            "TYPE-5",
        ),
        whole(
            "a list on a plain construction",
            PAIR,
            "Pair<u64>(left: 1_u64)",
            "TYPE-5",
        ),
        whole(
            "a conversion with one type",
            "",
            "cvt.wrap::<u64>(1_u64)",
            "OP-7",
        ),
        whole(
            "a conversion with a const",
            "",
            "cvt.wrap::<u64, 3>(1_u64)",
            "OP-7",
        ),
        whole(
            "a conversion of a type no row takes",
            "",
            "cvt.wrap::<Bool, u8>(flag)",
            "OP-7",
        ),
        whole(
            "a reinterpretation with one type",
            "",
            "reinterpret::<u64>(1_u64)",
            "OP-7",
        ),
        whole(
            "an infinity of an integer type",
            "",
            "finf::<u64>()",
            "OP-7",
        ),
    ]);
}

/// [TYPE-7] Condition 1 where no operation reads the operand: a reference
/// written as a call's argument, a field's value, a target's new value, a
/// condition, a scrutinee, a loop's endpoint, a returned value and a
/// destructuring's operand written as a consumption.
#[test]
fn a_reference_in_a_value_s_place_is_an_implicit_read() {
    const PAIR: &str = "nocopy struct Pair {\n  left: u64;\n}\n\n";
    let probe = |ty: &str, statements: &str| {
        (
            format!(
                "{PAIR}{}",
                unit_fn("probe", &format!("p: &{ty}"), "", statements)
            ),
            Some(("TYPE-7", "p")),
        )
    };
    let cases = [
        (
            "a prelude call",
            probe("u64", "  let kept = array_filled::<u64, 2>(value: p);\n"),
        ),
        ("a field", probe("u64", "  let kept = Pair(left: p);\n")),
        (
            "a new value",
            probe("u64", "  let kept = 1_u64;\n  set kept = p;\n"),
        ),
        ("a condition", probe("Bool", "  if p {\n  }\n")),
        (
            "a scrutinee",
            probe(
                "Option<u64>",
                "  match p {\n    Some(value: kept) => {\n    }\n    None() => {\n    }\n  }\n",
            ),
        ),
        (
            "an endpoint",
            probe("u64", "  for (i in 0_u64..p) {\n  }\n"),
        ),
        (
            "a consumed destructuring",
            probe("Pair", "  let Pair(left: kept) = move p;\n"),
        ),
        (
            "a returned value",
            (
                "fn probe(p: &u64) -> r: u64 pure {\n  return p;\n}\n".to_owned(),
                Some(("TYPE-7", "p")),
            ),
        ),
        (
            "a result of a list",
            (
                "fn probe(p: &u64) -> (one: u64, other: u64) pure {\n  return 1_u64, p;\n}\n"
                    .to_owned(),
                Some(("TYPE-7", "p")),
            ),
        ),
    ]
    .map(|(name, (items, expected))| (name, items, expected));
    hold(&cases);
}

/// [TYPE-7] A reference to a run names no one value of its element type, so
/// condition 1 does not hold where such a value is required: the position's
/// own rule rejects it, bare or consumed, and no repair proposes `^`. A
/// returned `move p` is [OWN-1]'s, defined before [REF-3] [DIAG-4].
#[test]
fn a_reference_to_a_run_in_a_value_s_place_is_no_implicit_read() {
    const ITEMS: &str =
        "nocopy struct Pair {\n  left: u64;\n}\n\nstruct Cell<T: copy> {\n  item: T;\n}\n\n";
    let in_unit = |element: &str, statement: &str| {
        format!(
            "{ITEMS}{}",
            unit_fn(
                "probe",
                &format!("p: &[{element}]"),
                "",
                &format!("  {statement}\n")
            )
        )
    };
    let returned = |parameter: &str, results: &str, value: &str| {
        format!("fn probe(p: {parameter}) -> {results} pure {{\n  return {value};\n}}\n")
    };
    let list = "(one: u64, other: u64)";
    let scrutinee = "match @ {\n    Some(value: kept) => {\n    }\n    None() => {\n    }\n  }";
    let propagated = "fn probe(p: &[Result<u64, u64>]) -> r: Result<u64, u64> pure {\n  let kept = propagate @;\n  return Ok<u64, u64>(value: kept);\n}\n";
    // Each source with `@` for the operand, its rule, and the marked text.
    let cases = [
        (
            "a field",
            in_unit("u64", "let kept = Pair(left: @);"),
            "TYPE-5",
            "@",
        ),
        (
            "a generic field",
            in_unit("u64", "let kept = Cell<u64>(item: @);"),
            "TYPE-5",
            "@",
        ),
        (
            "a new value",
            in_unit("u64", "let kept = 1_u64;\n  set kept = @;"),
            "TYPE-5",
            "@",
        ),
        ("a condition", in_unit("Bool", "if @ {\n  }"), "GRAM-6", "@"),
        (
            "a scrutinee",
            in_unit("Option<u64>", scrutinee),
            "TYPE-5",
            "@",
        ),
        (
            "an integer scrutinee",
            in_unit(
                "u64",
                "match @ {\n    0_u64 => {\n    }\n    else => {\n    }\n  }",
            ),
            "TYPE-5",
            "@",
        ),
        (
            "an endpoint",
            in_unit("u64", "for (i in 0_u64..@) {\n  }"),
            "TYPE-5",
            "@",
        ),
        (
            "a returned value",
            returned("&[u64]", "r: u64", "@"),
            "REF-3",
            "@",
        ),
        (
            "a result of a list",
            returned("&[u64]", list, "1_u64, @"),
            "REF-3",
            "@",
        ),
        (
            "a reference to another type in a list",
            returned("&u32", list, "1_u64, @"),
            "REF-3",
            "@",
        ),
        (
            "a propagated value",
            propagated.to_owned(),
            "ERR-3",
            "propagate @",
        ),
        (
            "a destructuring",
            in_unit("Pair", "let Pair(left: kept) = @;"),
            "TYPE-5",
            "let Pair(left: kept) = @;",
        ),
    ];
    let mut wrong = Vec::new();
    for (name, items, rule, at) in &cases {
        for operand in ["p", "move p"] {
            let source = program(&items.replace('@', operand));
            let (rule, at) = if *rule == "REF-3" && operand == "move p" {
                (&"OWN-1", &"p")
            } else {
                (rule, at)
            };
            let (failure, marked) = rejected(&source);
            let text = failure.to_string();
            let right = failure.rule_id() == Some(*rule)
                && marked.trim_end_matches(';') == at.replace('@', operand).trim_end_matches(';');
            if !right || text.contains("p^") || text.contains("holder^") {
                wrong.push(format!(
                    "== {name}, `{operand}`: expected {rule} at {at:?}, got {text}"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7, OWN-1, DIAG-4] A consumption written on a reference variable is
/// TYPE-7's implicit read where a value of its referent type is required, and
/// OWN-1's rejection where none is, each at the variable.
#[test]
fn a_consumed_reference_is_cited_by_what_its_position_requires() {
    const ITEMS: &str = "struct Copied {\n  left: u64;\n}\n\nnocopy struct Pair {\n  left: u64;\n}\n\nfn take(value: u64) -> r: unit pure {\n  return unit;\n}\n\nfn keep(value: Pair) -> r: unit pure {\n  return unit;\n}\n\nfn look(value: &u64) -> r: unit pure {\n  return unit;\n}\n\n";
    let probe = |parameter: &str, statements: &str| {
        format!(
            "{ITEMS}{}",
            unit_fn("probe", parameter, "", &format!("  {statements}\n"))
        )
    };
    let whole = "let Copied(left: kept) = move p;";
    let rows = [
        ("an argument", "p: &u64", "take(value: move p);", "TYPE-7"),
        (
            "an affine argument",
            "p: &Pair",
            "keep(value: move p);",
            "TYPE-7",
        ),
        (
            "a field",
            "p: &u64",
            "let kept = Copied(left: move p);",
            "TYPE-7",
        ),
        (
            "an operand",
            "p: &u64",
            "let kept = move p +wrap 1_u64;",
            "TYPE-7",
        ),
        (
            "a new value",
            "p: &u64",
            "let kept = 1_u64;\n  set kept = move p;",
            "TYPE-7",
        ),
        ("a condition", "p: &Bool", "if move p {\n  }", "TYPE-7"),
        (
            "a scrutinee",
            "p: &Option<u64>",
            "match move p {\n    Some(value: kept) => {\n    }\n    None() => {\n    }\n  }",
            "TYPE-7",
        ),
        ("a destructuring", "p: &Copied", whole, "TYPE-7"),
        ("an initializer", "p: &u64", "let kept = move p;", "OWN-1"),
        (
            "a reference argument",
            "p: &u64",
            "look(value: move p);",
            "OWN-1",
        ),
        (
            "an initializer in a loop",
            "p: &u64",
            "for (i in 0_u64..2_u64) {\n    let kept = move p;\n  }",
            "OWN-1",
        ),
    ];
    hold(&rows.map(|(name, parameter, statements, rule)| {
        (name, probe(parameter, statements), Some((rule, "p")))
    }));
    // Judged before the operand is checked.
    let read = "write `p^` in place of `move p`";
    let returned = |results: &str, row: &str, value: &str| {
        format!("fn probe(p: &u64) -> {results} {row} {{\n  return {value};\n}}\n")
    };
    let list = "(one: u64, other: u64)";
    let endpoint = "for (i in 0_u64..move p) {\n  }";
    let early = [
        ("an endpoint", probe("p: &u64", endpoint)),
        ("a returned value", returned("r: u64", "pure", "move p")),
        (
            "a result of a list",
            returned(list, "pure", "1_u64, move p"),
        ),
    ];
    hold(
        &early
            .clone()
            .map(|(name, items)| (name, items, Some(("TYPE-7", "p")))),
    );
    for (name, items) in early {
        let (failure, _) = rejected(&program(&items));
        assert!(failure.to_string().contains(read), "{name}: {failure}");
    }
    assert_accepted(&program(&returned("r: u64", "reads(p)", "p^")));
    assert_accepted(&program(&returned(list, "reads(p)", "1_u64, p^")));
    // Each repair, as the rejection words it and written out.
    let fixed = |parameter: &str, statements: &str, from: &str, to: &str, repair: &str| {
        let (failure, _) = rejected(&program(&probe(parameter, statements)));
        assert!(failure.to_string().contains(repair), "{failure}");
        let written = probe(parameter, &statements.replace(from, to));
        // Only a written dereference reads `p`.
        let row = if to == "p^" { " reads(p) {" } else { " pure {" };
        let head = format!("fn probe({parameter}) -> r: unit");
        let reads = written.replace(&format!("{head} pure {{"), &format!("{head}{row}"));
        assert!(reads.contains(&format!("{head}{row}")), "{reads}");
        assert_accepted(&program(&reads));
    };
    fixed("p: &u64", "take(value: move p);", "move p", "p^", read);
    fixed("p: &u64", endpoint, "move p", "p^", read);
    fixed("p: &Copied", whole, "move p", "p^", read);
    fixed(
        "p: &Pair, q: Pair",
        "keep(value: move p);",
        "move p",
        "move q",
        "write an owned value of type `Pair` in place of `move p`",
    );
    let named = "write `p` without `move`";
    fixed("p: &u64", "look(value: move p);", "move p", "p", named);
}

/// [TYPE-7, DIAG-4] Condition 1 at the value positions the tests above do not
/// write: a propagation, a subscript's offset, a range's endpoint, an integer
/// scrutinee, a prelude's and a generic's owned argument, a prelude enum's
/// field, an update's later argument, a spawned call's argument and an operand
/// of a type parameter's type, each at the variable, bare and consumed.
#[test]
fn a_reference_in_every_other_value_s_place_is_an_implicit_read() {
    const ITEMS: &str = "fn same<T: copy>(value: T) -> r: unit pure {\n  return unit;\n}\n\nfn sum(first: u64, second: u64) -> r: u64 pure {\n  return first;\n}\n\n";
    let unit = |statement: &str| {
        format!(
            "{ITEMS}{}",
            unit_fn(
                "probe",
                "p: &u64",
                "",
                &format!("  let rows = array_filled::<u64, 4>(value: 1_u64);\n  {statement}\n")
            )
        )
    };
    let cases = [
        ("a propagation", "fn probe(p: &Result<u64, u64>) -> r: Result<u64, u64> pure {\n  let kept = propagate @;\n  return Ok<u64, u64>(value: kept);\n}\n".to_owned()),
        ("an offset", unit("let kept = rows[@];")),
        ("a target's offset", unit("set rows[@] = 2_u64;")),
        ("a borrow's offset", unit("let part = &rows[@];")),
        ("a range's endpoint", unit("let part = &rows[0_u64..@];")),
        ("an integer scrutinee", unit("match @ {\n    0_u64 => {\n    }\n    else => {\n    }\n  }")),
        ("a prelude's argument", unit("let kept = box_new::<u64>(value: @);")),
        ("a generic's argument", unit("same::<u64>(value: @);")),
        ("a prelude enum's field", unit("let kept = Some<u64>(value: @);")),
        ("an update's later argument", unit("let kept = 1_u64;\n  set kept = sum(first: kept, second: @);")),
        ("a spawned call's argument", unit("let kept = spawn sum(first: 1_u64, second: @);").replace("fn probe(p: &u64) -> r: unit pure", "fn probe(p: &u64) -> r: unit pure waits")),
        ("an operand of a parameter's type", "fn probe<T: Int>(p: &T, q: T) -> r: unit pure {\n  let kept = q +wrap @;\n  return unit;\n}\n".to_owned()),
    ];
    for operand in ["p", "move p"] {
        hold(
            &cases
                .clone()
                .map(|(name, items)| (name, items.replace('@', operand), Some(("TYPE-7", "p")))),
        );
    }
}

/// [TYPE-7, OWN-1, REF-2, DIAG-4] A reference whose storage was moved away is
/// refused at one place by several rules, and the one defined first is cited:
/// TYPE-7 where a value is required, OWN-1 where its consumption is written
/// elsewhere, and REF-2 only where the reference itself is wanted.
#[test]
fn an_ended_reference_is_cited_by_the_first_rule_that_refuses_it() {
    const ITEMS: &str = "struct Pair {\n  left: u64;\n}\n\nfn narrow(value: u32) -> r: unit pure {\n  return unit;\n}\n\nfn take(value: u64) -> r: unit pure {\n  return unit;\n}\n\nfn look(value: &u64) -> r: unit pure {\n  return unit;\n}\n\n";
    let ended_of = |ty: &str, value: &str, statement: &str| {
        let body = format!(
            "  let first = {value};\n  let made = box_new::<{ty}>(value: first);\n  let p = &made.inner;\n  let gone = move made;\n  {statement}\n"
        );
        format!("{ITEMS}{}", unit_fn("probe", "", "", &body))
    };
    let ended = |statement: &str| ended_of("u64", "1_u64", statement);
    hold(&[
        (
            "a consumed argument",
            ended("take(value: move p);"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a consumed operand",
            ended("let kept = move p +wrap 1_u64;"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a bare argument",
            ended("take(value: p);"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a bare operand",
            ended("let kept = p +wrap 1_u64;"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a consumed initializer",
            ended("let kept = move p;"),
            Some(("OWN-1", "p")),
        ),
        (
            "a consumed reference argument",
            ended("look(value: move p);"),
            Some(("OWN-1", "p")),
        ),
        (
            "a reference argument",
            ended("look(value: p);"),
            Some(("REF-2", "p")),
        ),
        (
            "a copied reference",
            ended("let kept = p;"),
            Some(("REF-2", "p")),
        ),
        (
            "an argument of another type",
            ended("narrow(value: p);"),
            Some(("TYPE-5", "p")),
        ),
        (
            "a field",
            ended("let kept = Pair(left: p);"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a new value",
            ended("let kept = 1_u64;\n  set kept = p;"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a scrutinee",
            ended("match p {\n    0_u64 => {\n    }\n    else => {\n    }\n  }"),
            Some(("TYPE-7", "p")),
        ),
        (
            "an endpoint",
            ended("for (i in 0_u64..p) {\n  }"),
            Some(("TYPE-7", "p")),
        ),
        (
            "an offset",
            ended("let cells = array_filled::<u64, 2>(value: 0_u64);\n  let kept = cells[p];"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a condition",
            ended_of("Bool", "True()", "if p {\n  }"),
            Some(("TYPE-7", "p")),
        ),
        (
            "a destructuring",
            ended_of("Pair", "Pair(left: 1_u64)", "let Pair(left: kept) = p;"),
            Some(("TYPE-7", "p")),
        ),
    ]);
}

/// [REF-2] A use of an ended reference is refused wherever control brings the
/// end to it: over a loop's back edge, from one arm, in a nested statement and
/// at a delivery. The same programs without the end, or with the reference
/// formed again, are accepted.
#[test]
fn an_ended_reference_is_refused_wherever_control_reaches_its_use() {
    const LOOK: &str = "fn look(value: &u64) -> r: unit pure {\n  return unit;\n}\n\n";
    const ENDS: &str = "set made = box_new::<u64>(value: 2_u64);";
    let probe = |statements: &str| {
        let body = format!(
            "  let made = box_new::<u64>(value: 1_u64);\n  let p = &made.inner;\n{statements}"
        );
        format!("{LOOK}{}", unit_fn("probe", "flag: Bool", "", &body))
    };
    let shapes = [
        (
            "over a back edge",
            "  for (i in 0_u64..2_u64) {\n    look(value: p);\n    @\n  }\n",
        ),
        (
            "before a use in the body",
            "  for (i in 0_u64..2_u64) {\n    @\n    look(value: p);\n  }\n",
        ),
        (
            "over an outer back edge",
            "  for (i in 0_u64..2_u64) {\n    for (j in 0_u64..2_u64) {\n      look(value: p);\n    }\n    @\n  }\n",
        ),
        (
            "copied over a back edge",
            "  for (i in 0_u64..2_u64) {\n    let kept = p;\n    @\n  }\n",
        ),
        (
            "from one arm",
            "  if flag {\n    @\n  }\n  look(value: p);\n",
        ),
        (
            "in a nested statement",
            "  @\n  if flag {\n    look(value: p);\n  }\n",
        ),
        (
            "at a delivery",
            "  @\n  let kept = if flag {\n    give p;\n  } else {\n    give p;\n  }\n",
        ),
    ];
    hold(
        &shapes.map(|(name, shape)| (name, probe(&shape.replace('@', ENDS)), Some(("REF-2", "p")))),
    );
    let again = format!("{ENDS}@set p = &made.inner;");
    for end in ["let other = 2_u64;", again.as_str()] {
        hold(&shapes.map(|(name, shape)| {
            let indent = if shape.starts_with("  @") {
                "\n  "
            } else {
                "\n    "
            };
            (
                name,
                probe(&shape.replace('@', end).replace('@', indent)),
                None,
            )
        }));
    }
}
