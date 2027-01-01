//! [REL-1, REL-4, REL-5, OP-17, DER-1, PRF-1, PAR-3] Corners of range clauses whose guards and
//! conclusions are domain queries, rows applied to an element and combinations of these. Each
//! expected verdict is computed from the specification's own text: a query's from its row's Domain
//! cell at the bounds the program states, and a combination's from its truth table. Where a clause
//! says of one element what a plain relation can say of a value, the plain program stands beside it
//! as a second reference.

use super::range_relations::{
    EACH, REFUSED, WORDS, assert_judged, called, each, function, requires,
};

type Program = (&'static str, String, Option<&'static str>);

/// A caller that holds each clause of `given` of a function that requires
/// `owed`.
fn from(head: &str, given: &[&str], owed: &str) -> String {
    called(
        head,
        &given.iter().map(|text| requires(text)).collect::<String>(),
        &requires(owed),
    )
}

/// [OP-17] A query of an element is derived exactly where its row's Domain
/// cell follows from the element's bounds: at the last value that fits, and
/// not one beyond it, for each family, signedness and width.
#[test]
fn a_query_is_derived_up_to_the_end_of_its_rows_domain() {
    let of = |head: &str, given: &[&str], conclusion: &str| {
        let given = given
            .iter()
            .map(|text| {
                if text.starts_with("b ") {
                    requires(text)
                } else {
                    each(text)
                }
            })
            .collect::<String>();
        called(head, &given, &each(conclusion))
    };
    let shifts = "v: &[u64], s: &[u32]";
    let shifted = |most: &str, row: &str| {
        let bound = format!("forall each(k in 0_u64..s^.len): s^[k] <= {most}_u32");
        from(
            shifts,
            &[&bound],
            &format!("forall each(k in 0_u64..s^.len): {row}.defined(v^[k], s^[k])"),
        )
    };
    let (bytes, tiny, signed) = ("v: &[u8]", "v: &[i8], b: i8", "v: &[i64], b: i64");
    let programs: Vec<Program> = vec![
        ("a left shift", shifted("63", "ishl"), None),
        ("a left shift too far", shifted("64", "ishl"), REFUSED),
        ("a right shift", shifted("63", "ishr"), None),
        ("a right shift too far", shifted("64", "ishr"), REFUSED),
        (
            "a u8 sum",
            of(bytes, &["v^[k] <= 250_u8"], "v^[k] +defined 5_u8"),
            None,
        ),
        (
            "a u8 sum past the type",
            of(bytes, &["v^[k] <= 251_u8"], "v^[k] +defined 5_u8"),
            REFUSED,
        ),
        (
            "a u8 product by a constant",
            of(bytes, &["v^[k] <= 85_u8"], "v^[k] *defined 3_u8"),
            None,
        ),
        (
            "a u8 product by a constant past the type",
            of(bytes, &["v^[k] <= 86_u8"], "v^[k] *defined 3_u8"),
            REFUSED,
        ),
        (
            "a signed sum at the least value",
            of(
                tiny,
                &[
                    "-100_i8 <= v^[k], v^[k] <= 0_i8",
                    "b <= 0_i8",
                    "b >= -28_i8",
                ],
                "v^[k] +defined b",
            ),
            None,
        ),
        (
            "a signed sum below the least value",
            of(
                tiny,
                &[
                    "-100_i8 <= v^[k], v^[k] <= 0_i8",
                    "b <= 0_i8",
                    "b >= -29_i8",
                ],
                "v^[k] +defined b",
            ),
            REFUSED,
        ),
        (
            "an element taken from a value",
            of(WORDS, &["v^[k] <= b"], "b -defined v^[k]"),
            None,
        ),
        (
            "an element that may be greater",
            of(WORDS, &["v^[k] <= b + 1_u64"], "b -defined v^[k]"),
            REFUSED,
        ),
        (
            "an unsigned divisor",
            of(WORDS, &["v^[k] != 0_u64"], "b /defined v^[k]"),
            None,
        ),
        (
            "a signed divisor",
            of(
                signed,
                &["v^[k] != 0_i64, v^[k] != -1_i64"],
                "b %defined v^[k]",
            ),
            None,
        ),
        (
            "a signed divisor that may be -1",
            of(signed, &["v^[k] != 0_i64"], "b /defined v^[k]"),
            REFUSED,
        ),
        (
            "a signed divisor of a value that is not the least",
            of(
                signed,
                &["v^[k] != 0_i64", "b >= 0_i64"],
                "b /defined v^[k]",
            ),
            None,
        ),
        (
            "a negation",
            of("v: &[i8]", &["-127_i8 <= v^[k]"], "ineg.defined(v^[k])"),
            None,
        ),
        (
            "a negation of the least value",
            of("v: &[i8]", &["-128_i8 <= v^[k]"], "ineg.defined(v^[k])"),
            REFUSED,
        ),
        (
            "a magnitude",
            of("v: &[i8]", &["v^[k] != -128_i8"], "iabs.defined(v^[k])"),
            None,
        ),
        (
            "a narrowing",
            of(
                "v: &[u64]",
                &["v^[k] <= 255_u64"],
                "cvt.defined::<u64, u8>(v^[k])",
            ),
            None,
        ),
        (
            "a narrowing past the type",
            of(
                "v: &[u64]",
                &["v^[k] <= 256_u64"],
                "cvt.defined::<u64, u8>(v^[k])",
            ),
            REFUSED,
        ),
        (
            "a change of sign",
            of(
                "v: &[i64]",
                &["0_i64 <= v^[k]"],
                "cvt.defined::<i64, u64>(v^[k])",
            ),
            None,
        ),
        (
            "a change of sign below zero",
            of(
                "v: &[i64]",
                &["-1_i64 <= v^[k]"],
                "cvt.defined::<i64, u64>(v^[k])",
            ),
            REFUSED,
        ),
    ];
    assert_judged(&programs);
}

/// [OP-17] Where the facts at the point fix each operand of a query, it has
/// its predicate's value, of either sign: as a guard of an owed clause, whose
/// negation holds the guard and denies the conclusion [DER-1], as well as in
/// the disjunction that says the same of a value.
#[test]
fn a_guard_the_facts_fix_is_its_value() {
    let clauses = "v: &[u64], b: u64, c: u64";
    let plain = "x: u64, b: u64, c: u64";
    let guarded = |guard: &str| format!("{EACH} when {guard}: v^[k] <= 4_u64");
    let query = guarded("b %defined c");
    let denied = guarded("bnot(b %defined c)");
    let (either, neither) = (
        "bor(bnot(b %defined c), x <= 4_u64)",
        "bor(b %defined c, x <= 4_u64)",
    );
    let (zero, two): (&[&str], &[&str]) =
        (&["b == 5_u64", "c == 0_u64"], &["b == 5_u64", "c == 2_u64"]);
    assert_judged(&[
        (
            "plain: owed, the query fails",
            from(plain, zero, either),
            None,
        ),
        (
            "plain: owed, the query holds",
            from(plain, two, either),
            REFUSED,
        ),
        (
            "plain: owed, the denial fails",
            from(plain, two, neither),
            None,
        ),
        ("owed, the guard fails", from(clauses, zero, &query), None),
        ("owed, the guard holds", from(clauses, two, &query), REFUSED),
        (
            "owed, the denied guard fails",
            from(clauses, two, &denied),
            None,
        ),
        (
            "owed, the denied guard holds",
            from(clauses, zero, &denied),
            REFUSED,
        ),
    ]);
}

/// [OP-17, DER-1] An owed clause guarded by the denial of a query says that
/// the query or the conclusion holds, and is derived by the query's Domain
/// cell as that disjunction is.
#[test]
fn a_guard_the_bounds_derive_holds() {
    let plain = "x: u64, b: u64, c: u64";
    let clauses = "v: &[u64], b: u64, c: u64";
    let small = format!("{EACH}: v^[k] <= 9_u64");
    let guarded = |guard: &str| format!("{EACH} when {guard}: c <= 4_u64");
    assert_judged(&[
        (
            "plain: owed",
            from(
                plain,
                &["x <= 9_u64", "b <= 9_u64"],
                "bor(x +defined b, c <= 4_u64)",
            ),
            None,
        ),
        (
            "plain: owed, no bound",
            from(plain, &["x <= 9_u64"], "bor(x +defined b, c <= 4_u64)"),
            REFUSED,
        ),
        (
            "owed",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &guarded("bnot(v^[k] +defined b)"),
            ),
            None,
        ),
        (
            "owed, no bound",
            from(clauses, &[&small], &guarded("bnot(v^[k] +defined b)")),
            REFUSED,
        ),
    ]);
}

/// [OP-17, DER-1] A relation enters the problem with its negations moved to
/// its atoms, so a query under two of them is positive and its Domain cell
/// derives it: the denial of a conjunction holds where one member fails, and
/// that of a disjunction only where both do.
#[test]
fn a_query_under_two_negations_is_derived_by_its_cell() {
    let plain = "x: u64, b: u64, c: u64";
    let clauses = "v: &[u64], b: u64, c: u64";
    let small = format!("{EACH}: v^[k] <= 9_u64");
    let either = |x: &str| format!("bnot(band(bnot({x} +defined b), 4_u64 < c))");
    let both = |x: &str| format!("bnot(bor(bnot({x} +defined b), 4_u64 < c))");
    let each = |relation: String| format!("{EACH}: {relation}");
    let (x, element) = ("x <= 9_u64", small.as_str());
    let (b, c) = ("b <= 9_u64", "c <= 4_u64");
    assert_judged(&[
        (
            "plain: a conjunction denied",
            from(plain, &[x, b], &either("x")),
            None,
        ),
        (
            "plain: a conjunction denied, no bound",
            from(plain, &[x], &either("x")),
            REFUSED,
        ),
        (
            "plain: a disjunction denied",
            from(plain, &[x, b, c], &both("x")),
            None,
        ),
        (
            "plain: a disjunction denied, the query alone",
            from(plain, &[x, b], &both("x")),
            REFUSED,
        ),
        (
            "plain: a disjunction denied, the comparison alone",
            from(plain, &[x, c], &both("x")),
            REFUSED,
        ),
        (
            "a conjunction denied",
            from(clauses, &[element, b], &each(either("v^[k]"))),
            None,
        ),
        (
            "a conjunction denied, no bound",
            from(clauses, &[element], &each(either("v^[k]"))),
            REFUSED,
        ),
        (
            "a disjunction denied",
            from(clauses, &[element, b, c], &each(both("v^[k]"))),
            None,
        ),
        (
            "a disjunction denied, the query alone",
            from(clauses, &[element, b], &each(both("v^[k]"))),
            REFUSED,
        ),
        (
            "a disjunction denied, the comparison alone",
            from(clauses, &[element, c], &each(both("v^[k]"))),
            REFUSED,
        ),
    ]);
}

/// [OP-17] A side of an exclusive or that is a query is derived by its Domain
/// cell, and so is a query of a row whose own bound a clause states.
#[test]
fn a_query_in_an_exclusive_or_and_of_a_row_is_derived_by_its_cell() {
    let clauses = "v: &[u64], b: u64, c: u64";
    let small = format!("{EACH}: v^[k] <= 9_u64");
    let least = format!("{EACH}: imin(v^[k], c) <= 9_u64");
    assert_judged(&[
        (
            "an exclusive or of a query the bounds derive",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &format!("{EACH}: bxor(v^[k] +defined b, 9_u64 < v^[k])"),
            ),
            None,
        ),
        (
            "an exclusive or both of whose sides hold",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &format!("{EACH}: bxor(v^[k] +defined b, v^[k] <= 9_u64)"),
            ),
            REFUSED,
        ),
        (
            "an exclusive or of a denied query",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &format!("{EACH}: bxor(bnot(v^[k] +defined b), v^[k] <= 9_u64)"),
            ),
            None,
        ),
        (
            "an exclusive or of a denied query, no bound",
            from(
                clauses,
                &[&small],
                &format!("{EACH}: bxor(bnot(v^[k] +defined b), v^[k] <= 9_u64)"),
            ),
            REFUSED,
        ),
        (
            "an exclusive or within another",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &format!(
                    "{EACH}: bxor(bxor(v^[k] +defined b, v^[k] <= 9_u64), c <= 18446744073709551615_u64)"
                ),
            ),
            None,
        ),
        (
            "a guard that is an exclusive or",
            from(
                clauses,
                &[&small, "b <= 9_u64"],
                &format!("{EACH} when bxor(v^[k] +defined b, v^[k] <= 9_u64): c <= 4_u64"),
            ),
            None,
        ),
        (
            "a query over a row of the element",
            from(
                clauses,
                &[&least, "b <= 9_u64"],
                &format!("{EACH}: imin(v^[k], c) +defined b"),
            ),
            None,
        ),
        (
            "a query over a row of the element, no bound",
            from(
                clauses,
                &["b <= 9_u64"],
                &format!("{EACH}: imin(v^[k], c) +defined b"),
            ),
            REFUSED,
        ),
    ]);
}

/// [REL-4] A conclusion depends on every read of it: of two containers of
/// different lengths a query, a row or a disjunction says something only
/// where both elements exist.
#[test]
fn a_relation_over_two_containers_holds_where_both_reads_are_defined() {
    let head = "v: &[u64], w: &[u64], b: u64";
    let lengths = ["v^.len == 5_u64", "w^.len == 2_u64"];
    let program = |conclusion: &str, holds: bool| {
        let given = format!("{EACH}: {conclusion}");
        // The clause is read at 1, where both exist, and at 3, where one does.
        let at = if holds { "1_u64" } else { "3_u64" };
        let owed = format!("forall one(k in {at}..{at} + 1_u64): {}", "v^[k] <= 4_u64");
        from(head, &[lengths[0], lengths[1], &given], &owed)
    };
    let mut programs: Vec<Program> = Vec::new();
    for conclusion in [
        "band(v^[k] +defined w^[k], v^[k] <= 4_u64)",
        "band(imin(v^[k], w^[k]) <= b, v^[k] <= 4_u64)",
        "bnot(bor(4_u64 < v^[k], w^[k] == b))",
    ] {
        programs.push(("both exist", program(conclusion, true), None));
        programs.push(("one exists", program(conclusion, false), REFUSED));
    }
    assert_judged(&programs);
}

/// [REL-5] Condition 5 counts the payloads read as operands of a query or of
/// a row, and those of each member of a combination.
#[test]
fn an_operands_payload_requires_its_variant() {
    let types = "enum Cell {\n  Near(x: u64);\n  Far(y: u64);\n}\n\n";
    let formed = |clause: &str| format!("{types}{}", from("v: &[Cell], b: u64", &[clause], clause));
    let refused = Some("REL-5");
    assert_judged(&[
        (
            "a query",
            formed(&format!("{EACH}: v^[k].Near.x +defined v^[k].Far.y")),
            refused,
        ),
        (
            "a row",
            formed(&format!("{EACH}: imin(v^[k].Near.x, v^[k].Far.y) <= b")),
            refused,
        ),
        (
            "a disjunction",
            formed(&format!(
                "{EACH}: bor(v^[k].Near.x <= b, v^[k].Far.y +defined b)"
            )),
            refused,
        ),
        (
            "a variant the guard excludes",
            formed(&format!(
                "{EACH} when v^[k] is not Near: v^[k].Near.x +defined b"
            )),
            refused,
        ),
        (
            "a guard over a query of the other",
            formed(&format!(
                "{EACH} when v^[k].Far.y +defined b: v^[k].Near.x <= b"
            )),
            refused,
        ),
        (
            "one variant in each conclusion",
            formed(&format!(
                "{EACH}: v^[k].Near.x +defined b, imin(v^[k].Far.y, b) <= 4_u64"
            )),
            None,
        ),
    ]);
}

/// [REL-3, REL-5] A bound variable is no operand wherever the clause writes
/// one, and is one side of a comparison or a term of it anywhere.
#[test]
fn a_bound_variable_is_refused_as_an_operand_in_every_position() {
    let refused = Some("REL-5");
    let owed = |clause: &str| from(WORDS, &[], clause);
    let mut programs: Vec<Program> = vec![
        (
            "in a guard",
            owed(&format!("{EACH} when k +defined b: v^[k] <= b")),
            refused,
        ),
        (
            "in the end of a later range",
            owed(
                "forall each(i in 0_u64..v^.len, j in 0_u64..imin(i, b)) when j < v^.len: v^[j] <= b",
            ),
            refused,
        ),
        (
            "the second variable",
            owed("forall each(i in 0_u64..v^.len, j in 0_u64..v^.len): imax(v^[i], j) <= b"),
            refused,
        ),
        (
            "in a sum with an element",
            owed(&each_of("v^[k] + k +defined b")),
            refused,
        ),
        ("in parentheses", owed(&each_of("b +defined(k)")), refused),
        (
            "under a negation",
            owed(&each_of("bnot(k -defined b)")),
            refused,
        ),
        ("an amount", owed(&each_of("ishl.defined(b, k)")), refused),
        (
            "a conversion to a float",
            owed(&each_of("cvt.defined::<u64, f64>(k)")),
            refused,
        ),
    ];
    for conclusion in [
        "k == v^[k]",
        "bor(k != b, k < v^[k])",
        "v^[k] + k <= b + k",
        "imin(v^[k], b) <= k",
    ] {
        let clause = each_of(conclusion);
        programs.push((
            "a side of a comparison",
            from(WORDS, &[&clause], &clause),
            None,
        ));
    }
    assert_judged(&programs);
}

fn each_of(conclusion: &str) -> String {
    format!("{EACH}: {conclusion}")
}

/// [STATE-3, DER-1] A clause of the elements a write left behind still
/// speaks of those it did not reach. A literal offset settles that alone, and
/// so the row is the one the clause names; for a query the operands need
/// only be equal, which the branch gives.
#[test]
fn a_clause_reaches_the_elements_a_write_leaves() {
    let at_most = "fn at_most(n: u64) -> r: unit pure contract {\n  requires n <= 4_u64;\n} {\n  return unit;\n}\n\n";
    let row = |read: &str| {
        let contract = format!(
            "  requires v^.len == 3_u64;\n  requires {EACH}: imin(v^[k], high) <= 4_u64;\n"
        );
        let body = format!(
            "  set v^[0_u64] = high;\n  let one = v^[{read}];\n  let made = imin(one, high);\n  at_most(n: made);\n  return unit;\n"
        );
        format!(
            "{at_most}{}",
            function(
                "probe",
                "v: &[u64], high: u64",
                "unit writes(v)",
                &contract,
                &body
            )
        )
    };
    let query = |test: &str| {
        let contract = format!(
            "  requires i < v^.len;\n  requires j < v^.len;\n  requires {EACH}: v^[k] +defined high;\n"
        );
        let body = format!(
            "  set v^[i] = x;\n  if {test} {{\n    let one = v^[j];\n    let made = one + high;\n    return made;\n  }}\n  return 0_u64;\n"
        );
        function(
            "probe",
            "v: &[u64], high: u64, x: u64, i: u64, j: u64",
            "u64 writes(v)",
            &contract,
            &body,
        )
    };
    let kept = |value: &str| {
        let contract = format!(
            "  requires i < v^.len;\n  requires {EACH}: v^[k] +defined high;\n  ensures forall kept(k in 0_u64..v^.len): v^[k] +defined high;\n"
        );
        function(
            "probe",
            "v: &[u64], high: u64, x: u64, i: u64",
            "unit writes(v)",
            &contract,
            &format!("  set v^[i] = {value};\n  return unit;\n"),
        )
    };
    assert_judged(&[
        ("a row of an element beside the write", row("1_u64"), None),
        ("a row of the element written", row("0_u64"), REFUSED),
        (
            "a query of an element beside the write",
            query("i != j"),
            None,
        ),
        (
            "a query of an element that may be the one written",
            query("i <= j"),
            Some("OP-17"),
        ),
        (
            "a query kept by a write of a value it holds of",
            kept("0_u64"),
            None,
        ),
        ("a query a write may break", kept("x"), REFUSED),
    ]);
}

/// [FN-2, REL-3] A query or a row over the elements of a type parameter is
/// judged at the symbolic instance and at each concrete one.
#[test]
fn a_clause_over_a_type_parameter_is_judged() {
    let program = |first: &str| {
        format!(
            "fn probe<T: Int>(v: &[T], b: T) -> r: T reads(v) contract {{
  requires v^.len == 2_u64;
  requires forall fits(k in {first}..v^.len): v^[k] +defined b;
}} {{
  let one = v^[1_u64];
  let made = one + b;
  return made;
}}

fn narrow(v: &[u8]) -> r: u8 reads(v) contract {{
  requires v^.len == 2_u64;
  requires forall low(k in 0_u64..v^.len): v^[k] <= 250_u8;
}} {{
  let made = probe::<u8>(v: v, b: 5_u8);
  return made;
}}
"
        )
    };
    let over = program("1_u64").replace("250_u8", "251_u8");
    assert_judged(&[
        ("an element the clause covers", program("1_u64"), None),
        (
            "an element past the clause",
            program("2_u64"),
            Some("OP-17"),
        ),
    ]);
    let (verdict, _) =
        crate::semantic::decisions::decisions(|| super::judge(&format!("{over}{}", super::MAIN)));
    let failure = verdict.expect_err("251 + 5 is no u8");
    assert_eq!(failure.rule_id(), REFUSED, "{failure}");
}

/// [PRF-1] A certificate whose steps name facts of forms only the specification has owes everything
/// a certificate does: no step twice, and none where the facts alone give the target.
#[test]
fn a_certificate_over_such_facts_owes_what_any_does() {
    let program = |target: &str, steps: &[&str]| {
        let steps = steps
            .iter()
            .map(|step| format!("    use {step};\n"))
            .collect::<String>();
        format!(
            "fn probe(v: &[u64], h: u64, x: u64) -> r: unit pure contract {{
  requires forall low(k in 0_u64..v^.len): imin(v^[k], h) <= x;
  requires forall fits(k in 0_u64..v^.len): v^[k] +defined h;
  requires 2_u64 <= v^.len;
  requires x <= 100_u64;
}} {{
  invariant both: {target} {{
{steps}  }}
  return unit;
}}
"
        )
    };
    let sum = "imin(v^[0_u64], h) + imin(v^[1_u64], h) <= 2_u64 * x";
    let repeated = Some("PRF-1");
    assert_judged(&[
        (
            "two instances",
            program(sum, &["low(0_u64)", "low(1_u64)"]),
            None,
        ),
        (
            "one instance twice",
            program(sum, &["low(0_u64)", "low(0_u64)"]),
            repeated,
        ),
        (
            "beside a comparison",
            program(
                "imin(v^[0_u64], h) <= 100_u64",
                &["low(0_u64)", "(x <= 100_u64)"],
            ),
            None,
        ),
        (
            "a comparison that does not hold",
            program(sum, &["low(0_u64)", "low(1_u64)", "(x <= 99_u64)"]),
            repeated,
        ),
        (
            "a target the facts give",
            program("x <= 100_u64", &["low(0_u64)"]),
            repeated,
        ),
        (
            "a target nothing gives",
            program("x <= 99_u64", &["low(0_u64)", "fits(1_u64)"]),
            REFUSED,
        ),
    ]);
}

/// [PAR-3, PRF-1] The steps of a separation certificate name such facts too,
/// and a row over elements of two iterations is that row of each one's own
/// element.
#[test]
fn a_separation_certificate_names_rows_of_two_iterations() {
    let program = |clause: &str, target: &str, steps: &[&str]| {
        let steps = steps
            .iter()
            .map(|step| format!("      use {step};\n"))
            .collect::<String>();
        format!(
            "fn probe(order: &[u64], out: &[u64], m: u64) -> r: unit reads(order), writes(out) contract {{
  requires forall inj(p in 0_u64..order^.len, q in 0_u64..order^.len) when p < q: {clause};
}} {{
  let count = order^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {{
{steps}    }}
  ) {{
    let e = order^[k];
{target}    if at < out^.len {{
      set out^[at] = k;
    }}
  }}
  return unit;
}}
"
        )
    };
    let itself = "    let at = e;\n";
    let row = "    let at = imin(e, m);\n";
    let apart = "imin(order^[p], m) != imin(order^[q], m)";
    let refused = Some("PAR-3");
    let over_both = |least: &str| {
        let row = "imax(order^[p], order^[q])";
        format!("bor({row} <= 4_u64, order^[p] != order^[q]), {least} <= {row}")
    };
    assert_judged(&[
        ("a row of each iteration", program(apart, row, &[]), None),
        (
            "a row of each iteration, named",
            program(apart, row, &["inj(i, j)"]),
            None,
        ),
        (
            "a row that may be equal",
            program("imin(order^[p], m) <= imin(order^[q], m)", row, &[]),
            refused,
        ),
        (
            "another row than the clause's",
            program("imax(order^[p], m) != imax(order^[q], m)", row, &[]),
            refused,
        ),
        // Two conclusions about one row over an element of each iteration say
        // that the two differ only where both name one value.
        (
            "a row over both",
            program(&over_both("5_u64"), itself, &[]),
            None,
        ),
        (
            "a row over both that may be small",
            program(&over_both("4_u64"), itself, &[]),
            refused,
        ),
        (
            "a step twice",
            program(apart, row, &["inj(i, j)", "inj(i, j)"]),
            Some("PRF-1"),
        ),
    ]);
}

/// [DER-1, OP-17] An owed clause fails where every guard holds and some
/// conclusion does not. So one guard that the bounds refute is enough, a
/// guard that they give or leave open adds nothing to a conclusion it does
/// not imply, and the rejection names the conclusion that fails [REL-6].
#[test]
fn an_owed_clause_fails_where_its_guards_hold_and_a_conclusion_does_not() {
    let clauses = "v: &[u64], b: u64, c: u64";
    let small = format!("{EACH}: v^[k] <= 9_u64");
    let owed = |guards: &str, conclusions: &str| {
        from(
            clauses,
            &[&small, "b <= 9_u64"],
            &format!("{EACH} when {guards}: {conclusions}"),
        )
    };
    let either = "bor(bnot(v^[k] +defined b), c <= 4_u64)";
    let both = "band(bnot(v^[k] +defined b), c <= 4_u64)";
    let named = owed(either, "c <= 4_u64, c <= 3_u64");
    assert_judged(&[
        (
            "one of two guards fails",
            owed("c <= 4_u64, bnot(v^[k] +defined b)", "c <= 3_u64"),
            None,
        ),
        (
            "a guard the bounds give",
            owed("v^[k] +defined b", "c <= 4_u64"),
            REFUSED,
        ),
        (
            "a guard whose other member is the conclusion",
            owed(either, "c <= 4_u64"),
            None,
        ),
        (
            "a guard whose other member is weaker",
            owed(either, "c <= 3_u64"),
            REFUSED,
        ),
        (
            "a guard one of whose members fails",
            owed(both, "c <= 3_u64"),
            None,
        ),
        (
            "two conclusions, the second not derived",
            named.clone(),
            REFUSED,
        ),
    ]);
    let failure = super::judge(&format!("{named}{}", super::MAIN)).expect_err("c may be 4");
    let text = failure.to_string();
    let atom = super::requirement_subscripts::field(&text, "atom");
    assert!(
        atom.ends_with("c <= 3_u64") && !atom.contains("c <= 4_u64, c"),
        "{text}"
    );
}
