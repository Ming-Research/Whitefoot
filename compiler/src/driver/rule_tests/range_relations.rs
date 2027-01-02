//! [REL-1, REL-3, OP-17, DER-1] Range clauses whose guards and conclusions are any relation a
//! contract may state: domain queries, rows applied to an element, and combinations of these. Each
//! expected verdict is read off the specification: [OP-17] says when a domain atom is derived,
//! [STATE-3] which two results of a row are one value and [REL-4] which reads owe their
//! definedness. Each accepted program stands beside one that breaks the one fact it rests on.

use super::{MAIN, judge};
use crate::semantic::decisions::{Decision, decisions};
use crate::semantic::kernel::tallies::{Counting, Tally};

/// Judges each `(name, items, rule)`, `rule` being the one a rejection cites, and fails with every
/// program whose verdict or rule is another, or one of whose functions named `probe…` the checker
/// does not decide. A relation not formed [REL-5] is rejected before that.
pub(super) fn assert_judged(programs: &[(&str, String, Option<&str>)]) {
    let mut wrong = Vec::new();
    for (name, items, rule) in programs {
        let (verdict, made) = decisions(|| judge(&format!("{items}{MAIN}")));
        let made = made
            .iter()
            .filter(|(function, _)| function.starts_with("probe"))
            .map(|(_, made)| made)
            .collect::<Vec<_>>();
        let decided = !made.is_empty()
            && made.iter().all(|made| {
                **made
                    == Decision::Decided {
                        accepted: rule.is_none(),
                    }
            });
        let cited = verdict.as_ref().err().map(|failure| failure.rule_id());
        if (!decided && *rule != Some("REL-5")) || cited != rule.map(Some) {
            let text = verdict
                .err()
                .map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
            wrong.push(format!(
                "== {name}: expected {rule:?}, {made:?}\n{text}\n{items}"
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {}:\n{}",
        wrong.len(),
        programs.len(),
        wrong.join("\n")
    );
}

pub(super) const REFUSED: Option<&str> = Some("REL-6");

/// The clause `text` as a requirement, or nothing where it is empty.
pub(super) fn requires(text: &str) -> String {
    if text.is_empty() {
        String::new()
    } else {
        format!("  requires {text};\n")
    }
}

pub(super) fn function(name: &str, head: &str, result: &str, contract: &str, body: &str) -> String {
    let contract = if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{contract}}}")
    };
    format!("fn {name}({head}) -> r: {result}{contract} {{\n{body}}}\n")
}

/// The range clause `owed` over no element: it names the places the clause
/// reads and states nothing of them.
fn over_nothing(owed: &str) -> String {
    let Some((variable, rest)) = owed
        .strip_prefix("  requires forall each(")
        .and_then(|clause| clause.split_once(".."))
    else {
        return String::new();
    };
    let end = rest.find([',', ')']).expect("the range ends");
    format!("  requires forall held({variable}..0_u64{}", &rest[end..])
}

/// A caller that holds `given` of the function that requires `owed`, both
/// over the parameters `head`. Where `given` reads no element of `v`, the
/// caller names those `owed` reads, as [EFF-5] asks.
pub(super) fn called(head: &str, given: &str, owed: &str) -> String {
    let arguments = head
        .split(", ")
        .filter_map(|parameter| parameter.split_once(':'))
        .map(|(name, _)| format!("{name}: {name}"))
        .collect::<Vec<_>>()
        .join(", ");
    let names = if given.contains("v^[") {
        String::new()
    } else {
        over_nothing(owed)
    };
    format!(
        "{}\n{}",
        function("need", head, "unit pure", owed, "  return unit;\n"),
        function(
            "probe",
            head,
            "unit pure",
            &format!("{given}{names}"),
            &format!("  need({arguments});\n  return unit;\n")
        )
    )
}

pub(super) const EACH: &str = "forall each(k in 0_u64..v^.len)";
pub(super) const WORDS: &str = "v: &[u64], b: u64";

/// `conclusion` of every element of `v`.
pub(super) fn each(conclusion: &str) -> String {
    requires(&format!("{EACH}: {conclusion}"))
}

/// Every form REL-1 to REL-5 admit in a range clause: the head of a function
/// and a clause over it.
fn survey() -> Vec<(&'static str, String)> {
    let mut forms = Vec::new();
    for query in ["+defined", "-defined", "*defined", "/defined", "%defined"] {
        forms.push((WORDS, format!("{EACH}: v^[k] {query} b")));
    }
    let queries = [
        ("v: &[i64]", "ineg.defined(v^[k])"),
        ("v: &[u64]", "cvt.defined::<u64, u8>(v^[k])"),
        ("v: &[f64]", "cvt.defined::<f64, u8>(v^[k])"),
        (WORDS, "bnot(v^[k] +defined b)"),
        (WORDS, "bor(v^[k] +defined b, b == 0_u64)"),
        (WORDS, "bxor(v^[k] +defined b, v^[k] <= 4_u64)"),
        (
            WORDS,
            "band(v^[k] +defined b, bor(v^[k] <= 4_u64, v^[k] *defined b))",
        ),
        (WORDS, "imin(v^[k], b) <= 4_u64"),
        (WORDS, "iand(v^[k], 1_u64) == 0_u64"),
        (WORDS, "2_u64 * imin(v^[k], b) <= v^[k] + 3_u64"),
        ("v: &[u64]", "cvt.wrap::<u64, u8>(v^[k]) <= 4_u8"),
        ("v: &[f64]", "fge(v^[k], 0.0_f64) is True"),
        (
            "v: &[f64], x: f64",
            "bor(fge(v^[k], x) is True, feq(v^[k], x) is True)",
        ),
        (
            "v: &[Option<u32>], w: &[Option<u32>]",
            "bor(k >= w^.len, v^[k] != w^[k])",
        ),
        (
            "v: &[Array<u32, 5000>], w: &[Array<u32, 5000>]",
            "bor(k >= w^.len, v^[k] == w^[k])",
        ),
    ];
    forms.extend(queries.map(|(head, conclusion)| (head, format!("{EACH}: {conclusion}"))));
    let guards = [
        (WORDS, "v^[k] +defined b", "v^[k] <= 4_u64"),
        (WORDS, "imin(v^[k], b) <= 4_u64", "v^[k] <= 9_u64"),
        (
            "v: &[Option<u64>], b: u64",
            "v^[k] is Some",
            "v^[k].Some.value +defined b",
        ),
        (
            WORDS,
            "bxor(v^[k] <= 4_u64, b <= 4_u64)",
            "bor(v^[k] <= 3_u64, b <= 3_u64)",
        ),
    ];
    forms.extend(
        guards
            .map(|(head, guard, conclusion)| (head, format!("{EACH} when {guard}: {conclusion}"))),
    );
    let ranges = [
        "forall each(i in 0_u64..v^.len, k in 0_u64..imin(v^[i], b)) when k < v^.len: v^[k] <= b",
        "forall each(i in 0_u64..v^.len, k in i..v^.len): bor(v^[i] <= v^[k], v^[i] +defined v^[k])",
    ];
    forms.extend(ranges.map(|clause| (WORDS, clause.to_owned())));
    forms
}

/// [REL-1, REL-5, REL-6] No form a range clause admits stops the checker: a
/// caller that holds the clause satisfies it, and one that does not is
/// rejected.
#[test]
fn every_admitted_form_is_judged() {
    let forms = survey();
    let mut programs = Vec::new();
    for (head, clause) in &forms {
        programs.push((
            clause.as_str(),
            called(head, &requires(clause), &requires(clause)),
            None,
        ));
        programs.push((
            clause.as_str(),
            called(head, "", &requires(clause)),
            REFUSED,
        ));
    }
    let generic = |given: &str| {
        let clause = |text: &str| requires(&format!("forall each(k in 0_u64..n): {text}"));
        let given = if given.is_empty() {
            String::new()
        } else {
            clause(given)
        };
        format!(
            "fn need<const n: u64>(v: &Array<u64, n>, b: u64) -> r: unit pure contract {{\n{}}} {{\n  return unit;\n}}\n\nfn probe<const n: u64>(v: &Array<u64, n>, b: u64) -> r: unit pure{} {{\n  need::<n>(v: v, b: b);\n  return unit;\n}}\n",
            clause("v^[k] *defined n, v^[k] <= n * k, n * v^[k] <= 9_u64"),
            if given.is_empty() {
                String::new()
            } else {
                format!(" contract {{\n{given}}}")
            }
        )
    };
    programs.push((
        "a const generic",
        generic("v^[k] *defined n, v^[k] <= n * k, n * v^[k] <= 9_u64"),
        None,
    ));
    programs.push((
        "a const generic, one conclusion short",
        generic("v^[k] *defined n, n * v^[k] <= 9_u64"),
        REFUSED,
    ));
    assert_judged(&programs);
}

/// [OP-17] A domain atom of an element is derived by its row's Domain cell
/// over what is known of each element.
#[test]
fn a_domain_query_is_derived_from_the_elements_bounds() {
    let (small, bounded) = (each("v^[k] <= 9_u64"), requires("b <= 9_u64"));
    let sum = each("v^[k] +defined b");
    let product = each("v^[k] *defined b");
    let fixed = requires("b == 2_u64");
    let taken = |given: &str, step: &str, operator: &str| {
        function(
            "probe",
            "v: &[u64], b: u64, i: u64",
            "u64 reads(v)",
            &format!("  requires i < v^.len;\n{given}"),
            &format!("  let one = v^[i];\n{step}  let made = one {operator} b;\n  return made;\n"),
        )
    };
    assert_judged(&[
        (
            "a sum of two bounded values",
            called(WORDS, &format!("{small}{bounded}"), &sum),
            None,
        ),
        (
            "a sum with no bound on the other operand",
            called(WORDS, &small, &sum),
            REFUSED,
        ),
        (
            "a sum under a disjunction",
            called(
                WORDS,
                &format!("{small}{bounded}"),
                &each("bor(v^[k] +defined b, v^[k] == b)"),
            ),
            None,
        ),
        (
            "a difference that need not hold",
            called(
                WORDS,
                &format!("{small}{bounded}"),
                &each("v^[k] -defined b"),
            ),
            REFUSED,
        ),
        // The product's cell reads the operands' intervals [OP-18], which no
        // range fact bounds.
        (
            "a product of two bounded values",
            called(WORDS, &format!("{small}{bounded}"), &product),
            REFUSED,
        ),
        ("a product held", called(WORDS, &product, &product), None),
        (
            "a product computed of a bounded element",
            taken(
                &format!("{small}{bounded}"),
                "  invariant small: one <= 9_u64;\n",
                "*",
            ),
            None,
        ),
        (
            "a product computed of an element the interval does not bound",
            taken(&format!("{small}{bounded}"), "", "*"),
            Some("OP-17"),
        ),
        // The facts at the call fix the operand, so the row's value there is
        // the query's.
        (
            "a remainder by a value the facts fix",
            called(WORDS, &fixed, &each("v^[k] %defined b")),
            None,
        ),
        (
            "a remainder by an unknown value",
            called(WORDS, "", &each("v^[k] %defined b")),
            REFUSED,
        ),
    ]);
}

/// [OP-17, REL-2] A domain atom over literals' values is its predicate's
/// value, in a fact, in a guard and in a goal, whichever sign it has; a goal's
/// is that too where the facts at the point fix its operands.
#[test]
fn a_domain_atom_of_literals_is_its_value() {
    let (holds, fails) = ("250_u8 +defined 5_u8", "250_u8 +defined 6_u8");
    let guarded = |guard: &str| requires(&format!("{EACH} when {guard}: v^[k] <= 4_u64"));
    let low = each("v^[k] <= 4_u64");
    let head = "v: &[u64]";
    let two = "v: &[u64], b: u64, c: u64";
    let fixed = |divisor: u64| {
        format!(
            "{}{}",
            requires("b == 5_u64"),
            requires(&format!("c == {divisor}_u64"))
        )
    };
    let either = |atom: &str| each(&format!("bor({atom}, v^[k] <= 4_u64)"));
    assert_judged(&[
        ("a goal that holds", called(head, "", &each(holds)), None),
        ("a goal that fails", called(head, "", &each(fails)), REFUSED),
        (
            "a negated goal that holds",
            called(head, "", &each(&format!("bnot({fails})"))),
            None,
        ),
        (
            "a negated goal that fails",
            called(head, "", &each(&format!("bnot({holds})"))),
            REFUSED,
        ),
        (
            "a guard that holds",
            called(head, &guarded(holds), &low),
            None,
        ),
        (
            "a guard that fails",
            called(head, &guarded(fails), &low),
            REFUSED,
        ),
        (
            "a member of a fact that fails",
            called(head, &either(fails), &low),
            None,
        ),
        (
            "a member of a fact that holds",
            called(head, &either(holds), &low),
            REFUSED,
        ),
        (
            "a goal the facts fix",
            called(two, &fixed(2), &each("b %defined c")),
            None,
        ),
        (
            "a goal the facts fix to fail",
            called(two, &fixed(0), &each("b %defined c")),
            REFUSED,
        ),
        (
            "a negated goal the facts fix",
            called(two, &fixed(0), &each("bnot(b %defined c)")),
            None,
        ),
        (
            "a negated goal the facts fix to fail",
            called(two, &fixed(2), &each("bnot(b %defined c)")),
            REFUSED,
        ),
        (
            "a conversion that holds",
            called(head, "", &each("cvt.defined::<f64, u8>(4.0_f64)")),
            None,
        ),
        (
            "a conversion that fails",
            called(head, "", &each("cvt.defined::<f64, u8>(4.5_f64)")),
            REFUSED,
        ),
    ]);
}

/// [DER-1, STATE-3] A clause over a row of an element gives its relation of
/// the result the body computes of that element, whose operands are the ones
/// the program computes.
#[test]
fn a_clause_over_a_row_reaches_the_row_a_body_computes() {
    let computes = |head: &str, first: &str, conclusion: &str, value: &str, bound: &str| {
        let clause = format!(
            "  requires v^.len == 2_u64;\n  requires forall low(k in {first}..v^.len): {conclusion};\n"
        );
        format!(
            "fn at_most(n: {bound}) -> r: unit pure contract {{\n  requires {};\n}} {{\n  return unit;\n}}\n\n{}",
            if bound == "Bool" {
                "n is True"
            } else {
                "n <= 4_LIMIT"
            }
            .replace("LIMIT", bound),
            function(
                "probe",
                head,
                "unit reads(v)",
                &clause,
                &format!("  let one = v^[1_u64];\n{value}  at_most(n: made);\n  return unit;\n")
            )
        )
    };
    let word = "v: &[u64], high: u64";
    let shifted = |first: &str| {
        let clause = format!(
            "  define m = high + 1_u64;\n  requires high <= 90_u64;\n  requires v^.len == 2_u64;\n  requires forall low(k in {first}..v^.len): imin(v^[k], m) <= 4_u64;\n"
        );
        format!(
            "fn at_most(n: u64) -> r: unit pure contract {{\n  requires n <= 4_u64;\n}} {{\n  return unit;\n}}\n\n{}",
            function(
                "probe",
                word,
                "unit reads(v)",
                &clause,
                "  let one = v^[1_u64];\n  let m = high + 1_u64;\n  let made = imin(one, m);\n  at_most(n: made);\n  return unit;\n"
            )
        )
    };
    let sums = |first: &str, value: &str| {
        let clause = format!(
            "  requires v^.len == 2_u64;\n  requires forall fits(k in {first}..v^.len): v^[k] +defined high;\n"
        );
        function(
            "probe",
            word,
            "u64 reads(v)",
            &clause,
            &format!("  let one = v^[1_u64];\n  let made = one {value} high;\n  return made;\n"),
        )
    };
    let mut programs = vec![
        ("a sum the clause defines", sums("1_u64", "+"), None),
        (
            "a sum past the clause's range",
            sums("2_u64", "+"),
            Some("OP-17"),
        ),
        (
            "another operation than the clause's",
            sums("1_u64", "*"),
            Some("OP-17"),
        ),
        ("an operand that is a sum", shifted("1_u64"), None),
        (
            "an operand that is a sum, past the range",
            shifted("2_u64"),
            REFUSED,
        ),
    ];
    for (name, head, conclusion, value, bound) in [
        (
            "a row with a value",
            word,
            "imin(v^[k], high) <= 4_u64",
            "  let made = imin(one, high);\n",
            "u64",
        ),
        (
            "a u32 row with a literal",
            "v: &[u32]",
            "imin(v^[k], 90_u32) <= 4_u32",
            "  let made = imin(one, 90_u32);\n",
            "u32",
        ),
        (
            "a bit row",
            word,
            "iand(v^[k], high) <= 4_u64",
            "  let made = iand(one, high);\n",
            "u64",
        ),
        (
            "a wrapping conversion",
            "v: &[u64]",
            "cvt.wrap::<u64, u8>(v^[k]) <= 4_u8",
            "  let made = cvt.wrap::<u64, u8>(one);\n",
            "u8",
        ),
        (
            "a float comparison",
            "v: &[f64]",
            "fge(v^[k], 0.0_f64) is True",
            "  let made = fge(one, 0.0_f64);\n",
            "Bool",
        ),
    ] {
        programs.push((
            name,
            computes(head, "1_u64", conclusion, value, bound),
            None,
        ));
        programs.push((
            name,
            computes(head, "2_u64", conclusion, value, bound),
            REFUSED,
        ));
    }
    assert_judged(&programs);
}

/// [DER-1, STATE-3] Where nothing names a row's operand, the reads it comes
/// down to select a clause's instances: one a subscript of the operand makes,
/// and one a case of the operand names, as the element after a call that may
/// have written it is the old one or what the call left.
#[test]
fn a_row_is_reached_through_the_reads_its_operand_comes_down_to() {
    let holds = "fn holds(n: Bool) -> r: unit pure contract {\n  requires n is True;\n} {\n  return unit;\n}\n\n";
    let indirect = |first: &str| {
        let contract = format!(
            "  requires i < w^.len;\n  requires forall inside(k in 0_u64..w^.len): w^[k] < v^.len;\n  requires forall low(k in {first}..w^.len): fge(v^[w^[k]], 0.0_f64) is True;\n"
        );
        let body = "  let j = w^[i];\n  let one = v^[j];\n  let made = fge(one, 0.0_f64);\n  holds(n: made);\n  return unit;\n";
        format!(
            "{holds}{}",
            function(
                "probe",
                "w: &[u64], v: &[f64], i: u64",
                "unit reads(w), reads(v)",
                &contract,
                body
            )
        )
    };
    // `put` promises of its own call what that call promises.
    let written = |first: &str| {
        let head = "v: &[f64], i: u64";
        let promise = format!(
            "  requires i < v^.len;\n  ensures forall low(k in {first}..v^.len): fge(v^[k], 0.0_f64) is True;\n"
        );
        let put = function(
            "put",
            head,
            "unit writes(v[i])",
            &promise,
            "  return put(v: v, i: i);\n",
        );
        let body = "  put(v: v, i: i);\n  let one = v^[j];\n  let made = fge(one, 0.0_f64);\n  holds(n: made);\n  return unit;\n";
        let bounds = "  requires i < v^.len;\n  requires j < v^.len;\n";
        format!(
            "{holds}{put}\n{}",
            function(
                "probe",
                "v: &[f64], i: u64, j: u64",
                "unit writes(v)",
                bounds,
                body
            )
        )
    };
    assert_judged(&[
        ("an element another selects", indirect("0_u64"), None),
        (
            "an element another selects, past the range",
            indirect("1_u64"),
            REFUSED,
        ),
        ("an element of two cases", written("0_u64"), None),
        (
            "an element of two cases, past the range",
            written("1_u64"),
            REFUSED,
        ),
    ]);
}

/// [REL-1, REL-4] The end of a later range may apply a row to an element the
/// earlier variable selects, and owes that element's read.
#[test]
fn a_range_ends_at_a_row_of_an_element() {
    let head = "v: &[u64], b: u64, c: u64";
    let ends = |end: &str| {
        requires(&format!(
            "forall each(i in 0_u64..v^.len, j in 0_u64..{end}) when j < v^.len: v^[j] <= b"
        ))
    };
    let (near, far) = (ends("imin(v^[i], b)"), ends("imin(v^[i], c)"));
    let past = requires(
        "forall each(i in 0_u64..b, j in 0_u64..imin(v^[i], b)) when j < v^.len: v^[j] <= b",
    );
    assert_judged(&[
        ("the same end", called(head, &near, &near), None),
        ("another end", called(head, &near, &far), REFUSED),
        (
            "an end that reads past the elements",
            called(head, &past, &past),
            REFUSED,
        ),
    ]);
}

/// [REL-4] A conclusion says nothing where an element or a payload it reads,
/// in a query's or a row's operand too, does not exist.
#[test]
fn a_conclusion_over_a_read_that_does_not_exist_states_nothing() {
    let head = "v: &[u64], b: u64";
    let kept = |range: &str, conclusion: &str| {
        format!(
            "{}{}",
            requires("v^.len == 1_u64"),
            requires(&format!("forall each(k in 0_u64..{range}): {conclusion}"))
        )
    };
    // The caller's clause contradicts itself at 0, which `w` selects, so the
    // caller satisfies any requirement unless the conclusion states nothing.
    let selected = |element: &str, given: &str, conclusion: &str| {
        let given = format!(
            "{given}{}{}",
            requires("w^.len == 9_u64"),
            requires("w^[0_u64] <= 9_u64")
        );
        let clause = requires(&format!(
            "forall each(k in 0_u64..9_u64): w^[k] <= 9_u64, {conclusion}"
        ));
        called(
            &format!("v: &[{element}], w: &[u64], b: u64"),
            &format!("{given}{clause}"),
            &requires("1_u64 <= 0_u64"),
        )
    };
    let mut programs = vec![
        (
            "a query within the elements",
            called(
                head,
                &kept("v^.len", "v^[k] +defined b"),
                &kept("9_u64", "v^[k] +defined b"),
            ),
            None,
        ),
        (
            "a row within the elements",
            called(
                head,
                &kept("v^.len", "imin(v^[k], b) <= 4_u64"),
                &kept("9_u64", "imin(v^[k], b) <= 4_u64"),
            ),
            None,
        ),
    ];
    for (name, relation) in [
        ("a query", "READ +defined b"),
        ("a row", "imin(READ, b) <= 4_u64"),
    ] {
        let denied = |read: &str| {
            "band(RELATION, bnot(RELATION))".replace("RELATION", &relation.replace("READ", read))
        };
        let (element, payload) = (denied("v^[k]"), denied("v^[k].Some.value"));
        programs.extend([
            (
                name,
                selected("u64", "  requires v^.len == 1_u64;\n", &element),
                None,
            ),
            (
                name,
                selected("u64", "  requires v^.len == 0_u64;\n", &element),
                REFUSED,
            ),
            (
                name,
                selected(
                    "Option<u64>",
                    "  requires v^.len == 1_u64;\n  requires v^[0_u64] is Some;\n",
                    &payload,
                ),
                None,
            ),
            (
                name,
                selected(
                    "Option<u64>",
                    "  requires v^.len == 1_u64;\n  requires v^[0_u64] is None;\n",
                    &payload,
                ),
                REFUSED,
            ),
        ]);
    }
    assert_judged(&programs);
}

/// [REL-3, REL-5] A range variable is an integer with no integer type, so
/// neither it nor an affine expression over it is an operand of a row; an
/// element it selects is, and a const generic times it is no row.
#[test]
fn a_range_variable_is_no_operand_of_a_row() {
    let refused = [
        "k +defined b",
        "v^[k] +defined k",
        "k + 1_u64 *defined b",
        "imin(k, b) <= 4_u64",
        "cvt.wrap::<u64, u8>(k) <= 4_u8",
        "cvt::<u64, u64>(k) <= 4_u64",
        "bor(v^[k] <= b, k %defined b)",
    ];
    let mut programs = refused
        .map(|conclusion| {
            (
                conclusion,
                called(WORDS, "", &each(conclusion)),
                Some("REL-5"),
            )
        })
        .to_vec();
    let selected = each("v^[k] +defined b, imin(v^[k], b) <= 4_u64, v^[k] <= k + b");
    programs.push((
        "an element as an operand",
        called(WORDS, &selected, &selected),
        None,
    ));
    assert_judged(&programs);
}

/// [REL-3, REL-6, INV-2] A clause over a query is judged wherever a relation
/// is written.
#[test]
fn a_domain_query_stands_in_every_place_of_a_clause() {
    let promised = "forall fits(k in 0_u64..v^.len): v^[k] +defined b";
    let small = format!("{}{}", each("v^[k] <= 9_u64"), requires("b <= 9_u64"));
    let ensured = |given: &str| {
        function(
            "probe",
            WORDS,
            "unit pure",
            &format!("{given}  ensures {promised};\n"),
            "  return unit;\n",
        )
    };
    let looped = |test: &str, early: &str| {
        format!(
            "fn probe(v: &[u64], b: u64) -> r: Option<u64> reads(v) contract {{
  ensures when Some(value: all): {promised};
}} {{
  let n = v^.len;
  for (
    i in 0_u64..n,
    invariant forall before(q in 0_u64..i): v^[q] +defined b
  ) {{
    let one = v^[i];
    if {test} {{
    }} else {{
      return {early};
    }}
  }}
  return Some<u64>(value: n);
}}
"
        )
    };
    let own = |value: &str| {
        format!(
            "struct Row {{
  cells: Array<u64, 2>;
  high: u64;
  invariant(row): forall fits(k in 0_u64..2_u64): row.cells[k] +defined row.high;
}}

fn probe(row: &Row) -> r: u64 reads(row) {{
  let one = row^.cells[1_u64];
  let made = one + row^.{value};
  return made;
}}

fn probe_made(high: u64) -> r: Row pure contract {{
  requires high <= 9_u64;
}} {{
  let cells = array_filled::<u64, 2>(value: {});
  return Row(cells: cells, high: high);
}}
",
            if value == "high" { "4_u64" } else { "9_u64" }
        )
    };
    let unmade = own("high")
        .replace("value: 4_u64", "value: high")
        .replace("requires high <= 9_u64", "requires 9_u64 <= high");
    assert_judged(&[
        ("a postcondition", ensured(&small), None),
        (
            "a postcondition with no bound",
            ensured(&each("v^[k] <= 9_u64")),
            REFUSED,
        ),
        (
            "a loop and a routed postcondition",
            looped("one +defined b", "None<u64>()"),
            None,
        ),
        (
            "a loop that tests another query",
            looped("one *defined b", "None<u64>()"),
            REFUSED,
        ),
        ("a type invariant", own("high"), None),
    ]);
    // The loop keeps its invariant, and leaves at an element that need not
    // fit by the exit the postcondition is of.
    let (verdict, made) = decisions(|| {
        judge(&format!(
            "{}{MAIN}",
            looped("one +defined b", "Some<u64>(value: n)")
        ))
    });
    let text = verdict
        .expect_err("an exit before the last element")
        .to_string();
    assert!(
        text.contains("error[REL-6]") && text.contains("place: Postcondition"),
        "{text}"
    );
    assert!(
        text.contains("\"ensures when Some(value: all): forall fits"),
        "{text}"
    );
    assert!(
        made.contains(&("probe".to_owned(), Decision::Decided { accepted: false })),
        "{text}\n{made:?}"
    );
    // `probe` alone is decided and accepted here.
    let (verdict, _) = decisions(|| judge(&format!("{unmade}{MAIN}")));
    let failure = verdict.expect_err("the row's cells and its bound need not fit");
    assert_eq!(failure.rule_id(), REFUSED, "{failure}");
}

/// [STATE-3, DER-1] Two results of one row are one value only where their
/// operands are one value without a proof. At the next header the variable
/// may be the loop's own, which is only proved equal to the index the body
/// read, so a loop establishes a comparison of the elements, whose reads the
/// theory step joins, and no relation over a row of them.
#[test]
fn a_loop_establishes_a_comparison_and_no_row_of_an_element() {
    let looped = |ty: &str, conclusion: &str, step: &str, test: &str| {
        format!(
            "fn probe(v: &[{ty}], high: u64) -> r: unit reads(v) {{
  let n = v^.len;
  for (
    i in 0_u64..n,
    invariant forall low(k in 0_u64..i): {conclusion}
  ) {{
    let one = v^[i];
{step}    if {test} {{
    }} else {{
      return unit;
    }}
  }}
  return unit;
}}
"
        )
    };
    assert_judged(&[
        (
            "a comparison",
            looped("u64", "v^[k] <= 4_u64", "", "one <= 4_u64"),
            None,
        ),
        (
            "a row",
            looped(
                "u64",
                "imin(v^[k], high) <= 4_u64",
                "    let made = imin(one, high);\n",
                "made <= 4_u64",
            ),
            REFUSED,
        ),
        (
            "a float row",
            looped(
                "f64",
                "fge(v^[k], 0.0_f64) is True",
                "",
                "fge(one, 0.0_f64)",
            ),
            REFUSED,
        ),
    ]);
}

/// [MSR-3, REL-1] A conjunction over a query gives a rule for each member,
/// and an `unchanged` atom after it keeps its own instances.
#[test]
fn an_unchanged_atom_follows_a_conjunction_of_a_query() {
    let program = |at: &str| {
        format!(
            "struct Cell {{
  first: u64;
  second: u64;
}}

fn keep(v: &[u64], w: &[Cell]) -> r: unit writes(w) contract {{
  requires forall low(k in 0_u64..v^.len): v^[k] <= 4_u64;
  requires v^.len == 2_u64;
  requires w^.len == 3_u64;
  ensures forall each(k in 0_u64..2_u64): band(v^[k] +defined 1_u64, v^[k] <= 4_u64), w^[k] unchanged;
}} {{
  set w^[2_u64].first = 9_u64;
  return unit;
}}

fn at_most(n: u64) -> r: unit pure contract {{
  requires n <= 4_u64;
}} {{
  return unit;
}}

fn probe(v: &[u64], w: &[Cell]) -> r: unit writes(w) contract {{
  requires forall low(k in 0_u64..v^.len): v^[k] <= 4_u64;
  requires v^.len == 2_u64;
  requires w^.len == 3_u64;
  requires w^[{at}].first <= 4_u64;
}} {{
  keep(v: v, w: w);
  let one = w^[{at}].first;
  at_most(n: one);
  return unit;
}}
"
        )
    };
    assert_judged(&[
        ("an element the clause keeps", program("1_u64"), None),
        ("an element past its range", program("2_u64"), REFUSED),
    ]);
}

/// [REL-1, DER-1] The connectives as a guard, a conclusion, a fact and a
/// goal, nested and negated.
#[test]
fn combinations_are_judged_as_plain_relations_are() {
    let program = |given: &str, owed: &str| called(WORDS, given, owed);
    let guarded =
        |guard: &str, conclusion: &str| requires(&format!("{EACH} when {guard}: {conclusion}"));
    let either = each("bor(v^[k] <= 4_u64, v^[k] == b)");
    let odd = each("bxor(v^[k] <= 4_u64, b <= 4_u64)");
    assert_judged(&[
        (
            "a member fails",
            program(
                &format!("{either}{}", requires("4_u64 < b")),
                &each("bor(v^[k] <= 4_u64, 4_u64 < v^[k])"),
            ),
            None,
        ),
        (
            "a weaker disjunction",
            program(&either, &each("bor(v^[k] == b, v^[k] <= 9_u64)")),
            None,
        ),
        (
            "a stronger disjunction",
            program(&either, &each("bor(v^[k] == b, v^[k] <= 3_u64)")),
            REFUSED,
        ),
        (
            "a guard one of whose members holds",
            program(
                &guarded("bor(v^[k] <= 4_u64, 4_u64 < v^[k])", "v^[k] <= b"),
                &each("v^[k] <= b"),
            ),
            None,
        ),
        (
            "a guard that need not hold",
            program(
                &guarded("bor(v^[k] <= 4_u64, 6_u64 < v^[k])", "v^[k] <= b"),
                &each("v^[k] <= b"),
            ),
            REFUSED,
        ),
        (
            "an exclusive or",
            program(
                &format!("{odd}{}", requires("b <= 4_u64")),
                &each("4_u64 < v^[k]"),
            ),
            None,
        ),
        (
            "an exclusive or, the other way",
            program(
                &format!("{odd}{}", requires("b <= 4_u64")),
                &each("v^[k] <= 4_u64"),
            ),
            REFUSED,
        ),
        (
            "an exclusive or, its sides exchanged",
            program(&odd, &each("bxor(b <= 4_u64, v^[k] <= 4_u64)")),
            None,
        ),
        (
            "a negated disjunction",
            program(
                &each("bnot(bor(v^[k] <= 4_u64, v^[k] == b))"),
                &each("band(4_u64 < v^[k], v^[k] != b)"),
            ),
            None,
        ),
        (
            "a negated conjunction",
            program(
                &each("bnot(band(v^[k] <= 4_u64, v^[k] == b))"),
                &each("4_u64 < v^[k]"),
            ),
            REFUSED,
        ),
    ]);
}

/// [PRF-1] A certificate's steps are compared as written: two facts that a
/// division by a common factor makes one are two steps, and one stated twice
/// is a repetition.
#[test]
fn two_steps_over_a_row_repeat_only_as_written() {
    let program = |second: &str| {
        format!(
            "fn probe(v: &[u64], h: u64, x: u64, y: u64) -> r: unit pure contract {{
  requires forall twice(k in 0_u64..v^.len): 2_u64 * imin(v^[k], h) <= x;
  requires forall once(k in 0_u64..v^.len): 2_u64 * imin(v^[k], h) <= y;
  requires 1_u64 <= v^.len;
  requires x <= 100_u64;
  requires y <= 100_u64;
}} {{
  invariant both: 4_u64 * imin(v^[0_u64], h) <= x + y {{
    use twice(0_u64);
    use {second}(0_u64);
  }}
  return unit;
}}
"
        )
    };
    let scaled = |second: &str| {
        format!(
            "fn probe(v: &[u64], h: u64, w: u64) -> r: unit pure contract {{
  requires forall twice(k in 0_u64..v^.len): 2_u64 * imin(v^[k], h) <= 8_u64;
  requires forall once(k in 0_u64..v^.len): imin(v^[k], h) <= 4_u64;
  requires forall again(k in 0_u64..v^.len): 2_u64 * imin(v^[k], h) <= 8_u64;
  requires 1_u64 <= v^.len;
}} {{
  invariant both: 3_u64 * imin(v^[0_u64], h) <= 12_u64 {{
    use twice(0_u64);
    use {second}(0_u64);
  }}
  return unit;
}}
"
        )
    };
    assert_judged(&[
        ("two facts", program("once"), None),
        ("one fact twice", program("twice"), Some("PRF-1")),
        ("one bound scaled", scaled("once"), None),
        ("one bound by two names", scaled("again"), Some("PRF-1")),
    ]);
}

/// [PAR-3] An instance of a disjunction in a separation certificate names
/// each value in its own iteration: of two rows that scatter to one place,
/// each says which iteration it is of.
#[test]
fn a_disjunction_separates_two_iterations() {
    let program = |other: &str| {
        format!(
            "fn probe(order: &[u64], pos: &[u64], out: &[u64]) -> r: unit reads(order), writes(out) contract {{
  requires order^.len <= 100_u64;
  requires pos^.len == out^.len;
  requires forall inv(k in 0_u64..order^.len) when order^[k] < out^.len: bor(pos^[order^[k]] == k, pos^[order^[k]] == {other});
}} {{
  let count = order^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {{
    }}
  ) {{
    let e = order^[k];
    if e < out^.len {{
      set out^[e] = k;
    }}
  }}
  return unit;
}}
"
        )
    };
    assert_judged(&[
        (
            "a place that names its iteration",
            program("k + 100_u64"),
            None,
        ),
        (
            "a place the next iteration shares",
            program("k + 1_u64"),
            Some("PAR-3"),
        ),
    ]);
}

/// A function's head and a clause over it with so many relations.
type Shape<'a> = dyn Fn(usize) -> (String, String) + 'a;

/// [DER-1] Each further combination or query of a clause adds a constant
/// number of steps to judging a call that holds the clause and owes it.
#[test]
fn each_relation_of_a_clause_adds_a_constant_step() {
    let work = |head: &str, clause: &str| {
        let source = format!(
            "{}{MAIN}",
            called(head, &requires(clause), &requires(clause))
        );
        let counting = Counting::start();
        let verdict = judge(&source);
        assert!(verdict.is_ok(), "{verdict:?}\n{source}");
        counting.of(Tally::Term)
    };
    let either = |number: usize| format!("bor(v^[k] == b, v^[k] <= {number}_u64)");
    let listed = |count: usize, part: &dyn Fn(usize) -> String| {
        (1..=count).map(part).collect::<Vec<_>>().join(", ")
    };
    let nested = |count: usize, rows: [&str; 2], part: &dyn Fn(usize) -> String| {
        (2..=count).fold(part(1), |inner, number| {
            format!("{}({}, {inner})", rows[number % 2], part(number))
        })
    };
    let least = |number: usize| format!("v^[k] <= {number}_u64");
    let shapes: [(&str, &Shape); 6] = [
        ("conclusions", &|count| {
            (
                WORDS.to_owned(),
                format!("{EACH}: {}", listed(count, &either)),
            )
        }),
        ("guards", &|count| {
            (
                WORDS.to_owned(),
                format!(
                    "{EACH} when {}: v^[k] <= b",
                    nested(count, ["band", "band"], &either)
                ),
            )
        }),
        ("members", &|count| {
            (
                WORDS.to_owned(),
                format!("{EACH}: {}", nested(count, ["bor", "bor"], &least)),
            )
        }),
        ("nesting", &|count| {
            (
                WORDS.to_owned(),
                format!("{EACH}: {}", nested(count, ["bor", "band"], &least)),
            )
        }),
        ("queries of constants", &|count| {
            (
                WORDS.to_owned(),
                format!(
                    "{EACH}: {}",
                    listed(count, &|number| format!("v^[k] +defined {number}_u64"))
                ),
            )
        }),
        ("queries of values", &|count| {
            let head = format!(
                "v: &[u64], {}",
                listed(count, &|number| format!("b{number}: u64"))
            );
            (
                head,
                format!(
                    "{EACH}: {}",
                    listed(count, &|number| format!("v^[k] +defined b{number}"))
                ),
            )
        }),
    ];
    for (name, shape) in shapes {
        let counts = [4, 8, 16].map(|count| {
            let (head, clause) = shape(count);
            work(&head, &clause)
        });
        let [first, second] = [
            counts[1].saturating_sub(counts[0]),
            counts[2].saturating_sub(counts[1]),
        ];
        // Twice as many more take at most twice the steps, or a tenth beyond.
        assert!(
            counts[0] > 0 && 10 * second <= 21 * first,
            "{name}: {counts:?}"
        );
    }
}
