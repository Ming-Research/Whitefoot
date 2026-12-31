//! Corners of a relation that is not formed: the entry former around a read without `^`, a form
//! over the count of nodes beside others, the root of an invariant's read that no lookup finds, and
//! a value of a certificate step. Each verdict and place is the specification's text; a repair is
//! carried out as it is written, for [DIAG-5] offers only a change that works where it stands.

use super::{MAIN, judge};

/// The text of `source`'s rejection under the specification, or why it has none, on a stack as
/// large as the compiler's own workers have.
fn text(source: &str) -> String {
    let judged = || match judge(source) {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => format!("{failure}\n"),
    };
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(crate::WORKER_STACK_BYTES)
            .spawn_scoped(scope, judged)
            .expect("the checker's thread starts")
            .join()
            .expect("the check ends")
    })
}

/// The value of the line `field` of a rejection's text.
fn field<'text>(text: &'text str, field: &str) -> Option<&'text str> {
    text.lines().find_map(|line| {
        line.strip_prefix("  ")?
            .strip_prefix(field)?
            .strip_prefix(": ")
    })
}

/// Each stretch of `fix` between backticks, its index `[i]` made one the
/// requirements of [`entry_source`] admit.
fn alternatives(fix: &str) -> Vec<String> {
    fix.split('`')
        .skip(1)
        .step_by(2)
        .map(|read| read.replace("[i]", "[0_u64]"))
        .collect()
}

/// A function that writes what its one reference names, whose postcondition
/// compares with `read`. The range is empty, so the conclusion is never owed.
fn entry_source(parameter: &str, row: &str, target: &str, read: &str) -> String {
    let need = if parameter.starts_with("xs") {
        "  requires 4_u64 <= xs^.len;\n"
    } else {
        ""
    };
    format!(
        "struct Pair {{\n  low: u64;\n}}\n\nfn probe({parameter}, m: u64) -> r: unit writes({row}) contract {{\n{need}  ensures forall low(j in 0_u64..0_u64): iand(m, 3_u64) <= {read};\n}} {{\n  set {target} = m;\n  return unit;\n}}\n{MAIN}"
    )
}

/// [MSR-3, TYPE-7, DIAG-5] a read inside the entry former that lacks its `^`,
/// or reads a run whole, is [TYPE-7]'s, and what its repair writes in the
/// read's place is accepted there.
#[test]
fn a_read_at_entry_without_its_referent_step_has_a_repair_that_works() {
    let xs = ("xs: &[u64]", "xs", "xs^[0_u64]");
    let pair = ("p: &Pair", "p.low", "p^.low");
    let mut wrong = Vec::new();
    for ((parameter, row, target), read, right) in [
        (("n: &u64", "n", "n^"), "entry(n)", "entry(n^)"),
        (xs, "entry(xs.len)", "entry(xs^.len)"),
        (xs, "entry(xs).len", "entry(xs)^.len"),
        (xs, "entry(xs)", "entry(xs)^.len"),
        (xs, "entry(xs^)", "entry(xs^)[0_u64]"),
        (xs, "entry(xs)^", "entry(xs)^[0_u64]"),
        (pair, "entry(p.low)", "entry(p^.low)"),
        (pair, "entry(p).low", "entry(p)^.low"),
    ] {
        // The read the specification means is accepted, so the program around it is no reason of
        // its own.
        let control = text(&entry_source(parameter, row, target, right));
        if control != "accepted" {
            wrong.push(format!("{right}, the control: {control}"));
        }
        let found = text(&entry_source(parameter, row, target, read));
        let fix = field(&found, "mechanical_fix").unwrap_or_default();
        if !found.contains("[TYPE-7]") || alternatives(fix).is_empty() {
            wrong.push(format!("{read}: {found}"));
        }
        for written in alternatives(fix) {
            let applied = text(&entry_source(parameter, row, target, &written));
            if applied != "accepted" {
                wrong.push(format!("{read}, repaired as `{written}`: {applied}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [TYPE-7, DIAG-5] the same of a run read whole at entry in a comparison.
#[test]
fn a_run_read_whole_at_entry_is_rejected_at_the_run() {
    let mut wrong = Vec::new();
    for read in ["entry(xs^)", "entry(xs)^"] {
        let source = format!(
            "fn probe(xs: &[u64], m: u64) -> r: unit writes(xs) contract {{\n  requires 4_u64 <= xs^.len;\n  ensures m <= {read};\n}} {{\n  set xs^[0_u64] = m;\n  return unit;\n}}\n{MAIN}"
        );
        let found = text(&source);
        if !found.contains("[TYPE-7]")
            || !found.contains("RangeReferentUse")
            || field(&found, "mechanical_fix").is_none()
        {
            wrong.push(format!("{read}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [MSR-3, TYPE-7] a comparison, and a definition a postcondition reads, name the read's place and where its `^` goes.
#[test]
fn a_read_at_entry_names_where_its_referent_step_goes() {
    let probe = |clauses: &str| {
        format!(
            "fn probe(xs: &[u64], m: u64) -> r: unit writes(xs) contract {{\n{clauses}}} {{\n  set xs^[0_u64] = m;\n  return unit;\n}}\n{MAIN}"
        )
    };
    let need = "  requires 4_u64 <= xs^.len;\n";
    let compared = |read: &str| probe(&format!("{need}  ensures {read} == {read};\n"));
    let defined = |read: &str| {
        probe(&format!(
            "  define old = iand({read}, 3_u64);\n{need}  ensures old <= old;\n"
        ))
    };
    let mut wrong = Vec::new();
    for (name, source, right) in [
        (
            "compared",
            compared("entry(xs.len)"),
            compared("entry(xs^.len)"),
        ),
        (
            "defined",
            defined("entry(xs.len)"),
            defined("entry(xs^.len)"),
        ),
    ] {
        let found = text(&source);
        if !found.contains("[TYPE-7]")
            || field(&found, "mechanical_fix") != Some("write `entry(xs^.len)`")
        {
            wrong.push(format!("{name}: {found}"));
        }
        let applied = text(&right);
        if applied != "accepted" {
            wrong.push(format!("{name}, repaired: {applied}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [MSR-3] the steps inside the entry former apply before those after it, so
/// `entry(xs^)[j]`, `entry(xs)^[j]` and `entry(xs^[j])` are one read: a
/// postcondition over them has one verdict, whether the body keeps the
/// element, writes it, or a caller takes the fact.
#[test]
fn the_spellings_of_a_read_at_entry_have_one_verdict() {
    let body = "  requires 4_u64 <= xs^.len;\n";
    let probe = |ensures: &str| {
        format!(
            "fn probe(xs: &[u64], m: u64) -> r: unit writes(xs) contract {{\n{body}  ensures {ensures};\n}} {{\n  set xs^[0_u64] = m;\n  return unit;\n}}\n"
        )
    };
    let called = |ensures: &str, kept: &str| {
        format!(
            "{}\nfn caller(xs: &[u64]) -> r: unit writes(xs) contract {{\n{body}  ensures {kept};\n}} {{\n  probe(xs: xs, m: 7_u64);\n  return unit;\n}}\n",
            probe(ensures)
        )
    };
    let mut wrong = Vec::new();
    for (name, expected) in [
        ("a kept element", true),
        ("a written element", false),
        ("a kept range", true),
        ("a range over a written element", false),
        ("a caller of a kept range", true),
        ("a caller that asks for a written element", false),
    ] {
        for (before, after) in [
            ("entry(xs)^[", "]"),
            ("entry(xs^[", "])"),
            ("entry(xs^)[", "]"),
        ] {
            let at = |index: &str| format!("{before}{index}{after}");
            let range =
                |start: &str| format!("forall same(j in {start}..xs^.len): xs^[j] == {}", at("j"));
            let one = |index: &str| format!("xs^[{index}] == {}", at(index));
            let source = match name {
                "a kept element" => probe(&one("1_u64")),
                "a written element" => probe(&one("0_u64")),
                "a kept range" => probe(&range("1_u64")),
                "a range over a written element" => probe(&range("0_u64")),
                "a caller of a kept range" => called(&range("1_u64"), &one("2_u64")),
                _ => called(&range("1_u64"), &one("0_u64")),
            };
            let verdict = judge(&format!("{source}{MAIN}"));
            // What the body or the caller cannot prove is refused as a
            // postcondition, not as a read that does not form.
            let right = match &verdict {
                Ok(()) => expected,
                Err(failure) => !expected && matches!(failure.rule_id(), Some("REL-6" | "PRF-2")),
            };
            if !right {
                let found =
                    verdict.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned());
                wrong.push(format!("{name}, {}: {found}\n", at("j")));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [MSR-3, REL-5] the entry former reads a reference
/// parameter the row writes. Steps inside it make neither a parameter passed
/// by value nor an unwritten one such a parameter, and none stops the
/// compiler.
#[test]
fn an_entry_former_with_steps_reads_a_written_reference_alone() {
    let source = |parameter: &str, clause: &str| {
        format!(
            "struct Pair {{\n  low: u64;\n}}\n\nfn probe({parameter}) -> r: unit pure contract {{\n{clause}}} {{\n  return unit;\n}}\n{MAIN}"
        )
    };
    let mut wrong = Vec::new();
    for (parameter, read) in [
        ("p: Pair", "entry(p.low)"),
        ("p: &Pair", "entry(p^.low)"),
        ("p: &[u64]", "entry(p^).len"),
    ] {
        for clause in [
            format!("  ensures {read} == {read};\n"),
            format!("  define old = iand({read}, 3_u64);\n  ensures old <= old;\n"),
        ] {
            let found = judge(&source(parameter, &clause));
            if !found
                .as_ref()
                .is_err_and(|failure| failure.rule_id().is_some())
            {
                let found =
                    found.map_or_else(|failure| failure.to_string(), |()| "accepted".to_owned());
                wrong.push(format!("{parameter}, {clause}{found}\n"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const PRODUCT: &str = "write the sum as one product by a constant";
const PARAMETER: &str = "take it as a parameter of its own";
const TRUTH: &str = "take it as a `Bool` parameter";

fn sum(name: &str, terms: usize) -> String {
    vec![name; terms].join(" + ")
}

fn contract(clauses: &str) -> String {
    format!(
        "fn probe(i: u64, j: u64, xs: &[u64]) -> r: unit pure contract {{\n{clauses}}} {{\n  return unit;\n}}\n{MAIN}"
    )
}

fn body(statements: &str) -> String {
    format!(
        "fn probe(i: u64, j: u64, xs: &[u64]) -> r: unit pure contract {{\n  requires i <= 9_u64;\n  requires j <= 9_u64;\n}} {{\n{statements}  return unit;\n}}\n{MAIN}"
    )
}

/// A form over the count: what it is, its source and place, what its repair
/// says, `None` where it has none, and what it does not say.
type Oversized = (
    &'static str,
    String,
    &'static str,
    Option<&'static [&'static str]>,
    &'static [&'static str],
);

/// [REL-2, REL-5, DIAG-5] what of a relation is over 4096 nodes, not what
/// stands beside it, chooses the repair: a conjunct that is over the count by
/// itself is named in place of the conjunction, at any depth, and the place
/// decides whether a parameter can carry the value.
#[test]
fn the_part_over_the_limit_chooses_the_repair() {
    let big = format!("{} <= {}", sum("i", 1100), sum("j", 1100));
    let near = |name: &str| format!("{} <= 9216_u64", sum(name, 1024));
    let either = format!("bor({}, {})", near("i"), near("j"));
    let both = format!("band({}, {})", near("i"), near("j"));
    let rows: [Oversized; 14] = [
        (
            "a sum in a definition",
            contract(&format!(
                "  define big = iand(i, 3_u64) + {};\n  requires big <= big;\n",
                sum("i", 2100)
            )),
            "Requirement",
            Some(&[PRODUCT, PARAMETER]),
            &[],
        ),
        (
            "the same sum in the clause",
            contract(&format!(
                "  requires iand(i, 3_u64) + {} <= i;\n",
                sum("i", 2100)
            )),
            "Requirement",
            Some(&[PRODUCT, PARAMETER]),
            &[],
        ),
        (
            "a value beside a small conjunct",
            contract(&format!("  requires band(i <= 9_u64, {big});\n")),
            "Requirement",
            Some(&[PRODUCT, PARAMETER]),
            &["each conjunct"],
        ),
        (
            "a value two conjunctions down",
            contract(&format!(
                "  requires band(band(j <= 9_u64, {big}), i <= 9_u64);\n"
            )),
            "Requirement",
            Some(&[PRODUCT, PARAMETER]),
            &["each conjunct"],
        ),
        (
            "a disjunction beside a small conjunct",
            contract(&format!("  requires band(i <= 9_u64, {either});\n")),
            "Requirement",
            Some(&[TRUTH]),
            &["each conjunct"],
        ),
        (
            "a disjunction of a guard",
            contract(&format!(
                "  requires forall low(k in 0_u64..xs^.len) when band(i <= 9_u64, {either}): xs^[k] <= 9_u64;\n"
            )),
            "Requirement",
            Some(&[TRUTH]),
            &["each conjunct"],
        ),
        (
            "a value of a conclusion",
            contract(&format!(
                "  requires forall low(k in 0_u64..xs^.len): band(xs^[k] <= 9_u64, {big});\n"
            )),
            "Requirement",
            Some(&[PRODUCT]),
            &["each conjunct"],
        ),
        (
            "a conjunction a postcondition states",
            contract(&format!("  ensures {both};\n")),
            "Postcondition",
            Some(&["write each conjunct as a clause of its own"]),
            &[],
        ),
        (
            "a conjunction of a loop header",
            body(&format!(
                "  for (\n    k in 0_u64..4_u64,\n    invariant low: {both}\n  ) {{\n  }}\n"
            )),
            "LoopHeaderInvariant",
            Some(&["write each conjunct as an invariant of its own"]),
            &[],
        ),
        (
            "a value of a loop header",
            body(&format!(
                "  for (\n    k in 0_u64..4_u64,\n    invariant low: {big}\n  ) {{\n  }}\n"
            )),
            "LoopHeaderInvariant",
            Some(&[PRODUCT]),
            &["parameter"],
        ),
        (
            "a disjunction of a loop header",
            body(&format!(
                "  for (\n    k in 0_u64..4_u64,\n    invariant low: {either}\n  ) {{\n  }}\n"
            )),
            "LoopHeaderInvariant",
            None,
            &[],
        ),
        (
            "a disjunction beside a small conjunct of an invariant",
            body(&format!("  invariant low: band(i <= 9_u64, {either});\n")),
            "LocalInvariant",
            None,
            &[],
        ),
        (
            "a negated conjunction",
            contract(&format!("  requires bnot({both});\n")),
            "Requirement",
            Some(&[TRUTH]),
            &["each conjunct"],
        ),
        (
            "a value of a type invariant",
            format!(
                "struct Span {{\n  low: u64;\n  high: u64;\n  invariant small(span): {} <= span.high;\n}}\n{MAIN}",
                sum("span.low", 1500)
            ),
            "TypeInvariant",
            Some(&[PRODUCT]),
            &["parameter"],
        ),
    ];
    let mut wrong = Vec::new();
    for (name, source, place, needs, never) in rows {
        let found = text(&source);
        let fix = field(&found, "mechanical_fix");
        let right = found.contains("[REL-5]")
            && field(&found, "place") == Some(place)
            && field(&found, "condition") == Some("1")
            && field(&found, "reason") == Some("TooManyNodes")
            && match (fix, needs) {
                (None, None) => true,
                (Some(fix), Some(needs)) => {
                    needs.iter().all(|need| fix.contains(need))
                        && !never.iter().any(|not| fix.contains(not))
                }
                _ => false,
            };
        if !right {
            let short: Vec<_> = found
                .lines()
                .map(|line| line.chars().take(300).collect::<String>())
                .collect();
            wrong.push(format!("{name}: {}", short.join("\n")));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-5] condition 1: the lookup of the root name of an invariant's read is
/// that rule's own, at the invariant's place, wherever in the relation the
/// read stands.
#[test]
fn the_root_of_an_invariants_read_is_looked_up_for_its_relation() {
    let header = |invariant: &str| {
        body(&format!(
            "  for (\n    k in 0_u64..4_u64,\n    invariant {invariant}\n  ) {{\n  }}\n"
        ))
    };
    let local = |relation: &str| body(&format!("  invariant low: {relation};\n"));
    let carried = |relation: &str| {
        format!(
            "struct Span {{\n  low: u64;\n  high: u64;\n  invariant small(span): {relation};\n}}\n{MAIN}"
        )
    };
    let mut wrong = Vec::new();
    for (name, source, place) in [
        ("a side", local("missing <= 9_u64"), "LocalInvariant"),
        ("a term", local("i + missing <= 9_u64"), "LocalInvariant"),
        (
            "a truth row's operand",
            local("band(i <= 9_u64, missing <= 9_u64)"),
            "LocalInvariant",
        ),
        (
            "an operand",
            local("iand(missing, 3_u64) <= 9_u64"),
            "LocalInvariant",
        ),
        (
            "a header's side",
            header("low: missing <= 9_u64"),
            "LoopHeaderInvariant",
        ),
        (
            "a header's operand",
            header("low: iand(missing, 3_u64) <= 9_u64"),
            "LoopHeaderInvariant",
        ),
        (
            "a header's range end",
            header("forall low(q in 0_u64..missing): i <= 9_u64"),
            "LoopHeaderInvariant",
        ),
        (
            "a subscript",
            local("xs^[missing] <= 9_u64"),
            "LocalInvariant",
        ),
        (
            "a type invariant's side",
            carried("missing <= span.high"),
            "TypeInvariant",
        ),
        (
            "a type invariant's operand",
            carried("iand(missing, 3_u64) <= span.high"),
            "TypeInvariant",
        ),
        (
            "a header's conclusion",
            header("forall low(q in 0_u64..4_u64): missing <= 9_u64"),
            "LoopHeaderInvariant",
        ),
    ] {
        let found = text(&source);
        if !found.contains("[REL-5]")
            || field(&found, "place") != Some(place)
            || field(&found, "condition") != Some("1")
        {
            wrong.push(format!("{name}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PRF-1] a certificate names each step's formation as its own failure, and
/// a run a step or a header reads whole is given no alias or borrow, which
/// neither can write [REL-1].
#[test]
fn a_certificate_step_that_does_not_form_is_the_certificates() {
    let step = |step: &str| {
        format!(
            "fn same(x: u64) -> r: u64 pure {{\n  return x;\n}}\n\nfn probe(i: u64, j: u64, xs: &[u64]) -> r: unit pure contract {{\n  requires i <= j;\n}} {{\n  invariant low: i <= j {{\n    use ({step});\n  }}\n  return unit;\n}}\n{MAIN}"
        )
    };
    let mut wrong = Vec::new();
    for (name, source, rule) in [
        ("a call of a function", step("same(x: i) <= j"), "PRF-1"),
        ("a missing root", step("missing <= j"), "PRF-1"),
        (
            "a missing root of an operand",
            step("iand(missing, 3_u64) <= j"),
            "PRF-1",
        ),
    ] {
        let found = text(&source);
        if !found.contains(&format!("[{rule}]")) {
            wrong.push(format!("{name}: {found}"));
        }
    }
    let header = body("  for (\n    k in 0_u64..4_u64,\n    invariant low: i <= xs^\n  ) {\n  }\n");
    for (name, source) in [("a step", step("i <= xs^")), ("a header", header)] {
        let found = text(&source);
        if !found.contains("[TYPE-7]")
            || !found.contains("such as `xs^[i]`, or its length `xs^.len`")
        {
            wrong.push(format!("{name}, a run: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-3, PRF-1, TYPE-7] a step of an `apart` clause is a certificate's step
/// as one after a local invariant is: one that does not form is rejected as
/// that step is, and does not stop the compiler as unsupported.
#[test]
fn a_step_of_an_apart_clause_that_does_not_form_is_rejected() {
    let apart = |steps: &str| {
        format!(
            "fn same(x: u64) -> r: u64 pure {{\n  return x;\n}}\n\nfn probe(xs: &[u64], j: u64, n: &u64) -> r: unit writes(xs) {{\n  for (\n    k in 0_u64..xs^.len,\n    apart(a, b) {{{steps}}}\n  ) {{\n    set xs^[k] = j;\n  }}\n  return unit;\n}}\n{MAIN}"
        )
    };
    let step = |step: &str| apart(&format!("\n      use ({step});\n    "));
    let mut wrong = Vec::new();
    // Without the step the loop's certificate holds, so the step alone decides.
    let bare = text(&apart("\n    "));
    if bare != "accepted" {
        wrong.push(format!("no step: {bare}"));
    }
    for (name, relation, rule) in [
        ("a missing root", "missing <= j", "PRF-1"),
        (
            "a missing root of an operand",
            "iand(missing, 3_u64) <= j",
            "PRF-1",
        ),
        ("a call of a function", "same(x: j) <= j", "PRF-1"),
    ] {
        let found = text(&step(relation));
        if !found.contains(&format!("[{rule}]")) {
            wrong.push(format!("{name}: {found}"));
        }
    }
    for (name, relation, repair) in [
        (
            "a run",
            "j <= xs^",
            "such as `xs^[i]`, or its length `xs^.len`",
        ),
        (
            "a reference to a run",
            "j <= xs",
            "such as `xs^[i]`, or its length `xs^.len`",
        ),
        ("a reference", "j <= n", "write `n^`"),
    ] {
        let found = text(&step(relation));
        if !found.contains("[TYPE-7]") || !found.contains(repair) {
            wrong.push(format!("{name}: {found}"));
        }
    }
    // What the repairs name, written in the step, is formed there.
    for relation in ["j <= xs^.len", "j <= n^"] {
        let found = text(&step(relation));
        if found.contains("[TYPE-7]") || found.contains("unsupported") {
            wrong.push(format!("{relation}: {found}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PRF-1, PRF-2, TYPE-7] a value written after the name of a step's range
/// fact is read as a side of a comparison is, in a local invariant and in an
/// `apart` clause.
#[test]
fn a_named_steps_value_that_reads_a_reference_whole_has_the_relations_repair() {
    let program = |bound: &str, body: &str| {
        format!(
            "const table: Array<u64, 4> =[9_u64, 5_u64, 2_u64, 7_u64];\n\nfn probe(rows: &Array<u64, 4>, i: u64, xs: &[u64], n: &u64) -> r: unit pure contract {{\n  requires forall low(j in 0_u64..4_u64): rows^[j] <= {bound};\n  requires i < 4_u64;\n  requires n^ < 4_u64;\n}} {{\n{body}  return unit;\n}}\n{MAIN}"
        )
    };
    let local = |value: &str| {
        format!("  invariant small: rows^[i] <= 9_u64 {{\n    use low({value});\n  }}\n")
    };
    let apart = |value: &str| {
        format!(
            "  for (\n    k in 0_u64..4_u64,\n    apart(a, b) {{\n      use low({value});\n    }}\n  ) {{\n  }}\n"
        )
    };
    let mut wrong = Vec::new();
    let run = "such as `xs^[i]`, or its length `xs^.len`";
    let table: &[_] = &[("n", "write `n^`"), ("xs^", run), ("xs", run)];
    let ordinary: &[_] = &[("xs^", run)];
    // What a repair names is a value there; the certificate may still be
    // redundant or fall short.
    let formed: &[_] = &["n^", "xs^.len"];
    for (bound, place, body, whole, formed) in [
        (
            "table[j]",
            "local",
            &local as &dyn Fn(&str) -> String,
            table,
            formed,
        ),
        ("table[j]", "apart", &apart, table, formed),
        ("9_u64", "local", &local, ordinary, formed),
        ("9_u64", "apart", &apart, ordinary, &["xs^.len"]),
    ] {
        for (value, repair) in whole {
            let found = text(&program(bound, &body(value)));
            if !found.contains("[TYPE-7]") || !found.contains(repair) {
                wrong.push(format!("{bound}, {place}, {value}: {found}"));
            }
        }
        for value in formed {
            let found = text(&program(bound, &body(value)));
            let judged = found.contains("[PRF-1]") || found.contains("[REL-6]");
            if found != "accepted" && !judged {
                wrong.push(format!("{bound}, {place}, {value}: {found}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [REL-5] conditions 3 and 7: a route's name is fresh among the names its
/// clause can read, which a binding of the body is not [TYPE-6]; and a type's
/// invariant no exit selects is refused at its own place.
#[test]
fn a_route_and_a_carried_postcondition_name_their_place() {
    let route = |define: &str, field: &str, statement: &str| {
        format!(
            "fn probe(a: u64) -> result: Option<u64> pure contract {{\n{define}  ensures when Some(value: {field}): {field} <= {field};\n}} {{\n{statement}  return Some<u64>(value: a);\n}}\n{MAIN}"
        )
    };
    let mut wrong = Vec::new();
    for (name, source, place, condition) in [
        ("a parameter's name", route("", "a", ""), "Postcondition", "3"),
        ("a definition's name", route("  define kept = a;\n", "kept", ""), "Postcondition", "3"),
        (
            "a carried range postcondition",
            include_str!("../../../../tests/conformance/cases/rel5-neg-no-exit-selects-a-carried-range-postcondition.wf").to_owned(),
            "TypeInvariant",
            "7",
        ),
        (
            "a carried postcondition",
            format!("struct Pair {{\n  first: u64;\n  second: u64;\n  invariant ordered(pair): pair.first <= pair.second;\n}}\n\nfn spin() -> result: Pair pure {{\n  loop {{\n  }}\n}}\n{MAIN}"),
            "TypeInvariant",
            "7",
        ),
    ] {
        let found = text(&source);
        if !found.contains("[REL-5]") || field(&found, "place") != Some(place) || field(&found, "condition") != Some(condition) {
            wrong.push(format!("{name}: {found}"));
        }
    }
    let local = text(&route("", "kept", "  let kept = a;\n"));
    if local != "accepted" {
        wrong.push(format!("a binding of the body: {local}"));
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
