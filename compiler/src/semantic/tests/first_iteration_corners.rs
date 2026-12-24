//! Further ways a counted loop's body could rest on its first iteration
//! [ENT-5, PAR-2, RANGE-5]. The verdicts are the specification's: in the body
//! the binder is any value of its range, only the header batch and S11's two
//! bounds are known of it, and no overlap or certificate uses a fact that
//! holds because the iterations before it completed.

use crate::{SemanticOutcome, SemanticRule};

use super::super::loop_permission::{LoopDenial, LoopVerdict};
use super::with_semantics;

const REST: &str = r#"
fn at_most(at: u64, data: &[u64]) -> result: u64 reads(data) contract {
  requires at < data^.len;
} {
  return data^[at];
}

fn small_below(at: u64, data: &[u64]) -> result: u64 pure contract {
  requires at <= data^.len;
  requires forall small(x in 0_u64..at): data^[x] <= 5_u64;
} {
  return 0_u64;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;

const SPIN: &str = "loop @spin {\n let idle = 0_u64;\n }\n";

/// `body` in the canonical layout: two spaces for each open brace or
/// parenthesis, inside a function.
fn laid_out(body: &str) -> String {
    let mut depth = 1_usize;
    let mut out = String::new();
    for line in body.lines().map(str::trim) {
        let closes = usize::from(line.starts_with(['}', ')']));
        out.push_str(&"  ".repeat(depth - closes));
        out.push_str(line);
        out.push('\n');
        depth += line.matches(['{', '(']).count();
        depth -= line.matches(['}', ')']).count();
    }
    out
}

/// The function `probe` with these `requires` clauses and this body; `SPIN`
/// in the body stands for a loop that never ends.
fn probe(requires: &[&str], body: &str) -> String {
    let contract = if requires.is_empty() {
        String::new()
    } else {
        let clauses = requires
            .iter()
            .map(|relation| format!("  requires {relation};\n"))
            .collect::<String>();
        format!(" contract {{\n{clauses}}}")
    };
    // [EFF-2] the row states exactly what the body reads and writes.
    let reads = body.contains("= data^[") || body.contains("at_most(");
    let row = match (reads, body.contains("set out^[")) {
        (true, true) => "reads(data), writes(out)",
        (true, false) => "reads(data)",
        (false, true) => "writes(out)",
        (false, false) => "pure",
    };
    format!(
        "fn probe(low: u64, count: u64, data: &[u64], out: &[u64]) -> result: u64 {row}{contract} {{\n{}  return 0_u64;\n}}\n{REST}",
        laid_out(&body.replace("SPIN", SPIN))
    )
}

fn verdicts(source: &str) -> Vec<LoopVerdict> {
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(program) => program
            .data
            .permission
            .named("probe")
            .expect("a checked function has permissions")
            .loops
            .iter()
            .map(|judged| judged.verdict.clone())
            .collect(),
        other => panic!("expected acceptance, got {other:?}\n{source}"),
    })
}

/// The programs not rejected by the rule beside them.
fn not_rejected(cases: &[(&str, String, SemanticRule)]) -> Vec<String> {
    cases
        .iter()
        .filter_map(|(name, source, rule)| {
            with_semantics(source.as_bytes(), |outcome| match outcome {
                SemanticOutcome::SourceIssue { issue, .. } if issue.rule() == *rule => None,
                SemanticOutcome::Complete(_) => Some(format!("{name}: accepted")),
                other => Some(format!("{name}: want {rule:?}, got {other:?}\n{source}")),
            })
        })
        .collect()
}

/// [ENT-5] whatever ends the body, and whichever obligation needs the fact.
#[test]
fn no_way_to_end_the_body_makes_its_binder_the_first_value() {
    let one = &["1_u64 <= data^.len"][..];
    let cases = [
        (
            "returns",
            probe(
                one,
                "for (k in 0_u64..count) {\n let v = data^[k];\n return v;\n }\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "breaks",
            probe(
                one,
                "for (k in 0_u64..count) {\n let v = data^[k];\n break;\n }\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "continues the loop outside",
            probe(
                one,
                "for @rows (r in 0_u64..count) {\n for (k in 0_u64..count) {\n let v = data^[k];\n continue @rows;\n }\n }\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "returns in one arm and never ends in the other",
            probe(
                one,
                "for (k in 0_u64..count) {\n let v = data^[k];\n if v < 4_u64 {\n return v;\n } else {\n SPIN }\n }\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "a lower endpoint that is a parameter",
            probe(
                &["low < data^.len"],
                "for (k in low..count) {\n let v = data^[k];\n SPIN }\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "a callee's requirement",
            probe(
                one,
                "for (k in 0_u64..count) {\n let v = at_most(at: k, data: data);\n SPIN }\n",
            ),
            SemanticRule::Fn8,
        ),
        (
            "an exact subtraction",
            probe(
                &[],
                "for (k in 0_u64..count) {\n let v = 5_u64 - k;\n SPIN }\n",
            ),
            SemanticRule::Op2,
        ),
        (
            "a copy of the binder",
            probe(
                one,
                "for (k in 0_u64..count) {\n let at = k;\n let v = data^[at];\n SPIN }\n",
            ),
            SemanticRule::Op4,
        ),
    ];
    let wrong = not_rejected(&cases);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [RANGE-3] the range judgment takes the binder as any value of its range
/// too: at the first value the callee's range would be empty.
#[test]
fn a_range_requirement_does_not_take_the_binder_as_the_first_value() {
    let cases = [(
        "a callee's range requirement",
        probe(
            &["count <= data^.len"],
            "for (k in 0_u64..count) {\n let v = small_below(at: k, data: data);\n SPIN }\n",
        ),
        SemanticRule::Range3,
    )];
    let wrong = not_rejected(&cases);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [ENT-3.S11] what the two bounds of the range prove stays proved and keeps
/// the overlap, also where the range has one value.
#[test]
fn the_two_bounds_of_the_range_still_prove_the_body() {
    let read = "let v = data^[k];\n set out^[k] = v;\n SPIN }\n";
    for (requires, header) in [
        (
            &["1_u64 <= data^.len", "1_u64 <= out^.len"][..],
            "0_u64..1_u64",
        ),
        (
            &["1_u64 <= data^.len", "1_u64 <= out^.len", "count <= 1_u64"][..],
            "0_u64..count",
        ),
        (
            &["count <= data^.len", "count <= out^.len"][..],
            "low..count",
        ),
        (
            &[
                "low < data^.len",
                "low < out^.len",
                "count <= low + 1_u64",
                "low <= 9_u64",
            ][..],
            "low..count",
        ),
    ] {
        let source = probe(requires, &format!("for (k in {header}) {{\n {read}"));
        assert_eq!(
            verdicts(&source),
            [LoopVerdict::PermittedEligible],
            "{source}"
        );
    }
}

/// [ENT-5] only the binder's facts leave: another binding the body writes on
/// a path that reaches no later header keeps its fact, and such a loop never
/// overlaps, because the write outlives the iteration.
#[test]
fn a_fact_of_another_binding_survives_and_gives_no_overlap() {
    let source = probe(
        &["1_u64 <= data^.len"],
        "let at = 0_u64;\n for (k in 0_u64..count) {\n let v = data^[at];\n set at = 9_u64;\n SPIN }\n",
    );
    let judged = verdicts(&source);
    assert!(
        matches!(
            judged.as_slice(),
            [LoopVerdict::Denied(LoopDenial::NotAReduction { .. })]
        ),
        "{judged:?}"
    );
}

/// [PAR-2] a header invariant that says the binder is the first value holds
/// in order alone, so each loop whose body rests on it is refused the
/// overlap, through a nested loop too, and only that loop.
#[test]
fn a_first_value_in_a_header_refuses_only_the_loop_it_belongs_to() {
    let one = &["1_u64 <= data^.len"][..];
    let inner = probe(
        one,
        "for (k in 0_u64..count) {\n for (\n j in 0_u64..count,\n invariant near: j <= 0_u64\n ) {\n let v = data^[j];\n SPIN }\n }\n",
    );
    let judged = verdicts(&inner);
    assert!(
        matches!(
            judged.as_slice(),
            [
                LoopVerdict::PermittedEligible,
                LoopVerdict::Denied(LoopDenial::RestsOnAnotherIteration { .. })
            ]
        ),
        "{judged:?}\n{inner}"
    );
    let outer = probe(
        one,
        "for (\n k in 0_u64..count,\n invariant first: k <= 0_u64\n ) {\n for (j in 0_u64..count) {\n let v = data^[k];\n }\n SPIN }\n",
    );
    let judged = verdicts(&outer);
    assert!(
        matches!(
            judged.as_slice(),
            [
                LoopVerdict::Denied(LoopDenial::RestsOnAnotherIteration { .. }),
                LoopVerdict::PermittedEligible
            ]
        ),
        "{judged:?}\n{outer}"
    );
    let restated = probe(
        one,
        "for (\n k in 0_u64..count,\n invariant first: k <= 0_u64\n ) {\n invariant again: k <= 0_u64;\n let at = k;\n let v = data^[at];\n SPIN }\n",
    );
    let judged = verdicts(&restated);
    assert!(
        matches!(
            judged.as_slice(),
            [LoopVerdict::Denied(
                LoopDenial::RestsOnAnotherIteration { .. }
            )]
        ),
        "{judged:?}\n{restated}"
    );
}

/// [RANGE-5] a certificate holds no header invariant of its loop, so neither
/// a local invariant nor an operand's range that rests on one separates two
/// iterations that both write the first element.
#[test]
fn no_certificate_rests_on_a_first_value_in_its_own_header() {
    let requires = &["1_u64 <= data^.len", "1_u64 <= out^.len"][..];
    let header =
        "for (\n k in 0_u64..count,\n invariant first: k <= 0_u64,\n apart(i, j) {\n }\n ) {\n";
    let cases = [
        (
            "a local invariant",
            probe(
                requires,
                &format!(
                    "{header} invariant again: k <= 0_u64;\n let v = data^[0_u64];\n set out^[0_u64] = v;\n SPIN }}\n"
                ),
            ),
            SemanticRule::Range5,
        ),
        (
            "an operand's range",
            probe(
                requires,
                &format!(
                    "{header} let v = data^[0_u64];\n let square = k *wrap k;\n let r = k -wrap square;\n set out^[r] = v;\n SPIN }}\n"
                ),
            ),
            SemanticRule::Range5,
        ),
    ];
    let wrong = not_rejected(&cases);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// [PAR-2] a subscript bounded only by the range its operation gives it, a
/// range that rests on the header's first value, refuses the overlap like a
/// subscript that is the binder: at another value of the range it is past
/// the one element known.
#[test]
fn an_operation_on_a_first_value_in_a_header_gives_no_overlap() {
    let operations = ["k *wrap k", "k +wrap k", "k * 3_u64", "k + k", "k / 1_u64"];
    let permitted = operations
        .iter()
        .filter_map(|operation| {
            let source = probe(
                &["1_u64 <= data^.len"],
                &format!(
                    "for (\n k in 0_u64..count,\n invariant first: k <= 0_u64\n ) {{\n let at = {operation};\n let v = data^[at];\n SPIN }}\n"
                ),
            );
            let judged = verdicts(&source);
            (!matches!(
                judged.as_slice(),
                [LoopVerdict::Denied(
                    LoopDenial::RestsOnAnotherIteration { .. }
                )]
            ))
            .then(|| format!("{operation}: {judged:?}"))
        })
        .collect::<Vec<_>>();
    assert!(permitted.is_empty(), "{}", permitted.join("\n"));
}
