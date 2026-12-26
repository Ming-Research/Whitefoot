//! A counted loop whose body never reaches its next iteration [ENT-5]: in
//! the body the binder is any value of its range, so nothing is proved from
//! its being the first one, and no overlap [PAR-2] rests on that.

use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

use super::super::loop_permission::{LoopDenial, LoopVerdict};
use super::with_semantics;

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

/// A loop that never ends, `indent` spaces in.
fn endless(indent: usize) -> String {
    let pad = " ".repeat(indent);
    format!("{pad}loop @spin {{\n{pad}  let idle = 0_u64;\n{pad}}}\n")
}

/// `once` with the `requires` clauses, header and body given; every body
/// ends in [`endless`].
fn once(requires: &[&str], header: &str, body: &str) -> String {
    let requires = requires
        .iter()
        .map(|relation| format!("  requires {relation};\n"))
        .collect::<String>();
    format!(
        "fn once(count: u64, data: &[u64], out: &[u64]) -> result: u64 reads(data), writes(out) contract {{\n{requires}}} {{\n  for {header} {{\n{body}{}  }}\n  return 0_u64;\n}}\n{MAIN}",
        endless(4)
    )
}

const PLAIN: &str = "(k in 0_u64..count)";
const APART: &str = "(\n    k in 0_u64..count,\n    apart(a, b) {\n    }\n  )";
const COPY: &str = "    let v = data^[k];\n    set out^[k] = v;\n";

/// The verdicts of the loops of `once`, in source order.
fn verdicts(source: &str) -> Vec<LoopVerdict> {
    with_semantics(source.as_bytes(), |outcome| match outcome {
        SemanticOutcome::Complete(program) => program
            .data
            .permission
            .named("once")
            .expect("a checked function has permissions")
            .loops
            .iter()
            .map(|judged| judged.verdict.clone())
            .collect(),
        other => panic!("expected acceptance, got {other:?}\n{source}"),
    })
}

/// Each program proves something from its binder being the lower endpoint.
/// Iterations that overlap do not have that fact.
#[test]
fn no_obligation_rests_on_the_binder_being_its_first_value() {
    let read = "      let v = data^[k];\n      set out^[j] = v;\n";
    let both_arms = format!(
        "{COPY}    if v < 4_u64 {{\n{}    }} else {{\n{}    }}\n",
        endless(6),
        endless(6)
    );
    // `once` appends its own endless loop, which no path of this body needs.
    let branches = once(
        &["1_u64 <= data^.len", "count <= out^.len"],
        PLAIN,
        &both_arms,
    )
    .replacen(&format!("    }}\n{}", endless(4)), "    }\n", 1);
    let inner = format!(
        "    for (j in 0_u64..count) {{\n{read}{}    }}\n",
        endless(6)
    );
    let outer = format!("    for (j in 0_u64..count) {{\n{read}    }}\n");
    let either = format!(
        "    for (\n      j in 0_u64..count,\n      invariant near: k <= j\n    ) {{\n{read}    }}\n"
    );
    let cases = [
        (
            "one loop",
            once(&["1_u64 <= data^.len", "count <= out^.len"], PLAIN, COPY),
            SemanticRule::Op4,
        ),
        ("each arm ends in its own loop", branches, SemanticRule::Op4),
        (
            "a certificate from a stated first value",
            once(
                &["1_u64 <= data^.len", "1_u64 <= out^.len"],
                APART,
                "    invariant first: k <= 0_u64;\n    let v = data^[0_u64];\n    set out^[0_u64] = v;\n",
            ),
            // The header's certificate comes before the body's invariant, and
            // both writes are of one place.
            SemanticRule::Par3,
        ),
        (
            "a certificate from an operand's interval",
            once(
                &["1_u64 <= data^.len", "1_u64 <= out^.len"],
                APART,
                "    let v = data^[0_u64];\n    let square = k *wrap k;\n    let r = k -wrap square;\n    set out^[r] = v;\n",
            ),
            SemanticRule::Op4,
        ),
        (
            "the loop inside another",
            once(
                &["1_u64 <= data^.len", "count <= out^.len"],
                PLAIN,
                &inner.replace("data^[k]", "data^[j]"),
            ),
            SemanticRule::Op4,
        ),
        (
            "a loop inside it reads by its binder",
            once(&["1_u64 <= data^.len", "count <= out^.len"], PLAIN, &outer),
            SemanticRule::Op4,
        ),
        (
            "the inner invariant bounds its binder",
            once(
                &[
                    "1_u64 <= data^.len",
                    "count <= data^.len",
                    "count <= out^.len",
                ],
                PLAIN,
                &either,
            ),
            SemanticRule::Rel6,
        ),
    ];
    let wrong = cases
        .iter()
        .filter_map(|(name, source, rule)| {
            with_semantics(source.as_bytes(), |outcome| match outcome {
                SemanticOutcome::SourceIssue { issue, .. } if issue.rule() == *rule => None,
                other => Some(format!("{name}: want {rule:?}, got {other:?}\n{source}")),
            })
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// The rejection names the bound over the binder and the guard that states
/// it, and the program with that guard is accepted.
#[test]
fn the_rejection_leads_to_a_guard_on_the_binder() {
    let requires = ["1_u64 <= data^.len", "count <= out^.len"];
    let source = once(&requires, PLAIN, COPY);
    with_semantics(source.as_bytes(), |outcome| {
        let SemanticOutcome::SourceIssue { issue, .. } = outcome else {
            panic!("expected a rejection, got {outcome:?}");
        };
        let SemanticIssueKind::UnprovedObligation {
            obligation: residual,
            mechanical_fix,
            ..
        } = issue.kind()
        else {
            panic!("expected an unproved bound, got {issue:?}");
        };
        assert_eq!(residual, "k < data^.len");
        assert!(
            mechanical_fix.contains("guard `data^[k]` with `if k < data^.len {"),
            "{mechanical_fix}"
        );
    });
    let guarded =
        "    if k < data^.len {\n      let v = data^[k];\n      set out^[k] = v;\n    }\n";
    assert_eq!(
        verdicts(&once(&requires, PLAIN, guarded)),
        [LoopVerdict::PermittedEligible]
    );
}

/// What holds of every value of the range is proved as in any counted loop,
/// and the iterations may overlap, also where the first value's bound is
/// stated beside it.
#[test]
fn a_bound_on_the_whole_range_keeps_the_overlap() {
    for requires in [
        &["count <= data^.len", "count <= out^.len"][..],
        &[
            "1_u64 <= data^.len",
            "count <= data^.len",
            "count <= out^.len",
        ][..],
    ] {
        assert_eq!(
            verdicts(&once(requires, PLAIN, COPY)),
            [LoopVerdict::PermittedEligible]
        );
    }
}

/// A written header invariant may still say the binder is the first value,
/// since no path of the body owes it again. It holds only in order, so the
/// program is accepted and its overlap refused.
#[test]
fn a_header_invariant_on_the_first_value_gives_no_overlap() {
    let header = "(\n    k in 0_u64..count,\n    invariant first: k <= 0_u64\n  )";
    let verdicts = verdicts(&once(
        &["1_u64 <= data^.len", "count <= out^.len"],
        header,
        COPY,
    ));
    assert!(
        matches!(
            verdicts.as_slice(),
            [LoopVerdict::Denied(
                LoopDenial::RestsOnAnotherIteration { .. }
            )]
        ),
        "{verdicts:?}"
    );
}
