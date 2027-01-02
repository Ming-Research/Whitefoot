//! [OP-17, REL-6, PRF-1] The checker's answers give every verdict: operation domains, subscript bounds, range
//! formations, written call requirements and postconditions, loop header and local invariants, range clauses, local and
//! separation certificates and the invariants a type carries. A function with something the checker does not form or
//! judge stops as unsupported, unless it rejects something else there. A postcondition no exit selects [REL-5] is
//! judged in `variants`.

use super::{MAIN, assert_accepted, judge, rejected, span};
use crate::CompilationFailureKind;
use crate::semantic::decisions::{Decision, decisions};
use crate::semantic::withheld::unjudging;

/// What the specification's acceptance did with each function of `source`, by name, with the
/// check's result.
fn decided(
    source: &str,
) -> (
    Result<(), crate::CompilationFailure>,
    Vec<(String, Decision)>,
) {
    decisions(|| judge(source))
}

/// Each decision made of the function named `name`.
fn of<'d>(decisions: &'d [(String, Decision)], name: &str) -> Vec<&'d Decision> {
    decisions
        .iter()
        .filter(|(function, _)| function == name)
        .map(|(_, decision)| decision)
        .collect()
}

/// Each case is accepted by the decision of the function that owes the
/// obligation.
#[test]
fn the_checker_decides_the_ready_cases() {
    let cases = [
        (
            "op17-pos-quotient-bound-from-a-later-guard",
            include_str!(
                "../../../../tests/conformance/cases/op17-pos-quotient-bound-from-a-later-guard.wf"
            ),
            "probe",
        ),
        (
            "op17-pos-bitwise-not-mirrors-its-operand",
            include_str!(
                "../../../../tests/conformance/cases/op17-pos-bitwise-not-mirrors-its-operand.wf"
            ),
            "probe",
        ),
        (
            "call6-pos-a-returned-call-is-the-callee-s-value",
            include_str!(
                "../../../../tests/conformance/cases/call6-pos-a-returned-call-is-the-callee-s-value.wf"
            ),
            "forward",
        ),
    ];
    for (name, source, owner) in cases {
        let (verdict, decisions) = decided(source);
        for (function, decision) in &decisions {
            println!("{name}: {function}: {decision:?}");
        }
        if let Err(failure) = verdict {
            panic!("{name}: expected acceptance, got {failure}");
        }
        assert_eq!(
            of(&decisions, owner),
            [&Decision::Decided { accepted: true }],
            "{name}: the checker decides `{owner}`"
        );
    }
}

/// [REF-4, MSR-1, STATE-2] the checker decides and accepts the cases of run lengths and window
/// capacities: a range parameter's length across a call that writes its elements, a loop cursor's
/// length across a write of an element's field, and `place_back`'s requirement after `take_back`
/// with no program read of the length.
#[test]
fn the_checker_decides_run_lengths_and_window_capacities() {
    let cases = [
        (
            "ref4-pos-run-length-kept-across-an-element-write-call",
            include_str!(
                "../../../../tests/conformance/cases/ref4-pos-run-length-kept-across-an-element-write-call.wf"
            ),
            "probe",
        ),
        (
            "ref4-pos-loop-cursor-length-kept-across-a-field-write",
            include_str!(
                "../../../../tests/conformance/cases/ref4-pos-loop-cursor-length-kept-across-a-field-write.wf"
            ),
            "probe",
        ),
        (
            "state2-pos-length-below-capacity-at-a-requirement-read",
            include_str!(
                "../../../../tests/conformance/cases/state2-pos-length-below-capacity-at-a-requirement-read.wf"
            ),
            "again",
        ),
    ];
    for (name, source, owner) in cases {
        let (verdict, decisions) = decided(source);
        for (function, decision) in &decisions {
            println!("{name}: {function}: {decision:?}");
        }
        if let Err(failure) = verdict {
            panic!("{name}: expected acceptance, got {failure}");
        }
        assert_eq!(
            of(&decisions, owner),
            [&Decision::Decided { accepted: true }],
            "{name}: the checker decides `{owner}`"
        );
    }
}

/// [REF-4, REF-1, MSR-3] a run reference's `len` is that one reference's: each rebinding of a loop
/// cursor, each arm of a join and the reference a parameter held at entry has its own, and the
/// checker decides each function by it. `None` is acceptance, else the rule of the rejection.
#[test]
fn the_checker_reads_each_rebinding_s_own_run_length() {
    let cases: [(&str, &str, &str, Option<&str>); 6] = [
        (
            "a guard before the loop does not bound the narrowed cursor after it",
            "fn probe(items: &[u64], steps: u64) -> result: u64 reads(items) {
  let cursor = &items^[0_u64..items^.len];
  if cursor^.len > 3_u64 {
    for (i in 0_u64..steps) {
      if cursor^.len != 0_u64 {
        let length = cursor^.len;
        set cursor = &cursor^[1_u64..length];
      }
    }
    return cursor^[3_u64];
  }
  return 0_u64;
}",
            "probe",
            Some("OP-4"),
        ),
        (
            "a range ending at the len read before the loop is past the narrowed cursor",
            "fn probe(items: &[u64], steps: u64) -> result: u64 reads(items) {
  let cursor = &items^[0_u64..items^.len];
  let length = cursor^.len;
  for (i in 0_u64..steps) {
    if length != 0_u64 {
      set cursor = &cursor^[1_u64..length];
    }
  }
  return 0_u64;
}",
            "probe",
            Some("REF-4"),
        ),
        (
            "one arm of the join rebinds the range to an empty one",
            "fn probe(items: &[u64], c: Bool) -> result: u64 reads(items) {
  if items^.len == 0_u64 {
    return 0_u64;
  }
  let r = &items^[0_u64..items^.len];
  if c {
    set r = &items^[0_u64..0_u64];
  }
  return r^[0_u64];
}",
            "probe",
            Some("OP-4"),
        ),
        (
            "both arms of the join give a nonempty range",
            "fn probe(items: &[u64], c: Bool) -> result: u64 reads(items) contract {
  requires 2_u64 <= items^.len;
} {
  let r = &items^[0_u64..items^.len];
  if c {
    set r = &items^[1_u64..items^.len];
  }
  return r^[0_u64];
}",
            "probe",
            None,
        ),
        (
            "a postcondition reads the len of the reference the caller passed, not of the rebound one",
            "fn pick(items: &[u64], other: &[u64]) -> result: u64 writes(items) contract {
  requires 0_u64 < items^.len;
  requires other^.len == 10_u64;
  ensures result < items^.len;
} {
  set items^[0_u64] = 1_u64;
  set items = &other^[0_u64..10_u64];
  return 9_u64;
}",
            "pick",
            Some("REL-6"),
        ),
        (
            "a postcondition keeps the entry len after the parameter is rebound to an empty range",
            "fn keep(items: &[u64], other: &[u64]) -> result: u64 writes(items) contract {
  requires 0_u64 < items^.len;
  ensures result < items^.len;
} {
  let n = items^.len;
  set items^[0_u64] = 1_u64;
  set items = &other^[0_u64..0_u64];
  return n - 1_u64;
}",
            "keep",
            None,
        ),
    ];
    let mut wrong = Vec::new();
    for (name, function, owner, expected) in cases {
        let source = format!("{function}\n{MAIN}");
        let (verdict, decisions) = decided(&source);
        let got = match &verdict {
            Ok(()) => None,
            Err(failure) => Some(failure.rule_id().unwrap_or("no rule").to_owned()),
        };
        let decided_as = of(&decisions, owner);
        println!("{name}: {got:?}, {owner}: {decided_as:?}");
        if let Err(failure) = &verdict {
            println!("{failure}");
        }
        let expected_decision = Decision::Decided {
            accepted: expected.is_none(),
        };
        if got.as_deref() != expected || decided_as != [&expected_decision] {
            wrong.push(format!(
                "{name}: expected {expected:?} decided by the checker, got {got:?} with {decided_as:?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

const AT_MOST: &str = "
fn at_most(value: i64, limit: i64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}
";

/// [REL-6] the control of the later guard: a guard of `dividend >= -1` does not give the row's
/// clause, so the call's requirement is not derived and the checker rejects at the call, with the
/// instance and the disposition its payload states.
#[test]
fn a_guard_too_weak_for_the_quotient_s_clause_rejects_at_the_call() {
    let source = include_str!(
        "../../../../tests/conformance/cases/op17-neg-quotient-bound-guard-too-weak.wf"
    );
    let ((failure, cited), decisions) = decisions(|| rejected(source));
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert_eq!(
        failure.kind_name(),
        Some("UndischargedRelation"),
        "{failure}"
    );
    assert_eq!(
        cited, "at_most(value: quotient, limit: dividend)",
        "{failure}"
    );
    let text = format!("{failure}\n");
    for field in ["\n  place: Requirement\n", "\n  disposition: Unproved\n"] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: false }]
    );
}

/// [OP-17] an operation's domain the checker does not derive rejects under OP-17 at the operation:
/// refuted where its operands are constants at which the Domain fails, and unproved where the state
/// does not give the Domain. Over values the domain atom is derived by its Domain cell and refuted
/// only by its negative atom [OP-17, DER-1], so a requirement that the divisor is zero leaves it
/// unproved too.
#[test]
fn a_division_domain_not_derived_rejects_at_op_17() {
    for (requirement, dividend, divisor, disposition) in [
        ("dividend <= 9_i64", "7_i64", "0_i64", "Refuted"),
        ("divisor <= 9_i64", "dividend", "divisor", "Unproved"),
        ("divisor == 0_i64", "dividend", "divisor", "Unproved"),
    ] {
        let source = format!(
            "fn probe(dividend: i64, divisor: i64) -> result: i64 pure contract {{
  requires {requirement};
}} {{
  let quotient = {dividend} / {divisor};
  return quotient;
}}
{MAIN}"
        );
        let ((failure, cited), decisions) = decisions(|| rejected(&source));
        assert_eq!(failure.rule_id(), Some("OP-17"), "{failure}");
        assert_eq!(failure.kind_name(), Some("UnprovedObligation"), "{failure}");
        assert_eq!(cited, format!("{dividend} / {divisor}"), "{failure}");
        let text = format!("{failure}\n");
        let field = format!("\n  disposition: {disposition}\n");
        assert!(text.contains(&field), "{field:?} in {text}");
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }]
        );
    }
}

/// [REL-6] A function with a local invariant is decided: the call that uses
/// the quotient under the later guard is accepted.
#[test]
fn a_function_with_a_local_invariant_is_decided() {
    let source = "fn probe(dividend: i64, divisor: i64) -> result: unit pure contract {
  requires 1_i64 <= divisor;
} {
  invariant positive: 1_i64 <= divisor;
  let quotient = dividend / divisor;
  if dividend >= 0_i64 {
    at_most(value: quotient, limit: dividend);
  }
  return unit;
}
"
    .to_owned()
        + AT_MOST
        + MAIN;
    let (verdict, decisions) = decided(&source);
    if let Err(failure) = verdict {
        panic!("expected acceptance, got {failure}");
    }
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: true }],
        "{decisions:?}"
    );
}

/// [REL-3, REL-6] The checker judges the postcondition on the returned call's value, also beside a
/// separation certificate [PAR-3].
#[test]
fn a_returned_call_beside_a_separation_certificate_is_judged() {
    let certified = "fn bounded(n: u64) -> r: u64 pure contract {
  ensures r <= 5_u64;
} {
  if n <= 5_u64 {
    return n;
  }
  return 5_u64;
}

fn forward(n: u64, out: &[u64]) -> r: u64 writes(out) contract {
  requires n <= 9_u64;
  ensures r <= 5_u64;
} {
  for (
    k in 0_u64..n,
    apart(i, j) {
    }
  ) {
    if k < out^.len {
      set out^[k] = k;
    }
  }
  return bounded(n: n);
}
"
    .to_owned()
        + MAIN;
    let (verdict, decisions) = decided(&certified);
    assert!(verdict.is_ok(), "{verdict:?}");
    assert_eq!(
        of(&decisions, "forward"),
        [&Decision::Decided { accepted: true }],
        "{decisions:?}"
    );
}

/// A counted loop summing `step` per iteration under the header invariant
/// `sum <= i`, `sum` starting at `start`, with `before` written first in the
/// body; `values` is read only where `before` reads it.
fn summed(start: &str, step: &str, before: &str) -> String {
    let row = if before.is_empty() {
        "pure"
    } else {
        "reads(values)"
    };
    format!(
        "fn probe(values: &Array<u64, 4>, limit: u64) -> result: u64 {row} contract {{
  requires limit <= 100_u64;
}} {{
  let sum = {start};
  for (
    i in 0_u64..limit,
    invariant sum_bound: sum <= i
  ) {{
{before}    set sum = sum + {step};
  }}
  return sum;
}}
{MAIN}"
    )
}

/// [REL-6, STATE-5] a loop header invariant not derived at one of its
/// inputs rejects under REL-6 at the invariant, with the place, the
/// instance and the disposition its payload states: at the next-header
/// input where each iteration adds 2, and at the base input where the sum
/// starts at 5.
#[test]
fn a_header_invariant_not_derived_at_an_input_rejects_at_rel_6() {
    for (start, step) in [("0_u64", "2_u64"), ("5_u64", "1_u64")] {
        let source = summed(start, step, "");
        let ((failure, cited), decisions) = decisions(|| rejected(&source));
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert_eq!(
            failure.kind_name(),
            Some("UndischargedRelation"),
            "{failure}"
        );
        assert!(
            cited.contains("sum <= i"),
            "starting at {start}: {cited:?} in {failure}"
        );
        let text = format!("{failure}\n");
        for field in ["\n  place: LoopHeaderInvariant\n", "\n  disposition: "] {
            assert!(text.contains(field), "{field:?} in {text}");
        }
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }],
            "{decisions:?}"
        );
    }
    assert_accepted(&summed("0_u64", "1_u64", ""));
}

/// [DIAG-4, STATE-5] the failure reported is the first the walk judges: a
/// subscript in the body, judged after the base input and before the
/// next-header input, comes before the header invariant that input breaks.
#[test]
fn a_body_subscript_is_reported_before_the_header_invariant_its_back_edge_breaks() {
    let source = summed("0_u64", "2_u64", "    let read = values^[i];\n");
    let ((failure, cited), decisions) = decisions(|| rejected(&source));
    assert_eq!(failure.rule_id(), Some("OP-4"), "{failure}");
    assert!(cited.contains("[i]"), "{cited:?} in {failure}");
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// [REL-6] a local invariant not derived rejects under REL-6 at the
/// invariant, its place a local invariant.
#[test]
fn a_local_invariant_not_derived_rejects_at_rel_6() {
    let source = format!(
        "fn probe(a: u64) -> result: u64 pure contract {{
  requires a <= 10_u64;
}} {{
  invariant small: a <= 5_u64;
  return a;
}}
{MAIN}"
    );
    let ((failure, cited), decisions) = decisions(|| rejected(&source));
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert_eq!(
        failure.kind_name(),
        Some("UndischargedRelation"),
        "{failure}"
    );
    assert!(cited.contains("a <= 5_u64"), "{cited:?} in {failure}");
    let text = format!("{failure}\n");
    for field in ["\n  place: LocalInvariant\n", "\n  disposition: Unproved\n"] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// [PRF-1, DER-3] a certificate whose target the basis already derives is redundant: the checker
/// rejects it under PRF-1 with the condition its payload states, the disposition redundant [DIAG-1]
/// and one repair.
#[test]
fn a_redundant_certificate_rejects_at_prf_1() {
    let source = include_str!(
        "../../../../tests/conformance/cases/prf1-neg-certificate-redundant-after-header-bound.wf"
    );
    let ((failure, _), decisions) = decisions(|| rejected(source));
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{failure}");
    assert_eq!(
        failure.kind_name(),
        Some("RejectedCertificate"),
        "{failure}"
    );
    let text = format!("{failure}");
    for field in [
        "\n  condition: the certificate is redundant\n",
        "\n  goal: ",
        "\n  disposition: Redundant\n",
    ] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    assert!(
        !text.contains("repair: "),
        "the repair is the mechanical fix alone: {text}"
    );
    assert_eq!(
        of(&decisions, "scaled_bound"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// [PAR-3, DIAG-4] a rejected separation certificate is reported where the
/// walk enters its loop's header: after a goal before the loop, and before a
/// goal of the loop's body and a postcondition.
#[test]
fn a_rejected_separation_certificate_is_reported_where_its_loop_begins() {
    let source = |before: &str, inside: &str, result: &str| {
        format!(
            "fn probe(cells: &[u64], n: u64) -> result: u64 writes(cells) contract {{
  ensures result <= 5_u64;
}} {{
{before}  for (
    k in 0_u64..4_u64,
    apart(i, j) {{
    }}
  ) {{
{inside}    if 0_u64 < cells^.len {{
      set cells^[0_u64] = k;
    }}
  }}
  return {result};
}}
{MAIN}"
        )
    };
    let early = "  let early = n + 1_u64;\n";
    let inner = "    let inner = n + 2_u64;\n";
    for (name, text, rule, cited) in [
        (
            "the certificate alone",
            source("", "", "5_u64"),
            "PAR-3",
            "apart(i, j)",
        ),
        (
            "a goal before the loop",
            source(early, "", "5_u64"),
            "OP-17",
            "n + 1_u64",
        ),
        (
            "a goal of the body",
            source("", inner, "5_u64"),
            "PAR-3",
            "apart(i, j)",
        ),
        (
            "a postcondition",
            source("", "", "n"),
            "PAR-3",
            "apart(i, j)",
        ),
    ] {
        let ((failure, at), decisions) = decisions(|| rejected(&text));
        assert_eq!(failure.rule_id(), Some(rule), "{name}: {failure}");
        assert!(at.contains(cited), "{name}: {at:?} in {failure}");
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }],
            "{name}: {decisions:?}"
        );
    }
}

/// [PAR-3, OP-5, DIAG-4] a rejected certificate is reported before a condition
/// the basis decides, on whichever side of it the loop stands; but one in the
/// branch that condition never takes is not, for the condition's repair deletes
/// it. The certificate's step is unneeded in every state, a contradictory one
/// included.
#[test]
fn a_rejected_certificate_is_reported_unless_a_decided_condition_drops_its_loop() {
    let filled = "  for (
    k in 0_u64..4_u64,
    apart(i, j) {
      use same(i);
    }
  ) {
    if k < out^.len {
      set out^[k] = k;
    }
  }
";
    let nested: String = filled.lines().map(|line| format!("  {line}\n")).collect();
    let decided = "  if n < 9_u64 {\n    set seen = 1_u64;\n  }\n";
    for (name, body, rule, cited) in [
        (
            "before the condition",
            format!("{filled}{decided}"),
            "PRF-1",
            "same",
        ),
        (
            "after the condition",
            format!("{decided}{filled}"),
            "PRF-1",
            "same",
        ),
        (
            "in the branch taken",
            format!("  if n < 9_u64 {{\n{nested}  }}\n"),
            "PRF-1",
            "same",
        ),
        (
            "in the branch never taken",
            format!("  if 9_u64 <= n {{\n{nested}  }}\n"),
            "OP-5",
            "9_u64 <= n",
        ),
    ] {
        let source = format!(
            "fn probe(out: &[u64], n: u64) -> result: u64 writes(out) contract {{
  requires n < 8_u64;
  requires forall same(q in 0_u64..out^.len): out^[q] == out^[q];
}} {{
  let seen = 0_u64;
{body}  return seen;
}}
{MAIN}"
        );
        let ((failure, at), decisions) = decisions(|| rejected(&source));
        assert_eq!(failure.rule_id(), Some(rule), "{name}: {failure}");
        assert!(at.contains(cited), "{name}: {at:?} in {failure}");
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }],
            "{name}: {decisions:?}"
        );
    }
}

/// [PRF-1, DIAG-1] a certificate's step the state refutes rejects at the
/// step, its disposition refuted.
#[test]
fn a_refuted_certificate_step_rejects_as_refuted() {
    let source = format!(
        "fn probe(a: u64, b: u64) -> result: u64 pure contract {{
  requires a <= 5_u64;
  requires b <= 5_u64;
}} {{
  invariant small: b <= 4_u64 {{
    use (a >= 6_u64);
  }}
  return a;
}}
{MAIN}"
    );
    let ((failure, cited), decisions) = decisions(|| rejected(&source));
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{failure}");
    assert!(cited.contains("a >= 6_u64"), "{cited:?} in {failure}");
    let text = format!("{failure}\n");
    assert!(text.contains("\n  disposition: Refuted\n"), "{text}");
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// A function with a range clause and one with a parameter's type invariant are decided by the
/// checker.
#[test]
fn a_range_clause_and_a_type_invariant_are_decided() {
    let ranged = format!(
        "fn probe(a: &Array<u64, 8>, i: u64) -> r: u64 reads(a) contract {{
  requires i < 8_u64;
  requires forall small(k in 0_u64..8_u64): a^[k] <= 10_u64;
}} {{
  let x = a^[i];
  invariant bounded: x <= 10_u64;
  return x;
}}
{MAIN}"
    );
    let typed = format!(
        "struct Leaf {{
  v: u64;
  invariant small(leaf): leaf.v <= 9_u64;
}}

fn probe(leaf: Leaf) -> r: u64 pure {{
  let x = leaf.v;
  invariant bounded: x <= 9_u64;
  return x;
}}
{MAIN}"
    );
    let (_, decisions) = decided(&ranged);
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: true }],
        "{decisions:?}"
    );
    let (_, decisions) = decided(&typed);
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: true }],
        "{decisions:?}"
    );
}

/// Decision `unimplemented-source-stops-as-unsupported`: a function with a goal the checker does
/// not judge stops at the goal's clause, whether or not the goal holds. What the unjudged goal
/// cannot mend is rejected: a goal elsewhere that the state refutes, and a postcondition no exit
/// selects [REL-5]; a goal not proved that is not refuted may lack the fact. No source has such a
/// goal, so the answer to the invariant `low` is taken away.
#[test]
fn a_function_with_a_goal_not_judged_stops_or_is_definitely_rejected() {
    let probe = |head: &str, body: &str| {
        format!("fn probe{head} -> r: unit pure {{\n{body}  return unit;\n}}\n{MAIN}")
    };
    let branch = "  if flag {\n    let m = 4_u64;\n    invariant low: m <= 5_u64;\n  }\n";
    let probed = |source: &str| {
        let (verdict, decisions) = unjudging("low:", || decided(source));
        let made = decisions
            .into_iter()
            .filter(|(function, _)| function == "probe")
            .map(|(_, decision)| decision);
        (verdict, made.collect::<Vec<_>>())
    };
    for (name, source, clause) in [
        (
            "a goal that holds",
            probe("()", "  let n = 4_u64;\n  invariant low: n <= 5_u64;\n"),
            "invariant low: n <= 5_u64;",
        ),
        (
            "a goal that need not hold",
            probe("(n: u64)", "  invariant low: n <= 5_u64;\n"),
            "invariant low: n <= 5_u64;",
        ),
        (
            "a goal not proved beside one not judged",
            probe(
                "(flag: Bool, n: u64)",
                &format!("  invariant high: n <= 5_u64;\n{branch}"),
            ),
            "invariant low: m <= 5_u64;",
        ),
    ] {
        let (verdict, made_of) = probed(&source);
        let failure = verdict.expect_err(name);
        assert_eq!(
            failure.kind(),
            CompilationFailureKind::Unsupported,
            "{name}: {failure}"
        );
        assert_eq!(&source[span(&failure)], clause, "{name}: {failure}");
        assert_eq!(
            made_of,
            [Decision::Unsupported(
                crate::UnsupportedSemanticFeature::UnjudgedClause
            )],
            "{name}"
        );
    }
    let refuted = probe(
        "(flag: Bool)",
        &format!("  let k = 6_u64;\n  invariant high: k <= 5_u64;\n{branch}"),
    );
    let unselected = format!(
        "fn probe() -> r: Option<u64> pure contract {{\n  ensures when Some(value: v): v <= 5_u64;\n}} {{\n  let n = 4_u64;\n  invariant low: n <= 5_u64;\n  return None<u64>();\n}}\n{MAIN}"
    );
    for (name, source, rule) in [
        ("a goal refuted", refuted, "REL-6"),
        ("a postcondition no exit selects", unselected, "REL-5"),
    ] {
        let (verdict, made_of) = probed(&source);
        let failure = verdict.expect_err(name);
        assert_eq!(failure.rule_id(), Some(rule), "{name}: {failure}");
        assert_eq!(made_of, [Decision::Decided { accepted: false }], "{name}");
    }
}

/// `kept`, with `parameters` and `row`, whose body is `body`.
fn kept(parameters: &str, row: &str, body: &str) -> String {
    format!("fn kept({parameters}) -> result: unit {row} {{\n{body}  return unit;\n}}\n")
}

/// [REL-3, INV-2] A function owes the invariant of a part it hands on, and a
/// generic struct's own: one broken is rejected, one whole is accepted.
#[test]
fn an_invariant_of_a_value_handed_on_is_owed() {
    let leaf = "struct Leaf {
  v: u64;
  invariant small(leaf): leaf.v <= 9_u64;
}

struct Pair {
  leaf: Leaf;
}

struct Below<T> {
  value: T;
  v: u64;
  invariant small(below): below.v <= 9_u64;
}

fn take(pair: Pair) -> result: unit pure {
  return unit;
}

fn take_below(below: Below<u8>) -> result: unit pure {
  return unit;
}

fn take_leaf(leaf: Leaf) -> result: unit pure {
  return unit;
}

";
    for (name, function, rejection) in [
        (
            "a part broken before a call",
            kept(
                "both: Pair",
                "pure",
                "  set both.leaf.v = 99_u64;\n  take(pair: both);\n",
            ),
            Some("REL-6"),
        ),
        (
            "a part whole at a call",
            kept("both: Pair", "pure", "  take(pair: both);\n"),
            None,
        ),
        (
            "a generic struct's own, broken",
            kept(
                "below: Below<u8>",
                "pure",
                "  set below.v = 99_u64;\n  take_below(below: below);\n",
            ),
            Some("REL-6"),
        ),
        (
            "a generic struct's own, whole",
            kept("below: Below<u8>", "pure", "  take_below(below: below);\n"),
            None,
        ),
        (
            "a written part at the exit",
            kept(
                "cell: &Pair",
                "writes(cell)",
                "  set cell^.leaf.v = 99_u64;\n",
            ),
            Some("REL-6"),
        ),
        (
            "a struct's own, broken",
            kept(
                "leaf: Leaf",
                "pure",
                "  set leaf.v = 99_u64;\n  take_leaf(leaf: leaf);\n",
            ),
            Some("REL-6"),
        ),
        (
            "a struct's own, whole",
            kept("leaf: Leaf", "pure", "  take_leaf(leaf: leaf);\n"),
            None,
        ),
    ] {
        let (verdict, decisions) = decided(&format!("{leaf}{function}{MAIN}"));
        let rule = verdict.as_ref().err().map(|failure| failure.rule_id());
        assert_eq!(rule, rejection.map(Some), "{name}: {verdict:?}");
        let accepted = rejection.is_none();
        assert_eq!(
            of(&decisions, "kept"),
            [&Decision::Decided { accepted }],
            "{name}: {decisions:?}"
        );
    }
}

/// [REL-3] A type invariant inactive at a concrete instance is owed nowhere: a
/// function that hands on such a value is accepted, and a constant of the
/// instance is judged without it.
#[test]
fn an_inactive_type_invariant_stops_no_function_and_no_constant() {
    let pair = "struct Pair<T> {
  first: T;
  second: T;
  invariant ordered(pair): pair.first <= pair.second;
}

";
    let taken = "fn take(pair: Pair<Bool>) -> result: unit pure {
  return unit;
}

";
    let function = kept("both: Pair<Bool>", "pure", "  take(pair: both);\n");
    let (verdict, decisions) = decided(&format!("{pair}{taken}{function}{MAIN}"));
    assert!(verdict.is_ok(), "{verdict:?}");
    assert_eq!(
        of(&decisions, "kept"),
        [&Decision::Decided { accepted: true }],
        "{decisions:?}"
    );
    let constant = "const turned: Pair<f32> = Pair<f32>(first: 2.0_f32, second: 1.0_f32);\n";
    let verdict = judge(&format!("{pair}{constant}{MAIN}"));
    assert!(verdict.is_ok(), "{verdict:?}");
}

/// [INV-2, REL-3, CONST-2] A constant's construction owes each invariant its struct declares, in
/// every form the checker forms one: a generic struct's, one of three data, a range clause, and one
/// that reads another constant's element. Each is proved of the values the declaration gives or
/// rejected at REL-6 at the construction, nested ones first.
#[test]
fn a_constant_owes_the_invariants_its_values_type_declares() {
    let declared = "const table: Array<u64, 3> =[4_u64, 8_u64, 15_u64];

struct Pair {
  low: u64;
  high: u64;
  invariant ordered(p): p.low <= p.high;
}

struct Below<T> {
  value: T;
  v: u64;
  invariant small(b): b.v <= 9_u64;
}

struct Split {
  whole: u64;
  left: u64;
  right: u64;
  invariant adds(s): s.left + s.right == s.whole;
}

struct Filled {
  cells: Array<u64, 3>;
  most: u64;
  invariant(f): forall under(k in 0_u64..f.cells.len): f.cells[k] <= f.most;
}

struct Fits {
  size: u64;
  invariant fits(f): f.size <= table[1_u64];
}

struct Two {
  first: Pair;
  second: Array<Pair, 2>;
}

";
    let cases = [
        (
            "Pair",
            "Pair(low: 2_u64, high: 3_u64)",
            "Pair(low: 3_u64, high: 2_u64)",
            "3_u64 <= 2_u64",
        ),
        (
            "Below<u8>",
            "Below<u8>(value: 1_u8, v: 9_u64)",
            "Below<u8>(value: 1_u8, v: 99_u64)",
            "99_u64 <= 9_u64",
        ),
        (
            "Split",
            "Split(whole: 5_u64, left: 2_u64, right: 3_u64)",
            "Split(whole: 5_u64, left: 2_u64, right: 2_u64)",
            "2_u64 + 2_u64 == 5_u64",
        ),
        (
            "Filled",
            "Filled(cells:[1_u64, 5_u64, 3_u64], most: 5_u64)",
            "Filled(cells:[1_u64, 5_u64, 3_u64], most: 4_u64)",
            "<= 4_u64",
        ),
        (
            "Fits",
            "Fits(size: 8_u64)",
            "Fits(size: 9_u64)",
            "9_u64 <= table[1_u64]",
        ),
        (
            "Two",
            "Two(first: Pair(low: 1_u64, high: 1_u64), second:[Pair(low: 0_u64, high: 1_u64), Pair(low: 6_u64, high: 7_u64)])",
            "Two(first: Pair(low: 1_u64, high: 1_u64), second:[Pair(low: 0_u64, high: 1_u64), Pair(low: 8_u64, high: 7_u64)])",
            "8_u64 <= 7_u64",
        ),
    ];
    for (ty, holds, fails, instance) in cases {
        let of = |value: &str| format!("{declared}const it: {ty} = {value};\n{MAIN}");
        assert_accepted(&of(holds));
        let source = of(fails);
        let (failure, at) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{ty}: {failure}");
        assert_eq!(
            failure.kind_name(),
            Some("UndischargedRelation"),
            "{ty}: {failure}"
        );
        assert!(fails.contains(at), "{ty}: {at}: {failure}");
        assert!(failure.to_string().contains(instance), "{ty}: {failure}");
        // Each change the repair names, carried out: `holds` above writes
        // values that satisfy the invariant, and here no struct states it.
        // The closed derivation has no counterexample to a range clause.
        let values = if ty == "Filled" {
            "write values it follows from"
        } else {
            "write values that satisfy it"
        };
        let repair = format!(
            "{values}, or declare the constant with a struct that states no such invariant"
        );
        assert!(failure.to_string().contains(&repair), "{ty}: {failure}");
        let plain = declared
            .lines()
            .filter(|line| !line.starts_with("  invariant"))
            .collect::<Vec<_>>()
            .join("\n");
        assert_accepted(&format!("{plain}\nconst it: {ty} = {fails};\n{MAIN}"));
    }
}

/// [REL-1, REL-3, REL-6] A range clause of the function's own contract may be
/// guarded by an equality of arrays too long to list: a false postcondition is
/// rejected, and a requirement is a fact of the body.
#[test]
fn a_range_clause_guarded_by_a_long_array_s_equality_is_judged() {
    let guarded = |clause: &str| {
        format!(
            "fn probe(rows: &[Array<u32, 5000>], marks: &[u64], row: Array<u32, 5000>) -> result: u64 pure contract {{
  requires rows^.len == marks^.len;
  {clause} forall wrong(k in 0_u64..marks^.len) when rows^[k] == row: marks^[k] == 0_u64;
}} {{
  return 0_u64;
}}
{MAIN}"
        )
    };
    for (clause, accepted) in [("ensures", false), ("requires", true)] {
        let (verdict, decisions) = decided(&guarded(clause));
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted }],
            "{clause}: {decisions:?}"
        );
        assert_eq!(verdict.is_ok(), accepted, "{clause}: {verdict:?}");
    }
}

/// A generic function instantiated twice has one verdict: its symbolic body and each instance the
/// checker decides alike.
#[test]
fn a_generic_function_instantiated_twice_has_one_verdict() {
    for (guard, accepted) in [("0_i64", true), ("-1_i64", false)] {
        let source = format!(
            "fn halve<T>(dividend: i64, divisor: i64) -> result: unit pure contract {{
  requires 1_i64 <= divisor;
}} {{
  let quotient = dividend / divisor;
  if dividend >= {guard} {{
    at_most(value: quotient, limit: dividend);
  }}
  return unit;
}}

fn at_most(value: i64, limit: i64) -> result: unit pure contract {{
  requires value <= limit;
}} {{
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure {{
  halve::<u8>(dividend: 4_i64, divisor: 2_i64);
  halve::<Bool>(dividend: 4_i64, divisor: 2_i64);
  return std::process::exit_status(code: 0_u8);
}}
"
        );
        let (verdict, decisions) = decided(&source);
        let halves = decisions
            .iter()
            .filter(|(function, _)| function.starts_with("halve"))
            .map(|(_, decision)| decision)
            .collect::<Vec<_>>();
        assert!(!halves.is_empty(), "{decisions:?}");
        assert!(
            halves
                .iter()
                .all(|decision| **decision == Decision::Decided { accepted }),
            "{decisions:?}"
        );
        match verdict {
            Ok(()) => assert!(accepted, "{decisions:?}"),
            Err(failure) => {
                assert!(!accepted, "{failure}");
                assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
            }
        }
    }
}

/// A caller written, and judged, before its callee reads the callee's
/// requirement from the unit's contracts, which the signatures form before
/// any body is judged.
#[test]
fn a_caller_judged_before_its_callee_reads_the_callee_s_requirement() {
    for (bound, accepted) in [("3_u64", true), ("7_u64", false)] {
        let source = format!(
            "fn caller(value: u64) -> result: unit pure contract {{
  requires value <= {bound};
}} {{
  callee(n: value);
  return unit;
}}

fn callee(n: u64) -> result: unit pure contract {{
  requires n <= 5_u64;
}} {{
  return unit;
}}
{MAIN}"
        );
        let (verdict, decisions) = decided(&source);
        assert_eq!(
            of(&decisions, "caller"),
            [&Decision::Decided { accepted }],
            "{decisions:?}"
        );
        match verdict {
            Ok(()) => assert!(accepted),
            Err(failure) => {
                assert!(!accepted, "{failure}");
                assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
                assert!(
                    format!("{failure}").contains("\n  disposition: Unproved"),
                    "{failure}"
                );
            }
        }
    }
}

/// [REL-3, REL-4] a requirement's reads are defined in the function's entry state after its earlier
/// requirements, and a call owes only the requirement: a callee whose requirement subscripts past
/// any bound it states is rejected at that subscript though every caller bounds it, a caller that
/// owes such a requirement is rejected at its own requirement and not at the call, and stating the
/// bound first in each function accepts them.
#[test]
fn a_requirement_s_read_is_owed_in_the_entry_state_and_not_at_its_calls() {
    let program = |caller_bound: &str, callee_bound: &str| {
        format!(
            "fn caller(values: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {{
{caller_bound}  requires values^[at].len >= 1_u64;
}} {{
  pick(values: values, at: at);
  return unit;
}}

fn pick(values: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {{
{callee_bound}  requires values^[at].len >= 1_u64;
}} {{
  return unit;
}}
{MAIN}"
        )
    };
    let bound = "  requires at < values^.len;\n";
    let unbounded_callee = program(bound, "");
    let (failure, cited) = rejected(&unbounded_callee);
    let pick = unbounded_callee
        .find("fn pick")
        .expect("the callee is in the source");
    assert!(span(&failure).start > pick, "{failure} is not in `pick`");
    assert!(cited.starts_with("[at]"), "{failure}");
    let unbounded = program("", "");
    let (failure, cited) = rejected(&unbounded);
    assert_ne!(cited, "pick(values: values, at: at)", "{failure}");
    assert!(cited.starts_with("[at]"), "{failure}");
    assert_accepted(&program(bound, bound));
}

/// [REL-3, REL-4, REL-6] the checker answers a subscript a requirement reads, in the entry state
/// after the earlier requirements, so it decides the function: accepted where an earlier
/// requirement gives the bound, one through a `define` included, and rejected at the subscript
/// where none does, where only a later one does, and where the entry state refutes it.
#[test]
fn the_checker_answers_a_requirement_s_subscript() {
    let probe = |requirements: &str| {
        format!(
            "fn probe(rows: &[Slots<u8, 8>], at: u64) -> result: unit pure contract {{\n{requirements}}} {{\n  return unit;\n}}\n{MAIN}"
        )
    };
    let bound = "  requires at < rows^.len;\n";
    let read = "  requires rows^[at].len >= 1_u64;\n";
    for requirements in [
        format!("{bound}{read}"),
        "  define last = at;\n  requires last < rows^.len;\n  requires rows^[last].len >= 1_u64;\n"
            .to_owned(),
    ] {
        let source = probe(&requirements);
        let (verdict, decisions) = decided(&source);
        assert!(
            verdict.is_ok(),
            "{requirements}: {}",
            verdict.map_or_else(|failure| failure.to_string(), |()| String::new())
        );
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: true }],
            "{requirements}: {decisions:?}"
        );
    }
    for (requirements, line, disposition, repair) in [
        (
            read.to_owned(),
            2,
            "Unproved",
            "add `requires at < rows^.len;` to the contract ahead of",
        ),
        (
            format!("{read}{bound}"),
            2,
            "Unproved",
            "move `requires at < rows^.len;`",
        ),
        (
            format!("  requires rows^.len <= at;\n{read}"),
            3,
            "Refuted",
            "change what reaches `rows^[at]`",
        ),
    ] {
        let source = probe(&requirements);
        let (verdict, decisions) = decided(&source);
        let failure = verdict.expect_err("the subscript is not bounded where it is read");
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }],
            "{requirements}: {decisions:?}"
        );
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert_eq!(
            failure.kind_name(),
            Some("UndischargedRelation"),
            "{failure}"
        );
        let text = format!("{failure}\n");
        assert!(text.contains("\n  place: Requirement\n"), "{text}");
        let clause =
            format!("\n  clause: probe.wf:{line}:3 \"requires rows^[at].len >= 1_u64;\"\n");
        assert!(text.contains(&clause), "{text}");
        assert!(
            text.contains(&format!("\n  disposition: {disposition}\n")),
            "{text}"
        );
        assert!(
            text.contains(&format!("\n  mechanical_fix: {repair}")) && !text.contains("if at"),
            "{text}"
        );
        assert_eq!(&source[span(&failure)], "[at]", "{text}");
    }
}

/// A later requirement that gives the bound is moved only where the
/// subscripts it reads itself are proved before the one that fails: those of
/// the subscripted place or of an earlier requirement. One that reads
/// another subscript would fail where it is moved to, so the bound is added.
#[test]
fn a_later_requirement_is_moved_only_where_its_own_subscripts_are_proved() {
    for (contract, repair) in [
        (
            "  requires i < rows^.len;
  requires rows^[i][k].len >= 1_u64;
  requires k < rows^[i].len;
",
            "move `requires k < rows^[i].len;`",
        ),
        (
            "  define inside = k < rows^.len;
  define short = rows^[i].len <= 4_u64;
  requires i < rows^.len;
  requires rows^[i].len >= 1_u64;
  requires rows^[k].len >= 1_u64;
  requires band(inside, short);
",
            "move `requires band(inside, short);`",
        ),
        (
            "  define inside = k < rows^[i].len;
  define short = rows^[i][k].len <= 4_u64;
  requires i < rows^.len;
  requires rows^[i][k].len >= 1_u64;
  requires band(inside, short);
",
            "add `requires k < rows^[i].len;`",
        ),
        (
            "  define inside = k < rows^[i].len;
  define short = rows^[j].len <= 4_u64;
  requires i < rows^.len;
  requires rows^[i][k].len >= 1_u64;
  requires j < rows^.len;
  requires band(inside, short);
",
            "add `requires k < rows^[i].len;`",
        ),
    ] {
        let source = format!(
            "fn probe(rows: &[Slots<Slots<u8, 8>, 4>], i: u64, j: u64, k: u64) -> result: unit pure contract {{\n{contract}}} {{\n  return unit;\n}}\n{MAIN}"
        );
        let (failure, cited) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{contract}{failure}");
        assert_eq!(cited, "[k]", "{contract}{failure}");
        let text = format!("{failure}\n");
        assert!(
            text.contains(&format!("\n  mechanical_fix: {repair}")),
            "{contract}{text}"
        );
    }
}

/// [REL-4, OP-4] a subscript a postcondition or an invariant reads is
/// rejected at REL-6 with the relation's place and clause, and one the body
/// evaluates at OP-4.
#[test]
fn a_rejection_of_a_relation_s_subscript_cites_rel_6() {
    let probe = |contract: &str, body: &str| {
        format!(
            "fn probe(rows: &[Slots<u8, 8>], at: u64) -> result: u64 reads(rows){contract} {{\n{body}  return rows^.len;\n}}\n{MAIN}"
        )
    };
    for (source, place, clause) in [
        (
            probe(
                " contract {\n  ensures result <= rows^.len;\n  ensures result <= rows^[at].len;\n}",
                "",
            ),
            "Postcondition",
            "probe.wf:3:3 \"ensures result <= rows^[at].len;\"",
        ),
        (
            probe("", "  invariant row: rows^[at].len <= 8_u64;\n"),
            "LocalInvariant",
            "probe.wf:2:3 \"invariant row: rows^[at].len <= 8_u64;\"",
        ),
        (
            probe(
                "",
                "  for (\n    i in 0_u64..2_u64,\n    invariant row: rows^[at].len <= 8_u64\n  ) {\n  }\n",
            ),
            "LoopHeaderInvariant",
            "probe.wf:4:5 \"invariant row: rows^[at].len <= 8_u64\"",
        ),
    ] {
        let (failure, cited) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        assert_eq!(cited, "[at]", "{failure}");
        let text = format!("{failure}\n");
        assert!(text.contains(&format!("\n  place: {place}\n")), "{text}");
        assert!(text.contains(&format!("\n  clause: {clause}\n")), "{text}");
    }
    let (failure, _) = rejected(&probe("", "  let width = rows^[at].len;\n"));
    assert_eq!(failure.rule_id(), Some("OP-4"), "{failure}");
}

/// A generic function whose invariant scales `x <= y` by a factor equal to
/// the const generic `n`, with `steps` after the invariant's relation.
fn scaled_by_a_const_generic(steps: &str) -> String {
    format!(
        "fn scaled<const n: u64>(k: u64, x: u64, y: u64) -> r: unit pure contract {{
  requires k <= 100_u64;
  requires k == n;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
}} {{
  let sx = k * x;
  let sy = k * y;
  invariant ordered: sx <= sy{steps}
  return unit;
}}

fn top() -> r: unit pure {{
  let got = scaled::<3>(k: 3_u64, x: 1_u64, y: 2_u64);
  return got;
}}
{MAIN}"
    )
}

/// [FN-2, PRF-1, DIAG-5] whether a written certificate is redundant is a
/// judgment of the written body, as [OP-5]'s of a condition is, so it is
/// made at the symbolic instance and not again at a concrete one. The step
/// is needed there, where `n * x` is a product of two unknowns: without it
/// the generic body rejects. At `n = 3` the basis decides the target, and a
/// rejection there would have a repair, deleting the step, that the generic
/// body does not admit, so the function could be written in no way.
#[test]
fn a_certificate_the_generic_body_needs_is_not_redundant_at_a_concrete_instance() {
    let without = scaled_by_a_const_generic(";");
    let ((failure, _), decisions) = decisions(|| rejected(&without));
    assert_eq!(
        failure.rule_id(),
        Some("REL-6"),
        "without its step the symbolic instance rejects: {failure}"
    );
    assert_eq!(
        of(&decisions, "scaled::<n>"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
    let with = scaled_by_a_const_generic(" {\n    use k times (x <= y);\n  }");
    assert_accepted(&with);
}

/// [DIAG-1, DIAG-5, REL-6] the payload spells a datum as the writer writes
/// it, and only one with no source spelling in words; and a repair can be
/// carried out as it directs. The parameters `a` and `b` have their names
/// at a local invariant and at a loop's header, whether or not the body
/// read them before.
#[test]
fn an_invariant_s_rejection_spells_the_parameters_it_names() {
    let sources = [
        "  invariant same: a == b;\n",
        "  loop @once (\n    invariant same: a == b\n  ) {\n    break @once;\n  }\n",
    ];
    for body in sources {
        let source = format!(
            "fn probe(a: u64, b: u64) -> r: unit pure contract {{\n  requires a <= b;\n}} {{\n{body}  return unit;\n}}\n{MAIN}"
        );
        let (failure, _) = rejected(&source);
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        let text = format!("{failure}\n");
        assert!(
            text.contains("\n  instance: a == b\n") || text.contains("\n  instance: b == a\n"),
            "the instance names the two parameters: {text}"
        );
        assert!(
            !text.contains("held at entry"),
            "a named parameter is not described in words: {text}"
        );
    }
}

/// [DIAG-1, DIAG-5, REL-6] a value only the judged relation reads has its
/// name in the payload: a parameter a postcondition names, and a binding an
/// invariant names, which the repair's requirement does not name.
#[test]
fn a_value_only_the_judged_relation_reads_is_spelled_by_its_name() {
    let postcondition =
        "fn probe(b: u64) -> r: u64 pure contract {\n  ensures r <= b;\n} {\n  return 5_u64;\n}\n";
    let call = "fn five() -> r: u64 pure {\n  return 5_u64;\n}\n\nfn probe() -> r: unit pure {\n  let m = five();\n  invariant small: m <= 3_u64;\n  return unit;\n}\n";
    let overwritten = "struct Cell {\n  x: u64;\n}\n\nfn probe(c: &Cell) -> r: unit writes(c) {\n  let m = c^.x;\n  set c^.x = 5_u64;\n  invariant small: m <= 3_u64;\n  return unit;\n}\n";
    for (items, instance, requirement) in [
        (postcondition, "5_u64 <= b", Some("5_u64 <= b")),
        (call, "m <= 3_u64", None),
        (overwritten, "m <= 3_u64", Some("c^.x <= 3_u64")),
    ] {
        let (failure, _) = rejected(&format!("{items}{MAIN}"));
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        let text = format!("{failure}\n");
        assert!(
            text.contains(&format!("\n  instance: {instance}\n")),
            "{text}"
        );
        let offered = text.contains("to the function, so that each caller");
        assert_eq!(offered, requirement.is_some(), "{text}");
        if let Some(requirement) = requirement {
            assert!(
                text.contains(&format!("add `requires {requirement};`")),
                "{text}"
            );
        }
    }
}

/// [DIAG-1, DIAG-5, REL-3] a value only a callee's requirement reads is
/// spelled at the call by the callee's text over the arguments, in a relation
/// with a nested subscript too, and the guard
/// the repair writes with it admits the call.
#[test]
fn a_value_only_a_callee_s_requirement_reads_is_spelled_over_the_arguments() {
    let row = "&Array<Slots<u8, 8>, 9>";
    for (requirement, instance) in [
        ("a^[0_u64].len <= 3_u64", "b^[0_u64].len <= 3_u64"),
        (
            "a^[a^[0_u64].len].len <= 3_u64",
            "b^[b^[0_u64].len].len <= 3_u64",
        ),
    ] {
        let source = |effects: &str, body: &str| {
            format!(
                "fn narrow(a: {row}) -> r: u64 pure contract {{\n  requires {requirement};\n}} {{\n  return 0_u64;\n}}\n\nfn probe(b: {row}) -> r: u64 {effects} contract {{\n  requires forall held(k in 0_u64..0_u64): b^[k].len <= 3_u64;\n}} {{\n{body}  return 0_u64;\n}}\n{MAIN}"
            )
        };
        let (failure, _) = rejected(&source("pure", "  let w = narrow(a: b);\n"));
        assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
        let text = format!("{failure}\n");
        assert!(
            text.contains(&format!(
                "\n  clause: probe.wf:2:3 \"requires {requirement};\"\n"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("\n  instance: {instance}\n")),
            "{text}"
        );
        assert!(text.contains(&format!("if {instance} {{")), "{text}");
        let guarded = format!("  if {instance} {{\n    let w = narrow(a: b);\n  }}\n");
        assert_accepted(&source("reads(b)", &guarded));
    }
}

/// [DIAG-5, REL-3] a requirement is spelled as the entry names its values: a
/// subscript written with a local binding is required by the parameter the
/// binding took its value from.
#[test]
fn a_repair_s_requirement_names_no_local_binding() {
    let probe = |contract: &str| {
        format!(
            "fn probe(a: &Array<u8, 4>, x: u64) -> r: u8 reads(a){contract} {{\n  let t = x;\n  let read = a^[t];\n  return read;\n}}\n{MAIN}"
        )
    };
    let (failure, _) = rejected(&probe(""));
    assert_eq!(failure.rule_id(), Some("OP-4"), "{failure}");
    let text = format!("{failure}\n");
    assert!(text.contains("add `requires x < a^.len;`"), "{text}");
    assert_accepted(&probe(" contract {\n  requires x < a^.len;\n}"));
}

/// [DIAG-1, DIAG-5] a place's text names what its subscripts name: after `t`
/// is overwritten, `a^[t]` is no longer the element `v` was read from, and
/// where the function is entered there is no `t` to subscript with.
#[test]
fn a_place_is_spelled_only_while_its_subscripts_hold() {
    let overwritten = format!(
        "fn probe(a: &Array<u64, 4>, x: u64) -> r: unit reads(a) contract {{\n  requires x < 4_u64;\n}} {{\n  let t = x;\n  let v = a^[t];\n  set t = 0_u64;\n  invariant small: v <= 5_u64;\n  return unit;\n}}\n{MAIN}"
    );
    let (failure, _) = rejected(&overwritten);
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    let text = format!("{failure}\n");
    assert!(
        text.contains("\n  instance: v <= 5_u64\n") && !text.contains("a^[t]"),
        "{text}"
    );
}

/// [DIAG-5, REL-3] the length of an element subscripted by a local binding
/// is named by it where the bound is judged, and not in a requirement.
#[test]
fn a_repair_s_requirement_subscripts_by_no_local_binding() {
    let nested = format!(
        "fn probe(a: &Array<Array<u8, 4>, 4>, x: u64, i: u64) -> r: u8 reads(a) contract {{\n  requires x < 4_u64;\n}} {{\n  let t = x;\n  let read = a^[t][i];\n  return read;\n}}\n{MAIN}"
    );
    let (failure, _) = rejected(&nested);
    assert_eq!(failure.rule_id(), Some("OP-4"), "{failure}");
    let text = format!("{failure}\n");
    assert!(text.contains("\n  obligation: i < a^[t].len\n"), "{text}");
    assert!(!text.contains("requires i < a^[t]"), "{text}");
}

/// [FN-2, PRF-1] whether two steps state one comparison is a judgment of the written body too. The
/// last two steps differ where `n` is unknown and are one at `n = 3`, whose verdict is no ground to
/// change the generic body. [MSR-6] `n` is a value in a step at the symbolic instance, so the
/// checker decides that instance too.
#[test]
fn steps_a_concrete_argument_makes_one_are_not_repeated_there() {
    let source = format!(
        "fn scaled<const n: u64>(k: u64, x: u64, y: u64) -> r: unit pure contract {{
  requires n <= 100_u64;
  requires k <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
}} {{
  let kx = k * x;
  let ky = k * y;
  invariant ordered: kx + 2_u64 * x <= ky + 2_u64 * y + n + 3_u64 {{
    use k times (x <= y);
    use (x <= y + n);
    use (x <= y + 3_u64);
  }}
  return unit;
}}

fn top() -> r: unit pure {{
  let got = scaled::<3>(k: 3_u64, x: 1_u64, y: 2_u64);
  return got;
}}
{MAIN}"
    );
    let ((), decisions) = decisions(|| assert_accepted(&source));
    for function in ["scaled::<n>", "scaled::<3>"] {
        assert_eq!(
            of(&decisions, function),
            [&Decision::Decided { accepted: true }],
            "{decisions:?}"
        );
    }
}

/// `source` rejects at PRF-1 with `said`, at the symbolic instance of its
/// function `scaled` and not at the call that gives `n` a value.
fn rejects_at_the_symbolic_instance(source: &str, said: &str) {
    let ((failure, _), decisions) = decisions(|| rejected(source));
    assert_eq!(failure.rule_id(), Some("PRF-1"), "{failure}");
    let text = format!("{failure}\n");
    assert!(
        text.contains(said) && !text.contains("requested_at"),
        "{text}"
    );
    assert_eq!(
        of(&decisions, "scaled::<n>"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// [FN-2, PRF-1] a generic body is judged for redundancy at its symbolic
/// instance: a certificate the basis decides for every argument rejects.
#[test]
fn a_certificate_redundant_for_every_argument_rejects_at_the_symbolic_instance() {
    let source = format!(
        "fn scaled<const n: u64>(x: u64, y: u64) -> r: unit pure contract {{
  requires x <= n;
  requires x <= y;
}} {{
  invariant again: x <= y {{
    use (x <= y);
  }}
  return unit;
}}

fn top() -> r: unit pure {{
  let got = scaled::<3>(x: 1_u64, y: 2_u64);
  return got;
}}
{MAIN}"
    );
    rejects_at_the_symbolic_instance(&source, "\n  disposition: Redundant\n");
}

/// [FN-2, PRF-1] a generic body is judged for repeated steps at its symbolic
/// instance: a step it needs and writes twice rejects.
#[test]
fn a_step_a_generic_body_writes_twice_rejects_at_the_symbolic_instance() {
    let source =
        scaled_by_a_const_generic(" {\n    use k times (x <= y);\n    use k times (x <= y);\n  }");
    rejects_at_the_symbolic_instance(&source, "the step states what the earlier step");
}

/// [DIAG-5, REL-3] a requirement reads the entry state, so a repair offers
/// one only in the words of what the entry holds. After the two writes
/// `c^.x` holds what `c^.y` held at entry: `requires c^.x <= 5_u64` would
/// bound the overwritten value, and the relation would still reject, at a
/// local invariant and at a postcondition alike.
#[test]
fn a_repair_adds_no_requirement_on_a_place_the_body_overwrote() {
    let probe = |requirement: &str, postcondition: &str, invariant: &str| {
        let contract = format!("{requirement}{postcondition}");
        let contract = if contract.is_empty() {
            String::new()
        } else {
            format!(" contract {{\n{contract}}}")
        };
        format!(
            "struct Cell {{\n  x: u64;\n  y: u64;\n}}\n\nfn probe(c: &Cell) -> r: unit writes(c.x), writes(c.y){contract} {{\n  set c^.x = c^.y;\n  set c^.y = 0_u64;\n{invariant}  return unit;\n}}\n{MAIN}"
        )
    };
    let bound = "  requires c^.x <= 5_u64;\n";
    let entry = "  requires c^.y <= 5_u64;\n";
    for (postcondition, invariant) in [
        ("", "  invariant small: c^.x <= 5_u64;\n"),
        ("  ensures c^.x <= 5_u64;\n", ""),
    ] {
        assert_accepted(&probe(entry, postcondition, invariant));
        for requirement in ["", bound] {
            let source = probe(requirement, postcondition, invariant);
            let (failure, _) = rejected(&source);
            assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
            let text = format!("{failure}\n");
            assert!(
                !text.contains("requires c^.x <= 5_u64"),
                "the repair requires a bound on the value the body overwrote: {text}"
            );
        }
    }
}

/// [DIAG-5, REL-3] a repair's requirement, carried out as written, is
/// accepted: where the goal's value is computed through two local bindings,
/// and where it is computed from a place the body overwrites later. A
/// repair that offers no requirement is right too.
#[test]
fn a_requirement_a_repair_offers_for_a_computed_value_is_accepted() {
    let chain = |added: &str| {
        format!(
            "fn probe(a: &Array<u8, 4>, x: u64) -> r: u8 reads(a) contract {{\n  requires x <= 9_u64;\n{added}}} {{\n  let t = x;\n  let s = t + 1_u64;\n  let read = a^[s];\n  return read;\n}}\n{MAIN}"
        )
    };
    let overwritten = |added: &str| {
        format!(
            "struct Cell {{\n  x: u64;\n}}\n\nfn probe(c: &Cell) -> r: unit writes(c) contract {{\n  requires c^.x <= 9_u64;\n{added}}} {{\n  let m = c^.x + 1_u64;\n  set c^.x = 0_u64;\n  invariant small: m <= 3_u64;\n  return unit;\n}}\n{MAIN}"
        )
    };
    for (rule, program) in [
        ("OP-4", chain as fn(&str) -> String),
        ("REL-6", overwritten),
    ] {
        let source = program("");
        let (failure, _) = rejected(&source);
        assert_eq!(failure.rule_id(), Some(rule), "{failure}");
        let text = format!("{failure}\n");
        let Some((_, rest)) = text.split_once("add `requires ") else {
            continue;
        };
        let (requirement, _) = rest
            .split_once(";`")
            .expect("the requirement ends in a semicolon");
        let repaired = program(&format!("  requires {requirement};\n"));
        if let Err(again) = judge(&repaired) {
            panic!("`requires {requirement};` does not repair {text}: {again}");
        }
    }
}

/// [PRF-1, REL-6] a target its derived steps do not reach is no failure of
/// the certificate: the invariant rejects at the place that owes it.
#[test]
fn a_target_its_certificate_does_not_reach_rejects_at_rel_6() {
    let source = format!(
        "fn probe(n: u64, x: u64, y: u64) -> r: unit pure contract {{
  requires n <= 100_u64;
  requires x <= 100_u64;
  requires y <= 100_u64;
  requires x <= y;
}} {{
  let sx = n * x;
  let sy = n * y;
  invariant ordered: sx + 1_u64 <= sy {{
    use n times (x <= y);
  }}
  return unit;
}}
{MAIN}"
    );
    let ((failure, cited), decisions) = decisions(|| rejected(&source));
    assert_eq!(failure.rule_id(), Some("REL-6"), "{failure}");
    assert!(
        cited.contains("invariant ordered"),
        "{cited:?} in {failure}"
    );
    assert!(
        format!("{failure}\n").contains("\n  place: LocalInvariant\n"),
        "{failure}"
    );
    assert_eq!(
        of(&decisions, "probe"),
        [&Decision::Decided { accepted: false }],
        "{decisions:?}"
    );
}

/// [DIAG-4] a rejected certificate takes its place in the walk's order among
/// the other failures: before a subscript after it, and after one before it.
#[test]
fn a_rejected_certificate_is_ordered_among_the_other_failures() {
    let redundant = "  invariant small: i <= 9_u64 {\n    use (i <= 9_u64);\n  }\n";
    let subscript = "  let read = a^[i];\n";
    for (body, rule, kind) in [
        (
            format!("{redundant}{subscript}"),
            "PRF-1",
            "RejectedCertificate",
        ),
        (
            format!("{subscript}{redundant}"),
            "OP-4",
            "UnprovedObligation",
        ),
    ] {
        let source = format!(
            "fn probe(a: &Array<u8, 4>, i: u64) -> r: u8 reads(a) contract {{\n  requires i <= 9_u64;\n}} {{\n{body}  return read;\n}}\n{MAIN}"
        );
        let ((failure, _), decisions) = decisions(|| rejected(&source));
        assert_eq!(failure.rule_id(), Some(rule), "{failure}");
        assert_eq!(failure.kind_name(), Some(kind), "{failure}");
        assert_eq!(
            of(&decisions, "probe"),
            [&Decision::Decided { accepted: false }],
            "{decisions:?}"
        );
    }
}
