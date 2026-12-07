//! Temporary probe of item 487: each test lists the in-scope cases of its part
//! whose verdict under the draft's rules differs from the manifest's.

use std::path::Path;

use whitefoot::CompilationFailure;

use super::super::corpus::{self, DiagnosticCoordinate, Expectation, Span, Verdict};
use super::failure_verdict;
use super::ledger::check_under_draft;

fn want(expect: &Expectation) -> String {
    match expect {
        Expectation::Accept => "accept".to_owned(),
        Expectation::Run(exit) => format!("run {exit}"),
        Expectation::Reject(rule) => rule.clone(),
        Expectation::RejectDiagnostics(diagnostics) => diagnostics
            .iter()
            .map(|diagnostic| diagnostic.rule.clone())
            .collect::<Vec<_>>()
            .join("+"),
        Expectation::Unsupported => "unsupported".to_owned(),
    }
}

fn got(id: &str, result: &Result<(), CompilationFailure>) -> String {
    match result {
        Ok(()) => "accept".to_owned(),
        Err(failure) => {
            let text = failure.to_string();
            let first = text.lines().next().unwrap_or_default();
            let first = first.strip_prefix(&format!("{id}.wf:")).unwrap_or(first);
            let count = failure.diagnostics().count();
            format!(
                "{:?}{} {}",
                failure.kind(),
                if count > 1 { format!(" x{count}") } else { String::new() },
                first.chars().take(90).collect::<String>()
            )
        }
    }
}

fn differs(expect: &Expectation, span: Option<Span>, reached: &Verdict) -> bool {
    let expect = match expect {
        Expectation::Run(_) => &Expectation::Accept,
        other => other,
    };
    let spanned = span.is_none_or(|span| {
        matches!(reached, Verdict::Reject(reached)
            if reached.len() == 1
                && reached[0].coordinate == Some(DiagnosticCoordinate {
                    source_ordinal: 0,
                    byte_start: span.start,
                    byte_end: span.end,
                }))
    });
    !(expect.matched_by(reached) && spanned)
}

fn judged(directory: &Path, cases: &[(String, Expectation, Option<Span>)]) -> Vec<String> {
    let mut lines = Vec::new();
    for (id, expect, span) in cases {
        let result = check_under_draft(directory, id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        if differs(expect, *span, &reached) {
            lines.push(format!("{id} | want {} | got {}", want(expect), got(id, &result)));
        }
    }
    lines
}

fn report(run: &str, part: usize, total: usize, lines: &[String]) {
    assert!(
        lines.is_empty(),
        "run {run} part {part}: {} of {total} differ\n{}",
        lines.len(),
        lines.join("\n")
    );
}

const PARTS: usize = 4;

fn run_scope(part: usize) {
    let scope = include_str!("draft_runs/scope.txt")
        .lines()
        .collect::<std::collections::BTreeSet<_>>();
    let cases = corpus::load()
        .into_iter()
        .filter(|case| scope.contains(case.id.as_str()))
        .enumerate()
        .filter(|(index, _)| index % PARTS == part)
        .map(|(_, case)| (case.id, case.expect, case.span))
        .collect::<Vec<_>>();
    let lines = judged(&corpus::corpus_directory().join("cases"), &cases);
    report("scope", part, cases.len(), &lines);
}

#[test]
fn probe_scope_0() {
    run_scope(0)
}
#[test]
fn probe_scope_1() {
    run_scope(1)
}
#[test]
fn probe_scope_2() {
    run_scope(2)
}
#[test]
fn probe_scope_3() {
    run_scope(3)
}
