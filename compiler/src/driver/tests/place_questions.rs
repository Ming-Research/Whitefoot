//! The new checker's own answers to the questions about places [EFF-5,
//! REF-2, OP-11], one accepted and one rejected source for each form a
//! question has, read from the records and not from the verdict: a rejected
//! source's verdict may be another rule's, or the active checker's.

use std::path::Path;

use super::super::draft_rules::check_under;
use super::check;
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::semantic::kernel::sources::Slot;
use crate::semantic::kernel::state::recording::Recording;
use crate::{CompilerLimits, RuleSet, SourceInput};

/// Each question of `kind` in `source`, by whether the new checker proves
/// it, `None` where it is not answered, and the active checker's refusal.
pub(super) fn answers(name: &str, source: &[u8], kind: &str) -> (Vec<Option<bool>>, Option<String>) {
    let (answers, refusal) = answers_under(name, source, RuleSet::Active);
    let of_kind = answers.into_iter().filter(|(answered, _)| answered == kind).map(|(_, proved)| proved);
    (of_kind.collect(), refusal)
}

/// Each record of `source` with its kind, by whether the new checker proves
/// it, where the check judges the source under `rules`, and its refusal.
pub(super) fn answers_under(name: &str, source: &[u8], rules: RuleSet) -> (Vec<(String, Option<bool>)>, Option<String>) {
    let relations = Relations::start();
    let recording = Recording::judging_sources();
    let refusal = check_under(&[SourceInput::new(name, source)], CompilerLimits::default(), rules)
        .err()
        .map(|failure| failure.to_string());
    let (records, _) = recording.finish();
    drop(relations.finish());
    let mut answers = Vec::new();
    for record in &records {
        let Some(Ok(judged)) = &record.judged else {
            continue;
        };
        for (slot, kind) in judged.sources.answers.iter().zip(&judged.kinds) {
            let proved = match slot {
                Slot::One(answer) => Some(answer.outcome == Outcome::Proved),
                _ => None,
            };
            answers.push((format!("{kind:?}"), proved));
        }
    }
    (answers, refusal)
}

/// Why the questions of `kind` in `source` are not answered as `proved`
/// says: every one of them proved, or some one answered as not proved.
fn wrong(name: &str, source: &[u8], kind: &str, proved: bool) -> Option<String> {
    let (answers, refusal) = answers(name, source, kind);
    let right = !answers.is_empty()
        && if proved {
            answers.iter().all(|answer| *answer == Some(true))
        } else {
            answers.contains(&Some(false)) && !answers.contains(&None)
        };
    (!right).then(|| format!("{name}: {kind} questions answered {answers:?}, and proved is {proved}; the check: {refusal:?}"))
}

const CALL: &str = "CallSeparation";
const REFERENCE: &str = "ReferencePreservation";
const EXCHANGE: &str = "ExchangeSeparation";

/// Cases of the conformance suite, each with the kind of its questions and
/// whether they are proved.
const CASES: &[(&str, &str, bool)] = &[
    // Two arguments of a call.
    ("next/cases/own7-pos-inner-pair-below-unrelated-outer-indices", CALL, true),
    ("next/cases/own7-neg-inner-pair-not-proved-below-unrelated-outer-indices", CALL, false),
    ("cases/eff5-pos-paged-distinct-pages", CALL, true),
    // Two positions of one selection of a map's entries.
    ("cases/eff5-pos-one-selection-of-entries-passed-twice", CALL, true),
    // An argument beside a read of the callee's contract.
    ("cases/eff5-pos-contract-nested-index-separate", CALL, true),
    ("cases/eff5-neg-contract-nested-index-alias", CALL, false),
    ("cases/eff5-pos-contract-computed-index-separate", CALL, true),
    ("cases/eff5-neg-contract-computed-index-alias", CALL, false),
    // An argument beside the key set another argument's reference follows.
    ("cases/eff5-pos-key-set-selected-by-an-index-a-loop-keeps", CALL, true),
    ("cases/eff5-neg-key-set-selected-by-an-index-a-loop-rewrites", CALL, false),
    // A reference after a write, judged where the write is.
    ("cases/ref2-pos-bystander-preservation", REFERENCE, true),
    ("cases/ref2-neg-bystander-direct-write", REFERENCE, false),
    ("cases/ref2-neg-bystander-joined-target", REFERENCE, false),
    ("cases/ref2-neg-bystander-late-guard", REFERENCE, false),
    // A reference a loop binds again.
    ("cases/ref2-neg-loop-rebound-index-alias-read-after-write", REFERENCE, false),
    ("cases/ref2-neg-bystander-loop-backedge", REFERENCE, false),
    ("next/cases/ref2-neg-loop-cover-may-select-a-named-element", REFERENCE, false),
    // An element, a range or a page after a call that changes its window.
    ("cases/ref2-pos-slot-reference-after-user-length-ensures", REFERENCE, true),
    ("cases/ref2-neg-slot-reference-after-user-without-length-ensures", REFERENCE, false),
    ("cases/ref2-pos-range-reference-after-user-length-ensures", REFERENCE, true),
    ("cases/ref2-neg-range-reference-after-user-pop", REFERENCE, false),
    ("cases/ref2-pos-page-reference-after-user-length-ensures", REFERENCE, true),
    ("cases/ref2-neg-page-reference-after-user-shrink", REFERENCE, false),
    ("cases/ref2-neg-second-page-reference-after-user-shrink", REFERENCE, false),
    ("next/cases/ref2-pos-page-reference-from-two-formations-after-a-replacement", REFERENCE, true),
    ("cases/ref2-neg-page-reference-from-two-formations-after-shrink", REFERENCE, false),
    // The entries of a map after a write of a key set.
    ("cases/ref2-pos-entries-after-another-key-set-of-the-window-is-written", REFERENCE, true),
    ("cases/ref2-neg-entries-after-a-key-set-at-an-unproved-position-is-written", REFERENCE, false),
    ("cases/ref2-neg-entries-kept-from-the-round-before-while-this-rounds-index-differs", REFERENCE, false),
    ("next/cases/ref2-pos-entries-formed-again-each-round-beside-another-key-set", REFERENCE, true),
    ("cases/ref2-neg-entries-formed-again-each-round-beside-an-unproved-key-set", REFERENCE, false),
    // The two places of an exchange.
    ("cases/op11-pos-proved-separated-ancestors", EXCHANGE, true),
];

#[test]
fn each_form_of_question_is_answered_by_the_new_checker() {
    let suite = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance");
    let failures = CASES
        .iter()
        .filter_map(|(case, kind, proved)| {
            let source = std::fs::read(suite.join(format!("{case}.wf"))).unwrap_or_else(|error| panic!("{case}: {error}"));
            wrong(case, &source, kind, *proved)
        })
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{} cases:\n{}", failures.len(), failures.join("\n"));
}

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

const EXCHANGED: &str = "struct Node {
  value: u64;
  next: Option<Box<Node>>;
}

fn exchange(rows: &Array<Node, 2>, i: u64, j: u64) -> result: unit writes(rows) {
  if i <= j {
    if j < 2_u64 {
      let parent = &rows^[j];
      match parent^.next {
        Some(value: child) => {
          swap(first: &rows^[i], second: &child^.inner);
        }
        None() => {
        }
      }
    }
  }
  return unit;
}
";

/// [OP-11] an ancestor and what may lie below it are not exchanged.
#[test]
fn an_exchange_of_a_possible_ancestor_is_not_proved() {
    let source = format!("{EXCHANGED}{MAIN}");
    assert_eq!(wrong("exchange.wf", source.as_bytes(), EXCHANGE, false), None);
    let apart = source.replace("i <= j", "i < j");
    assert_eq!(wrong("exchange.wf", apart.as_bytes(), EXCHANGE, true), None);
}

const COPIED: &str = "struct Cell {
  value: u64;
}

fn reset(cells: &Array<Cell, 4>, at: u64) -> result: unit writes(cells[at]) contract {
  requires at < 4_u64;
} {
  set cells^[at] = Cell(value: 0_u64);
  return unit;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 reads(cells), writes(cells[j]) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  let kept = &cells^[i].value;
  reset(cells: cells, at: j);
  let again = kept;
  return again^;
}
";

/// [REF-2] a copy made after the event, and a second use, wait on the same
/// judgment of the reference the event met.
#[test]
fn a_copy_or_a_second_use_after_an_event_waits_on_the_events_judgment() {
    let copied = format!("{COPIED}{MAIN}");
    let twice = copied.replace("  let again = kept;\n  return again^;", "  let once = kept^;\n  return once +wrap kept^;");
    for source in [copied, twice] {
        assert_eq!(wrong("copied.wf", source.as_bytes(), REFERENCE, true), None);
        let unproved = source.replace("  requires i != j;\n", "");
        assert_eq!(wrong("copied.wf", unproved.as_bytes(), REFERENCE, false), None);
    }
}

/// [OWN-7] the active checker still refuses two places whose indices are read
/// from elements, whether or not they are proved distinct: only the draft
/// compares them.
#[test]
fn the_active_checker_keeps_its_verdict_on_indices_read_from_elements() {
    let suite = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
        .join("tests/conformance/next/cases");
    for case in [
        "eff5-pos-elements-selected-by-distinct-elements",
        "eff5-neg-elements-selected-by-elements-not-proved-distinct",
        "eff5-neg-joined-argument-with-one-index-from-an-element",
    ] {
        let source = std::fs::read(suite.join(format!("{case}.wf"))).unwrap_or_else(|error| panic!("{case}: {error}"));
        let failure = check(&[SourceInput::new(case, &source)], CompilerLimits::default())
            .expect_err("the active checker refuses the case");
        assert_eq!(failure.rule_id(), Some("EFF-5"), "{case}: {failure}");
    }
}
