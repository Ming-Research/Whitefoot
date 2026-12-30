//! [DIAG-4] Distinguish the refusal of an operation through an atomic
//! binding from a refusal at the handle or at an enclosing move.

use super::{CompilationFailureKind, CompilationStage, CompilerLimits, SourceInput, check};
use crate::CompilationFailure;

fn rejected(source: &str, rule: &str, kind: &str) -> CompilationFailure {
    let failure = check(
        &[SourceInput::new("authority.wf", source.as_bytes())],
        CompilerLimits::default(),
    )
    .expect_err(source);
    assert_eq!(failure.kind(), CompilationFailureKind::Source, "{failure}");
    assert_eq!(failure.stage(), CompilationStage::Semantics, "{failure}");
    assert_eq!(failure.rule_id(), Some(rule), "{failure}");
    assert_eq!(failure.diagnostics().count(), 1, "{failure}");
    assert!(failure.to_string().contains(kind), "{failure}");
    failure
}

fn marks(failure: &CompilationFailure, source: &str, before: &str, place: &str) {
    let start = source.find(before).expect(source) + before.len();
    assert!(source[start..].starts_with(place), "{source}");
    let span = failure.source_coordinate().expect("the offending place");
    assert_eq!(usize::try_from(span.start().value()).unwrap(), start, "{failure}");
    assert_eq!(usize::try_from(span.end().value()).unwrap(), start + place.len(), "{failure}");
}

/// Both operands are writes even when the exchange leaves storage unchanged.
/// With one handle, the target-count check cannot mask the operand check.
#[test]
fn exchange_marks_the_first_read_only_operand() {
    let source = "fn main(h: SharedRead<Box<u8>>, local: Box<u8>) -> result: unit pure waits {
  atomic state = &h {
    swap(first: state, second: state);
  }
  return unit;
}
";
    let writable = source.replace("SharedRead", "Shared");
    check(
        &[SourceInput::new("authority.wf", writable.as_bytes())],
        CompilerLimits::default(),
    )
    .expect("an equal-place exchange of writable noncopy state is admitted");
    for (program, before) in [
        (source.to_owned(), "first: "),
        (source.replace("first: state", "first: &local"), "second: "),
    ] {
        let failure = rejected(&program, "SHARE-2", "ReadonlyWriteTarget");
        marks(&failure, &program, before, "state");
    }
}

/// [OWN-1] defers consumption through a read-only binding to [SHARE-2].
/// Both the binding and its alias are written as dereferences.
#[test]
fn consumption_reports_the_authority_of_the_resolved_state() {
    for (alias, target) in [("", "state"), ("    let view = &state^;\n", "view")] {
        let source = format!(
            "fn main(h: SharedRead<Box<u8>>) -> result: unit pure waits {{\n  atomic state = &h {{\n{alias}    let taken = move {target}^;\n  }}\n  return unit;\n}}\n"
        );
        let failure = rejected(&source, "SHARE-2", "ReadonlyWriteTarget");
        marks(&failure, &source, "move ", &format!("{target}^"));
        rejected(&source.replace("SharedRead", "Shared"), "OWN-1", "MoveThroughReference");
    }
}
