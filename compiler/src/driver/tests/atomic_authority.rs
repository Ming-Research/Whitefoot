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
    assert_eq!(
        usize::try_from(span.start().value()).unwrap(),
        start,
        "{failure}"
    );
    assert_eq!(
        usize::try_from(span.end().value()).unwrap(),
        start + place.len(),
        "{failure}"
    );
}

/// Both operands are writes even when the exchange leaves storage unchanged.
/// With one handle, the target-count check cannot mask the operand check.
#[test]
fn exchange_marks_the_first_read_only_operand() {
    let source = "fn work(h: SharedRead<Box<u8>>, local: Box<u8>) -> result: unit pure waits {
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
            "fn work(h: SharedRead<Box<u8>>) -> result: unit pure waits {{\n  atomic state = &h {{\n{alias}    let taken = move {target}^;\n  }}\n  return unit;\n}}\n"
        );
        let failure = rejected(&source, "SHARE-2", "ReadonlyWriteTarget");
        marks(&failure, &source, "move ", &format!("{target}^"));
        rejected(
            &source.replace("SharedRead", "Shared"),
            "OWN-1",
            "MoveThroughReference",
        );
    }
}

/// [EXEC-2, PRE-1] A last close transfers the value out of the old object.
/// Check the detached store and the read of a new object independently of
/// write authority inside atomic. The three results distinguish a non-last
/// close (0), an observed false (1) and an observed true (2).
#[test]
fn close_edit_and_share_a_cancellation_state() {
    let source = "alias CancelState = std::time::CancelState;

fn work(h: Shared<CancelState>) -> result: u8 pure waits {
  match shared_close::<CancelState>(shared: move h) {
    None() => {
      return 0_u8;
    }
    Some(value: owned) => {
      set owned.fired = True();
      let fresh = shared_new::<CancelState>(value: move owned);
      let view = shared_read::<CancelState>(shared: &fresh);
      atomic s = &view {
        if s^.fired {
          return 2_u8;
        }
      }
      return 1_u8;
    }
  }
}
";
    for program in [source.to_owned(), source.replace("True()", "False()")] {
        check(
            &[SourceInput::new("close.wf", program.as_bytes())],
            CompilerLimits::default(),
        )
        .expect(&program);
    }
}
