use crate::{SemanticIssueKind, SemanticOutcome, SemanticRule};

use super::super::kernel::sources::obligations::{OwnKind, RecordKind};
use super::super::model::{CheckedExpression, CheckedIntegerOperation, CheckedStatement};
use super::judged::{Owed, accepted_judgment};
use super::{assert_rule, with_semantics};

#[test]
fn retains_each_mode_and_rejects_unsigned_types() {
    let source = br#"fn main() -> status: std::process::ExitStatus pure {
  let wrapped = iabs.wrap(-128_i8);
  let exact = iabs(-42_i16);
  let absolute_value_is_defined = iabs.defined(-42_i64);
  let absolute_result = iabs.checked(-42_i32);
  return std::process::exit_status(code: 0_u8);
}
"#;
    with_semantics(source, |outcome| {
        let SemanticOutcome::Complete(checked) = outcome else {
            panic!("integer absolute-value family must check: {outcome:?}");
        };
        let operations = checked.data.functions[0]
            .body
            .as_deref()
            .expect("WF body")
            .iter()
            .filter_map(|statement| match statement {
                CheckedStatement::Let {
                    value: CheckedExpression::IntegerOperation { operation, .. },
                    ..
                } => Some(*operation),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            operations,
            [
                CheckedIntegerOperation::AbsoluteWrap,
                CheckedIntegerOperation::AbsoluteExact,
                CheckedIntegerOperation::AbsoluteDefined,
                CheckedIntegerOperation::AbsoluteChecked,
            ]
        );
    });

    assert_rule(
        b"fn main() -> status: std::process::ExitStatus pure {\n  let value = iabs.wrap(1_u8);\n  return std::process::exit_status(code: 0_u8);\n}\n",
        SemanticRule::Op7,
        SemanticIssueKind::invalid_operation(),
    );
}

#[test]
fn active_invariant_excludes_the_signed_minimum_from_exact_absolute_value() {
    let source = br#"fn magnitudes(floor: i32, limit: u64) -> result: unit pure contract {
  requires -2147483647_i32 <= floor;
  requires floor <= 100_i32;
  requires limit <= 10_u64;
} {
  let value = floor;
  for @items (
    i in 0_u64..limit,
    invariant above_minimum: floor <= value,
    invariant progress: value <= floor + i
  ) {
    let magnitude = iabs(value);
    set value = value + 1_i32;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = accepted_judgment(source, "magnitudes");
    let domains = judged
        .operations
        .iter()
        .filter(|goal| {
            matches!(
                goal.owed,
                Owed::Record(RecordKind::IntegerDomain) | Owed::Own(OwnKind::IntegerDomain)
            )
        })
        .collect::<Vec<_>>();
    assert!(
        !domains.is_empty() && domains.iter().all(|goal| goal.discharged),
        "{domains:?}"
    );
}
