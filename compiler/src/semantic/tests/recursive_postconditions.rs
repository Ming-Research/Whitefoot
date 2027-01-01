//! Same-component induction hypotheses preserve the ordinary call boundary.

use super::assert_rule_kind;
use super::postconditions::assert_complete;
use crate::{SemanticIssueKind, SemanticRule};

const CALLBACK: &str = r#"interface Identity {
  fn get(value: i32) -> result: i32 pure contract {
    ensures result == value;
  };
}

fn apply<interface Identity>(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  let selected = Identity::get(value: value);
  return selected;
}

fn actual(value: i32) -> result: i32 pure contract {
  ensures result == value;
} {
  cycle(value: value);
  return value;
}

binding Selected : Identity {
  get = actual;
}

fn cycle(value: i32) -> result: unit pure {
  let ignored = apply::<Selected>(value: value);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  let ignored = apply::<Selected>(value: 1_i32);
  return std::process::exit_status(code: 0_u8);
}
"#;

#[test]
fn a_postcondition_an_actual_does_not_establish_is_refused_in_its_recursive_component() {
    let source = CALLBACK.replace("  return value;", "  return 0_i32;");
    assert_rule_kind(source.as_bytes(), SemanticRule::Rel6, |kind| {
        matches!(
            kind,
            SemanticIssueKind::UndischargedRelation {
                place: crate::RelationPlace::Postcondition,
                ..
            }
        )
    });
}

#[test]
fn recursive_generic_instances_prove_their_written_relations() {
    let source = br#"fn repeat<T: Int>(value: T, depth: u64) -> result: T pure contract {
  ensures result == value;
} {
  if 0_u64 < depth {
    let next_depth = depth - 1_u64;
    let inner = repeat::<T>(value: value, depth: next_depth);
    return inner;
  }
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  let small = repeat::<i32>(value: 7_i32, depth: 2_u64);
  let wide = repeat::<u64>(value: 9_u64, depth: 2_u64);
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_complete(source);
}
