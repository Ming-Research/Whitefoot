//! [OWN-7, SHARE-2] each state an atomic statement opens is a root of its
//! own, so a write to a state of a type parameter reaches no place of the
//! cancellation state beside it, whatever type the parameter stands for.

use super::{assert_accepted, rejected};

/// A generic update beside a fired cancellation, with `before` and `after`
/// around the write of the whole ordinary state.
fn update(before: &str, after: &str) -> String {
    format!(
        "fn require_same(left: Bool, right: Bool) -> result: unit pure contract {{
  requires left == right;
}} {{
  return unit;
}}

fn put<T: drop>(object: &Shared<T>, stop: &SharedRead<std::time::CancelState>, value: T) -> result: unit reads(object), reads(stop) waits {{
  let fresh = move value;
  let yes = True();
  atomic inside = &object^, state = &stop^ when state^.fired {{
{before}    swap(first: inside, second: &fresh);
    require_same(left: {after}, right: yes);
  }}
  return unit;
}}

fn main() -> status: std::process::ExitStatus pure waits {{
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let stop = std::time::cancel_state(watch: &watch);
  std::time::cancel_fire(source: &source);
  let number = shared_new::<u8>(value: 0_u8);
  put::<u8>(object: &number, stop: &stop, value: 2_u8);
  return std::process::exit_status(code: 0_u8);
}}
"
    )
}

#[test]
fn a_write_to_a_generic_state_keeps_the_guards_fact_of_a_cancellation() {
    assert_accepted(&update("", "state^.fired"));
}

#[test]
fn a_write_to_a_generic_state_keeps_a_reference_into_a_cancellation() {
    assert_accepted(&update("    let flag = &state^.fired;\n", "flag^"));
}

/// The write still ends what is known of its own root: the same statement
/// with one struct state, whose replacement takes its flag's fact away.
#[test]
fn a_write_to_a_state_ends_the_guards_fact_of_that_state() {
    let source = "struct Row {
  ready: Bool;
}

fn require_same(left: Bool, right: Bool) -> result: unit pure contract {
  requires left == right;
} {
  return unit;
}

fn put(object: &Shared<Row>, value: Row) -> result: unit reads(object) waits {
  let fresh = move value;
  let yes = True();
  atomic inside = &object^ when inside^.ready {
    swap(first: inside, second: &fresh);
    require_same(left: inside^.ready, right: yes);
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";
    let (failure, cited) = rejected(source);
    assert!(cited.contains("require_same"), "{cited}: {failure}");
}
