//! Temporary probe of item 460, removed in the commit after its run: which
//! verdict main's checker gives the examples of items 216 and 217. Each
//! example has one test per possible verdict, so exactly one of each pair
//! passes; the control shows the harness reaches fact invalidation.

use crate::{SemanticOutcome, SemanticRule};

use super::{assert_accepts, assert_rule_kind, with_semantics};

const OUTER_INDEX_STRICT: &str = "fn probe(rows: &[Slots<Slots<u8, 8>, 8>], a: u64, b: u64, k: u64, l: u64, m: u64) -> result: u8 writes(rows) contract {
  requires a < rows^.len;
  requires b < rows^.len;
  requires k < l;
  requires k < rows^[a].len;
  requires l < rows^[b].len;
  requires m < rows^[b][l].len;
} {
  doc \"Probe of item 216: the write to rows[a][k] and the read of rows[b][l] differ in their outer index and are separated by k < l.\";
  set rows^[a][k] = slots_new::<u8, 8>();
  let value = rows^[b][l][m];
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  doc \"Checking probe.\";
  return std::process::exit_status(code: 0_u8);
}
";

const SWAP_FIELD_TARGETS: &str = "nocopy struct Token {
  v: u8;
}

struct Row {
  a: u8;
  b: Token;
}

fn exchange(rows: &[Row], i: u64, j: u64) -> result: unit writes(rows) contract {
  requires i < rows^.len;
  requires j < rows^.len;
} {
  doc \"Probe of item 217: the two targets end in the field b and differ only in their index step.\";
  swap(first: &rows^[i].b, second: &rows^[j].b);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  doc \"Checking probe.\";
  return std::process::exit_status(code: 0_u8);
}
";

fn weak() -> String {
    let weak = OUTER_INDEX_STRICT.replace("requires k < l;", "requires k <= l;");
    assert_ne!(weak, OUTER_INDEX_STRICT);
    weak
}

fn rejected(source: &str) -> bool {
    with_semantics(source.as_bytes(), |outcome| {
        matches!(outcome, SemanticOutcome::SourceIssue { .. })
    })
}

#[test]
fn outer_index_strict_is_accepted() {
    assert_accepts(OUTER_INDEX_STRICT.as_bytes());
}

#[test]
fn outer_index_strict_is_rejected_by_op4() {
    assert_rule_kind(OUTER_INDEX_STRICT.as_bytes(), SemanticRule::Op4, |_| true);
}

#[test]
fn outer_index_weak_is_accepted() {
    assert_accepts(weak().as_bytes());
}

#[test]
fn outer_index_weak_is_rejected_by_op4() {
    assert_rule_kind(weak().as_bytes(), SemanticRule::Op4, |_| true);
}

#[test]
fn swap_field_targets_is_accepted() {
    assert_accepts(SWAP_FIELD_TARGETS.as_bytes());
}

#[test]
fn swap_field_targets_is_rejected() {
    assert!(rejected(SWAP_FIELD_TARGETS));
}

#[test]
fn swap_field_targets_is_rejected_by_op11() {
    assert_rule_kind(SWAP_FIELD_TARGETS.as_bytes(), SemanticRule::Op11, |_| true);
}

/// The same-base case of PR 453 (`ent5-pos-disjoint-nested-symbolic-index-write`
/// with `i <= j` in place of `i < j`, as `ent5-neg-overlapping-symbolic-index-write`
/// is): its rejection shows the harness reaches fact invalidation.
#[test]
fn same_base_weak_control_is_rejected_by_op4() {
    let source = "fn probe(rows: &[Slots<Slots<u8, 8>, 8>], i: u64, j: u64, k: u64) -> result: u8 writes(rows) contract {
  requires rows^.len >= 1_u64;
  requires i <= j;
  requires j < rows^[0_u64].len;
  requires k < rows^[0_u64][i].len;
} {
  doc \"Control.\";
  set rows^[0_u64][j] = slots_new::<u8, 8>();
  let value = rows^[0_u64][i][k];
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  doc \"Control.\";
  return std::process::exit_status(code: 0_u8);
}
";
    assert_rule_kind(source.as_bytes(), SemanticRule::Op4, |_| true);
}

/// The same-base strict case is accepted today, so the strict probe's
/// verdict is not a property of the harness.
#[test]
fn same_base_strict_control_is_accepted() {
    let source = "fn probe(rows: &[Slots<Slots<u8, 8>, 8>], i: u64, j: u64, k: u64) -> result: u8 writes(rows) contract {
  requires rows^.len >= 1_u64;
  requires i < j;
  requires j < rows^[0_u64].len;
  requires k < rows^[0_u64][i].len;
} {
  doc \"Control.\";
  set rows^[0_u64][j] = slots_new::<u8, 8>();
  let value = rows^[0_u64][i][k];
  return value;
}

fn main() -> status: std::process::ExitStatus pure {
  doc \"Control.\";
  return std::process::exit_status(code: 0_u8);
}
";
    assert_accepts(source.as_bytes());
}
