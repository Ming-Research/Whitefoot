//! Loops that carry several accumulators [PAR-2]: the reference is the
//! sequential meaning of the loop, in which the halves of a range combine per
//! accumulator only while nothing but its own update reads a running value.

use super::{assert_answers, ledger_of};

/// `entries` adds the running total of
/// `contexts`, so two halves of the range cannot be combined.
const SUM_DEPENDENT: &[u8] = b"struct Counts {
  contexts: u64;
  paragraphs: u64;
  entries: u64;
}

fn sum_dependent(results: &[Counts]) -> counts: Counts reads(results) {
  let count = results^.len;
  let contexts = 0_u64;
  let paragraphs = 0_u64;
  let entries = 0_u64;
  for (k in 0_u64..count) {
    let got = results^[k];
    set contexts = contexts +sat got.contexts;
    set paragraphs = paragraphs +sat got.paragraphs;
    set entries = entries +sat contexts;
  }
  return Counts(contexts: contexts, paragraphs: paragraphs, entries: entries);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Each accumulator adds one field of its own
/// element and none reads another.
const SUM_NATURAL: &[u8] = b"struct Counts {
  contexts: u64;
  paragraphs: u64;
  entries: u64;
}

fn sum_natural(results: &[Counts]) -> counts: Counts reads(results) {
  let count = results^.len;
  let contexts = 0_u64;
  let paragraphs = 0_u64;
  let entries = 0_u64;
  for (k in 0_u64..count) {
    let got = results^[k];
    set contexts = contexts +sat got.contexts;
    set paragraphs = paragraphs +sat got.paragraphs;
    set entries = entries +sat got.entries;
  }
  return Counts(contexts: contexts, paragraphs: paragraphs, entries: entries);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// The same increment reaching the other accumulator through a local.
const DEPENDENT_THROUGH_A_LOCAL: &[u8] = b"fn main() -> status: std::process::ExitStatus pure {
  let first = 0_u64;
  let second = 0_u64;
  let third = 0_u64;
  for @dep (i in 0_u64..16_u64) {
    set first = first +sat i;
    let seen = first;
    set second = second +sat seen;
    set third = third +sat i;
  }
  return std::process::exit_status(code: 0_u8);
}
";

/// Two accumulators, each read by its own update alone, in the inner loop of a
/// nest, and a second accumulator of the same nest that reads the first.
fn nest(second: &str) -> String {
    format!(
        "fn main() -> status: std::process::ExitStatus pure {{
  let first = 0_u64;
  let second = 0_u64;
  for @rows (r in 0_u64..4_u64) {{
    for @cols (c in 0_u64..4_u64) {{
      set first = first +sat c;
      set second = second +sat {second};
    }}
  }}
  return std::process::exit_status(code: 0_u8);
}}
"
    )
}

#[test]
fn a_loop_of_accumulators_read_only_by_their_own_updates_is_granted() {
    assert_answers(
        &ledger_of("sum_natural.wf", SUM_NATURAL),
        &[(
            "PAR-2",
            12,
            "granted; accumulates `set contexts = contexts +sat got.contexts;` (sum_natural.wf:14) by `+sat`, `set paragraphs = paragraphs +sat got.paragraphs;` (sum_natural.wf:15) by `+sat`, `set entries = entries +sat got.entries;` (sum_natural.wf:16) by `+sat`",
        )],
    );
}

/// The answer names the update and the read of it that meet, whether the read
/// stands in the other update or in a local before it.
#[test]
fn a_loop_whose_accumulator_is_read_outside_its_update_is_not_granted() {
    for (name, source, line, pair) in [
        (
            "sum_dependent.wf",
            SUM_DEPENDENT,
            12,
            "`set contexts = contexts +sat got.contexts;` (sum_dependent.wf:14) and the read `contexts` (sum_dependent.wf:16)",
        ),
        (
            "dependent_local.wf",
            DEPENDENT_THROUGH_A_LOCAL,
            5,
            "`set first = first +sat i;` (dependent_local.wf:6) and the read `first` (dependent_local.wf:7)",
        ),
    ] {
        let ledger = ledger_of(name, source);
        let answer = super::ledger_answer(&ledger, "PAR-2", line);
        assert!(
            answer.starts_with(&format!("not granted: the write {pair} meet")),
            "{answer}"
        );
    }
}

/// Each loop of a nest is judged on its own, and the read refuses both.
#[test]
fn a_nest_is_judged_at_each_loop() {
    for (second, granted) in [("c", true), ("first", false)] {
        let ledger = ledger_of("nest.wf", nest(second).as_bytes());
        for line in [4, 5] {
            let answer = super::ledger_answer(&ledger, "PAR-2", line);
            assert_eq!(
                answer.starts_with("granted; "),
                granted,
                "{second}, line {line}: {answer}"
            );
        }
    }
}
