//! [STATE-5] a counted loop's binder has a value of its own at the header,
//! whether or not a path returns there. Every loop here ends its body in a
//! loop that never leaves, so in order only the first iteration runs: the
//! body reads an arbitrary value of the range, while the base batch of the
//! header's invariants reads the lower endpoint's.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::Slot;
use super::super::derivation::One;
use super::super::obligations::{OwnKind, RecordKind};
use super::{answer_of, with_sources_of};

const SPIN: &str = "    loop @spin {\n      let idle = 0_u64;\n    }\n";

/// `probe` over `count` and `data`: its requirement, the statement before the
/// loop, the header, and the body before the loop that never leaves.
fn endless(requirement: &str, before: &str, header: &str, body: &str) -> String {
    let row = if body.contains("data^[") {
        "reads(data)"
    } else {
        "pure"
    };
    format!(
        "fn probe(count: u64, data: &[u64]) -> result: unit {row} contract {{\n  requires {requirement};\n}} {{\n{before}  for ({header}) {{\n{body}{SPIN}  }}\n  return unit;\n}}\n"
    )
}

/// Whether the only record of `kind` in `items` is proved.
fn proved(items: &str, kind: RecordKind) -> bool {
    let mut outcome = None;
    with_sources_of(
        items,
        "probe",
        &mut One::new(Shortcuts::On),
        |kept, _, sources| {
            outcome = Some(answer_of(kept, sources, kind).outcome.clone());
        },
    );
    match outcome {
        Some(Outcome::Proved) => true,
        Some(Outcome::Open { .. } | Outcome::Refuted) => false,
        other => panic!("proved or not: {other:?} in {items}"),
    }
}

/// Whether the header invariant's record is proved at its one input, the
/// entry.
fn proved_at_entry(items: &str) -> bool {
    let mut outcomes = Vec::new();
    with_sources_of(
        items,
        "probe",
        &mut One::new(Shortcuts::On),
        |_, _, sources| {
            for slot in &sources.answers {
                if let Slot::Inputs(inputs) = slot {
                    outcomes.extend(inputs.iter().map(|(_, answer)| answer.outcome.clone()));
                }
            }
        },
    );
    let [outcome] = outcomes.as_slice() else {
        panic!("one invariant at one input: {outcomes:?} in {items}");
    };
    *outcome == Outcome::Proved
}

/// [STATE-5, OP-4] the body's subscript reads the binder's own value: a
/// length of at least 1 does not bound it, and the upper endpoint does. In
/// overlapped execution the second iteration reads `data^[1]` before the
/// first is known never to finish [PAR-2].
#[test]
fn a_body_that_never_completes_reads_no_first_value_of_the_binder() {
    for (requirement, bounded) in [("1_u64 <= data^.len", false), ("count <= data^.len", true)] {
        let items = endless(
            requirement,
            "",
            "k in 0_u64..count",
            "    let v = data^[k];\n",
        );
        assert_eq!(proved(&items, RecordKind::Bounds), bounded, "{requirement}");
    }
}

/// [STATE-5, PRF-1] nor does an invariant of the body hold at the lower
/// endpoint's value alone; the one the header test gives does.
#[test]
fn an_invariant_of_a_body_that_never_completes_holds_for_every_binder() {
    for (relation, holds) in [("k <= 0_u64", false), ("k < count", true)] {
        let items = endless(
            "1_u64 <= data^.len",
            "",
            "k in 0_u64..count",
            &format!("    invariant first: {relation};\n"),
        );
        assert_eq!(
            proved(&items, RecordKind::LocalInvariant),
            holds,
            "{relation}"
        );
    }
}

/// [STATE-5, OP-17] the binder is at least the lower endpoint in the body,
/// so its predecessor is defined where the lower endpoint is 1 and not where
/// it is 0.
#[test]
fn the_binder_of_a_body_that_never_completes_keeps_its_range() {
    for (lower, defined) in [(1, true), (0, false)] {
        let items = endless(
            "1_u64 <= data^.len",
            "",
            &format!("k in {lower}_u64..count"),
            "    let before = k - 1_u64;\n",
        );
        assert_eq!(
            proved(&items, RecordKind::IntegerDomain),
            defined,
            "from {lower}"
        );
    }
}

/// [STATE-5, REL-3] the base batch reads the binder at the lower endpoint's
/// value: what relates a variable's value before the loop to it holds there,
/// and what the lower endpoint does not satisfy does not.
#[test]
fn the_base_batch_of_a_body_that_never_completes_reads_the_lower_endpoint() {
    for (relation, holds) in [
        ("done == k", true),
        ("k == 0_u64", true),
        ("k == 1_u64", false),
    ] {
        let items = endless(
            "1_u64 <= data^.len",
            "  let done = 0_u64;\n",
            &format!("\n    k in 0_u64..count,\n    invariant first: {relation}\n  "),
            "",
        );
        assert_eq!(proved_at_entry(&items), holds, "{relation}");
    }
    let items = endless(
        "count <= data^.len",
        "",
        "\n    k in 0_u64..count,\n    invariant forall low(x in 0_u64..k): data^[x] < 1_u64\n  ",
        "",
    );
    with_sources_of(
        &items,
        "probe",
        &mut One::new(Shortcuts::On),
        |_, _, sources| {
            let outcomes = sources
                .own_goals()
                .filter(|own_goal| own_goal.kind == OwnKind::RangeHeaderInvariant)
                .map(|own_goal| own_goal.answer.outcome.clone())
                .collect::<Vec<_>>();
            assert_eq!(
                outcomes,
                [Outcome::Proved],
                "no element lies below the lower endpoint"
            );
        },
    );
}

/// [STATE-5] a header invariant proved at the entry is a fact of the body's
/// binder: written at the header, `k == 0` bounds the subscript that nothing
/// else does.
#[test]
fn a_header_invariant_of_the_first_value_is_a_fact_of_the_body() {
    let items = endless(
        "1_u64 <= data^.len",
        "",
        "\n    k in 0_u64..count,\n    invariant first: k == 0_u64\n  ",
        "    let v = data^[k];\n",
    );
    assert!(proved(&items, RecordKind::Bounds));
}
