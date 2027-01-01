//! [STATE-4, REF-4] the length of the run reference a join joins, a measure
//! the join bounds as it does a window's: held by a reference variable that
//! the arms `set`, or delivered by a value selection's arms.

use std::fmt::Write as _;

use crate::ir::IrBlockId;
use crate::semantic::kernel::derive::join::bounded_places;
use crate::semantic::kernel::derive::{Outcome, Shortcuts};

use super::checked;
use super::invariants::{Walked, walk};

/// `probe` with `joins` references, each `ps` or `qs` by a branch of its
/// own, `delivered` by the arms or set in them, and one invariant `goal`
/// over their lengths `l1`, `l2`, ... and `v`, the length of `ys`.
fn program(joins: usize, delivered: bool, contract: &str, goal: &str) -> String {
    let mut parameters = String::new();
    let mut body = String::new();
    for i in 1..=joins {
        let _ = write!(parameters, ", c{i}: Bool");
        let _ = if delivered {
            write!(
                body,
                "  let b{i} = if c{i} {{\n    give ps;\n  }} else {{\n    give qs;\n  }}\n"
            )
        } else {
            write!(
                body,
                "  let b{i} = ys;\n  if c{i} {{\n    set b{i} = ps;\n  }} else {{\n    set b{i} = qs;\n  }}\n"
            )
        };
    }
    for i in 1..=joins {
        let _ = writeln!(body, "  let l{i} = b{i}^.len;");
    }
    let contract = if contract.is_empty() {
        String::new()
    } else {
        format!(" contract {{\n{contract}}}")
    };
    format!(
        "fn probe(ys: &[u64], ps: &[u64], qs: &[u64]{parameters}) -> result: unit reads(ys), reads(ps), reads(qs){contract} {{\n{body}  let v = ys^.len;\n  invariant kept: {goal};\n  return unit;\n}}\n"
    )
}

const BOTH: &str = "  requires ys^.len <= ps^.len;\n  requires ys^.len <= qs^.len;\n";

fn walked(items: &str) -> Walked {
    let (kept, _) = checked(items, "probe");
    let mut state = kept.state().expect("the state forms");
    walk(&kept, &mut state, Shortcuts::Off)
}

/// The sum of two joined lengths needs each join's bound: a derivation takes
/// one join's cases at a time. Where one arm's length has no bound, neither
/// has the joined one.
#[test]
fn a_sum_of_joined_lengths_is_bounded_where_each_arm_s_is() {
    for delivered in [false, true] {
        let outcome = |contract: &str| {
            let walked = walked(&program(2, delivered, contract, "v + v <= l1 + l2"));
            walked.invariants[0].1.clone()
        };
        assert_eq!(outcome(BOTH), Outcome::Proved, "delivered {delivered}");
        let one = outcome("  requires ys^.len <= ps^.len;\n");
        assert!(
            matches!(one, Outcome::Open { .. }),
            "delivered {delivered}: {one:?}"
        );
    }
}

/// A joined length is a place only where an input's fact names a length the
/// join takes, as a window's length is. The joined reference itself is one
/// place either way.
#[test]
fn a_joined_length_no_fact_names_gets_no_bound() {
    for delivered in [false, true] {
        for (contract, places) in [(BOTH, 2), ("", 1)] {
            let (kept, _) = checked(&program(1, delivered, contract, "0_u64 <= v"), "probe");
            let mut state = kept.state().expect("the state forms");
            walk(&kept, &mut state, Shortcuts::On);
            let bounded = (0..kept.form.blocks.len())
                .map(|block| IrBlockId(u32::try_from(block).expect("a block")))
                .filter(|block| state.arm_sources(*block).len() > 1)
                .collect::<Vec<_>>()
                .into_iter()
                .map(|join| bounded_places(&mut state, join).expect("the places").len())
                .collect::<Vec<_>>();
            assert_eq!(
                bounded,
                [places],
                "delivered {delivered}, contract {contract:?}"
            );
        }
    }
}

/// Along a chain of joins, each of which bounds one length more, the theory
/// step is called at most twice as often when the chain doubles.
#[test]
fn bounding_joined_lengths_grows_in_step_with_the_joins() {
    let calls = [8, 16, 32].map(|joins| {
        let walked = walked(&program(joins, false, BOTH, &format!("v <= l{joins}")));
        assert_eq!(walked.invariants[0].1, Outcome::Proved, "{joins} joins");
        walked.work.theory.calls
    });
    assert!(
        calls.windows(2).all(|pair| pair[1] <= 2 * pair[0]),
        "{calls:?}"
    );
}
