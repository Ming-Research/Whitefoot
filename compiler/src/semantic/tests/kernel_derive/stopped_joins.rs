//! [STATE-3, STATE-4, DER-2, OP-18] what stopping at the atoms' ceiling must
//! hold to in shapes of copying other than a plain chain of branches: the
//! work past the ceiling, and what a join records of a value it bounds.

use std::fmt::Write as _;

use crate::semantic::kernel::derive::{Shortcuts, basis, interval, judge};
use crate::semantic::kernel::number::Num;
use crate::semantic::kernel::state::Trial;

use super::invariants::walk;
use super::only_value;
use super::read_values::{OVER, is_over};
use super::reads::{Posed, formed_with_work};

/// How each level of a chain takes its value from one of two fields of the
/// structure above it.
#[derive(Clone, Copy, Debug)]
pub(super) enum Taking {
    /// In a branch that sets it.
    Branch,
    /// In a branch, both parts of what it took written beside after it, so
    /// that each part is named whole.
    WrittenAfter,
    /// The same, written in each arm.
    WrittenInArm,
    /// In a branch, after it a part three levels down written, on the way
    /// both to and beside the parts the next levels take.
    WrittenBelow,
    /// By an `if` that gives it.
    Given,
    /// Through a reference a branch chose.
    Reference,
    /// In a branch, what it took then built again with its parts crossed.
    Crossed,
    /// In a branch, one part of what it took copied into the other in a
    /// second branch.
    Copied,
}

/// A function that takes one integer out of its parameter's structure of
/// `levels` levels, and then does `rest`.
pub(super) fn chain(levels: usize, taking: Taking, rest: &str) -> String {
    let mut types = String::new();
    let mut body = format!("  let v{levels} = s;\n");
    for level in 1..=levels {
        let below = if level == 1 {
            "u64".to_owned()
        } else {
            format!("T{}", level - 1)
        };
        let _ = write!(
            types,
            "struct T{level} {{\n  a: {below};\n  b: {below};\n  pad: u64;\n}}\n\n"
        );
    }
    for level in (1..=levels).rev() {
        let to = level - 1;
        let beside = |indent: &str, from: &str| {
            if to < 2 {
                return String::new();
            }
            format!("{indent}set v{to}.a.pad = {from};\n{indent}set v{to}.b.pad = {from};\n")
        };
        body.push_str(&match taking {
            Taking::Branch | Taking::WrittenAfter => format!(
                "  let v{to} = v{level}.a;\n  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n  }}\n{}",
                if matches!(taking, Taking::Branch) { String::new() } else { beside("  ", "k") }
            ),
            Taking::WrittenBelow => {
                let mut taken = format!("  let v{to} = v{level}.a;\n  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n  }}\n");
                if to >= 4 {
                    let _ = write!(taken, "  set v{to}.a.b.a.pad = k;\n  set v{to}.b.a.b.pad = n;\n");
                }
                taken
            }
            Taking::Crossed | Taking::Copied => {
                let mut taken = format!("  let v{to} = v{level}.a;\n  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n  }}\n");
                if to >= 1 && matches!(taking, Taking::Crossed) {
                    let _ = write!(taken, "  let from{to} = v{to};\n  set v{to} = T{to}(a: from{to}.b, b: from{to}.a, pad: k);\n");
                } else if to >= 1 {
                    let _ = write!(taken, "  if k > {to}_u64 {{\n    set v{to}.a = v{to}.b;\n  }}\n");
                }
                taken
            }
            Taking::WrittenInArm => format!(
                "  let v{to} = v{level}.a;\n{}  if n > {to}_u64 {{\n    set v{to} = v{level}.b;\n{}  }}\n",
                beside("  ", "n"),
                beside("    ", "k")
            ),
            Taking::Given => format!("  let v{to} = if n > {to}_u64 {{\n    give v{level}.b;\n  }} else {{\n    give v{level}.a;\n  }}\n"),
            Taking::Reference => format!(
                "  let r{to} = &v{level}.a;\n  if n > {to}_u64 {{\n    set r{to} = &v{level}.b;\n  }}\n  let v{to} = r{to}^;\n"
            ),
        });
    }
    format!(
        "{types}fn probe(s: T{levels}, n: u64, k: u64) -> result: unit pure {{\n{body}{rest}  return unit;\n}}\n"
    )
}

/// Asserts that past a ceiling of 32 atoms each level more adds no more than
/// the levels before it did, though it doubles the paths to the value.
fn stops(taking: Taking) {
    // The first join of a chain written below its parts stops at nine levels.
    let first = if matches!(taking, Taking::WrittenBelow) {
        9
    } else {
        7
    };
    let works = [0, 1, 2, 3].map(|more| {
        let levels = first + more;
        let posed = Posed::of(
            &chain(
                levels,
                taking,
                "  let x = v0;\n  invariant same: x <= 1_u64;\n",
            ),
            "probe",
        );
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(32, Trial::default());
        let (work, point, goal) = formed_with_work(&posed, &mut state, "same");
        assert_eq!(
            judge(&mut state, point, &goal).expect("judged").outcome,
            OVER,
            "{taking:?}, {levels} levels"
        );
        assert_eq!(state.validate(), Ok(()), "{taking:?}, {levels} levels");
        work
    });
    let [first, second, third, fourth] = works;
    assert!(
        fourth - third <= 2 * (second - first),
        "{taking:?}: {works:?}"
    );
}

/// [DER-2] a chosen part that is named whole, since parts of it were written
/// after the choice, stops at the ceiling like any other: finding what a
/// stopped join asks of its inputs follows no path by itself.
#[test]
fn a_chain_of_parts_written_after_each_choice_stops_at_the_ceiling() {
    stops(Taking::WrittenAfter);
    stops(Taking::WrittenBelow);
}

/// The other ways a level can take its value stop as well, and so does one
/// whose parts were moved about after it.
#[test]
fn every_way_of_choosing_a_part_stops_at_the_ceiling() {
    for taking in [
        Taking::Branch,
        Taking::WrittenInArm,
        Taking::Given,
        Taking::Reference,
        Taking::Crossed,
        Taking::Copied,
    ] {
        stops(taking);
    }
}

/// [STATE-4, OP-18, DER-3] a join records the bound every input has, with no
/// condition and under no ceiling, so a value a branch holds to ten lies in
/// [0, 10] for the judgments that open no definition, however many values its
/// other input names: the interval a row's hull is formed from, and the basis
/// a redundant condition is found by.
#[test]
fn a_joined_value_past_the_ceiling_keeps_the_bound_its_join_records() {
    let rest = "  if v0 > 10_u64 {\n    set v0 = 10_u64;\n  }\n  let x = v0;\n  invariant bounded: x <= 10_u64;\n  let y = x *wrap x;\n  invariant product: y <= 100_u64;\n";
    let posed = Posed::of(&chain(5, Taking::Branch, rest), "probe");
    let found = [4096, 16].map(|ceiling| {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        walk(&posed.kept, &mut state, Shortcuts::On);
        ["bounded", "product"].map(|name| {
            let (point, goal) = posed.goal(&mut state, name);
            let range = interval(&mut state, point, only_value(&goal)).expect("an interval");
            (
                range,
                basis(&mut state, point, Some(&goal)).expect("the basis"),
            )
        })
    });
    let within = |most: i128| (Some((Some(Num::from(0)), Some(Num::from(most)))), true);
    assert_eq!(found[0], [within(10), within(100)], "within the ceiling");
    assert_eq!(found[1], [within(10), within(100)], "past the ceiling");
}

/// [STATE-4, OP-18, DER-3] the same of a field of a joined structure: the
/// parts of a value whose join stopped are found from its inputs as any
/// other's are.
#[test]
fn a_part_past_the_ceiling_keeps_the_bound_its_join_records() {
    let rest = "  if v1.a > 10_u64 {\n    set v1.a = 10_u64;\n  }\n  let x = v1.a;\n  invariant bounded: x <= 10_u64;\n  let y = x *wrap x;\n  invariant product: y <= 100_u64;\n";
    let posed = Posed::of(&chain(5, Taking::Branch, rest), "probe");
    let found = [4096, 8].map(|ceiling| {
        let mut state = posed
            .kept
            .state()
            .expect("the state forms")
            .tried(ceiling, Trial::default());
        walk(&posed.kept, &mut state, Shortcuts::On);
        let (_, goal) = posed.goal(&mut state, "bounded");
        let over = is_over(&state, only_value(&goal));
        let ranges = ["bounded", "product"].map(|name| {
            let (point, goal) = posed.goal(&mut state, name);
            let range = interval(&mut state, point, only_value(&goal)).expect("an interval");
            (
                range,
                basis(&mut state, point, Some(&goal)).expect("the basis"),
            )
        });
        (over, ranges)
    });
    let within = |most: i128| (Some((Some(Num::from(0)), Some(Num::from(most)))), true);
    assert_eq!(
        found[0],
        (false, [within(10), within(100)]),
        "within the ceiling"
    );
    assert_eq!(
        found[1],
        (true, [within(10), within(100)]),
        "past the ceiling"
    );
}
