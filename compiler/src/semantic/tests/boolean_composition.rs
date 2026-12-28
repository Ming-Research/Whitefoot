//! [STATE-1, STATE-2, DER-1] what a condition formed by `band`, `bor` and
//! `bnot` gives on each of its edges: a true `band` both members, a false
//! `bor` the negation of both, and `bnot` the other sign's; a false `band`
//! and a true `bor` bound neither member.

use super::judged::{accepted_judgment, judgment};

/// a true `band` guard publishes both positive conjuncts, so both guarded
/// subscripts discharge.
#[test]
fn passed_band_guard_establishes_positive_conjuncts_and_discharges_both() {
    let source = br#"const table: Array<u8, 8> =[0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8];

fn read_pair(low: u64, high: u64) -> result: u8 pure {
  let low_ok = low < 8_u64;
  let high_ok = high < 8_u64;
  let both = band(low_ok, high_ok);
  if both {
    let first = table[low];
    let second = table[high];
    return second;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = accepted_judgment(source, "read_pair");
    assert_eq!(judged.operations.len(), 2);
}

/// the ruled-flip guard shape. The `bor` else edge establishes both
/// negative disjuncts (whose projections negate to the two-sided bound) and
/// contributes nothing on the true edge, so the guarded subscript discharges
/// on the edge the guard protects.
#[test]
fn bor_guard_false_edge_establishes_negative_disjuncts_and_discharges() {
    let source = br#"const table: Array<u8, 4> =[0_u8, 0_u8, 0_u8, 0_u8];

fn get(symbol: u64) -> result: u8 pure {
  let below = symbol < 0_u64;
  let above = symbol >= 4_u64;
  let invalid = bor(below, above);
  if invalid {
    return 0_u8;
  } else {
    return table[symbol];
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = accepted_judgment(source, "get");
    assert_eq!(judged.operations.len(), 1);
}


/// `bnot` flips the sign both ways, and the De Morgan shape falls out of
/// recursion, never rewriting: `+bnot(bor(A, B))` records `-bor`, `-A`,
/// `-B`; `-bnot(bor(A, B))` flips to the disjunctive sign and stops after
/// the child.
#[test]
fn bnot_flips_recursively_without_rewriting() {
    let source = br#"const table: Array<u8, 8> =[0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8, 0_u8];

fn guard(index: u64) -> result: u8 pure {
  let low = index < 4_u64;
  let high = index >= 8_u64;
  let outside = bor(low, high);
  let inside = bnot(outside);
  if inside {
    return table[index];
  } else {
    return 0_u8;
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let judged = accepted_judgment(source, "guard");
    assert_eq!(judged.operations.len(), 1);
}

/// A body entry has a `band` requirement's conjuncts. At the
/// caller, the same true `band` guard proves the complete requirement.
#[test]
fn band_requirement_and_guard_share_the_same_conjuncts() {
    // The subscripted storage is a const `Array<u8, 8>`. Its `len` is the
    // type constant N [MSR-1, WIN-1], a standing fact of the place, which is
    // what lets the two conjuncts stay the literal bounds the members below
    // pin; a window parameter would carry `len` as a runtime number its block
    // stores and the conjuncts would have to name it.
    let source = br#"const table: Array<u8, 8> =[0_u8, 1_u8, 2_u8, 3_u8, 4_u8, 5_u8, 6_u8, 7_u8];

fn pick(low: u64, high: u64) -> result: u8 pure contract {
  define low_ok = low < 8_u64;
  define high_ok = high < 8_u64;
  define both = band(low_ok, high_ok);
  requires both;
} {
  let first = table[low];
  return first;
}

fn caller(low: u64, high: u64) -> result: u8 pure {
  let low_ok = low < 8_u64;
  let high_ok = high < 8_u64;
  let both = band(low_ok, high_ok);
  if both {
    return pick(low: low, high: high);
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    assert_eq!(accepted_judgment(source, "pick").operations.len(), 1);
    assert_eq!(judgment(source, "caller").requirements.len(), 1);
}

/// The band/derived-index discharge asymmetry, pinned. A conjunct that bounds
/// a let-bound derived value keeps the relation its own comparison binding
/// recorded, so the conjoined guard discharges exactly what the equivalent
/// pair of nested single-bound guards discharges. Before the members were read
/// through their bindings, the expanded conjunct read
/// `at +wrap 1 < input^.len`, whose arithmetic root has no term form,
/// and the second subscript's obligation survived while the first discharged.
///
/// The runtime length comes from a range reference [REF-4], which is what
/// v0.59's `Slice<u8>` parameter became: its one measure is `len`, read as
/// the place form `input^.len` [OP-15, MSR-1].
///
/// Both halves are branch guards. The guard proves the decomposition directly:
/// without the binding-read the conjoined half fails `[OP-4]` on
/// `next < input^.len` while the nested half still discharges.
#[test]
fn band_conjunct_over_a_derived_binding_discharges_like_the_single_bound_pair() {
    let conjoined = br#"fn read_pair(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  let both = band(at_ok, next_ok);
  if both {
    let first = input^[at];
    let second = input^[next];
    return first +wrap second;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let separate = br#"fn read_pair(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  if at_ok {
    if next_ok {
      let first = input^[at];
      let second = input^[next];
      return first +wrap second;
    }
    return 0_u8;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    for source in [conjoined.as_slice(), separate.as_slice()] {
        let summary = judgment(source, "read_pair");
        assert_eq!(summary.operations.len(), 2);
        assert!(
            summary.operations.iter().all(|o| o.discharged),
            "both subscripts must discharge: {:?}",
            summary.operations
        );
    }
}

/// `if band(..)` admits both subscripts on the true edge and neither on the
/// false edge, because `-band` carries only disjunctive content.
#[test]
fn band_guard_over_a_derived_binding_admits_the_true_edge_only() {
    let source = br#"fn window(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  let both = band(at_ok, next_ok);
  if both {
    let first = input^[at];
    let second = input^[next];
    return first +wrap second;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(source, "window");
    assert_eq!(summary.operations.len(), 2);
    assert!(summary.operations.iter().all(|o| o.discharged));
    let else_edge = br#"fn window(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  let both = band(at_ok, next_ok);
  if both {
    return 0_u8;
  } else {
    return input^[next];
  }
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(else_edge, "window");
    assert_eq!(summary.operations.len(), 1);
    assert!(
        !summary.operations[0].discharged,
        "a false `band` bounds neither conjunct: {:?}",
        summary.operations[0]
    );
}

/// The negative twin the widening must keep failing: reading the conjuncts
/// through their bindings proves exactly the two bounds the band names and no
/// third one, so a subscript by an index the band never bounded still carries
/// its obligation, and a disjunction still bounds neither side. Guards for the
/// same reason as the positive case above.
#[test]
fn band_over_derived_bindings_proves_no_unnamed_bound() {
    let uncovered = br#"fn read_three(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let far = at +wrap 2_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  let both = band(at_ok, next_ok);
  if both {
    let first = input^[at];
    let third = input^[far];
    return first +wrap third;
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(uncovered, "read_three");
    assert_eq!(summary.operations.len(), 2);
    assert_eq!(
        summary.operations.iter().filter(|o| o.discharged).count(),
        1,
        "only the named bound discharges: {:?}",
        summary.operations
    );
    let disjoined = br#"fn read_pair(input: &[u8], at: u64) -> result: u8 reads(input) {
  let next = at +wrap 1_u64;
  let spare = input^.len;
  let at_ok = at < spare;
  let next_ok = next < spare;
  let either = bor(at_ok, next_ok);
  if either {
    return input^[next];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    let summary = judgment(disjoined, "read_pair");
    assert_eq!(summary.operations.len(), 1);
    assert!(
        !summary.operations[0].discharged,
        "a disjunction bounds neither side: {:?}",
        summary.operations[0]
    );
}
