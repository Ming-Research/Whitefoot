//! [OP-17, STATE-2, REL-6] exact results, conversion domains, shifts and joined
//! checked results at their edges, judged by the one derivation. What each
//! program should give is read from the operation table of the draft
//! specification, `spec/next/kernel-spec.md`: a program not proved has inputs
//! at which what it claims is false, or a claim the table states no fact for.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::derivation::One;
use super::super::obligations::{self, RecordKind};
use super::super::{Answer, ExitAnswer, Slot};
use super::with_sources_of;

/// Holds `probe` of `items` to `expected`: every goal proved, or the goals not
/// proved all of the one kind.
fn judge(name: &str, items: &str, expected: Option<RecordKind>) -> Result<(), String> {
    let mut left = Vec::new();
    let mut judged = 0_usize;
    with_sources_of(items, "probe", &mut One::new(Shortcuts::On), |kept, _, sources| {
        assert!(
            sources.unanswered.is_empty() && sources.unformed.is_empty() && sources.unselected.is_empty(),
            "{name} is judged whole: {:?} {:?} {:?}",
            sources.unanswered,
            sources.unformed,
            sources.unselected
        );
        for (record, slot) in kept.function.obligations.iter().zip(&sources.answers) {
            let answers: Vec<&Answer> = match slot {
                Slot::One(answer) => vec![answer.as_ref()],
                Slot::Exits(exits) => exits
                    .iter()
                    .filter_map(|exit| match exit {
                        ExitAnswer::Judged { answer, .. } => Some(answer.as_ref()),
                        ExitAnswer::NotSelected { .. } => None,
                    })
                    .collect(),
                _ => continue,
            };
            judged += answers.len();
            let kind = obligations::kind(&kept.function, record);
            left.extend(answers.into_iter().filter(|answer| answer.outcome != Outcome::Proved).map(|_| kind));
        }
    });
    let reached = match expected {
        None => left.is_empty(),
        Some(kind) => !left.is_empty() && left.iter().all(|found| *found == kind),
    };
    if judged > 0 && reached {
        return Ok(());
    }
    Err(format!("{name}: of {judged} goals these are not proved: {left:?}; expected {expected:?}"))
}

fn judge_all(cases: &[(&str, Option<RecordKind>, &str)]) {
    let failures = cases
        .iter()
        .filter_map(|(name, expected, items)| judge(name, items, *expected).err())
        .collect::<Vec<_>>();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// [OP-17, STATE-2, REL-6] a checked result's facts hold where its value was
/// taken: beside repeated rows, other arms, loops and later steps of the row.
#[test]
fn checked_results_keep_their_facts_where_they_hold() {
    judge_all(&[
        // A join's direct input keeps the bound its branch gave its operand only where that input was taken: a later step of the same row at the same operands is not bounded by it.
        (
            "checked join later step",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let outer = if a < 4_u64 {
    give a *checked 2_u64;
  } else {
    give 0_u64 +checked 1_u64;
  }
  match outer {
    Ok(value: first) => {
      match a *checked 2_u64 {
        Ok(value: twice) => {
          at_most(value: twice, limit: 6_u64);
        }
        Err(error: refused) => {
        }
      }
    }
    Err(error: refused) => {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // Two arms take one row at the same operands under different bounds: each arm's payload is inside the hull of both, 81 at most.
        (
            "checked one row in two arms",
            None,
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let outer = if a < 4_u64 {
    give a *checked a;
  } else if a < 10_u64 {
    give a *checked a;
  } else {
    give 0_u64 +checked 1_u64;
  }
  match outer {
    Ok(value: first) => {
      at_most(value: first, limit: 81_u64);
    }
    Err(error: refused) => {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-checked-one-row-in-two-arms: the first arm's bound of 9 does not hold of the second's payload.
        (
            "checked one row in two arms low",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let outer = if a < 4_u64 {
    give a *checked a;
  } else if a < 10_u64 {
    give a *checked a;
  } else {
    give 0_u64 +checked 1_u64;
  }
  match outer {
    Ok(value: first) => {
      at_most(value: first, limit: 9_u64);
    }
    Err(error: refused) => {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A checked result carried out of a loop is the one of the last iteration, so the first result's bound does not hold of it.
        (
            "checked loop carried",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe() -> result: unit pure {
  let last = 0_u64 +checked 1_u64;
  for (i in 0_u64..10_u64) {
    set last = i *checked 2_u64;
  }
  match last {
    Ok(value: payload) => {
      at_most(value: payload, limit: 1_u64);
    }
    Err(error: refused) => {
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // In a loop a checked result's facts are about the operand's value at its step, not about the value a later set gives the same binding.
        (
            "checked loop operand set",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(start: u64) -> result: unit pure {
  let x = start;
  for (i in 0_u64..10_u64) {
    let outcome = if x < 4_u64 {
      give x *checked 2_u64;
    } else {
      give 0_u64 +checked 1_u64;
    }
    set x = i +wrap 50_u64;
    match outcome {
      Ok(value: first) => {
        match x *checked 2_u64 {
          Ok(value: twice) => {
            at_most(value: twice, limit: 6_u64);
          }
          Err(error: refused) => {
          }
        }
      }
      Err(error: refused) => {
      }
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A checked conversion's z == a and its domain hold on the edge that selects Ok alone: on the Err edge of a joined result the operand is not bounded by the destination.
        (
            "checked join err edge",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(value: u64, narrow: Bool) -> result: unit pure {
  let outcome = if narrow {
    let low = iand(value, 3_u64);
    give cvt.checked::<u64, u8>(low);
  } else {
    give cvt.checked::<u64, u8>(value);
  }
  match outcome {
    Ok(value: small) => {
    }
    Err(error: refused) => {
      at_most(value: value, limit: 255_u64);
    }
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // Only the checked input of a joined result has the conversion's bound: a constructed Ok beside it holds 200.
        (
            "checked join constructed arm",
            Some(RecordKind::Postcondition),
            r#"fn probe(value: u64, c: Bool) -> result: Result<u8, NarrowError> pure contract {
  requires value < 8_u64;
  ensures when Ok(value: payload): payload < 8_u8;
} {
  let outcome = if c {
    give cvt.checked::<u64, u8>(value);
  } else {
    give Ok<u8, NarrowError>(value: 200_u8);
  }
  return outcome;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // Only the checked input of a joined result has the conversion's bound: a parameter's result beside it has none.
        (
            "checked join parameter arm",
            Some(RecordKind::Postcondition),
            r#"fn probe(value: u64, c: Bool, given: Result<u8, NarrowError>) -> result: Result<u8, NarrowError> pure contract {
  requires value < 8_u64;
  ensures when Ok(value: payload): payload < 8_u8;
} {
  let outcome = if c {
    give cvt.checked::<u64, u8>(value);
  } else {
    give given;
  }
  return outcome;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A propagated joined result takes the edge that selects Ok, where each input's conversion gives z == a.
        (
            "checked join propagate",
            None,
            r#"fn at_most(value: u8, limit: u8) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(value: u64, narrow: Bool) -> result: Result<unit, NarrowError> pure contract {
  requires value < 8_u64;
} {
  let outcome = if narrow {
    let low = iand(value, 3_u64);
    give cvt.checked::<u64, u8>(low);
  } else {
    give cvt.checked::<u64, u8>(value);
  }
  let small = propagate outcome;
  at_most(value: small, limit: 7_u8);
  return Ok<unit, NarrowError>(value: unit);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-checked-join-propagate: a bound the second input's payload may exceed is not proved.
        (
            "checked join propagate low",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u8, limit: u8) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(value: u64, narrow: Bool) -> result: Result<unit, NarrowError> pure contract {
  requires value < 8_u64;
} {
  let outcome = if narrow {
    let low = iand(value, 3_u64);
    give cvt.checked::<u64, u8>(low);
  } else {
    give cvt.checked::<u64, u8>(value);
  }
  let small = propagate outcome;
  at_most(value: small, limit: 6_u8);
  return Ok<unit, NarrowError>(value: unit);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A signed operand's checked conversion returned as the second result: where it holds Ok, z == a bounds the payload.
        (
            "checked second result exit",
            None,
            r#"fn probe(value: i64) -> (stamp: u8, outcome: Result<u8, NarrowError>) pure contract {
  requires -5_i64 <= value;
  requires value <= 5_i64;
  ensures when outcome is Ok(value: payload): payload <= 5_u8;
} {
  let narrowed = cvt.checked::<i64, u8>(value);
  return 3_u8, narrowed;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-checked-second-result-exit: the payload may be 5.
        (
            "checked second result exit low",
            Some(RecordKind::Postcondition),
            r#"fn probe(value: i64) -> (stamp: u8, outcome: Result<u8, NarrowError>) pure contract {
  requires -5_i64 <= value;
  requires value <= 5_i64;
  ensures when outcome is Ok(value: payload): payload <= 4_u8;
} {
  let narrowed = cvt.checked::<i64, u8>(value);
  return 3_u8, narrowed;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A checked magnitude returned as Ok is the exact row's value with its hull: at least 0.
        (
            "checked magnitude exit",
            None,
            r#"fn probe(a: i8) -> result: Result<i8, Overflow> pure contract {
  ensures when Ok(value: payload): 0_i8 <= payload;
} {
  return iabs.checked(a);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-checked-magnitude-exit: the magnitude of 0 is 0.
        (
            "checked magnitude exit low",
            Some(RecordKind::Postcondition),
            r#"fn probe(a: i8) -> result: Result<i8, Overflow> pure contract {
  ensures when Ok(value: payload): 1_i8 <= payload;
} {
  return iabs.checked(a);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A checked remainder returned as Ok is the exact row's value with its facts: below its divisor.
        (
            "checked remainder exit",
            None,
            r#"fn probe(a: u64, b: u64) -> result: Result<u64, DivError> pure contract {
  ensures when Ok(value: payload): payload < b;
} {
  return a %checked b;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-checked-remainder-exit: no fact puts the remainder strictly below the dividend.
        (
            "checked remainder exit low",
            Some(RecordKind::Postcondition),
            r#"fn probe(a: u64, b: u64) -> result: Result<u64, DivError> pure contract {
  ensures when Ok(value: payload): payload < a;
} {
  return a %checked b;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
    ]);
}

/// [OP-17] an unsigned `ishr` is `/` by the power, at the least and greatest
/// amount and beside `%`.
#[test]
fn an_unsigned_shift_is_the_quotient_at_its_ends() {
    judge_all(&[
        // An unsigned shift is the quotient by the power at both ends of the amount: by 0 the operand itself, by K - 1 at most 1.
        (
            "shift extreme amounts",
            None,
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn same(value: u64, limit: u64) -> result: unit pure contract {
  requires value == limit;
} {
  return unit;
}

fn narrow(value: u8) -> result: unit pure contract {
  requires value <= 1_u8;
} {
  return unit;
}

fn probe(a: u64, b: u8) -> result: unit pure {
  let whole = ishr(a, 0_u32);
  same(value: whole, limit: a);
  let top = ishr(a, 63_u32);
  at_most(value: top, limit: 1_u64);
  let bit = ishr(b, 7_u32);
  narrow(value: bit);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-shift-extreme-amounts: the top bit may be set.
        (
            "shift top bit low",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u64, limit: u64) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let top = ishr(a, 63_u32);
  at_most(value: top, limit: 0_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // What an unsigned shift by 3 leaves is the remainder by 8: both rows' quotients are the one floor(a / 8).
        (
            "shift and remainder agree",
            None,
            r#"fn same(value: u64, limit: u64) -> result: unit pure contract {
  requires value == limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let quotient = ishr(a, 3_u32);
  let back = quotient * 8_u64;
  let rest = a - back;
  same(value: rest, limit: a % 8_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-shift-and-remainder-agree: the remainder by 7 is another value.
        (
            "shift and remainder by seven",
            Some(RecordKind::CallRequirement),
            r#"fn same(value: u64, limit: u64) -> result: unit pure contract {
  requires value == limit;
} {
  return unit;
}

fn probe(a: u64) -> result: unit pure {
  let quotient = ishr(a, 3_u32);
  let back = quotient * 8_u64;
  let rest = a - back;
  same(value: rest, limit: a % 7_u64);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
    ]);
}

/// [OP-17] a conversion's domain is exactly its predicate at a constant, and
/// owed at every pair of types its parameters admit.
#[test]
fn a_conversion_is_judged_at_its_constant_and_at_every_admitted_pair() {
    judge_all(&[
        // Every integer from 0 to 2^24 is exact in both float types.
        (
            "generic float bounded",
            None,
            r#"fn probe<D: Float>(value: u64) -> result: D pure contract {
  requires value <= 16777216_u64;
} {
  return cvt::<u64, D>(value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // 2^24 + 1 is not exact in f32, so a bound past 2^24 does not convert to every float type.
        (
            "generic float bounded wide",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<D: Float>(value: u64) -> result: D pure contract {
  requires value <= 16777217_u64;
} {
  return cvt::<u64, D>(value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // 2^24 + 2 is past the derived range and exact in both float types.
        (
            "generic float constant",
            None,
            r#"fn probe<D: Float>() -> result: D pure {
  return cvt::<u64, D>(16777218_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // 2^24 + 1 is exact in f64 and not in f32.
        (
            "generic float constant mixed",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<D: Float>() -> result: D pure {
  return cvt::<u64, D>(16777217_u64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // 127 is integral and in every integer type's range.
        (
            "generic from float constant",
            None,
            r#"fn probe<D: Int>() -> result: D pure {
  return cvt::<f64, D>(127.0_f64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // 128 is outside i8.
        (
            "generic from float constant mixed",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<D: Int>() -> result: D pure {
  return cvt::<f64, D>(128.0_f64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The f64 nearest 0.1 is not exact in f32, though it is in f64.
        (
            "generic narrow float constant",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<D: Float>() -> result: D pure {
  return cvt::<f64, D>(0.1_f64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A type parameter's float may be an f64 that f32 does not hold.
        (
            "generic float source narrow",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<T: Float>(value: T) -> result: f32 pure {
  return cvt::<T, f32>(value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A T of at most 1 may be negative, which an unsigned D does not hold.
        (
            "generic one side bounded",
            Some(RecordKind::ConversionDomain),
            r#"fn probe<T: Int, D: Int>(value: T) -> result: D pure contract {
  requires value <= 1_T;
} {
  return cvt::<T, D>(value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A T from 0 to 1 is in every integer type's range.
        (
            "generic zero to one",
            None,
            r#"fn probe<T: Int, D: Int>(value: T) -> result: D pure contract {
  requires 0_T <= value;
  requires value <= 1_T;
} {
  return cvt::<T, D>(value);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // -0.0 is finite and integral with the value 0.
        (
            "negative zero converts",
            None,
            r#"fn probe() -> result: u8 pure {
  return cvt::<f64, u8>(-0.0_f64);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A branch that fixes the operand at 2^24 + 2 makes it constant, and f32 holds that value.
        (
            "branch constant to float",
            None,
            r#"fn probe(value: u32) -> result: f32 pure {
  if value == 16777218_u32 {
    return cvt::<u32, f32>(value);
  }
  return 0.0_f32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-branch-constant-to-float: f32 does not hold 2^24 + 1.
        (
            "branch constant to float odd",
            Some(RecordKind::ConversionDomain),
            r#"fn probe(value: u32) -> result: f32 pure {
  if value == 16777217_u32 {
    return cvt::<u32, f32>(value);
  }
  return 0.0_f32;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
    ]);
}

/// [OP-17, CONST-2] a read of a named constant is one value only where one
/// element or field is selected.
#[test]
fn a_named_constant_s_field_is_its_written_value() {
    judge_all(&[
        // A named const's float field is the one value written there, here integral.
        (
            "struct constant float field",
            None,
            r#"struct Pair {
  whole: f64;
  half: f64;
}

const pair: Pair = Pair(whole: 3.0_f64, half: 3.5_f64);

fn probe() -> result: u8 pure {
  let read = pair.whole;
  return cvt::<f64, u8>(read);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-struct-constant-float-field: the other field holds 3.5.
        (
            "struct constant other float field",
            Some(RecordKind::ConversionDomain),
            r#"struct Pair {
  whole: f64;
  half: f64;
}

const pair: Pair = Pair(whole: 3.0_f64, half: 3.5_f64);

fn probe() -> result: u8 pure {
  let read = pair.half;
  return cvt::<f64, u8>(read);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // A field read below an unknown subscript of a named const is at most the greatest that field holds in any element.
        (
            "constant rows field",
            None,
            r#"fn at_most(value: u32, limit: u32) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

struct Pair {
  small: u32;
  large: u32;
}

const rows: Array<Pair, 2> =[Pair(small: 1_u32, large: 90_u32), Pair(small: 3_u32, large: 70_u32)];

fn probe(i: u64) -> result: unit pure contract {
  requires i < 2_u64;
} {
  let read = rows[i].small;
  at_most(value: read, limit: 3_u32);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // The control of op17-pos-constant-rows-field: the second element's field is 3.
        (
            "constant rows field low",
            Some(RecordKind::CallRequirement),
            r#"fn at_most(value: u32, limit: u32) -> result: unit pure contract {
  requires value <= limit;
} {
  return unit;
}

struct Pair {
  small: u32;
  large: u32;
}

const rows: Array<Pair, 2> =[Pair(small: 1_u32, large: 90_u32), Pair(small: 3_u32, large: 70_u32)];

fn probe(i: u64) -> result: unit pure contract {
  requires i < 2_u64;
} {
  let read = rows[i].small;
  at_most(value: read, limit: 2_u32);
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
        // An element read at an unknown subscript is no one value: the second is 1.5.
        (
            "constant array float element",
            Some(RecordKind::ConversionDomain),
            r#"const weights: Array<f64, 2> =[1.0_f64, 1.5_f64];

fn probe(i: u64) -> result: u8 pure contract {
  requires i < 2_u64;
} {
  let read = weights[i];
  return cvt::<f64, u8>(read);
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#,
        ),
    ]);
}

/// [OP-17] `cvt.wrap` at a constant is wrap_Dst(a), worked out here by
/// remainders over i128: every pair of integer types, at the source's ends and
/// one value between, and no other value of the destination.
#[test]
fn a_wrapping_conversion_of_a_constant_is_its_residue_between_every_two_types() {
    const TYPES: [(&str, u32, bool); 8] = [
        ("u8", 8, false),
        ("u16", 16, false),
        ("u32", 32, false),
        ("u64", 64, false),
        ("i8", 8, true),
        ("i16", 16, true),
        ("i32", 32, true),
        ("i64", 64, true),
    ];
    let ends = |width: u32, signed: bool| {
        if signed {
            (-(1_i128 << (width - 1)), (1_i128 << (width - 1)) - 1)
        } else {
            (0, (1_i128 << width) - 1)
        }
    };
    let mut requirements = String::new();
    let mut right = String::new();
    let mut wrong = Vec::new();
    for (index, (source, source_width, source_signed)) in TYPES.into_iter().enumerate() {
        requirements.push_str(&format!(
            "fn same_{source}(value: {source}, limit: {source}) -> result: unit pure contract {{\n  requires value == limit;\n}} {{\n  return unit;\n}}\n\n"
        ));
        let (least, greatest) = ends(source_width, source_signed);
        for (place, (destination, width, signed)) in TYPES.into_iter().enumerate() {
            for (nth, value) in [least, 100, greatest].into_iter().enumerate() {
                let residue = value.rem_euclid(1_i128 << width);
                let (low, high) = ends(width, signed);
                let wrapped = if residue > high { residue - (1_i128 << width) } else { residue };
                let name = format!("v{index}_{place}_{nth}");
                let line = |limit: i128| {
                    format!("  let {name} = cvt.wrap::<{source}, {destination}>({value}_{source});\n  same_{destination}(value: {name}, limit: {limit}_{destination});\n")
                };
                right.push_str(&line(wrapped));
                if nth == 2 {
                    wrong.push(line(if wrapped == low { wrapped + 1 } else { wrapped - 1 }));
                }
            }
        }
    }
    let program = |body: &str| format!("{requirements}fn probe() -> result: unit pure {{\n{body}  return unit;\n}}\n");
    let mut failures = judge("every residue", &program(&right), None).err().into_iter().collect::<Vec<_>>();
    failures.extend(
        wrong
            .iter()
            .filter_map(|line| judge(line, &program(line), Some(RecordKind::CallRequirement)).err()),
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// [DER-1] a result below forty joins that share their inputs is judged by the
/// derivation itself: a walk of each path to it would not end.
#[test]
fn a_result_below_forty_shared_joins_is_judged() {
    let mut body = String::from(
        "fn probe(value: u64, c: Bool) -> result: Result<u8, NarrowError> pure contract {\n  ensures when Ok(value: payload): payload <= 255_u8;\n} {\n  let low = iand(value, 3_u64);\n  let r0 = cvt.checked::<u64, u8>(value);\n  let r1 = cvt.checked::<u64, u8>(low);\n",
    );
    for step in 2..42 {
        body.push_str(&format!(
            "  let r{step} = if c {{\n    give r{};\n  }} else {{\n    give r{};\n  }}\n",
            step - 1,
            step - 2
        ));
    }
    body.push_str("  return r41;\n}\n");
    judge_all(&[("forty shared joins", None, &body)]);
}
