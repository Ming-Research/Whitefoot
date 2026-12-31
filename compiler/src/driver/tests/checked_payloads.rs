//! [OP-17] what the payload of a checked operation's `Ok` is known to be.

use super::{CompilerLimits, check};
use crate::{CompilationFailure, SourceInput};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

fn judge(items: &str) -> Result<(), CompilationFailure> {
    let source = format!("{items}{MAIN}");
    check(&[SourceInput::new("payload.wf", source.as_bytes())], CompilerLimits::default())
}

/// [OP-17, DER-1] The payload of `Ok` has the exact quotient's bounds, which
/// `propagate` takes as a `match` does, at the word's width and at a byte's.
/// With the weaker premise n = 4 * d reads one element past the array.
#[test]
fn a_checked_payload_keeps_its_bound_past_a_match() {
    let program = |ty: &str, factor: u32, step: &str| {
        format!("fn probe(n: {ty}, d: {ty}, a: &Array<u64, 4>) -> result: Result<u64, DivError> reads(a) contract {{
  requires 1_{ty} <= d;
  requires d <= 16_{ty};
  requires n < {factor}_{ty} * d;
}} {{
{step}
}}
")
    };
    let forwarded = "  let outcome = n /checked d;
  let k = propagate outcome;
  let v = a^[k];
  return Ok<u64, DivError>(value: v);";
    let narrow = "  match n /checked d {
    Ok(value: k) => {
      let at = cvt::<u8, u64>(k);
      let v = a^[at];
      return Ok<u64, DivError>(value: v);
    }
    Err(error: refused) => {
      return Err<u64, DivError>(error: refused);
    }
  }";
    for (ty, step, site) in [("u64", forwarded, "[k]"), ("u8", narrow, "[at]")] {
        let good = program(ty, 4, step);
        let result = judge(&good);
        assert!(result.is_ok(), "{good}{result:?}");
        let bad = program(ty, 5, step);
        let failure = judge(&bad).expect_err("an index past the array");
        assert_eq!(failure.rule_id(), Some("OP-4"), "{bad}{failure:?}");
        let at = failure.source_coordinate().expect("a source rejection cites the source");
        let start = usize::try_from(at.start().value()).unwrap();
        assert!(bad[start..].starts_with(site), "{bad}{failure}");
    }
}
