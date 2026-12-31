//! [OP-17] what the payload of a checked operation's `Ok` is known to be.

use super::{CompilerLimits, check};
use crate::{CompilationFailure, SourceInput};

const MAIN: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";

fn judge(items: &str) -> Result<(), CompilationFailure> {
    let source = format!("{items}{MAIN}");
    check(
        &[SourceInput::new("payload.wf", source.as_bytes())],
        CompilerLimits::default(),
    )
}

/// [OP-17, DER-1] The payload of `Ok` has the exact quotient's bounds, which
/// `propagate` takes as a `match` does, at the word's width and at a byte's.
/// With the weaker premise the payload is 4 at n = 4 * d.
#[test]
fn a_checked_payload_keeps_its_bound_past_a_match() {
    let program = |ty: &str, factor: u32, step: &str| {
        format!(
            "fn small(value: {ty}) -> result: unit pure contract {{
  requires value <= 3_{ty};
}} {{
  return unit;
}}

fn probe(n: {ty}, d: {ty}) -> result: Result<{ty}, DivError> pure contract {{
  requires 1_{ty} <= d;
  requires d <= 16_{ty};
  requires n < {factor}_{ty} * d;
}} {{
{step}
}}
"
        )
    };
    for ty in ["u64", "u8"] {
        let forwarded = format!(
            "  let outcome = n /checked d;
  let k = propagate outcome;
  small(value: k);
  return Ok<{ty}, DivError>(value: k);"
        );
        let matched = format!(
            "  match n /checked d {{
    Ok(value: k) => {{
      small(value: k);
      return Ok<{ty}, DivError>(value: k);
    }}
    Err(error: refused) => {{
      return Err<{ty}, DivError>(error: refused);
    }}
  }}"
        );
        for step in [forwarded, matched] {
            let good = program(ty, 4, &step);
            let result = judge(&good);
            assert!(result.is_ok(), "{good}{result:?}");
            let bad = program(ty, 5, &step);
            let failure = judge(&bad).expect_err("a payload past the bound");
            assert_eq!(failure.rule_id(), Some("REL-6"), "{bad}{failure:?}");
            let at = failure
                .source_coordinate()
                .expect("a source rejection cites the source");
            let start = usize::try_from(at.start().value()).unwrap();
            assert!(
                bad[start..].starts_with("small(value: k)"),
                "{bad}{failure}"
            );
        }
    }
}
