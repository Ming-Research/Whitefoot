//! [MOD-8] proof receipts: which analyses a check takes from a receipt and
//! which it runs afresh.

use super::CacheDirectory;
use crate::{CompilerLimits, SourceInput, driver};

/// [MOD-8, ENT-2] a function whose proof reads a projected integer offset
/// keys its receipt by the place the offset stands for, not by the order the
/// compilation interned places in: every analysis builds a key, a warm check
/// runs none afresh, and an earlier function that interns other places first
/// leaves the later function's receipt in use.
#[test]
fn a_projected_offset_analysis_is_keyed_by_its_place() {
    let directory = CacheDirectory::new("projected-offset-receipts");
    let cache = directory.open();
    let cursor = "struct Cursor {\n  k: u64;\n  other: u64;\n}\n\n";
    let first = "fn first(table: &[Slots<u8, 8>], c: &Cursor, j: u64) -> result: u8 reads(table), reads(c.other) contract {\n  requires c^.other < table^.len;\n} {\n  if j < table^[c^.other].len {\n    return table^[c^.other][j];\n  }\n  return 1_u8;\n}\n\n";
    let select = r#"fn select(table: &[Slots<u8, 8>], s: &Cursor, i: u64) -> result: u8 reads(table), reads(s.k) contract {
  requires s^.k < table^.len;
} {
  if i < table^[s^.k].len {
    return table^[s^.k][i];
  }
  return 0_u8;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
"#;
    // The verdict, and how many analyses ran afresh: with a key, and with none.
    let analyzed = |source: &str| {
        let inputs = [SourceInput::new("projected-offsets.wf", source.as_bytes())];
        let fresh =
            driver::check(&inputs, CompilerLimits::default()).map_err(|failure| failure.to_string());
        let before = cache.receipt_misses();
        let cached = driver::check_with_cache(&inputs, CompilerLimits::default(), &cache)
            .map_err(|failure| failure.to_string());
        assert_eq!(cached, fresh, "receipts change no verdict");
        let after = cache.receipt_misses();
        (cached, (after.0 - before.0, after.1 - before.1))
    };
    let source = format!("{cursor}{select}");
    let (cold, (missed, keyless)) = analyzed(&source);
    assert_eq!(cold, Ok(()));
    assert!(missed > 0, "the cold check analyzes afresh");
    assert_eq!(keyless, 0, "every analysis, `select`'s included, builds a key");
    assert_eq!(
        analyzed(&source),
        (Ok(()), (0, 0)),
        "a warm check takes every analysis from a receipt"
    );
    // `first` is checked before `select` and interns its own projected
    // offsets first, so every place `select` reads takes another dense id.
    assert_eq!(
        analyzed(&format!("{cursor}{first}{select}")),
        (Ok(()), (1, 0)),
        "only the new function is analyzed afresh"
    );
}
