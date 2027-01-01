//! A function's `repeatable` is part of its boundary [REP-1, MOD-8, MOD-15]: a check that reuses
//! earlier results judges it as a fresh one does.

use super::super::{BuildCache, CheckOutcome, check, check_with_cache};
use super::{
    CacheDirectory, PROGRAM_GRAPH, ROOT_BODY, ROOT_INTERFACE, TOOL_BODY, TOOL_INTERFACE,
    USER_INTERFACE, recomputed, verdicts,
};
use crate::{CompilerLimits, SourceInput};

const READY_INTERFACE: &[u8] = b"public fn ready(count: &u64) -> result: Bool reads(count) repeatable doc \"Whether any is left.\";\n";
const READY_BODY: &[u8] = b"fn ready(count: &u64) -> result: Bool reads(count) repeatable {\n  return count^ > 0_u64;\n}\n";
const PLAIN_INTERFACE: &[u8] =
    b"public fn ready(count: &u64) -> result: Bool reads(count) doc \"Whether any is left.\";\n";
const PLAIN_BODY: &[u8] =
    b"fn ready(count: &u64) -> result: Bool reads(count) {\n  return count^ > 0_u64;\n}\n";
const CLIENT_BODY: &[u8] = b"fn left(count: &u64) -> result: Bool reads(count) repeatable {\n  let result = pkg::base::ready(count: count);\n  return result;\n}\n\nfn use_half() -> result: u8 pure {\n  return 1_u8;\n}\n";

/// The rule that rejects each subject, after asserting that a run with the
/// cache reports what a run without one does.
fn rules(
    interface: &'static [u8],
    body: &'static [u8],
    cache: &BuildCache,
) -> Vec<(String, Option<String>)> {
    let records: Vec<(&str, &[u8])> = vec![
        ("base/module.wfm", interface),
        ("base/ready.wf", body),
        ("user/module.wfm", USER_INTERFACE),
        ("user/use.wf", CLIENT_BODY),
        ("tool/module.wfm", TOOL_INTERFACE),
        ("tool/spare.wf", TOOL_BODY),
        ("module.wfm", ROOT_INTERFACE),
        ("main.wf", ROOT_BODY),
    ];
    recomputed(PROGRAM_GRAPH, &records, cache);
    verdicts(PROGRAM_GRAPH, &records, Some(cache))
        .into_iter()
        .map(|(subject, outcome, _)| {
            let rule = match outcome {
                CheckOutcome::Rejected { rule, .. } => rule,
                CheckOutcome::Accepted { .. } => None,
            };
            (subject, rule)
        })
        .collect()
}

/// A client that relies on a callee's `repeatable` is checked again when the
/// callee's interface drops the word, and a definition that drops it alone
/// no longer repeats its declaration.
#[test]
fn a_dropped_repeatable_is_refused_with_the_cache_as_without_it() {
    let directory = CacheDirectory::new("repeatable");
    let cache = directory.open();
    let expected = |base: Option<&str>, user: Option<&str>, app: Option<&str>| {
        [
            ("pkg::base", base),
            ("pkg::user", user),
            ("pkg::tool", None),
            ("pkg", None),
            ("app", app),
        ]
        .map(|(subject, rule)| (subject.to_owned(), rule.map(str::to_owned)))
        .to_vec()
    };
    assert_eq!(
        rules(READY_INTERFACE, READY_BODY, &cache),
        expected(None, None, None)
    );
    assert_eq!(
        rules(PLAIN_INTERFACE, PLAIN_BODY, &cache),
        expected(None, Some("REP-1"), Some("REP-1"))
    );
    assert_eq!(
        rules(READY_INTERFACE, PLAIN_BODY, &cache),
        expected(Some("MOD-15"), None, Some("MOD-15"))
    );
    assert_eq!(
        rules(PLAIN_INTERFACE, READY_BODY, &cache),
        expected(Some("MOD-15"), Some("REP-1"), Some("MOD-15"))
    );
}

/// In one bundle, a guard whose helper drops the word is refused though
/// every proof receipt of the accepted program is at hand.
#[test]
fn a_guard_whose_helper_drops_repeatable_is_refused_beside_its_receipts() {
    let directory = CacheDirectory::new("repeatable-guard");
    let cache = directory.open();
    let marked = "fn positive(count: &u64) -> result: Bool reads(count) repeatable {\n  return count^ > 0_u64;\n}\n\nfn take(counter: &Shared<u64>) -> result: u64 reads(counter) waits {\n  atomic count = &counter^ when positive(count: count) {\n    let taken = count^;\n    set count^ = 0_u64;\n    return taken;\n  }\n}\n\nfn main() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 0_u8);\n}\n";
    let plain = marked.replace(" repeatable {", " {");
    let judged = |source: &str| {
        let inputs = [SourceInput::new("guard.wf", source.as_bytes())];
        let fresh =
            check(&inputs, CompilerLimits::default()).map_err(|failure| failure.to_string());
        let cached = check_with_cache(&inputs, CompilerLimits::default(), &cache)
            .map_err(|failure| failure.to_string());
        assert_eq!(cached, fresh, "receipts change no verdict");
        cached
    };
    assert_eq!(judged(marked), Ok(()));
    let refused = judged(&plain).expect_err("the guard's callee is not repeatable");
    assert!(
        refused.contains("[SHARE-2]: AtomicGuardNotRepeatable"),
        "{refused}"
    );
    assert_eq!(judged(marked), Ok(()));
}
