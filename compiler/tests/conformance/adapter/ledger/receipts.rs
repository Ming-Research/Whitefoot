//! The verdict ledger checked through shared proof receipts under the draft's
//! rules [MOD-8].
//!
//! A receipt that stands for an analysis it was not made for gives a wrong
//! verdict, and one whose key holds something no analysis reads is never
//! found again. The first shows only where the analyses of many programs meet
//! in one cache, and the second only in the cache's own counts, so this test
//! checks every entry of the ledger, and every manifest case without one,
//! twice. The first check goes through one cache that all of them fill. The
//! second goes, in the reverse order and with other display paths, through a
//! cache that at first holds only the receipts of the first, so that no
//! recorded verdict lets it skip an analysis. An entry must reach its target
//! the first time and the same verdict the second time, and the second check
//! of an accepted entry must run no analysis afresh.
//!
//! A record lists the answers about other bodies it was formed from and is in
//! no key by them, so the last of two programs that share a function's text
//! and differ in a callee's body leaves the record there is. An entry that
//! runs an analysis afresh is therefore checked twice more through a cache of
//! its own, where no other program's record can stand in the place of its
//! own, and it is the second of those that must run none.
//!
//! What it cannot see is a key that changes only with the unit's dense
//! numbering, since both checks read the same bytes; the compiler's own tests
//! of the key's spelling cover that.

use std::path::Path;

use whitefoot::BuildCache;

use super::super::super::corpus::{self, Expectation, Verdict};
use super::super::{case_workers, failure_verdict, run_cases};
use super::{Entry, NamedPanic, RuleMap, check_spelled, lines_of, matched, rule_map, unlisted};
use crate::programs::support::fixture_directory;
use crate::receipt_coverage::copy_receipts;

/// One check of an entry through a cache.
struct Checked {
    verdict: Verdict,
    /// The analyses taken from receipts.
    reused: u64,
    /// The analyses run afresh with a key, and with none.
    missed: (u64, u64),
}

/// Checks `entry` through the cache at `directory`, in a handle of its own so
/// that the handle's counts are the entry's.
fn check(entry: &Entry, directory: &Path, displayed: bool) -> Checked {
    let _named = NamedPanic(&entry.id);
    let cache = BuildCache::open(directory, [0x5c; 32]).expect("the receipt cache opens");
    let verdict = match check_spelled(&entry.directory(), &entry.id, displayed, Some(&cache)) {
        Ok(()) => Verdict::Accept,
        Err(failure) => failure_verdict(&failure),
    };
    Checked {
        verdict,
        reused: cache.receipt_counts().0,
        missed: cache.receipt_misses(),
    }
}

/// The second check of `entry`, through the shared cache; where an analysis of
/// an accepted entry ran afresh, with the counts of the second of two checks
/// through the cache at `own`, which only they use.
fn check_again(entry: &Entry, shared: &Path, own: &Path) -> (Checked, bool) {
    let second = check(entry, shared, true);
    if second.verdict != Verdict::Accept || second.missed == (0, 0) {
        return (second, false);
    }
    check(entry, own, false);
    let verdict = second.verdict;
    (Checked { verdict, ..check(entry, own, true) }, true)
}

/// What the two checks of `entry` show against its receipts, if anything. A
/// stop as unsupported is the ledger's own test's to list.
fn fault(entry: &Entry, map: &RuleMap, first: &Checked, second: &Checked) -> Option<String> {
    let (target, span) = entry.target.as_ref()?;
    let unsupported = matches!(first.verdict, Verdict::Unsupported(_))
        && *target != Expectation::Unsupported;
    if !unsupported && !matched(target, *span, &first.verdict, map) {
        return Some(format!("want {target:?} reached {:?}", first.verdict));
    }
    if second.verdict != first.verdict {
        return Some(format!(
            "reached {:?}, then {:?} from the receipts",
            first.verdict, second.verdict
        ));
    }
    if first.verdict != Verdict::Accept {
        return None;
    }
    if second.missed != (0, 0) {
        return Some(format!(
            "{} analyses ran afresh under other paths, {} of them with no key",
            second.missed.0 + second.missed.1,
            second.missed.1
        ));
    }
    let analyzed = first.reused + first.missed.0 + first.missed.1 > 0;
    (analyzed && second.reused == 0)
        .then(|| "the second check took no analysis from a receipt".to_owned())
}

/// [MOD-8] under the draft's rules, proof receipts shared by every program
/// change no verdict and stand for every analysis of an accepted one.
#[test]
fn shared_proof_receipts_reach_every_target_under_the_draft_rules() {
    let mut entries = lines_of("ledger");
    let map = rule_map();
    let kept = unlisted(corpus::load(), &[&entries, &lines_of("ready")], &map)
        .unwrap_or_else(|error| panic!("{error}"));
    entries.extend(kept);
    entries.retain(|entry| entry.target.is_some());
    let mut entries = corpus::shard(entries);
    let directory = fixture_directory();
    let (first, second) = (directory.path().join("first"), directory.path().join("second"));
    let before = run_cases(&entries, case_workers(), |entry| check(entry, &first, false));
    copy_receipts(&first, &second);
    entries.reverse();
    let mut after = run_cases(&entries, case_workers(), |entry| {
        check_again(entry, &second, &directory.path().join("own").join(&entry.id))
    });
    entries.reverse();
    after.reverse();
    let faults = entries
        .iter()
        .zip(before.iter().zip(&after))
        .filter_map(|(entry, (first, (second, _)))| {
            fault(entry, &map, first, second).map(|said| format!("  {} {said}", entry.id))
        })
        .collect::<Vec<_>>();
    let afresh: u64 = before.iter().map(|first| first.missed.0 + first.missed.1).sum();
    let reused: u64 = after.iter().map(|(second, _)| second.reused).sum();
    let apart = entries.iter().zip(&after).filter(|(_, (_, apart))| *apart);
    println!(
        "draft receipts: {} entries, {afresh} analyses afresh, then {reused} from receipts; checked through a cache of \
         their own: {:?}",
        entries.len(),
        apart.map(|(entry, _)| entry.id.as_str()).collect::<Vec<_>>()
    );
    assert!(
        faults.is_empty(),
        "{} of {} entries miss what shared proof receipts must give\n{}",
        faults.len(),
        entries.len(),
        faults.join("\n")
    );
    assert!(afresh > 0 && reused > 0, "the ledger exercised reuse");
}

/// Each fault of a receipt is one the test above reports.
#[test]
fn a_receipt_that_moves_a_verdict_or_stands_for_nothing_is_reported() {
    let entry = Entry {
        id: "an-entry".to_owned(),
        target: Some((Expectation::Accept, None)),
        new_case: false,
    };
    let checked = |verdict, reused, missed| Checked {
        verdict,
        reused,
        missed,
    };
    let said = |first: &Checked, second: &Checked| fault(&entry, &RuleMap::new(), first, second);
    let first = checked(Verdict::Accept, 0, (3, 0));
    assert_eq!(said(&first, &checked(Verdict::Accept, 3, (0, 0))), None);
    let reported = [
        said(&checked(Verdict::Reject(Vec::new()), 0, (1, 0)), &first),
        said(&first, &checked(Verdict::Reject(Vec::new()), 3, (0, 0))),
        said(&first, &checked(Verdict::Accept, 2, (1, 0))),
        said(&first, &checked(Verdict::Accept, 2, (0, 1))),
        said(&first, &checked(Verdict::Accept, 0, (0, 0))),
    ];
    let wanted = ["want Accept", "from the receipts", "1 analyses", "1 of them", "took no analysis"];
    for (reported, wanted) in reported.iter().zip(wanted) {
        assert!(reported.as_ref().is_some_and(|said| said.contains(wanted)), "{reported:?}");
    }
}
