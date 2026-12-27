# Merge conflicts between concurrent works (#1802)

Question: which files make concurrent works conflict when main is merged into
their branches, and which layouts would avoid it.

`replay.py SINCE UNTIL` replays every two-parent work merge of the window with
`git merge-tree` and lists the conflicting files; it also reruns some of the
conflicting three-way merges under other layouts. It serves the comparison
after #1802 lands and is removed once that is recorded here.

## Before (2026-12-09T03:00Z to 2026-12-23T03:00Z, run 2026-12-23)

4,487 merges replayed, 467 conflicting. This counts merge commits reachable
from the refs; it is not the count of 760 in the item, which was taken from the
engine's records, so compare only counts made by this script.

| Conflicting merges | File |
| ---: | --- |
| 75 | `proof/Whitefoot.lean` |
| 60 | `proof/Whitefoot/theorems.txt` |
| 51 | `research/investigations/spec-redesign/LEAN-L4.md` |
| 44 | `research/investigations/spec-redesign/LEAN-L8.md` |
| 31 | `proof/Whitefoot/Realizes.lean` |
| 31 | `design/log.md` (frozen in the archive since) |
| 30 | `design/decisions/language/soundness-proof.md` |
| 24 | `proof/Whitefoot/OwnProofs/Interface.lean` |
| 21 | `research/investigations/spec-redesign/LEAN-L3.md` |
| 17 | `proof/Fixtures/Lowering.lean` |
| 15 | `tests/conformance/next/ledger/t3.jsonl` |

Other layouts, replayed on the same conflicts:

| File and layout | Still conflicting |
| --- | ---: |
| theorem table as it was | 60 |
| one blank line between entries | 36 |
| one file for each part of the model | 36 |
| sorted by statement name, one blank line between | 5 |
| soundness decisions as they were | 30 |
| without the decisions on how proof work was divided | 13 |

The planned layouts are import lists and verdict ledger merged by union, no
theorem table (the check derives which statements are proved and each open one
has a file of its own under `proof/Whitefoot/open/`), one record file per piece
of proof work and no decisions on work division. Under them 287 of the 439
conflicting merges not solely about the frozen log would remain. Taking every
conflict in the records as gone is an upper bound on the gain.

Marking open statements in their Lean source instead was not taken: the files
that hold most of them are imported by 180 to 430 of the 1,034 modules, so each
proof would edit a file that large parts of the model rebuild from (the rebuild
itself not measured).

What remains, by conflicting file (a merge with two such files counts twice):
689 file conflicts, of which 97 are ones where both sides only added text where
the base had none; in code files (`.lean`, `.rs`) 71 of 606. The files with
most (the soundness decisions' additions are read on the file as it was):

| Conflicts | Only additions | File |
| ---: | ---: | --- |
| 31 | 0 | `proof/Whitefoot/Realizes.lean` |
| 24 | 0 | `proof/Whitefoot/OwnProofs/Interface.lean` |
| 17 | 1 | `proof/Fixtures/Lowering.lean` |
| 13 | 8 | `design/decisions/language/soundness-proof.md` (without the division decisions) |
| 12 | 6 | `proof/Fixtures/OwnershipCounterexamples.lean` |
| 11 | 0 | `proof/Whitefoot/OwnProofs/Common.lean` |
| 11 | 10 | `proof/Fixtures/StateCounterexamples.lean` |
| 10 | 0 | `proof/Whitefoot/TypeProof/EntryCongruence.lean` |
| 9 | 0 | `compiler/src/semantic/kernel/sources/contracts.rs` |
| 9 | 1 | `proof/Whitefoot/Typing.lean` |
| 8 | 0 | `research/investigations/spec-redesign/T3-TARGETS.md` |

- In the two counterexample files 16 of 23 conflicts are independent additions,
  where works append a new group at the end. New groups should go in new files,
  and the rule belongs where they are appended.
- In the other code files a conflict nearly always changes existing lines on
  both sides (528 of 583). Giving each declaration its own file would have left 29 of 31
  conflicts in `Realizes.lean` and 24 of 24 in `OwnProofs/Interface.lean`
  (measured once with a split at declaration starts); the other files were not
  replayed that way.
- The compiler has 112 of the file conflicts, over 52 files, 16 of them only
  additions. In the five with most (`kernel/sources/contracts.rs` and
  `payloads.rs`, `kernel/state/point.rs` and `table.rs`,
  `check/draft_acceptance.rs`), the conflicts read change the same code, the
  same `use` lines or the same module summary comment, in a checker that
  several works are still building. A split by content would not separate
  them, so none is planned.
- `T3-TARGETS.md` is deleted at the switch to the new specification.

## After

To be counted by item #1813, over a window of the same length (14 days)
starting at the merge of #1802. The number of merges will differ, so compare
conflicting merges per merge replayed (before: 467 of 4,487).

## Lean statement files (#2057)

From a checkout with main's history, run
`python3 -I research/investigations/merge-conflicts/test_lean_statement_baseline.py`
to check the baseline before comparing splits. It replays four recorded
merges from their parents and requires a conflict in each selected path.
All five Lean files named in #2057 and the shared L8 notes occur in the
sample. Use these commits with candidate layouts to distinguish conflicts
within a block from conflicts between blocks. Remove the baseline script
once the layout comparison records its reproducible cases and results.
