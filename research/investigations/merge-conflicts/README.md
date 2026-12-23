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

Most of what remains is concurrent edits of the same proof definitions.
Giving each declaration its own file would have left 29 of 31 conflicts in
`Realizes.lean` and 24 of 24 in `OwnProofs/Interface.lean` (measured once with
a split at declaration starts).
