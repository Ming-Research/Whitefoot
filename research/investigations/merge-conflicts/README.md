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
sample. Keep the baseline until the migration trial covers these cases.

### Which boundaries separate the edits

The source for the proposed layout is `ffb1849141`. These are Git text
previews, before generating Lean modules. They say nothing about whether
two branches' changes typecheck together or how many merges will conflict.

For a merge below take its first and second parents as left and right.
For a pair take the two commits as given. To see the lines on each side
of a conflict in one path, set `left`, `right` and `file` and use

```sh
base=$(git merge-base "$left" "$right")
git merge-file -p --diff3 --object-id $(git rev-parse "$left:$file" "$base:$file" "$right:$file")
```

For a slice, take the indicated lines from each `git show "$rev:$file"`
with `sed -n` into three scratch files and use `git merge-file -p` on
them in left, base, right order. Read Git's exit code before filtering
the output. A positive conflict count is distinct from a command error.

| Merge | What both parents changed in the selected paths |
| --- | --- |
| `019a76df54` | `DescribeStatements` has both the list of owners and edits to `ArgumentsGiven` itself. The `StatePremises` comment in `SafetyPremises` and three passages of `LEAN-L8.md` name the owners of different parts of a call together. |
| `f6a3f59e63` | The comment and fields of `DescribePremises` and the comment and declaration of `WritesTake` in `RowActsStatements`. |
| `6bb5c9ec3a` | The construction of `PiecesAt` inside `piecesDescribe` in `DescribeProof/Compose`. |
| `51b452c723` | `ContextPremises` and `ContextPremises.faithful` in `SafetyPremises` and `SafetyProof`, both in chapter 12. |

Moving an intact structure or theorem keeps the overlapping lines in
each of these cases. In particular, taking just the composition in
`6bb5c9ec3a` (from line 377, 377, 381 respectively to the end) still
gives exit 1 on the `enters` field. For `baafb3ca1e` and `8c678f6f92`
the first section alone (30–208, 30–208, 30–209) gives exit 1 inside
`reached_traced`. Both edit the same `refine`. A change to how those proofs
are written would go beyond moving declarations.

### Independent additions at one insertion point

In `proof/Whitefoot/DescribeStatements.lean`, #2030
(`a320c424db`) and #2165 (`48668984f8`) both added declarations after
`ComparedCallsApart` and before the comment on `DescribePremises`.
The base is `ffb1849141`. Each row below is a separate three-way preview
of source ranges, inclusive, before adding namespace wrappers.

| Contents | Left | Base | Right | Git exit |
| --- | --- | --- | --- | --- |
| Everything before the piece 1 heading | 1–1279 | 1–1193 | 1–1222 | 1 |
| Shared definitions through the call comparisons and entry reading | 1–1116 | 1–1115 | 1–1134 | 0 |
| Premises, including the helpers for the callee and its arguments | 1117–1279 | 1116–1193 | 1135–1222 | 0 |

The last two rows partition the first. The first output of the pair
keeps both `ViewsProof.Targets` and `EntryRegions` imports and `EntriesRead`.
The second keeps `CalleesNamed`, `ReferentProper`, `PassedProper`,
`ReadsKeptApart`, `EntryReadsApart` and both sets of new fields, including
`entryReads` and `entered`. Neither side's helpers can be moved to a module
that imports `DescribePremises`, which uses them. A heading or the nearest
old declaration alone cannot tell which side of this cut an addition takes.

The same pair also shows why a migration preview must distinguish the
paths it handles from the rest of the merge. With Git 2.54.0, using the
original trees before any split,

```sh
git merge-tree --write-tree --merge-base=ffb1849141^{tree} \
  a320c424db^{tree} 48668984f8^{tree}
```

gave exit 1 with stages 1, 2 and 3 for both `DescribeStatements.lean`
and `DescribeProof/Entries.lean` under `proof/Whitefoot/`. The result
tree kept both insertions inside conflict markers in the former and
included both `Whitefoot.OwnProofs.WritesUnder` and `Whitefoot.EntryRegions`
in `proof/Whitefoot.lean`, which has `merge=union`. Even a clean merge
of the new statement modules would leave `DescribeProof/Entries.lean`
to its authors.

Other edits to allow for in migration are visible with
`git diff ffb1849141...<commit> -- proof/Whitefoot`. In `8c678f6f92`
`Held.typedPlaces` leaves `DescribeStatements` for `TypeSteps`. In
`baafb3ca1e` `StartTyped.callerPlain` leaves `SafetyProof` for `StartTyped`
and the row statements gain `Reader.EdgeTakenBy` beside `Reader.EdgeTaken`.
Restoring a missing section from main would duplicate declarations.

### Shared prose

In `research/investigations/spec-redesign/LEAN-L8.md`, the merge of
`ffb1849141` and #2181 (`b4a42e5436`) from `2e2f32c60a` gives exit 2.
Each conflict spans adjacent lines in one paragraph. Taking lines 532
and 2389 together on all three sides gives exit 0 and keeps #2200 for
the row. Lines 533 and 2388 together give exit 0 and keep #2192 and the
account of #1995 for the call. These slices identify the information
to move. Each block needs complete prose of its own. The call record
can also hold the assignments repeated at lines 207 and 3141.

The list in `DescribeStatements` has the same problem within one line.
In `baafb3ca1e` and `b4a42e5436` line 31 adds the owners of statement
forms on one side and changes an evaluation owner on the other. The
same pair also changes `EdgesReachArrivals` and `FormsTakeActs` on both
sides, so separating the lists alone cannot make that entire merge clean.

In `9a87f33e10` the parents both replaced the `entryTakesNothing` bullet
in `LEAN-L4.md`, one describing the arguments and one adding the limit on
results. The merged text has distinct bullets for `EntryRealized` and
`entryReturnsOne`. L4, L8 and `S5-PREMISES.md` already direct new work
to its own note. The diffs of #2030 and #2165 from `ffb1849141` both
change `S5-PREMISES/2180.md` as well as their own notes. Corrections
need to identify the older sentence from the correcting item's note.

### Migrating a branch based on the old layout

Use Python 3.9 or newer and Git with `git merge-tree --write-tree --merge-base`
accepting tree objects. The trial used Git 2.54.0. Save the pre-merge work
tip and take the tool from the split main commit so it also works while the
regular merge is conflicted.

```sh
git show main:proof/split-statements.py > "$TMPDIR/split-statements.py"
python3 "$TMPDIR/split-statements.py" migrate HEAD main "$TMPDIR/wf-2057-preview"
```

Use a fresh output directory. The preview updates neither the checkout
nor the index. An exit of 0 is a clean Git merge, 1 indicates unresolved
conflicts, and 2 indicates invalid input or a Git command failure. Review
the paths in `apply.txt` and copy their counterparts under `apply/` into
the usual merge. Apply the deletions in `remove.txt`. Git may have called
some old paths conflicts simply because main replaced them with import
entries. Resolve those paths to the import entries and include the
listed split paths. Keep ordinary Git resolutions for paths outside the
split. Review the regular merge as well as the preview before committing.

For a genuine conflict, look at `merge-messages.json` and `conflicts/`.
Stages 1, 2 and 3 are the ancestor, the projected work and split main.
`conflicts/result/` carries the conflicted result for split paths. A rename
can name more than one path; resolve them together. `headers/` contains
diffs of comments that moved out of the old headers or the shared state
comment. Carry a change of ownership into the work's own numbered note,
naming the document, heading and statement it corrects. Review old diffs
to `S5-PREMISES.md`, `LEAN-L4.md`, `LEAN-L8.md` and other items' notes the
same way, including field comments whose assignment went into a block note.

If the old tree already tracks a generated destination, the tool reports
the path before exporting. Reconcile the existing file with the split
module before retrying. A file-local `open` that crosses a split boundary
also stops the preview. Keep the opening and its users in one scope, or
qualify the names in the affected declarations before retrying.

A boundary error names the module and the old anchor. Choose the start of
the destination range by a unique line prefix that includes any attached
doc comment. A prefix equal to the original explicitly assigns a new
insertion just before the boundary to the preceding range. For example,
#2122 added definitions of forms before `ArrivalsReached`, so its override
keeps them with the forms:

```json
{
  "work": {
    "RowActsStatements": {
      "/-- `FormsTake.arrives` alone:": "/-- `FormsTake.arrives` alone:"
    }
  }
}
```

Pass that file as `--boundaries boundaries.json` before `migrate`. Use
`base` for an ancestor-specific anchor and `source` for regeneration.
When deleting the whole range after an anchor, explicitly set that anchor
to the following boundary so the range can be empty.
In `SafetyProof` the prefix `/-- The composition, for every start of the entry`
marks where the shared `open` commands end. If the comment changed, give its
new prefix under `SafetyProof` in the applicable role.
To regenerate after a change to unsplit main, run
`python3 proof/split-statements.py generate <unsplit-main> <fresh-directory>`.
The output's `proof/` holds the generated files. Review `old-comments/`
for commentary that needs to move into a block. The tool and this migration
section serve the pre-split works and can be removed once they migrate.

### Trial results

The migration trial is `python3 -I proof/test-split-statements.py`.
It needs the exact work commits named in the script. It replays the original
and projected Git trees, leaving the index and checkout untouched.
The complete prose notes are compared separately by
`python3 -I research/investigations/merge-conflicts/test_lean_statement_prose.py`.

- #2030 (`a320c424db`) and #2165 (`48668984f8`), with base `ffb1849141`.
  Before projection, Git conflicts on the original statement file. After
  projection, both new imports, all six helpers and both sets of premise
  fields survive. The independent conflict in `DescribeProof/Entries.lean`
  remains. Migrating #2165 onto the split alone reports its separate
  `LEAN-L8.md` conflict.
- #2122 (`baafb3ca1e`). The tool rejects the ambiguous insertion until
  the forms placement is given. It then preserves `Reader.EdgeTakenBy`
  in the forms and the work's relocation of `StartTyped.callerPlain`
  into `StartTyped.lean`. The merge does not export the latter path for
  reapplication. The old header edits are available for review. Against
  split main regenerated from `b2bd93f292`, Git reports two unrelated
  conflicts in `ConcurrencyProof/CopiesUnnamed.lean` and `SourceCopies.lean`.
- Repeating generation from `b2bd93f292` yields identical files and retains
  the new cancellation-state reading and safety premises.
  Regenerating from #2122's updated source retains the new form declaration
  and the removal from the old safety proof. A missing revision, a missing
  boundary and a duplicated boundary each produce a diagnostic.
- #2122 and #2161 still edit the same proof in `DescribeProof/Compose.lean`.
  The layout leaves that proof together.
- Review regressions exercise an attributed declaration at a boundary,
  a longer `open` command, an edited composition doc comment, and a split
  module renamed on the main side. The tool requires placement for the
  declaration, copies the whole scope command, preserves the comment with
  an explicit boundary in both modes and exports the clean merge under
  the new path.
- For both a same-line overlap and a deletion versus a modification of
  `FormsReachEdges`, migration exits 1. It saves the ancestor and both
  sides plus the conflicted result and leaves the path out of both apply lists.
- Complete notes replayed from `019a76df54` keep #2187 in the body-return
  account and #2192 in the in-place account. The shared field still points
  `ExitSources` to the body-return account. The complete #2181 note replay
  keeps #2200 in the row account and #2192 in the in-place account.

[The CI migration trial](https://github.com/Ming-Research/Whitefoot/actions/runs/52049954296)
ran `python3 -I proof/test-split-statements.py` on `34620cb120` with Git
2.56.1 and exited 0. Its five red controls each exited 1. With the tool at
`02a69c66e0`, an attributed declaration was silently assigned, the complete
`open` line was missing, and the rename destination was absent from
`apply.txt`. At `b50abab64c` the doc-comment override was an unknown boundary.
At `edbf746460` the deletion returned exit 2 with the boundary-order error.
The fixed tool accepted the explicit empty range and both conflict cases
returned exit 1 with the stages and conflicted result. The declaration check
matched the namespace, variable scope, mutual groups and body of all 220
declarations. The complete prose replay command above exited 0 locally.

[The #2165 rerun](https://github.com/Ming-Research/Whitefoot/actions/runs/52050642962)
ran the same command on `e6185010bc` and exited 0. The #2165 migration
itself exited 1, reported `LEAN-L8.md` as an outside conflict and left it
out of both application lists. It still exported `DescribeStatements/Common.lean`.

[The projection preservation rerun](https://github.com/Ming-Research/Whitefoot/actions/runs/52051810808)
ran on `41b5c7aa2f` and exited 0. The old tool accepted a tracked split
destination and a cross-block `open Nat`. Both `generate` and `migrate`
now exit 2 with a path or scope diagnostic and create no output directory.
An `open Nat` inside a section wholly within a block is preserved.

After #2165 merged, the split was regenerated from main `c9b56b5fdb`,
including `EntriesRead` and the new proof of `EntryArgumentsApart`.
The historical conflict trial keeps `f6d57291b5` as its split target so
that the #2165 conflict remains a test of the original input.

[The scope keyword rerun](https://github.com/Ming-Research/Whitefoot/actions/runs/52053856969)
on `82e1cfb732` reproduced the crash on a term using the identifier `end'`.
With the fix, both `generate` and `migrate` preserve the declaration and
exit 0. Both report the line of an unmatched `end` and exit 2. The complete
migration test exits 0.
