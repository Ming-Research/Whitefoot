# Keeping the Lean build between proof runs

`proof.yml` and the `proof` job of `fast.yml` check the Lean models in `proof/` from an empty checkout. Their stage
`proof-build` (`lake build`) compiles every Lean file each time (86 when it was written, 109 on 2026-12-08), though the model of the active specification
(`WhitefootProof`, 17,366 of the 35,664 lines under `proof/`) does not change until the specification's model is
replaced, and a work changes a few files. This record states what was changed, the question, and what was measured on 2026-12-08 after
the change was merged (item 806).

## The change

- Both workflows restore the Lake build directory `proof/.lake` from GitHub's cache before the stages. The key names the
  runner OS, a hash of `proof/lean-toolchain` and `proof/lakefile.lean`, and a hash of every `.lean` file under
  `proof/`; the restore falls back to the newest entry of the same toolchain and lakefile. Lake decides what to
  recompile from the hashes of the sources and imports, so a restored directory is used only for modules whose inputs
  did not change.
- Only a run of `proof.yml` on `main` that no engine request started (a push to `main`, or a run started by hand on
  `main`) saves an entry, and only when its exact key was not found. Every other run restores and never saves. With
  every run saving, each distinct content of a work or a fast request would write an entry into `main`'s scope of the
  repository's cache, which has a cap of 10 GB and evicts the least recently used entry, so the entry the others
  restore from would be evicted by the churn. A saving rule of one entry per change of `main` keeps the set small, and
  a run rebuilds its own difference from `main`.
- The rule above has since changed. The keep step `Name the build to keep` in `.github/workflows/proof.yml` no longer
  tests whether an engine request started the run: a run on `main` whose formal build passed keeps its build under its
  tree's key (`.github/proof-sources.pl`, `keep`), unless the restored entry already holds that tree's passed build. The
  step runs only where `github.ref == 'refs/heads/main'`, so every other run still restores and never saves.
- The build stage runs under the label `proof-build-cached` when a directory was restored and `proof-build` when not
  (`WHITEFOOT_PROOF_CACHE`, `.github/proof-check.sh`), each with its own row in `.github/time-budgets.txt`.
- A run that restored a directory first deletes the built files of every module that has no source file any more, so
  that a build with a still-imported deleted module fails as a build from nothing does, without relying on what Lake
  does with a stale file. The script prints how many files it deleted.

## Question and criterion

Does a build that restores the directory `main` kept cost a small part of a build from nothing on the same CPU model,
when one leaf proof file changed, and does it give the verdict the build from nothing gives, also when a restored file
is stale, a proof is wrong or an imported module is deleted?

The proposal is rejected if, on one CPU model, the restored build of a one-leaf-file change takes more than 25% of the
cold build of the same content, or if any restored run gives a verdict (the exit status of each stage) different from
the cold run's.

## What the records show of the build before the change

- A build from nothing: `lake build` took 70.85 s and 72.06 s at two commits on 2026-10 (`research/investigations/
  l1-determinism/README.md`, item 9); 96.5 s, 55.1 s and 88.6 s for one content on three hosted runners on 2026-12-07
  (comment of `.github/time-budgets.txt`); 97.5 s on 2026-10-24 (`time-budgets.md`).
- The job `Lean model and proofs` of `proof.yml`, whole (checkout, installing Lean, the five stages), in the engine's
  records of passed runs: 34 runs from 69 s to 158 s, median 86 s, with two passed jobs of 27 s and 28 s left out (a
  query of the table `timed_jobs`, 2026-12-07).

## What was measured (2026-12-08)

The measurement is a temporary workflow of item 806's branch (not kept; it is in the branch's history before the commit
that removes it). Each job restored the Lake directory main kept with the key and the fallback prefix of `proof.yml`, applied
one scenario, ran `.github/proof-check.sh` with `WHITEFOOT_PROOF_CACHE=restored` (`proof-build-cached`), then deleted
`proof/.lake` and ran the same content from nothing (`proof-build`), on the same hosted machine. Each job wrote the stage
lines, the exit status of every stage and the CPU model as check annotations, which the run's page shows. Every job's
restore was an exact hit of an entry that a push to main saved (the push of 4c81bd093, and that of e2c0ddea3 for the two
full runs), so what was restored is the unedited content of the branch. The scenarios, on the 109 files of `proof/`
(`Whitefoot/Value.lean` has 67 modules that import it, directly or not):

- no edit;
- leaf file: a theorem appended to `proof/Fixtures/Derivation.lean`, imported by `Fixtures.lean` only;
- foundation module: a theorem appended to `proof/Whitefoot/Value.lean`, the module most others import;
- wrong proof: `theorem tmp_bad : 1 = 2 := by decide` appended to the leaf file;
- deleted import: `proof/WhitefootProof/GenGrows.lean` removed, which `WhitefootProof.lean` imports.

The runs are two full runs of the same commit (f55e19304: 47972029941 and 47972316177 of the workflow `tmp-proof-cached`),
21 jobs each: 6 jobs of the leaf and of the foundation scenario and 3 of each other scenario, and two pilots of one job
(47971271537, 47971695563; the leaf scenario at 25fd98d18, before main's L7 proofs were merged, 2.0 s and 74.98 s on a
Xeon 6975P; they are not in the tables). Seconds of the build stage on GitHub's `ubuntu-24.04` machines:

| scenario | CPU class | jobs | cached build, s | build from nothing, s | largest cached/cold |
|---|---|---|---|---|---|
| no edit | epyc-9v45 | 1 | 0.4 | 70.16 | 0.6% |
| no edit | epyc-9v74 | 1 | 0.5 | 85.51 | 0.6% |
| no edit | xeon-6975p | 4 | 0.4 | 75.57 to 80.25 | 0.5% |
| leaf file | Platinum 8370C (no column) | 1 | 2.8 | 115.13 | 2.4% |
| leaf file | epyc-7763 | 4 | 2.9 | 119.46 to 124.56 | 2.4% |
| leaf file | epyc-9v45 | 1 | 2.4 | 75.17 | 3.2% |
| leaf file | epyc-9v74 | 1 | 2.4 | 87.87 | 2.7% |
| leaf file | xeon-6975p | 5 | 2.0 to 2.1 | 75.16 to 79.78 | 2.8% |
| foundation module | epyc-7763 | 2 | 33.59 to 35.19 | 122.55 to 127.84 | 27.5% |
| foundation module | epyc-9v45 | 1 | 20.46 | 62.53 | 32.7% |
| foundation module | epyc-9v74 | 5 | 26.46 to 33.90 | 89.69 to 116.78 | 29.5% |
| foundation module | xeon-6975p | 4 | 22.47 to 24.06 | 76.25 to 79.59 | 30.2% |
| wrong proof | epyc-7763 | 2 | 2.6 | 123.26 to 126.87 | 2.1% |
| wrong proof | epyc-9v74 | 2 | 2.1 to 2.2 | 88.11 to 89.40 | 2.5% |
| wrong proof | xeon-6975p | 2 | 1.9 | 77.50 to 79.06 | 2.5% |
| deleted import | epyc-7763 | 2 | 0.5 | 103.44 to 105.50 | 0.5% |
| deleted import | epyc-9v45 | 1 | 0.5 | 63.74 | 0.8% |
| deleted import | xeon-6975p | 3 | 0.4 | 63.23 to 63.61 | 0.6% |

Results against the criterion:

- Lake reuses the restored directory. In the leaf scenario it printed `Built Fixtures.Derivation` and `Built Fixtures`
  only (2 modules); in the foundation scenario 70 modules; with no edit none (it replayed the `StandardAxioms` messages).
  The cached build of a leaf file took 2.0 to 2.9 s on every machine, at most 3.2% of the build from nothing on the same
  machine, against the 25% the proposal was to be rejected at. The foundation change, the worst change a work makes,
  took 20.5 to 35.2 s, 27.5% to 32.7% of its paired build from nothing.
- The verdicts are the same. In all 44 pairs (the 42 jobs of the tables and the two pilots) the exit status of each of the
  five stages was the same in the cached run and the run from nothing, also for the wrong proof (only the build stage
  failed, in both) and the deleted import (the build and the conformance stage failed, in both).
- The deletion of built files of modules with no source matches Lake's layout. In the three deleted-import jobs of the
  first full run and the three of the second, the script reported 11 deleted files, the 11 files of `WhitefootProof/GenGrows`
  under `proof/.lake/build/lib/lean` and `proof/.lake/build/ir` counted in the job before the run.
- Therefore no change to the restore, the deletion or the stage labels was needed.
- With the directory restored, the five stages of a leaf change took 20.7 to 35.0 s together, of which `proof-runs` is
  15.8 s on the faster machines; the build is no longer the stage that costs most there.

Other runs seen on 2026-12-08, read from the public step times only (no stage seconds): the push run of main at 4c81bd093
(47969557247), which found no cache, took 157 s for the five stages and its budget verdict step failed, so a stage was over
its row (`proof-build`, 115 s, by the arithmetic of the other four stages' times, about 130 s; a guess, since its log is not
public); the same commit run by hand with the cache restored (47970655302), 48 s for the five stages; the push run of main
at e2c0ddea3, which added `RelProofs.lean` and `RelReads.lean` and restored the earlier entry by the prefix (47971670365),
36 s. The `proof` job of the fast workflow with the directory restored took 55 to 71 s whole on this branch (four requests),
where the engine's records of that job before the change hold 192 runs from 84 s to 207 s. The paired runs from nothing show
that the cold row of `proof-build` (115 s) is too low for some hosted machines: 119.46 to 127.84 s on epyc-7763 in the 8
jobs that ran to the end, 116.78 s at most on epyc-9v74 and 115.13 s on the Platinum 8370C, against 115 s; whether to raise it is the owner's decision.
The owner raised it on 2026-12-08 to 155 s on epyc-9v45 and 170 s on the other Linux classes, from paired readings of
part L2's shared change built from nothing (`research/investigations/spec-redesign/LEAN-L2.md`, "The route for
GRAM-1's analysis").

## The budget of `proof-build-cached`

`.github/time-budgets.txt` sets each Linux class of the row `proof-build-cached` once, by the rule it states (1.1 times the
maximum plus the maximum's distance above the median, rounded up to 5 s), from the cached seconds of the leaf and the
foundation scenarios of the 42 jobs of the tables, the two changes background of item 806 names; the no-edit, wrong-proof
and deleted-import jobs are reported and not in the sample (the first only lowers the median, the other two end early). The
mix of the two changes makes the distance above the median mostly the distance between them. The job on a Platinum 8370C
has no column and has no value.

| class | runs in the sample | slowest foundation run, s | rule's value, s | cell |
|---|---|---|---|---|
| epyc-7763 | 6 | 35.19 | 75 | 75 |
| epyc-9v74 | 6 | 33.90 | 45 | 45 |
| epyc-9v45 | 2 | 20.46 | 35 | 35 |
| xeon-8573c | 0 | none | none | 75 (the row's largest) |
| xeon-6975p | 9 | 24.06 | 50 | 75 (the row's largest, as for every owner-added column) |

These are runs of a temporary workflow, not of main, and each class is short of the 20 runs of the rule by 14, 14, 18, 20
and 11 (in the table's order); the cells are kept until a class has 20 recorded runs. The computation is
`budget_for` of `.github/recompute-time-budgets.py` over the cached seconds in hundredths.

The owner raised the row on 2026-12-08 to 100, 75, 75, 100 and 100 s in the table's order (epyc-7763, epyc-9v74,
epyc-9v45, xeon-8573c, xeon-6975p): part L2's change to the syntax model's shared files, built over a build of main at
7d2b357c2, took 87.2 to 87.4 s, 64.3 to 66.2 s, 51.0 to 62.4 s and 53.7 to 57.3 s on the four classes timed, 100, 75, 75
and 70 s by the rule, and the two owner-added columns take the row's largest
(`research/investigations/spec-redesign/LEAN-L2.md`, "The route for GRAM-1's analysis").

## The build's time by how much a change rebuilds (2026-12-08, item 912)

The row `proof-build-cached` was set from a leaf change and a change to a module 67 of 109 modules imported. On
2026-12-08 the merge of item 764 (e41e8aa0b) changed modules that most of the 233 modules import, and its check before
the merge took 141.7 s against the row's 75 s. This section records an exploratory measurement (no criterion was written
before it) of how the cached build's time depends on what a change rebuilds, for item 912, which re-sets the row.

### Method

Two temporary versions of `.github/proof-check.sh` ran in place of the six stages through the fast workflow's check
`proof` on GitHub's hosted machines (4 CPUs), each printing its table as the end of a failed step; both are in the history
of item 912's branch (66ad04561 and cebc0fbde) before the commit that takes them back. The numbers are in
`proof-build-rebuilds-2026-12-08.tsv`, one row per timed `lake build`:

- edits (4 jobs: runs 48117661778, 48117669403, 48117677446, 48117684869): from main's kept directory of e41e8aa0b
  (restored as an exact hit: the first build rebuilt nothing), a theorem `True := trivial` appended to one module whose
  modules importing it, directly or not, number 1, 5, 47, 68, 110, 136 and 179, the directory put back after each
  (`rsync`), then a build from nothing;
- replays (6 jobs: runs 48120587829, 48120560733, 48120601423, 48120577487, 48120594526, 48120570217): `proof/` of
  6cfce147e built from nothing, then the `proof/` of each of the next ten merges of main that changed it, up to e41e8aa0b,
  put in place in turn and built, as each merge's push run built it from the directory the push before it kept; then a
  build from nothing of e41e8aa0b. The lakefile and the toolchain did not change in that range.

`predicted` is the number of modules whose source differs from the build before, with every module that imports one of
them, directly or not, counted from the `import` lines; `built_modules` counts the modules of Lake's `Built` lines.

### Findings

- The import lines predict what Lake rebuilds. In all 28 timed edits, Lake built exactly the predicted modules. In the
  replays it built them all and, in 9 of the 10 steps, 2 to 9 more: in each step, exactly the modules outside the library
  `Whitefoot` (whose modules are precompiled) that import one of its modules, with the modules that import those, counted
  from the import lines of each merge (Fixtures.GraphReader, Fixtures.Select, Syntax and up to three more). They are
  rebuilt when the library's shared library is linked again, which a change of compiled code causes and an appended
  theorem does not (the edits relinked nothing). `lake build --no-build` exited 3 and named 5 to 13 modules whatever the
  edit, so it does not give the set.
- A change of any module of `Whitefoot` rebuilds at least 47 of the 233 modules: the root module `Whitefoot` imports every
  module of the library, and 45 modules import it, directly or not (18 fixture files, `StandardAxioms` and `Theorems`
  directly). Counted from the import lines of each commit, the 18 commits of main's first-parent history that changed
  `proof/` from 5d8c5eb7b (165 modules) to e41e8aa0b rebuilt 37 to 167 modules, 21% to 72% of the model, and 14 of them
  at most a third; seven of the ten replayed ones rebuilt 21% to 28%.
- On one machine, a change's build takes a stable share of that machine's build from nothing (each job's own build from
  nothing; the share differs by at most 4 points between the CPU models):

| change | rebuilt modules | share of the model | share of the build from nothing |
|---|---|---|---|
| appended theorem, 1 importer | 2 of 233 | 1% | 1% to 2% |
| appended theorem, 5 importers | 6 of 233 | 3% | 3% |
| merges 786996692, 72b7d64e6, f6e317858, 07a60c36d, 9105b2533 | 44 to 50 of 179 to 212 | 21% to 28% | 15% to 21% |
| appended theorem, 47 importers | 48 of 233 | 21% | 15% |
| merges 7d2b357c2, cbfc81627 | 61 of 225, 58 of 210 | 27%, 28% | 22% to 26% |
| appended theorem, 68 importers | 69 of 233 | 30% | 24% to 27% |
| merge 7a3a4aab2 | 88 of 197 | 45% | 25% to 28% |
| appended theorem, 110 and 136 importers | 111 and 137 of 233 | 48% and 59% | 30% to 36% |
| merge 7d682ca08 | 129 of 225 | 57% | 34% to 39% |
| appended theorem, 179 importers | 180 of 233 | 77% | 46% to 48% |
| merge e41e8aa0b (item 764) | 167 of 233 | 72% | 60% to 65% |

- Seconds of the build stage on each CPU model (all runs of the class; the build from nothing is of e41e8aa0b):

| class | jobs | merges rebuilding at most a third | merges rebuilding more | e41e8aa0b's merge | build from nothing |
|---|---|---|---|---|---|
| epyc-7763 | 1 | 36.0 to 56.0 | 61.1 to 144.9 | 144.9 | not reached (the job's time ran out) |
| epyc-9v74 | 2 | 27.4 to 42.8 | 46.0 to 110.0 | 110.0 | 170.2 and 180.3 |
| epyc-9v45 | 1 | 22.3 to 33.3 | 37.8 to 90.4 | 90.4 | 150.1 |
| xeon-8573c | 2 | 31.4 to 49.3 | 53.3 to 125.3 | 125.3 | 165.0 and 197.9 |
| xeon-6975p | 4 | 23.6 to 37.3 | 39.5 to 92.8 | 92.4 and 92.8 | 145.2 to 147.0 |

- The rows of `.github/time-budgets.txt` before the owner's raise of the same day (above) hold neither. `proof-build-cached` (75, 45, 35, 75 and 75 s for
  epyc-7763, epyc-9v74, epyc-9v45, xeon-8573c and xeon-6975p) is under the merge of e41e8aa0b on every class, and on
  epyc-9v74 within 2.2 s of the slowest merge that rebuilt a third or less (42.8 s against 45 s). `proof-build` (115 s on
  every class) is under every build from nothing measured, 145.2 to 197.9 s.
- Applied by the table's rule to the replayed merges, split at a third of the modules (`budget_for` of
  `.github/recompute-time-budgets.py`; a class's own runs, before the rule for owner-added columns): a third or less gives
  75, 60, 45, 65 and 50 s (7, 7, 7, 7 and 14 runs), more than a third 220, 170, 140, 190 and 140 s (3, 3, 3, 3 and 6
  runs), in the order of the columns; the builds from nothing give 205, 170, 235 and 165 s for epyc-9v74, epyc-9v45,
  xeon-8573c and xeon-6975p (2, 1, 2 and 4 runs).
- Part L2's changes, whose readings set the owner's raise above, rebuild more than a third of the model by the same
  count from the import lines: a623fb243 over 7d2b357c2, 89 of 245 modules (36%); its merge 3912e4cc6 over acfda61dd, 89
  of 253 (35%); the earlier forms 2a0e01a47 over e27f3c7bb, 86 of 195 (44%), and 3c429668a over f6e317858, 104 of 231
  (45%). Built over main's build, a623fb243 took 39.5% to 43.5% of the same run's build of main from nothing (LEAN-L2.md's
  third table: 39.5% to 39.6% on epyc-7763, 41.0% to 41.3% on epyc-9v74, 42.7% to 43.5% on epyc-9v45, 39.6% to 41.1% on
  xeon-6975p), more than 7d682ca08 above with a larger share of the modules. No change rebuilding just under a third and
  changing compiled code was timed; that one would take a share near part L2's is a guess. At 3912e4cc6 (253 modules) a
  change to `Analysis.lean` alone rebuilds 87, over a third, and one to `Delivery.lean` alone 80, under it; the library
  module with the most importers under a third is `Segments.lean` (83).
- Building from nothing in every push to main, held to the cells the rule gives these builds from nothing (205, 170, 235
  and 205 s on epyc-9v74, epyc-9v45, xeon-8573c and xeon-6975p, the last as an owner-added column), costs 107.9 to 166.5 s
  more per push than the merges rebuilding at most a third (each class's builds from nothing against its replayed merges:
  127.4 to 152.9 s on epyc-9v74, 116.8 to 127.8 s on epyc-9v45, 115.7 to 166.5 s on xeon-8573c, 107.9 to 123.4 s on
  xeon-6975p), and a build from nothing trips its cell only 19.9 to 70.0 s later (24.7 and 34.8 s on epyc-9v74, 19.9 s on
  epyc-9v45, 37.1 and 70.0 s on xeon-8573c, 58.0 to 59.8 s on xeon-6975p). epyc-7763 had no build from nothing.

## The labels and budgets that follow the rebuild (item 912)

### The design

`.github/proof-check.sh` counts, before the build, how many modules it will rebuild, and gives the build stage a label
and a budget row by that:

| build | label in the log | budget row |
|---|---|---|
| nothing restored | `proof-build` | `proof-build` |
| restored, with a record of the restored directory's sources, and `3k <= n` | `proof-build-cached` | `proof-build-cached` |
| restored, and `3k > n` or no record | `proof-build-cached-wide` | `proof-build-cached-wide` (item 1610; `proof-build` before) |

`n` is the number of module files (every `*.lean` under `proof/` outside `.lake`, without `lakefile.lean`). `k` counts
the modules whose source differs from the record or is absent from it, with every module that imports one of them,
directly or not, read from the `import` lines. The record is `proof/.lake/whitefoot-sources`, one line `SHA-1 PATH` for
each module file, which a build stage that passed writes and one that failed deletes; it is saved with the directory.
A wide build was held to the row of a build from nothing, as a part of its work, and kept its own label so that the row
of `proof-build` was recomputed from builds from nothing only (`.github/recompute-time-budgets.py` groups by label). Item
1610 gave it a row of its own: builds from nothing are rare, so that row could never reach the 20 readings a class needs,
while wide builds are the most frequent stage (402 of 503 readings in 25 hours), so a row of their own follows the model as
it grows (`lean-stage-budgets.md`, "Lean stage readings after the model grew"). Lake's own `--no-build` cannot give the count: it exited 3 and named 5 to 13 modules whatever the edit
(above). The threshold is a third of the modules, the owner's choice among the ways to split the row: the replayed merges and
edits that rebuilt at most a third took 1% to 27% of their machine's build from nothing, those that rebuilt between a third
and a half 25% to 36%, and more than half 34% to 65% (the table above), so no measured break lies at a third; the share
rises with the modules rebuilt, and the one threshold keeps the narrow row to the changes a usual work makes (14 of the
last 18 merges that changed `proof/`).

Before the first push to main that saves a directory with a record, the directory main kept has none, so every restored run
is wide until then; that only loosens a check.

### The values

No further run was made to set values (the owner's choice: the ten hosted jobs above are the sample). Each Linux cell of
both rows is the larger of the cell it had and the table's rule over the ten jobs' runs, computed with `budget_for` of
`.github/recompute-time-budgets.py` over the seconds in `proof-build-rebuilds-2026-12-08.tsv`: for `proof-build-cached`
every row of a restored build that changed something and has `3 * predicted <= modules` (the replay's steps after the
first, and the edits `fixture1`, `sealing5`, `leaf47` and `ops68`), and for `proof-build` the builds from nothing of
e41e8aa0b. A class with 20 runs follows the rule on its own; one with fewer is set once from its runs; the two Xeon columns
take the larger of the row's largest class value and their own, and a class with no run takes the row's largest.

| row | epyc-7763 | epyc-9v74 | epyc-9v45 | xeon-8573c | xeon-6975p |
|---|---|---|---|---|---|
| `proof-build-cached`, runs | 7 | 11 | 7 | 11 | 22 |
| `proof-build-cached`, the rule on the class's own runs | 75 | 60 | 45 | 70 | 60 |
| `proof-build-cached`, computed cell | 75 | 60 | 45 | 75 | 60 |
| `proof-build-cached`, the cell before | 100 | 75 | 75 | 100 | 100 |
| `proof-build-cached`, the cell now | 100 | 75 | 75 | 100 | 100 |
| `proof-build`, runs | 0 | 2 | 1 | 2 | 4 |
| `proof-build`, the rule on the class's own runs | none | 205 | 170 | 235 | 165 |
| `proof-build`, computed cell | 235 | 205 | 170 | 235 | 205 |
| `proof-build`, the cell before | 170 | 170 | 155 | 170 | 170 |
| `proof-build`, the cell now | 235 | 205 | 170 | 235 | 205 |

No cell is lowered. The `proof-build-cached` cells keep the owner's raise of the same day because no change that rebuilds
just under a third and changes compiled code was timed, and part L2's change, which did, took 39.5% to 43.5% of main's
build from nothing (above), where the computed values are 30% to 35% of the builds from nothing of the two classes that
have one in these jobs; whether a change of that kind takes a share like part L2's is a guess, and the larger cells keep
`main` from going red on one until each class has 20 runs of its own. They are recomputed then. Each build the ten jobs
timed is under the cell of its class and row: the narrow merges took 22.3 to 56.0 s against the cells' 75 to
100 s, the wide merge e41e8aa0b 90.4 to 144.9 s and the builds from nothing 145.2 to 197.9 s against `proof-build`'s 170 to
235 s. Part L2's change (89 of 245 modules, more than a third) is a wide build, and the 53.6 to 87.4 s it took over a build
of main is far under the row of `proof-build`.

`epyc-7763` has no build from nothing among the ten jobs (the job's time ran out), so its cell, 235 s, is the row's
largest. Main's own build from nothing on that class at 7d2b357c2 took 220.9 s with 225 modules, and the model has 253
modules now: a build from nothing there may exceed 235 s (a guess; no run of that class since), and the first one that
does is a raise for the owner.

### What the new test cases catch

`.github/test-proof-check.sh` runs `proof-check.sh` with a stand-in for `lake` on a model of nine modules and checks the
label, the row and the printed line for nothing restored, a leaf change, a change under a third, a change that rebuilds
exactly a third, one more than a third, a new module, a deleted module, no change, no record, a failed build, and a missing
CPU file; `.github/test-run-check.sh` checks `--row` in its own group; `.github/recompute-time-budgets.py --self-test`
checks that the wide label's lines parse, each kind of line apart, and that the wide runs neither join another label's
window nor get a row. Each case was seen to fail under a deliberate fault, as a temporary commit of the branch (taken back
by the commit after it) through `run_tests` `static`, which stops at the first failing test script, so each fault ran as
a commit of its own on the same code. The runs of 2026-12-08:

| fault | the case that failed | run |
|---|---|---|
| the threshold `4k` instead of `3k` | `test-proof-check`: exactly a third (3 of 9) reported as wide | 48140155850 |
| the closure counted the direct importers only | `test-proof-check`: the change of module A reported as narrow (3 of 9) | 48140082931 |
| the record kept after a failed build | `test-proof-check`: a failed build left the record | 48140174152 |
| no record labelled `proof-build-cached` | `test-proof-check`: a directory with no record not reported wide | 48140110046 |
| no CPU model line | `test-proof-check`: the CPU model line missing | 48140127337 |
| the wide build not held to a row | `test-proof-check`: a wide build not reported held to `proof-build` | 48140091704 |
| the record never written | `test-proof-check`: the record of a build from nothing missing | 48140100829 |
| the lakefile counted as a module | `test-proof-check`: the record holds a tenth line, `lakefile.lean` | 48140135620 |
| `--row` ignored (the label's own row read) | `test-run-check`, group `row`: the BUDGET line of `--row within other` | 48138236785 |
| the END line naming the row | `test-run-check`, group `row` (seen on a copy of `.github/` only, not through `run_tests`) | none |
| the wide label's runs parsed into `proof-build` | `recompute-time-budgets --self-test`: the wide log's label read as `proof-build` | 48140166104 |
| the BUDGET line parsed only without a held-to-row suffix | `recompute-time-budgets --self-test`: the wide log's budget read as none | 48140641326 |
| the overrun line parsed only without a held-to-row suffix | `recompute-time-budgets --self-test`: the wide log's budget read as none | 48140626233 |
| a label's window taken by prefix (`proof-build` over the cached and wide runs too) | `recompute-time-budgets --self-test`: `proof-build` 370 s and `proof-build-cached` 220 s instead of 55 and 25 | 48140634623 |

The first form of the self-test case did not see the fault of the BUDGET-line parse: it gave one label both a BUDGET line
and, later, an OVER line, and the tool takes a label's budget from the later of the two, so the fault passed `static`
(the commit 6351148e4, run 48140118937). The case now reads the two kinds of line in logs of their own, and each fault of the
two parses fails it (the last three runs above). The faults of `proof-check.sh` and `run-check.pl` were also run on copies of
`.github/` on the same day; each exited non-zero with the message the CI run shows.

### The control job (2026-12-08)

The criterion was written before the run: with the table as set, (i) a theorem appended to a library module with few
importers (`Whitefoot/CarriedProofs.lean`, 48 of 253 modules to rebuild) runs as `proof-build-cached` with no overrun;
(ii) the same with `#eval IO.sleep 90000` runs as `proof-build-cached` with an enforced overrun and a failing verdict under
a push to main; (iii) the replay of e41e8aa0b's merge over a build of 7d2b357c2's tree runs as `proof-build-cached-wide`
held to `proof-build`, with no overrun; (iv) a `def` with code appended to every module runs as `proof-build-cached-wide`
in at most 1.05 times the same job's build from nothing; (v) a `def` with code appended to the module with the most
importers within a third (`Whitefoot/Segments.lean`, 83 of 253) runs as `proof-build-cached` with no overrun. Any other
outcome rejects the values, the threshold or the bound.

Two temporary versions of `.github/proof-check.sh` ran the branch's script (cut down to its build stage, so that the real
labels, record and rows were exercised) through the fast workflow's check `proof` on GitHub's hosted machines; both are in
the history of item 912's branch (baed94539 and 015c730c5) before the commit that takes them back. Each case ran
`proof-check.sh` as a workflow would, over main's kept directory brought up to date and given its record (cases i, ii, v:
the directory put back with `rsync` after each), then judged its budget record as a push to main does. Both jobs ran on
an Intel Xeon Platinum 8573C (class xeon-8573c): run 48135207529 (cases i, ii, v and a build from nothing) and run
48135213651 (cases iii and iv). Seconds of the build stage:

| case | modules to rebuild | label, row | seconds | cell | verdict |
|---|---|---|---|---|---|
| i: theorem in `CarriedProofs.lean` | 48 of 253 | `proof-build-cached` | 35.9 | 100 | no overrun, exit 0 |
| ii: i and a 90 s `#eval` | 48 of 253 | `proof-build-cached` | 126.4 | 100 | enforced overrun, exit 1 |
| v: `def` with code in `Segments.lean` | 83 of 253 | `proof-build-cached` | 54.9 | 100 | no overrun, exit 0 |
| build from nothing, 253 modules (job of i, ii, v) | | `proof-build` | 184.3 | 235 | no overrun |
| iii: build from nothing of 7d2b357c2's `proof/` | | `proof-build` | 181.1 | 235 | no overrun |
| iii: e41e8aa0b's merge over it | 167 of 233 (28 changed) | `proof-build-cached-wide`, held to `proof-build` | 123.4 | 235 | no overrun |
| iv: build from nothing, 253 modules (job of iii, iv) | | `proof-build` | 222.8 | 235 | no overrun |
| iv: `def` with code in every module | 253 of 253 (253 changed) | `proof-build-cached-wide`, held to `proof-build` | 223.0 | 235 | no overrun |

Against the criterion: (i) holds; (ii) holds, at 26% over the cell; (iii) holds, at 53% of the cell and 68% of the
7d2b357c2 tree's build from nothing in the same job; (iv) holds, 223.0 s against 222.8 s, 1.001 times, so a wide build that
rebuilds everything costs what a build from nothing costs and the row of `proof-build` is the right bound for it; (v) holds,
54.9 s, 30% of the 184.3 s build from nothing of the job of case v (25% of the other job's 222.8 s), so a change of compiled
code that rebuilds just under a third took a smaller share of a build from nothing than part L2's change did (39.5% to
43.5%), and the cell of 100 s leaves 45 s over it. The values, the threshold and the bound stand. The jobs also show:

- The job restored main's kept directory, which has no record of its sources; a plain `lake build` brought it up to date
  and case `setup`, run with nothing restored, wrote the record (0.4 s). The cases then counted from it: 48 modules for
  `CarriedProofs.lean` and 83 for `Segments.lean`, the numbers the two modules were chosen by. Lake's own `Built` lines also
  print the steps it replays, so their counts (216 and 266) do not say how many it rebuilt.
- Case v built one more `c.o` than case i (1 against 0) and 50 more steps, as a def with code appended is expected to
  (fact 4 of the plan).
- A build from nothing of the same 253 modules took 184.3 s and 222.8 s on two hosted machines of one CPU model, 21% apart,
  against the cell of 235 s of `proof-build` on that class; the second is 12 s under it. These two are not in the sample
  the cells were computed from (the owner's choice not to run more jobs to set values), so a build from nothing on a slow
  machine of that model is close to the cell, and with the earlier builds of that class (165.0 and 197.9 s at 233 modules)
  the rule over all of them would give 285 s (265 s over the two builds of 253 modules alone).

## How much time a small set of modules can take (2026-12-12, item 1023)

### Evidence and question

Can the build choose its row **before** running, using the cost of the modules in
the restored directory? A slower version of the same edit must still trip the same
budget. The question concerns which of the existing two rows to apply. It does
not change either row's values or the checks Lake runs.

[Item 875's probe](https://github.com/Ming-Research/Whitefoot/actions/runs/48556016961/job/149185344982)
at 4642ac2cc on 2026-12-10 used four processors of an EPYC 9V74. The first
build of 48dfda044 over the restored directory took 0.6 s and built no jobs.
Moving to e772c0e09 (the probe's same `proof/` tree) changed 12 module files,
eight new, and put 74 of 285 in the import closure. That is below a third.
The first forward build took 138.6 s against 75 s cached and 205 s cold.
The reverse took 132.9 s. The second forward build took 133.7 s and had 83
built jobs to the first's 107. The probe switched the sources back without
clearing the outputs of the added modules. Only the first forward build
starts with main's original cache. Those job counts include other targets
besides Lean modules.

In the first build `Whitefoot.SyntaxProof.Select` alone took 68 s. It imports
`Shared`, which imports the changed `Whitefoot.SyntaxStatements`. There is a
history for that work even before the edit. [The push of 385b48b17](https://github.com/Ming-Research/Whitefoot/actions/runs/48536541783/job/149117268705)
built that module in 48 s on a Xeon 6975P-C. [The push of 48dfda044](https://github.com/Ming-Research/Whitefoot/actions/runs/48547812430/job/149156523487)
restored that key, replayed the module **without a duration**, built its
`:dynlib` in 43 ms and saved the key the probe restored. Recording only the
last run's `Built` lines would lose the 48 s. A facet such as `:dynlib` cannot
stand in for the module either.

In [Lake v4.35.0's build action](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Common.lean#L299-L331)
the job clock surrounds the build and the trace write. The [serialized trace](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Common.lean#L64-L76)
has no duration. But [a module build](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Module.lean#L993-L1005)
[writes the setup file just before invoking Lean](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Actions.lean#L54-L65).
The difference between the modification times of the
[trace and setup files](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Config/Module.lean#L119-L129)
might give the previous cost in a cache that already exists. This needs a
check on an actual restore. It omits part of setup and the clock precision
can change in transit. The alternative is to save the successful build's
module durations alongside the source hashes, carrying forward unbuilt
modules. That requires a new record and a way to populate it on existing
caches.

### Comparison fixed before the probe

Keep the current count rule as a control and as a floor for wide builds.
On the same changed files and transitive importers compare three ways to
extend it. Let W be the sum of module times, L the longest sum along an
import chain, and P the number of processors available to the job. Compute
each of W, L and max(W/P, L) for the rebuild set and for all the current
modules. For each measure, try calling the build wide also when its share
exceeds one third, using the current split without tuning it to the example.
Count a shared importer once in W. L takes the largest predecessor, and a
cached predecessor costs zero in the rebuild. These are estimates, since
the module times can come from different machines and omit linking. Record
the largest single module too, to see whether accounting for a chain buys
anything.

For a new module or one with no usable interval try the median of the known
module times, with a one-second floor for whole-second timestamps. Use the
previous cost of an edited module. If there are no times, the count alone
remains available. Keep the existing wide outcome for a missing source
record. Compare the predicted names with timed module builds, excluding
replays, native facets and executable targets. Check the restored interval of
`Select` against its last actual build, and check newly written intervals
against the same jobs' [printed durations](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Run.lean#L127-L151).
Reject the timestamp source if the restored expensive module is missing or
differs by more than two seconds from the logged time, or a timed module of
at least ten seconds in the replay lacks a matching interval within two
seconds. Allow for rounding of the two endpoints and Lake's display.

Start each case with a fresh copy of the same build of 48dfda044. Use the
first forward change of item 875, the control theorem in `CarriedProofs`
from the earlier study, and that theorem with an added 105 s delay to
exceed even the largest cached cell. Reject a rule if it leaves item 875
narrow, moves either control to wide, or changes the prediction when only
the delay is added. Check that the ordinary control fits and the delayed
one overruns its cached row, and report the actual wall time and the wide
row for item 875 separately. A cold-row overrun is a separate issue.
Use the existing evidence above for the earlier merges, deleted imports,
builds from nothing and all-module edits. No change to the proof or budget
verdict is part of the experiment.

### Restored times and the same-cache comparison

[The hosted probe](https://github.com/Ming-Research/Whitefoot/actions/runs/48962416239/job/150594436520)
at a92271c40 ran on four processors of an EPYC 9V74. It ran only the build
stage of the driver, including the cleanup, source record, row choice and
`run-check.pl`. The step deliberately exited 1 to print its table in the
engine's failure report. Setup and all three Lake builds exited 0. The
probe judged each budget record with the event and ref of a push to main.

The restore matched the key saved by edd13ac61. All 281 modules had both
files and a positive interval. The build to put the cache back at 48dfda044
took 49.81 s. All 277 modules then had a positive interval. The interval
of `Select` was 48.629 s both times against the earlier 48 s log. In each
of setup, ordinary, item 875 and delay, every timed module had a pair and
the largest absolute differences from Lake's printed times were 0.992,
0.977, 0.980 and 0.991 s. The interval source passed the two-second test
on this restore. It requires no change to what a push saves.

Each case used a separate copy preserving the timestamps of that same
277-module build. The ordinary edit appended
`theorem replayControl : True := trivial` to `Whitefoot/CarriedProofs.lean`.
The delayed edit added `#eval IO.sleep 105000` as well. Item 875 used
e772c0e09. The probe floored each known weight at 1 s and used the median
of the known intervals of current modules, floored at 1 s, for the eight
additions (about 1.18 s each). Both controls had complete history.

| Case | Predicted / current | Timed modules | W, rebuild / all (s) | L, rebuild / all (s) | max(W/4, L), rebuild / all (s) | Wall (s) | Old main verdict |
|---|---|---|---|---|---|---|---|
| Ordinary | 48 / 277 | 48 | 139.32 / 721.60 | 26.71 / 91.42 | 34.83 / 180.40 | 42.09 | pass |
| Item 875 | 74 / 285 | 85 | 223.55 / 731.07 | 75.20 / 91.42 | 75.20 / 182.77 | 114.23 | fail |
| Delay | 48 / 277 | 48 | 139.32 / 721.60 | 26.71 / 91.42 | 34.83 / 180.40 | 146.63 | fail |

The sum alone misses item 875 at 30.6%. Even substituting its largest
module (48.63 s) for the chain in the combined estimate leaves the same
30.6%. The chain through the expensive module includes work before and
after it. The combined estimate puts item 875 at 41.1% and both controls
at 19.3%. Applying the existing 205 s wide and 75 s narrow cells would
pass the first two builds and fail the delayed one. These are comparisons
with the recorded wall times. The probe ran the old classifier.

All predicted names appeared among timed module jobs. Both controls
matched exactly. The eleven extra jobs in item 875 were `Syntax` and the
following modules of `Fixtures` — `Chapter6`, `Chapter6Testing`, `GraphReader`,
`IntVectors`, `ModuleLocality`, `Modules`, `OpCounterexamples`, `OpFactTesting`,
`Probes` and `Select`. Together they cost 23.95 job seconds. This is the
kind of difference seen on the earlier merge replays. Adding all eleven
unconditionally would overcount the controls. The estimate is for choosing
a row, and Lake still determines what to build.

### Cross-check against main

The push that merged item 875 differed from its earlier probe. In the
[actual push](https://github.com/Ming-Research/Whitefoot/actions/runs/48962604214/job/150595024459)
at 4640f1df1 the closure was 78 of 289 on an EPYC 7763 and `Select` took
70 s. The [preceding push](https://github.com/Ming-Research/Whitefoot/actions/runs/48961890874/job/150592771169)
at f369dccb2 (item 815) had another expensive closure, without rebuilding
`Select`. Both pushes passed all six commands and failed the final verdict
on the cached build alone.

The following is a retrospective calculation, using four processors for
each estimate. The wall times are observations. The percentages are
reconstructions from preceding module times, not readings of those jobs'
initial directories. Each row uses the current revision's import graph and
its changed Lean files against the first parent. From left to right the
time shares are W, L and max(W/4, L), each divided by the corresponding
whole-model value. The last column shows the measured wall time against
the two existing cells, narrow then wide.

| Push | Predicted / current | Timed | Work | Chain | Combined | Wall / narrow / wide (s) |
|---|---|---|---|---|---|---|
| [caa46fce3](https://github.com/Ming-Research/Whitefoot/actions/runs/48563268854/job/149211049122) | 48 / 277 | 59 | 16.7% | 24.9% | 16.7% | 43.10 / 100 / 205 |
| [edd13ac61](https://github.com/Ming-Research/Whitefoot/actions/runs/48576661626/job/149258902370) | 52 / 281 | 63 | 17.2% | 27.4% | 17.2% | 71.47 / 75 / 205 |
| f369dccb2 | 90 / 281 | 98 | 41.7% | 78.5% | 41.7% | 101.65 / 75 / 205 |
| 4640f1df1 | 78 / 289 | 89 | 32.7% | 82.2% | 40.5% | 146.90 / 100 / 235 |

[Module inputs](proof-build-costs-2026-12-12.tsv) are in seconds. A dash
means no reading. `seed_s` is the probe's per-module weight after setup,
rounded to milliseconds. The other columns are durations of timed `Built`
lines matching a Lean module name exactly, for setup, the three trials and
the named pushes. The probe's summary used unrounded intervals.

To reconstruct the four rows, start with the seed, discarding every module
timed in setup. Fill those gaps where possible from the 48dfda044 push.
The remaining seed entries come from the restored edd13ac61 cache and
none was built in either of the next two pushes after 48dfda044. The cache
keys in the linked logs connect each push to the next. At each step use
the median for a missing time as above, then replace just the times that
push reports, **after** calculating its shares. No trial timing enters the
reconstruction. It lacks two old module times at caa46fce3, five at
edd13ac61 including four additions, none at f369dccb2 and only the eight
additions at 4640f1df1.

### What the comparisons distinguish

The proposed extension keeps a rebuild wide when the count already says
so, and also uses the wide row when the combined share exceeds a third.
A build with many jobs that can overlap and a build that must perform
much of its work in sequence can each be costly. Dividing the total job
time by available processors accounts for the former. The longest chain
accounts for the latter. Their maximum avoids charging for both when the
jobs on the chain already contribute to the sum.

A chain share alone also separates the three trials, but gives up some
sensitivity. For example, applying the same `CarriedProofs` edit to the
reconstructed inputs before f369dccb2 gives 34.01 / 98.73 s along the
chain (34.5%) and 44.00 / 194.96 s combined (22.6%). A largest-module
share alone also separates the trials, but an edit to
`WhitefootProof.GenGrows` at that point would take the wide row for a
four-module closure, at 25.96 / 48.63 s for the largest module and
29.16 / 194.96 s combined. These two examples are calculations on the
recorded weights, with no wall-time claim.

The estimate does not identify new expensive proofs before their first
build. The cached prices mix machines, the restore may lose timestamps,
and the module graph omits some jobs. The comparison tested a single
parallelism level. Neither the percentages nor the threshold guarantee a
wall time as the proof grows. A timing from the build being judged would
let a slowdown help select its own larger budget.

### Replay with the implemented classifier

[The implementation replay](https://github.com/Ming-Research/Whitefoot/actions/runs/48965118538/job/150603023649)
at `7c4f91d6e` on 2026-12-12 used four processors of a Xeon Platinum 8573C.
It rebuilt the same seed revision over a newer cache, then gave each of the
three cases a fresh copy of that seed. The probe ran the driver's build stage
and judged the budget record as a push to main. All three Lake builds passed.

| Case | Estimated rebuild / full (s) | Predicted / timed modules | Wall / budget (s) | Budget verdict |
| --- | --- | --- | --- | --- |
| Ordinary | 37.979 / 199.756 | 48 / 48 | 45.72 / 100 | pass |
| Item 875 | 121.111 / 202.416 | 74 / 85 | 126.84 / 235 | pass |
| Delay | 37.979 / 199.756 | 48 / 48 | 150.53 / 100 | fail |

The two controls had identical estimates and used the cached budget. Item 875
used the cold budget under `proof-build-cached-wide`. Lake again built eleven
additional modules for item 875 and built every predicted module in all three
cases. The probe reported the difference after the build.

On the ordinary case's restored directory, eleven paired invocations of the
classifier alternated the old and new code. The median rose from 48.69 ms
(47.98–49.96 ms) to 53.71 ms (52.65–55.25 ms), with a median paired difference
of 5.03 ms. This times the classifier process, including its input reads and
processor query, apart from cleanup and Lake execution.

## Build budgets after the classifier change (2026-12-12)

The [run ledger](proof-build-budgets-2026-12-12.tsv) covers the completed
main pushes and main-ref dispatches of `proof.yml` from CPU logging at
`b6312c727` through the `47bf9ed3d` push. It includes dispatch
[48144734618](https://github.com/Ming-Research/Whitefoot/actions/runs/48144734618),
which checked `b6312c727` before it reached main. The last push is
[48975264462](https://github.com/Ming-Research/Whitefoot/actions/runs/48975264462).
The next dispatch, 48975326500, was still running at collection.
The workflow head comes from the Actions listing. The checkout, CPU, stage,
time and verdict come from the proof job log. The abbreviated checkout is
the one Git printed. Of 58 jobs, two were skipped and 56 recorded build
times. The build stage succeeded in 54 jobs, including jobs that failed
later. The wide builds in
[48971342950](https://github.com/Ming-Research/Whitefoot/actions/runs/48971342950/job/150622764340)
and [48971702058](https://github.com/Ming-Research/Whitefoot/actions/runs/48971702058/job/150623957556)
finished within budget but exited with code 1. The ledger retains those
times. The replay uses successful builds because a failed build may
finish before completing the work the budget is meant to cover.

The 27 pushes and 29 dispatches with readings all restored a cache.
The dispatches checked revisions ahead of their workflow heads.
The proof rows' 20-build threshold uses actual builds of main. The
count-and-time classifier has two eligible readings from main. EPYC 9V45
took 3.63 s with zero modules predicted and Xeon Platinum 8573C took
81.59 s. All other CPU and stage pairs have zero eligible readings.
The table tool reports no change. An older narrow label needs evidence
of the new classification before it can enter the calculation.
Wide restores remain available to check the cold limit.

### Where the time goes

In [48965303818](https://github.com/Ming-Research/Whitefoot/actions/runs/48965303818/job/150603613097)
the EPYC 9V45 cold build took 243.43 s after the ordinary coverage
stage (2.50 s). Lake's slowest Lean jobs were `Select` (70 s),
`GrammarDataKernel` (37 s), `GenGrows` (22 s), `WorkedRender` (19 s)
and `ObligationSound` (17 s). In
[48963843126](https://github.com/Ming-Research/Whitefoot/actions/runs/48963843126/job/150599006542)
two fresh builds of main at `4640f1df1` on Xeon 6975P-C took 251.93
and 257.32 s. Their slowest jobs were `Select` (76 and 78 s),
`GenGrows` (28 s each), `WorkedRender` (21 s), `ObligationSound` (20 s)
and `Shape` (14 s). Main was already over 205 s before the new
grammar-data proof. This probe built all default Lake targets in a fresh
directory, so its times include building the coverage target. Its printed
summaries repeat the same readings.

The table-proof probe [48967373970](https://github.com/Ming-Research/Whitefoot/actions/runs/48967373970/job/150610136632)
on EPYC 9V45 measured a same-host cold pair of 228.206 s on main
(`410202edb`) and 239.341 s with the proof (`43f2c840c`), adding
11.135 s. Both exceeded 170 s. The other CPU readings in that probe
family also timed every default Lake target from nothing, inside
the syntax check. They include the coverage target and support
provisional values. The probe printed selected table jobs, so its
logs cannot rank all the jobs of those main builds. The stopped branch
attempts supply no reading.

The new classifier reported a small restore in
[48973738336](https://github.com/Ming-Research/Whitefoot/actions/runs/48973738336/job/150630361494)
on EPYC 7763. The estimate was 42.778 of 219.623 s for 69 of 295 modules,
and the build took 105.62 s. The slowest Lean jobs were
`Fixtures.OwnershipCounterexamples` (19 s), `Fixtures.DerivationOrderTesting`
(17 s), `Fixtures.Chapter6` (11 s), `Fixtures.DerivationTesting` (10 s)
and `Fixtures.SyntaxStatementChecks` (8.9 s). On EPYC 9V74,
[48972886773](https://github.com/Ming-Research/Whitefoot/actions/runs/48972886773/job/150627667876)
took 78.66 s. Its corresponding top jobs took 13, 11, 8.3, 8.2 and 6.1 s.
That job used the earlier count rule. Both jobs show the same restored
cache key (ending in `318983`), identical `proof/` trees (`3ac348a4e`)
and the same module count. This supports the narrow classification for
the 9V74, with the time estimate observed on the 7763. The earlier table
proof overruns in [48971042588](https://github.com/Ming-Research/Whitefoot/actions/runs/48971042588/job/150621704275)
and [48971855458](https://github.com/Ming-Research/Whitefoot/actions/runs/48971855458/job/150624244930)
also used the count rule. Their slowest jobs were `TablesModel` (20 and
27 s), `TablesArmsCheck` (16 and 22 s), and the ownership and derivation
fixtures (13 and 11 s, then 19 and 16 s).

The earlier main overruns of 146.90 and 101.65 s spent their longest
module jobs in `Select` and the operation proofs, respectively. The
classifier comparison above already tested their routing problem.
The [grammar-data investigation](../spec-redesign/LEAN-L2.md#item-869s-grammar-data)
also timed lower-cost kernel checks for comparisons and index validation.
Further options suggested by the job rankings are reducing work in
`Select` or avoiding the fixture rebuilds. The logs give no verified
redundant proof step or unnecessary dependency to remove. The same-host
table-proof pair isolates that change's added time, but the data leave
source growth and host variance unresolved for the rise in cold readings
across dates. There is no concrete further change to isolate in CI here.

### Provisional values for decision

The inputs below support provisional budgets on CPUs with observed
overruns. They are not a 20-run recomputation. Each indication is 1.1
times the maximum plus its distance above the median, rounded up to 5 s.

| Build | CPU | Current (s) | Supporting runs | Times (s) | Median (s) | Maximum (s) | Indicated (s) |
| --- | --- | ---: | --- | --- | ---: | ---: | ---: |
| Cold | EPYC 7763 | 235 | [48967364575](https://github.com/Ming-Research/Whitefoot/actions/runs/48967364575), [48969050030](https://github.com/Ming-Research/Whitefoot/actions/runs/48969050030) | 389.705, 396.386 | 393.0455 | 396.386 | 440 |
| Cold | EPYC 9V45 | 170 | [48965303818](https://github.com/Ming-Research/Whitefoot/actions/runs/48965303818) | 243.43 | 243.43 | 243.43 | 270 |
| Cold | Xeon Platinum 8573C | 235 | [48967367340](https://github.com/Ming-Research/Whitefoot/actions/runs/48967367340) | 350.189 | 350.189 | 350.189 | 390 |
| Cold | Xeon 6975P-C | 205 | [48963843126](https://github.com/Ming-Research/Whitefoot/actions/runs/48963843126), two builds | 251.93, 257.32 | 254.625 | 257.32 | 290 |
| Narrow restore | EPYC 7763 | 100 | [48973738336](https://github.com/Ming-Research/Whitefoot/actions/runs/48973738336), [48974561163](https://github.com/Ming-Research/Whitefoot/actions/runs/48974561163) | 96.67, 105.62 | 101.145 | 105.62 | 125 |
| Narrow restore | EPYC 9V74 | 75 | [48972886773](https://github.com/Ming-Research/Whitefoot/actions/runs/48972886773) | 78.66 | 78.66 | 78.66 | 90 |

The cold EPYC 9V74 cell has no comparable new overrun. Other narrow
cells have no evidenced need for a raise. The rule for the owner-added
Xeon columns uses the largest recomputed class value once a row has
one. This sample yields none. The largest cold value is also the
fallback for unmapped CPUs. Under the full proposal it rises from 235
to 440 s, covering the 357.896 s raw cold reading on an unmapped
Xeon Platinum 8370C in [48967370074](https://github.com/Ming-Research/Whitefoot/actions/runs/48967370074).

### Replay

The replay looked up the CPU of each successful build stage in each
table and used the largest Linux cell on unmapped CPUs. Wide restores
used the cold row. These are stage comparisons. Dispatches report the
overrun while applicable main pushes enforce it.

Of the four stages measured with the new classifier and six earlier
wide restores, nine fit both tables and 48973738336 changes from
over to within. Across all 54 successful stages with their original
labels, 47 fit both tables, five go from over to within (48523676254, 48523749583,
48970575971, 48972886773 and 48973738336), and two remain over
(48961890874 and 48962604214). None newly exceeds its budget. The
original labels describe the verdicts at the time. The reconstruction
above puts the last two builds under the wide limit, within the
current cold cells.

The six cold readings supporting the proposal exceed their current
cells and fit the proposed cells. The EPYC 9V45 paired probe's
228.206 and 239.341 s builds also exceed 170 s and fit 270 s. The
8370C reading exercises the fallback. The narrow 8573C cell stays
at 100 s, so the earlier 150.53 s delayed restore still goes over.

Freezing a provisional calculation at the first new-classifier
7763 dispatch (105.62 s) gives 120 s. The later 96.67 s dispatch
with a newer proof tree fits both 100 and 120 s. This checks the
earlier estimate on a later build, although it gives the same verdict
under the existing limit. The two 6975P-C cold readings come from
one probe. The window provides no other eligible later readings
for an independent comparison of the provisional values.

### Owner's decision for small restores

The owner chose 125 s for EPYC 7763 and kept 75 s for EPYC 9V74
pending a reading classified by estimated time on that CPU. The
EPYC 7763 increase also raises the unmapped-CPU fallback for narrow
restores from 100 to 125 s. In the ledger the unmapped Xeon 6973P-C
reading of 81.27 s fits both.

With only the approved narrow change applied, the 105.62 s build
changes from over to within and the other nine readings in the
new-classifier and inherently wide comparison still fit. Across the
54 successful stages with their original labels, four change from over
to within (48523676254, 48523749583, 48970575971 and 48973738336), three remain over
(48961890874, 48962604214 and 48972886773), and 47 still fit both.

The next main pushes were outside the calculation window.
[48976165343](https://github.com/Ming-Research/Whitefoot/actions/runs/48976165343/job/150638019058)
rebuilt 168 of 298 modules on Xeon 8573C as a wide restore in
225.25 s against 235 s. [48976902924](https://github.com/Ming-Research/Whitefoot/actions/runs/48976902924/job/150640361103)
rebuilt 53 of 298 on Xeon 6975P-C as a narrow restore in 49.51 s
against 100 s. Both are within the existing limits, with no new
reading for the two narrow cells considered by the owner.

### Owner's decision for cold builds

The owner chose the EPYC 9V45 increase from 170 to 270 s and the Xeon
6975P-C increase from 205 to 290 s. The 9V45 reading was taken in the
ordinary build stage. The 6975P-C readings repeat the same cold probe on
one host. The owner kept the current values for EPYC 7763 and Xeon
8573C, where the support came from the raw table-proof probes.

The approved cold limits cover the three cited readings and both sides of
the EPYC 9V45 paired probe. The unmapped-CPU fallback rises from 235 to
290 s. The 8370C probe at 357.896 s still exceeds it, and the cold 7763
and 8573C probe readings still exceed their 235 s cells. All wide restores
in the ledger already fit their cold cells. The 54-stage replay therefore
has the same four over-to-within changes and three remaining overruns
reported above for the approved narrow change, with no newly over-budget
builds. None of the regular proof runs in the ledger had a cold build.

## Module names in the restored directory

On 2026-12-12 the [cache regression run](https://github.com/Ming-Research/Whitefoot/actions/runs/48975332348/job/150635384306)
at `da4386a3e` built the small package in `.github/test-proof-cache.sh` with
the pinned Lake and ran the original restore cleanup over its build directory.
The coverage stage observed the directory before the build stage could
recreate files. Cleanup had removed the native library of `Whitefoot.OpRows`
and the `.olean` and `.setup.json` of `Whitefoot.«A.B»` while both sources
still existed. It kept the `.olean` and `.setup.json` of `Whitefoot.«Keep.Gone»`
after the test removed that source, because `Whitefoot/Keep.lean` still existed.
These are effects of cutting the artifact path at its first dot. A native
module library uses Lake's mangled, package-qualified symbol stem, while a
quoted module component can contain a literal dot in the path on disk.
The test records deletion and retention before recompilation and does not
measure rebuild time.

For the cleanup change, compare the two drivers on separate copies of the
same Lake directory with the same proof sources, on one CI runner. Read
cleanup wall time separately from the build stage's wall time, and record
the deletion count as a control. This checks whether invoking Lean to decode
the plugin names costs more than the build work it saves. One paired run
first checks the method. If the added cleanup time cancels the saved build
time, the decoder approach needs a cheaper way to recover the same names.

The [paired run](https://github.com/Ming-Research/Whitefoot/actions/runs/48986728005/job/150671823335)
on 2026-12-12 used one Xeon 6975P-C runner with four processors. Both sides
began with copies of the same exact-hit cache and ran the coverage and build
stages in the same checkout. The baseline ran the cleanup from `888c24611`.
The candidate ran the cleanup at `5477ef602`.

| Cleanup | Files removed | Cleanup wall (s) | Coverage wall (s) | Build wall (s) | Sum (s) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | 884 | 0.734 | 0.80 | 2.91 | 4.444 |
| Candidate | 0 | 1.964 | 0.70 | 0.50 | 3.164 |

Both builds passed. The baseline build relinked 221 module plugins. The
candidate spent 1.230 s more on cleanup and 2.410 s less on the build. The sum
of the three phases fell by 1.280 s in this run. The sample covers an exact
cache hit on one runner, with the baseline run first.

## The present policy (item 1820, 2026-12-23)

[Where a Lean check starts](lean-build-starts.md) has the comparison this rests
on. An entry is named by the runner's system, the hash of the toolchain and
lakefile and the Git tree of `proof/`, so that it can be found from any commit.
A check starts from the entry of its commit's history whose modules to rebuild
last took the least time, or from one of main's history where it has none.
`proof.yml` keeps each passed build of a run on main's ref, the engine's check
before a merge included. `fast.yml` keeps its cold and wide builds, and of a
failed one the modules it finished. Formal checks start only from builds of
`proof.yml`. The repository's cache limit was 30 GB, raised from GitHub's free
10 GB on 2026-12-23. See the
[later increase](../lean-cache-size/README.md#the-limit-on-2026-12-29).
It needs a budget for the space above 10 GB, since GitHub
makes the cache read-only once the budget is spent. The organization's Actions
budget is 5 USD a month and stops use beyond it. The policies in the sections above and below are the
earlier ones.

## A fast build shared within one work

Two fast checks of W505 restored the same main entry. The checked commits
had identical proof trees (`git rev-parse 73444e815c2c:proof 2140ec5c91d8:proof`).
Both builds reported 27 changed sources and 300 of 365 modules to rebuild.
The first took [289.51 s](https://github.com/Ming-Research/Whitefoot/actions/runs/49093823997)
and the second [303.45 s](https://github.com/Ming-Research/Whitefoot/actions/runs/49094496386).
An entry for each request would repeat the same data.

The first work-cache policy tried the exact main key, then one key for the
work, runner OS, Lean toolchain and lakefile, then the newest compatible main
entry. It saved the first cold or broad build after all six stages passed.
Later edits left that entry in place until GitHub evicted it. The
[source-specific policy](lean-rebuilds.md#checking-source-specific-work-caches)
allows several builds for the same work and configuration. Lake checks the
current inputs, the script prunes deleted modules and formal checks read only
the main namespace.

To repeat the comparison, dispatch `fast.yml` twice on the same workflow revision
with `runner=github`, `work=505`, `checks=["proof"]` and distinct call names.
Use the two commits above in order. In `gh run view RUN --log` compare the
matched key, modules to rebuild and the seconds on the `END proof-build` lines.
The second build should have no changed modules and run all six stages.

## The build's time limit in the fast check (item 1522)

The fast check's `proof` step stopped every stage at 900 s (`WHITEFOOT_CHECK_TIMEOUT`) in a job of 20 minutes.
A broad rebuild of a change below the models' common imports (550 or more of about 590 modules)
was stopped at 900 s with exit 124 and no failed module on AMD EPYC 7763 hosts
(runs 50476219879, 50477841068, 50482162835, 50484826454, 50491354056), and took 617 to 801 s on other CPU models
(runs 50486238120, 50479465332, 50487397716, 50496416037, 50497632470), 882 s on one commit
and 902.099 s in the run 50495492059, which the limit stopped.
Those runs are the reports of the work's observations; the engine's records of the fast check's `proof` job
(4,332 rows, queried on 2026-12-19) show that the 15 longest jobs, 1,028 to 1,079 s, all failed in the step `proof`:
a build stopped at 900 s leaves 128 to 179 s for the rest of the job: checkout, toolchain install, cache restore,
the other stages and the upload (a reading of those totals, not a timing of each step).
The 2,526 recorded `Test results` jobs took at most 47 s after at most 63 s of queue.

The build stage's limit is now 1,260 s (21 minutes) in the fast check, the other five stages keep 900 s, and the job
has 24 minutes. A build that uses its whole limit then leaves 3 minutes for the rest of the job, about the 128 to
179 s seen. `proof.yml` sets no `WHITEFOOT_CHECK_TIMEOUT`, so its stages keep `run-check.pl`'s 1,800 s in a job of
30 minutes, and it is unchanged. A job that runs its whole 24 minutes, followed by the `Test results` job (up to 47 s after up to 63 s of queue),
can pass the engine's 25-minute limit for the whole request; only a build that is close to its own limit does that.

**The stop now follows the budget (item 1737, 2026-12-22).** A restored build's budget is a cell times its estimate
plus 30 s over 100 s, so it grows with the rebuild: the largest cell, 245 s, at the whole model's estimate of 1,133 s
gives 2,850 s, far past the 1,260 s above, and run 51087839293 built for 1,226.6 s against a budget of 1,993 s. The
build stage now stops at the later of its workflow's limit (1,260 s here, 1,800 s in `proof.yml`) and 300 s past its
budget, so that a slow build is reported over budget before it is stopped. A fixed larger stop would be passed by the
budget after about 5% more model. The `proof` jobs of both workflows have 90 minutes, and the engine waits 95 minutes
for a fast request (170 since item 2051, [lean-split-fast.md](lean-split-fast.md)) and 100 for a full workflow (170 since
item 2038, [lean-split-build.md](lean-split-build.md)).
