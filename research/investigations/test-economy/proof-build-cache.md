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
