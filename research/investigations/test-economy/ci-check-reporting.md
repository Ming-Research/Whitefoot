# CI check reporting: what the faults looked like

Findings behind item 1673, read on 2026-12-23 from hosted runs and the engine's records. Each is one observation, not a criterion set beforehand.

## Lean warnings on a repeated or restored build

A two-module Lake project on Lean 4.35.0 (run 51443589731): the second `lake build`, `lake exe`, `lake --no-build build` and a build after editing only the importer each print the unchanged module's warnings under `Replayed`. The fast `proof` check of main's tree on a restored main cache (run 51443589416) printed 43 distinct warnings in 19 files (15 unused simp arguments, 13 deprecations, 12 unused section variables, 3 unused variables). So a check of the build's log sees every module's warnings.

The same project built with `lake build --wfail` (run 51450321610) built every target, the warned module's importers and the executable included, then exited 1 naming the warned module; a second such build failed again on the replayed warning, `lake --no-build exe` after it ran and exited 0, and a module with only an `info:` line passed.

The proof check now builds with `--wfail`, so a Lean work in flight turns red as soon as its change, or a merge of main into it, adds a warning. Merging main into the branch of item 1673 did so once: the merged modules brought four unused section variables (run 51460917678).

## `repository-invariants` on Xeon 6975P-C

The engine's readings step from about 22.2 s to 24.1 s where the base first holds PR1176 (`1a5b0b6cd`, item 1737); PR1177 (`7da0065b6`), which first looked like the boundary, merged on top of it. Both scripts timed three times each on one 6975P-C (run 51448565761), wall seconds:

| Revision | `test-proof-check.sh` | `test-run-check.sh` |
| --- | --- | --- |
| `1a5b0b6cd~1` | 13.19, 12.73, 12.69 | 7.09, 7.05, 7.05 |
| `1a5b0b6cd` | 14.62, 14.65, 14.74 | 7.15, 7.15, 7.13 |
| main at `8a55af0e3` | 14.55, 14.50, 14.56 | 7.13, 7.11, 7.07 |

PR1176's added proof-check cases account for the step. The two scripts and `host-toolchain.sh --self-test` run one after another in `_repository-tools`.

## The Windows I/O host failure on `7da0065b6`

Job log of run 51139527092: the stage `windows-ordinary-values` failed with `Assertion failed: handles_after == handles_before, file src/backend/ordinary_values_probe.c, line 692`, so `windows-bridge-init` after it never ran. The assertion compares the process-wide handle count across one refused open. The same commit passed when run again. The cause is not confirmed: the log does not give the two counts.

## The cancelled `asan programs` job on `7da0065b6`

Run 51139526950: cancelled at the job's 30 minute limit. Its log answers HTTP 404, so the cause cannot be read.

## The fast `proof` check with nothing to restore

Run 51333893297: neither a Lake directory nor module timings were restored, the build ran as `proof-build-unestimated` and was stopped at 1260 s. Builds from nothing with an estimate took 1196 to 1524 s on the same day.

## Unit part 3 and the footprint test (2026-12-23)

`driver::tests::kernel_corpus::the_access_list_covers_the_old_checkers_footprints`
calls `corpus()` and is not in `@corpus_readers` of `.github/shard-tests.pl`, so
the round robin over sorted names places it in part 2, 3 or 4, where it builds
the shared corpus a second time beside about 1,450 other tests; the part it
lands in changes with the test list. Read from the job logs of four gate runs
(temporary workflow, run 51451626120); part 1 holds the listed readers.

| gate run | commit | part with the footprint test | its seconds | that part | part 1 |
|---|---|---|---:|---:|---:|
| 51297319997 | 364ea95ec8 | 2 (EPYC 9V45) | 66.7 | 110.9 | 72.2 (9V74) |
| 51339388637 | c19383902d | 3 (EPYC 7763) | 236.4 | 284.2 | 66.3 (9V45) |
| 51397115797 | 4210805732 | 4 (EPYC 9V74) | 190.5 | 229.5 | 68.6 (6975P) |
| 51423222031 | 2439846d5f | 3 (EPYC 9V74) | 108.4 | 147.7 | 104.1 (7763) |

The test was added by `07a5a5447`. A search of `compiler/src/driver/tests` for
functions that call `corpus()` finds no other reader missing from the list.

## repository-invariants: which branch ends last (2026-12-23)

From the static job logs of the same temporary run: on an EPYC 9V74 (gate run
51423222031) `test-proof-check: ok`, the end of the tools branch, came 2.9 s
before the files branch's last line; on a Xeon 6975P-C the tools branch ended
0.3 s after it. Moving `test-proof-check.sh` to a branch of its own would have
shortened these two stages by at most 0.3 s. Item 1665 measured no gain from
running every self-test side by side.

Engine readings of the stage whose job passed and whose commit holds PR1176
(`1a5b0b6cd`), among the newest 200 readings of the stage: EPYC 7763
39 (median 35.8, maximum 38.9), EPYC 9V74 40 (33.7,
40.7), EPYC 9V45 25 (26.9, 31.2), Xeon 6975P-C 44 (24.2, 24.8), Xeon 8573C 23
(34.0, 43.6). Every column of the row has the 20 runs the budget rule asks for.

## A name no test has (2026-12-23)

The engine already tells it apart from a skipped name (fast run 51451989034 on
main `8a55af0e3`): `not run: no test in the run has this name` against `not run:
each test it names was skipped`.
