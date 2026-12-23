# CI check reporting: what the faults looked like

Findings behind item 1673, read on 2026-12-23 from hosted runs and the engine's records. Each is one observation, not a criterion set beforehand.

## Lean warnings on a repeated or restored build

A two-module Lake project on Lean 4.35.0 (run 51443589731): the second `lake build`, `lake exe`, `lake --no-build build` and a build after editing only the importer each print the unchanged module's warnings under `Replayed`. The fast `proof` check of main's tree on a restored main cache (run 51443589416) printed 43 distinct warnings in 19 files (15 unused simp arguments, 13 deprecations, 12 unused section variables, 3 unused variables). So a check of the build's log sees every module's warnings.

The same project built with `lake build --wfail` (run 51450321610) built every target, the warned module's importers and the executable included, then exited 1 naming the warned module; a second such build failed again on the replayed warning, `lake --no-build exe` after it ran and exited 0, and a module with only an `info:` line passed.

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
