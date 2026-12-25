# The slowest Lean modules of the proof build

Question: which modules take the most build time in recent runs of
`proof.yml`, weighted by how often they are rebuilt, and can each one's slow
step be made cheaper without checking less?

Comparison, fixed before any change: base and candidate built in one job on
one runner, then each module built alone (`lake lean`), one warm-up and three
interleaved rounds without the profiler, medians. A change stays only where the
sum over what it adds or edits, native compile and link included, falls by at
least 10% and by more than the runs vary, with each module's peak memory at
most 110% of before.

`collect.py` reads the last 60 runs that ran the build job (2026-12-25, push
and engine runs) and totals Lake's `Built <module> (<time>)` lines. These
seconds are taken while four processes build at once, so they are larger than
a module built alone. `modules.tsv` holds the 60 modules with the largest
total, `runs.tsv` each run. The first 20 modules hold 43852 of 217386 module
seconds (20%), the first 100 hold 44%, and `Fixtures` 36%. The 51 runs that
built anything built a mean of 4263 module seconds.

## Where the time of the first twenty goes

A profile of each alone (`lake lean <file> -- --profile
-Dtrace.profiler=true`, Intel Xeon Platinum 8573C, run 51746760352, base
d3c7ec04c). Seconds include the profiler. The case walks of the atomic
realization (ranks 11 to 15 and 20) are no longer on main, and the walk of
`FirstCaseWalk` and the closure of `DivisionClosure` are now checked in parts
on main.

| module | slow step, profiled | outcome |
|---|---|---|
| `FirstCaseWalk` | one `decide +kernel` a part, 7.6 to 11.1 s (`WalkPart0`) | not tried |
| `CleanupTransfer` | `#guard`s, one 20.7 s; 48.5 s interpretation | changed (`ConcurrencyLemmas.piecesAt`) |
| `ViewShared` | `cbv` and kernel checks in `example`s, 4 to 13 s each | `decide +kernel` in place of `cbv`: no `Decidable` instance |
| `Prelude.ReadProof` | kernel check of `parse_of`, 38.7 s; three others 42 s elapsed beside it | changed |
| `OwnershipCounterexamples` | no command above 1.5 s; interpretation 11 s, elaboration 7.5 s | not tried |
| `ViewSources` | `Concrete.passes`: `cbv` 55 s | `decide +kernel`: fails to reduce |
| `DrainedSteps` | `#guard`s, one 18.0 s; interpretation 32 s | changed (helpers compiled, `DrainedStepsForms`) |
| `SecondCaseWalk` | `walked`, one `decide +kernel`, 31 s | not tried |
| `TypeProof.InputQuestionInventory` | kernel check of `supplyingArgument_eq`, 36.6 s | changed |
| `OwnershipTargets` | `#eval`s, up to 5.8 s; interpretation 22 s | changed (runs shared); helpers compiled gained nothing |
| `OwnershipAtomic` | two `#eval`s of 7 s walking the same program | changed (one walk) |
| `StateCounterexamples` | no command above 1.5 s; elaboration 8 s | not tried |
| `SecondCaseProof.Parses` | `decide +kernel` of two records, 10 and 18 s | not tried |
| `FirstCaseProof.DivisionClosure` | one `decide +kernel` a part, 14.6 s (`DivisionPart0`) | not tried |

## What the changes gave

`timings.tsv` holds the medians of run 51759747473 (Intel Xeon 6975P-C, base
8d1aee757): elaboration alone, Lake's native compile and link, and peak memory.
`CleanupTransfer` falls from 39.6 to 26.4 s with no edit of its own: its time
is in `ConcurrencyLemmas.piecesAt`, which now stops at the first rearrangement
that holds; `ConcurrencyLemmas` itself changes little.

`rebuilt.tsv` holds which of these modules each run of `runs.tsv` rebuilt, and
`savings.py .` applies each module's ratio to its median seconds there:
a mean of 156 module seconds in each of the 51 runs that built anything (the
other 9 built nothing), of 4263, or about 39 s of a build on four processors.
This is an estimate: the ratios are of modules built alone.
