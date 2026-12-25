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

Added after the first measurement: the sum also takes the importers whose time
a change moves. The change to `ConcurrencyLemmas.piecesAt` edits one module and
saves in another: by the first rule it passed only through that module's native
compile time (10.69 to 9.47 s; elaboration alone 7.42 to 7.23 s), while its
importer `CleanupTransfer` fell from 39.6 to 26.4 s.

`collect.py` reads the last 60 runs that ran the build job (2026-12-25, push
and engine runs) and totals Lake's `Built <module> (<time>)` lines. These
seconds are taken while four processes build at once, so they are larger than
a module built alone. `modules.tsv` holds the 60 modules with the largest
total, `runs.tsv` each run. The first 20 modules hold 43852 of 217386 module
seconds (20%), the first 100 hold 44%, and `Fixtures` 36%. The 51 runs that
built anything built a mean of 4263 module seconds.

## Where the time of the first twenty goes

Ranks are the order of `modules.tsv`. Steps were profiled alone (`lake lean
<file> -- --profile -Dtrace.profiler=true`, Intel Xeon Platinum 8573C, run
51746760352, base d3c7ec04c; seconds include the profiler), except where a run
is named. Paired results without a run named are in `timings.tsv`.

| rank, module | slow step | outcome |
|---|---|---|
| 1 `FirstCaseWalk` (on main now the parts `WalkPart0` to `3`) | one `decide +kernel` a part, 7.6 to 11.1 s. One part (run 51774295505): 1.6 s walking, about 3.2 s the race check of the leaves, 1.1 s the end-of-life check, 0.9 s the event order | unchanged. Computing each machine's successors once: 7.04 against 7.21 s (run 51773272942). A race check that looks ahead only from an access: 4.87 to 4.55 s with that test alone, about 0.3 of a part's 7 s |
| 2 `CleanupTransfer` | `#guard`s, one 20.7 s; 48.5 s interpretation | 39.6 to 26.4 s, by `ConcurrencyLemmas.piecesAt` stopping at the first rearrangement that holds |
| 3 `ViewShared` | `cbv` and kernel checks in `example`s, 4 to 13 s each | unchanged. `decide +kernel` in place of `cbv` does not elaborate: the statements have no `Decidable` instance |
| 4 `Prelude.ReadProof` | kernel check of `parse_of`, 38.7 s; three others 42 s elapsed beside it | 37.9 to 4.6 s: the kernel no longer unfolds the lexer and recognizer |
| 5 `OwnershipCounterexamples` | no command above 1.5 s; interpretation 11 s, elaboration 7.5 s | unchanged: the time is spread over many small commands, so no one step to make cheaper |
| 6 `ViewSources` | `Concrete.passes`: `cbv` 55 s | unchanged. `decide +kernel` there fails to reduce |
| 7 `DrainedSteps` | `#guard`s, one 18.0 s; interpretation 32 s | 28.6 to 11.0 s: its helpers compiled, in `DrainedStepsForms` (0.9 s) |
| 8 `SecondCaseWalk` | `walked`, one `decide +kernel`, 31 s: each function body analyzed again at every machine | 33.7 to 28.2 s: the analysis states are a literal, checked once |
| 9 `TypeProof.InputQuestionInventory` | kernel check of `supplyingArgument_eq`, 36.6 s | 29.9 to 1.3 s: proved over any summaries |
| 10 `OwnershipTargets` | `#eval`s, up to 5.8 s; interpretation 22 s | 23.7 to 15.1 s: the runs' results shared. Compiling the helpers in a module of their own gained nothing |
| 11 to 15 `OwnershipAtomicRealizesWalk6, 2, 5, 4, 3` | the atomic realization's case walks | no longer on main (retired by ceba7f557) |
| 16 `StateCounterexamples` | no command above 1.5 s; elaboration 8 s | unchanged: no one step to make cheaper |
| 17 `OwnershipAtomic` | two `#eval`s of 7 s walking the same program | 12.7 to 7.1 s: one walk |
| 18 `SecondCaseProof.Parses` | `decide +kernel` of two records, 10 and 18 s; the token check is the largest field | 20.7 to 18.0 s: each token text checked once |
| 19 `FirstCaseProof.DivisionClosure` (with `FactsClosure`, six parts each) | one `decide +kernel` a part, 15 s, 11.6 s of it searching for the keys again (run 51765532196) | each part 16 to 11 s, peak memory 4.1 to 3.5 million kB: the keys are read along a literal tree |
| 20 `OwnershipAtomicRealizesWalk1` | the atomic realization's case walk | no longer on main (retired by ceba7f557) |

## What the changes gave

`timings.tsv` holds the medians, elaboration alone, Lake's native compile and
link, and peak memory: of run 51759747473 (Intel Xeon 6975P-C, base
8d1aee757) for ranks 2, 4, 7, 9, 10 and 17, and of run 51767378167 (AMD EPYC
7763, same base) for ranks 8, 18 and 19. Summed over what each change edits or
moves, native parts included, the facts closures fall 28% (202.6 to 145.1 s),
the second case's walk with its importers 14% (41.1 to 35.3 s) and `Parses`
13% (21.0 to 18.3 s).

`Fixtures.FirstCaseStates`, edited to take the closure's keys from the same
tree search, rose from 2.32 to 2.40 s (run 51775978357, AMD EPYC 9V45); the
facts closures' sum with it still falls 28%.

`CleanupCutByOrder` and `DrainedStepsMore` import changed modules and were
measured and not moved (rows marked `unmoved`; their native seconds are taken
as unchanged). `DraftReferenceGaps`, `OwnershipAtomicTesting` and
`OwnershipHandleCycle` call `walksClean`, which does the same work as before;
they were not timed.

`rebuilt.tsv` holds which of these modules each run of `runs.tsv` rebuilt, and
`savings.py .` applies each module's ratio to its median seconds there:
a mean of 167 module seconds in each of the 51 runs that built anything (the
other 9 built nothing), of 4263, or about 42 s of a build on four processors.
This is an estimate: the ratios are of modules built alone. The facts closures'
parts are new on main and were built by 2 of those runs, so they count for
little in that mean; each run that rebuilds all twelve saves about 94 module seconds
from them alone.
