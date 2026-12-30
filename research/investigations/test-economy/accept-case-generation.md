# Generating accept cases in the conformance walk

The conformance walk judged an `accept` case by checking it and generated no
code for it, so a program that checks and then stops in lowering, target
layout or LLVM passed the gate. This record says what generating those cases
found, what it costs, and why the walk runs two of the six overlap modes.
Measurements are of 2026-12-22 on GitHub's hosted Linux runners, with the
`gate` profile unless a row says otherwise.

## The silent exit of one part

Item 1528 repeats a report of 2026-12-19. In-process compilation of the
`accept` cases, split by sorted index modulo 8, ended without output for the
part whose remainder is 6 on default worker stacks
([50512214268](https://github.com/Ming-Research/Whitefoot/actions/runs/50512214268),
[50512215845](https://github.com/Ming-Research/Whitefoot/actions/runs/50512215845)),
and passed when each case ran alone on a 64 MiB stack. A stack overflow was
suspected.

The same eight parts were run on the current tree
([51062146796](https://github.com/Ming-Research/Whitefoot/actions/runs/51062146796))
and on the tree the report used
([51062146943](https://github.com/Ming-Research/Whitefoot/actions/runs/51062146943)),
with the gate's cargo settings and with the fast check's. In all four, part 6
failed with exit status 101, an ordinary failed assertion, and the other seven
passed. The failing case is `op9-neg-known-overflow-in-unused-schema`, whose
sorted index is 406, and 406 modulo 8 is 6. It stopped with a target-layout
failure, `Unrepresentable`, in every overlap mode.

The case declares `Giant`, a struct larger than the target can address, and a
generic function that would allocate it if anything called it. STOR-6 limits
the layout obligation to the types a program materializes, and the lowering
laid out every declared one. It now takes only the types the emitted functions
reach.

No other case failed: not one by one in six modes on stacks of 1, 2 and 8 MiB
(the two runs above), and not in the off and on modes on stacks from 512 KiB to
8 MiB
([51058931150](https://github.com/Ming-Research/Whitefoot/actions/runs/51058931150)).
The compiler's own worker threads have 8 MiB, so no stack was enlarged.

This case fails on a 64 MiB stack too, which contradicts the report's
statement that every case passed there. Why the failure did not show then was
not found.

## Cost

Seconds over the 723 `accept` cases, one after another in one process:

| Step | Runner A | Runner B |
|---|---|---|
| Check only, as before | 15.8 | 21.5 |
| Compile, overlap off | 16.8 | 22.5 |
| Compile, every permitted call offered | 16.8 | 22.4 |
| LLVM verification of both modes | not measured | 25.0 |

Both columns are from run 51058931150, on two of its jobs. Compiling with
overlap off includes the check, so it replaces it. The two modes with their
verification add about 1 + 17 + 25 = 43 s, or about 15 s for each of the three
walk parts.

All six modes without verification took 284 s of user time in run 51062146796
(the eight parts together), or 247 s with the fast check's cargo settings.

## Why the walk, and why two modes

The generation sits in the walk, not in a corpus test of its own, because such
a test would check every case a second time and a fast check could not name one
of its cases.

Of the six overlap modes the walk runs two, to keep the added time small. The
two times above are different quantities and cannot be divided: 284 s is the
whole user time of six modes, their checks included and LLVM verification left
out, with eight parts run in turn on several threads each; 43 s is the time two
modes add over the old check, verification included, one case after another.
The modes left out adjust how parallel work is handed out and have tests of
their own.

For the parallel mode, `--par` lowers as the mode that offers every permitted
call does and then withdraws offers, so it emits less hand-out code. The walk
runs the one that emits more. The withdrawing step, which users get, is then
not run on an accept-only case. The sanitizer walk runs it on the `run` cases.

## Added time of each walk part

Each walk part was then run with the gate's own command, `shard-tests.pl corpus
walk-i/3`, on the finished change
([51079961504](https://github.com/Ming-Research/Whitefoot/actions/runs/51079961504)).
"Before" is the stage `compiler/test-corpus-walk` in the gate runs the engine
keeps for the same part and CPU model. "After" is the sum of the part's two test
processes and leaves out Cargo's own start, so the difference reads slightly
low. The stage times are of 2026-12-22, in seconds of wall time.

| Part | CPU model | Before: runs, mean, range | After | Added |
|---|---|---|---|---|
| 1 | EPYC 9V74 | 19, 71.5, 65.0 to 87.2 | 89.1 | 18 |
| 2 | EPYC 7763 | 16, 88.4, 83.4 to 92.5 | 106.8 | 18 |
| 3 | Xeon 8573C | 5, 79.6, 75.7 to 84.2 | 97.0 | 17 |

Each "after" is one run. All three stay below the stage's smallest budget, 215 s.
