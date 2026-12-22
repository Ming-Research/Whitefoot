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
