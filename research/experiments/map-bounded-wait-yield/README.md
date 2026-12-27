# Does the map's bounded wait stay bounded when it yields?

Question: the witness "a sleeper beside statements that grow a map with a held
entry" woke 46 ms late once on a hosted runner against a 44 ms limit
(`compiler/tests/programs/busy_driver.rs`). A table move waits 2^16 pauses for
a held cell before it leaves the block, and that wait calls `sched_yield`
every few thousand pauses. Comparison: the same witness (shape 5) built against
the runtime as it is, without the yield, and with no wait at all, run in turn on
one host under 0, 4 and 12 busy-loop processes. The cause is rejected if
removing the yield does not remove the late wakes.

Measured 2026-12-25 on GitHub's ubuntu-24.04 runners, 4 processors, commit
0883264fa (runs 51858736623, AMD EPYC 9V45, and 51860871027, EPYC 7763; the
temporary workflow is in the commits of this branch). Each cell is 300 runs;
lateness in ms.

| load | drivers | variant | p50 | p99 | max | over 44 | longest mover wait |
|---:|---:|---|---:|---:|---:|---:|---:|
| 0 | 1 | as is | 0 | 0 | 0 | 0 | under 2 |
| 0 | 2 | as is | 0 | 0 | 1 | 0 | 3 |
| 4 | 1 | as is | 0 | 24 | 26 | 0 | 75 |
| 4 | 1 | no yield | 1 | 5 | 5 | 0 | 6 |
| 4 | 2 | as is | 0 | 25 | 35 | 0 | 81 |
| 4 | 2 | no yield | 0 | 2 | 3 | 0 | 5 |
| 12 | 1 | as is | 64 | 110 | 122 | 253 | 172 |
| 12 | 1 | no yield | 4 | 9 | 10 | 0 | 6 |
| 12 | 1 | no wait | 0 | 5 | 7 | 0 | under 2 |
| 12 | 2 | as is | 61 | 112 | 119 | 236 | 166 |
| 12 | 2 | no yield | 0 | 2 | 3 | 0 | 4 |
| 12 | 2 | no wait | 0 | 2 | 3 | 0 | under 2 |

An earlier run (51852969063, EPYC 9V74) ran a C control, a 50 ms sleep beside a
spinning thread, in the same loop: at load 4 it was at most 7 ms late in 600
runs, the growing-map witness at most 57 ms (2 runs over 44). A mover wait is
timed from the first sight of the locked cell to the listing of the block, after
65,599 pauses each time.

Result: the yield is the cause. The wait is bounded in pauses, but each yield
gives the processor away for as long as the host likes, so under load the wait
takes up to 172 ms of a thread that runs no other context meanwhile.

The 14 tests of `busy_driver`, run 20 times with four test threads (run
51852060569, EPYC 7763), passed every time; the largest lateness was 32 ms for
the growing map at 2 drivers, 23 ms for "map statements" (limit 44), 56 of 150
ms for the deadline, 10 of 100 ms for the cancellation and 46 of 84 ms for the
read.

Not covered: the "map statements" witness does not meet this wait (no mover
wait of 2 ms or more, and the same distribution without the yield). Under 12
busy loops it was over 44 ms in 7 to 13 of 600 runs with either runtime; the
cause of that tail was not established. At 4 busy loops its largest lateness
was 29 ms.

## The fix, measured

The mover's and the writer's patience-bounded waits now keep the processor.
The same witness built from the changed map source (fixed) and from the source
at 4361da7d2 (base), 300 runs each, in turn on one host (run 51863293080,
2026-12-25, commit de65c5651, ubuntu-24.04, 4 processors, AMD EPYC 9V45);
lateness in ms.

| load | drivers | variant | p50 | p99 | max | over 44 |
|---:|---:|---|---:|---:|---:|---:|
| 4 | 1 | base | 0 | 24 | 26 | 0 |
| 4 | 1 | fixed | 1 | 5 | 6 | 0 |
| 4 | 2 | base | 0 | 27 | 43 | 0 |
| 4 | 2 | fixed | 0 | 1 | 3 | 0 |
| 12 | 1 | base | 70 | 111 | 122 | 257 |
| 12 | 1 | fixed | 3 | 9 | 11 | 0 |
| 12 | 2 | base | 61 | 115 | 118 | 222 |
| 12 | 2 | fixed | 0 | 2 | 3 | 0 |

`finish_move` still yields while it waits for a running mover, which no
patience bounds; with it in place the fixed build was as late as the variant
without any yield above.
