# Read-pair comparison counts across checker workers

The [reported Linux unit part 4 failure][original] occurred with 510 comparisons
at six levels and 2813 at eight. The growth assertion permits at most five
times the six-level count. The same part [reproduced the failure][repro] with
510 and 2813, and passed in another run with 701 and 2813.

## Attribution

In [96 isolated runs without tracing][trace] using the Linux unit profile,
the test failed 21 times, always with 510 and 2813. In traced runs the common
derivation problems and searches matched up to the point where the calling
thread sometimes ran an extra `surely_meeting` query for the writes to
`cells`. Its appearance on that thread left the permission report unchanged.

The checker sends executable permission work through `in_parallel`, which
lets the calling thread and workers take items from the same queue. The
comparison counter in `Separated::leaves_open` counted only on the current
thread. To distinguish missing counts from changing search work, the
[dual-count trial][dual] counted each call both there and in the existing
test tally that follows work onto compiler workers.

| Levels | Calling thread | Workers | Total | Runs without tracing | Runs with tracing |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 510 | 191 | 701 | 19 | 25 |
| 6 | 701 | 0 | 701 | 13 | 7 |
| 8 | 2046 | 767 | 2813 | 17 | 14 |
| 8 | 2813 | 0 | 2813 | 15 | 18 |

The total was 701 at six levels and 2813 at eight in all 64 isolated
processes. The count depends on thread placement only when the worker
contribution is omitted. The two shard attempts of this dual-count trial
did not run the original growth test in part 4 after adding the new test.
The attribution uses the isolated phase, which named the growth test
exactly.

The [direct regression][red] gives the same open-read problem to the
calling thread and a scoped worker that joins its recordings. It observed
two comparisons in each location with the shared tally, and zero on the
worker with the old observation path. This exercises the actual comparison
and recording code with a fixed assignment to the worker.

## Verification with the complete tally

The [worker regression without the trial instrumentation][clean-red] failed
before the fix, with zero counted for the worker and two for the caller.
The [focused tests after the fix][focused] passed the worker regression,
the original fivefold check, the equivalence test for open reads and all
four selected permission tests.

All 28 [isolated Linux CI runs after the fix][fixed] accepted the fixture
and compared 701 pairs at six levels and 2813 at eight. This held in all 24
runs with four available CPUs and all four runs restricted to one CPU.
The complete permission reports, including the denial for the two writes
to `cells`, matched the reports before the fix in every run.

[original]: https://github.com/Ming-Research/Whitefoot/actions/runs/52106546646/job/161119841730
[repro]: https://github.com/Ming-Research/Whitefoot/actions/runs/52197118079/job/161410081116
[trace]: https://github.com/Ming-Research/Whitefoot/actions/runs/52198118365/job/161413352973
[dual]: https://github.com/Ming-Research/Whitefoot/actions/runs/52199501937
[red]: https://github.com/Ming-Research/Whitefoot/actions/runs/52199502979/job/161417797274
[clean-red]: https://github.com/Ming-Research/Whitefoot/actions/runs/52200558111/job/161421135664
[focused]: https://github.com/Ming-Research/Whitefoot/actions/runs/52201242469/job/161423296063
[fixed]: https://github.com/Ming-Research/Whitefoot/actions/runs/52201850697/job/161425238718
