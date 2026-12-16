# Unit and proof-receipt job costs

## December 16 baseline evidence

The [merge-round replay](https://github.com/Ming-Research/Whitefoot/blob/792eae704/research/investigations/test-economy/merge-rounds.md)
already includes the unit changes from `b3482243b` and the receipt changes
from `973459eac`. These are the six first-attempt candidate jobs at or above
300 s. All six passed their checks. The whole-job and queue times come from
the [job timestamps](https://github.com/Ming-Research/Whitefoot/blob/792eae704/research/investigations/test-economy/merge-round-jobs-2026-12-16.tsv).
Build, tests and group are the successful stage end lines in each job's log.
Outside group is whole-job time minus the group stage, so it includes setup,
result upload and cleanup, with the rounding of the job timestamps. Times
are seconds.

| Scope and pair | Job | CPU | Job | Queue | Build | Tests | Group | Outside group |
|---|---|---|---:|---:|---:|---:|---:|---:|
| Wide 1 | [Unit 2 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49778983590/job/153357196195) | EPYC 7763 | 330 | 3 | 175.85 | 134.41 | 310.48 | 19.52 |
| Narrow 1 | [Unit 4 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49783869276/job/153374180639) | EPYC 7763 | 307 | 4 | 187.65 | 95.48 | 283.38 | 23.62 |
| Narrow 2 | [Unit 2 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49788001343/job/153388265631) | Xeon 8573C | 328 | 3 | 180.74 | 122.15 | 303.18 | 24.82 |
| Narrow 1 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49783869276/job/153374180431) | Xeon 8573C | 314 | 3 | 144.80 | 142.89 | 288.00 | 26.00 |
| Narrow 2 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49788001343/job/153388265648) | Xeon 8370C | 316 | 3 | 140.01 | 149.34 | 289.45 | 26.55 |
| Wide 3 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49790950517/job/153398350183) | EPYC 7763 | 312 | 27 | 139.70 | 151.73 | 291.69 | 20.31 |

The unit part 2 jobs ran 1,268 tests each and the part 4 job ran 1,224.
Each receipt job reported 6,482 checks, 345,151 reused analyses and 4,200
publications. The slow unit builds consumed 176–188 s after rounding.
The receipt tests consumed 143–152 s on top of 140–145 s of cold build.
The receipt groups completed within 300 s and crossed that mark once the
other job steps were counted. Queue time affects the round's elapsed time
and is outside the whole-job figures.

The replay checked `6ca8291f`. Use the current production Gate for the next
control, since its timing collection and result validation differ from the
replay's. The historical phase totals locate the cost, but the different
host instances and the absence of finer phase totals leave specific causes
open.

## Comparisons to choose a change

For unit jobs, use the same source and a clean build per arm to distinguish
compiler build cost from test assignment. Compare assignments on the same
built executable, preserving shared initializations and the test inventory.
Count preparation and result handling in the standalone jobs. Reject an
assignment that fails to shorten the longest part or increases their combined
machine time.

For the receipt job, time the reverse and forward walks separately and
record whether batch trials publish and rerun. Preserve both walks through
one cache, the source verdicts and spans, the reuse and publication checks,
and the separate changed-path coverage. Compare any build change with a
cold target on both arms. The [previous target-selection trial](time-budgets.md#shared-receipt-checks-and-the-linux-corpus-assignment-2026-12-12)
found a 5.49 s gain on one processor model and a 7.10 s loss on another.
Require a shorter whole job and matching evidence before adopting a change.

Confirm the selected change with three same-source pairs per scope and
alternate which arm starts first. Keep the job inventory, runners, scope
selection, test outcomes and result collection comparable. The candidate
passes when every job is below 300 s, each scope's median sum of job times
does not increase, and each scope's median elapsed time including queues
falls. Report every miss, with its measured phase costs and any limit on
attribution.
