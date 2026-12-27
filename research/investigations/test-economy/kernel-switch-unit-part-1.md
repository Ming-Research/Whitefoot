# Linux unit part 1 after the kernel switch

## December 27 baseline

Times in seconds come from the same Linux `unit 1 of 5` job in each Gate
run, joined to the engine's stage records by job name. Whole-job time
excludes queue time. The two cancelled jobs have no completed stage
records. The model and image match between the 07:14 and 10:14 UTC jobs
(four vCPUs, Ubuntu image 20261129.29.1).

| Gate run | Checked commit | CPU | Job | Group | Rust build | Tests |
|---|---|---|---:|---:|---:|---:|
| [52070645402](https://github.com/Ming-Research/Whitefoot/actions/runs/52070645402/job/161004704083) | `73063baeef8` | Xeon 6973P-C | 353 | 326.759 | 221.834 | 104.641 |
| [52073649348](https://github.com/Ming-Research/Whitefoot/actions/runs/52073649348/job/161014215237) | `fe54199909` | Xeon 6975P-C | 316 | 279.700 | 188.228 | 91.244 |
| [52093272671](https://github.com/Ming-Research/Whitefoot/actions/runs/52093272671/job/161077109061) | `b0a4aab5f7` | Xeon 6975P-C | 696 | 675.040 | 134.070 | 540.711 |
| [52100980513](https://github.com/Ming-Research/Whitefoot/actions/runs/52100980513/job/161101850341) | `79e9ab713c` | unrecorded | 916, cancelled | | | |
| [52102851383](https://github.com/Ming-Research/Whitefoot/actions/runs/52102851383/job/161107897523) | `79e9ab713c` | unrecorded | 915, cancelled | | | |
| [52104725776](https://github.com/Ming-Research/Whitefoot/actions/runs/52104725776/job/161113991488) | `2394793f97` | Xeon 6975P-C | 711 | 686.258 | 138.091 | 547.888 |

On the matching CPU model, the 380-second increase at the switch
comes from a 449.467-second rise in the test stage while the build fell
54.158 seconds. The first unit part became the longest Linux matrix
job in that run. Before the switch, part 4 took 359 seconds in
52073649348. The runner for part 5 of 52104725776 took 621 seconds,
so part 1's saving alone would overstate the gain in that run's
longest job.

The four longest readers each reported 540.557–540.566 seconds in
52093272671 and 547.730–547.738 seconds in 52104725776. The other two
reported 0 and 0.004 seconds in each run. `.github/shard-tests.pl`
selects all six by exact name for one libtest process. They read the
same `OnceLock` in `compiler/src/driver/tests/kernel_corpus.rs`. The
reported times include waiting for initialization and cannot be added.
The public job metadata confirms the job times and cancellations.
The component times and the reader times come from the engine's
readings 38581, 38655, 38692, 38786, 38787 and 38838.

## Attribution still open

The switch changed the checker, the corpus and the readers together.
Within each selected case, the shared initializer calls `check_case`
with state and permission recording, finishes those recordings and
calls `judge_forms(&kept, 2)`. The timings locate the increase in the
shared walk but do not attribute it within the walk. In particular,
the redundancy test's own 0.004 seconds excludes work already done
by that initializer. Earlier [phase readings](shared-unit-corpus-cost.md)
cover a different revision and corpus.

Measure the real unit part on matching hosted Linux CPUs. Count case
and module entry checks, timed recording work and both independent
judgment rounds. Record one initialization's elapsed time, case
worker time and per-reader time outside acquisition. Look at the
slowest cases before deciding whether work is broadly distributed.
For attribution across the switch, compare cases with identical
source and module inputs separately from revised and added cases,
and report coverage differences in the old and new recordings.
Verify a proposed cause by removing the measured cost in a control
on the same inputs and observing its effect.

Compare a measured reduction in repeated work with partitioning by
case across jobs if the remaining work warrants it. A partition must
check each single-file or module case once across the jobs, keep all
module entries and both redundancy judgments, and combine
corpus-wide counts and failure reports with the current semantics.
Keep the shared readers together within each part. Reject a trial
with different evidence or a longer slowest job. Compare the first
part, the slowest job, total Gate elapsed time and the sum of job
execution times with the same Gate selection. Report queueing and
extra cold builds separately.
