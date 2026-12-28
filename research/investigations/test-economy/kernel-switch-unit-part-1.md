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

## December 27 paired attribution

[Run 52114306063](https://github.com/Ming-Research/Whitefoot/actions/runs/52114306063/job/161144247614)
at `113675c468` built and ran the cold hosted part at `fe54199909` then
`b0a4aab5f7` on one four-vCPU EPYC 9V45 with nightly-2026-12-11.
Both builds, test stages and groups exited 0. Seconds include the probes.

| Wall time or count | Before | After |
|---|---:|---:|
| Build |154.44|120.86|
| Tests |78.32|479.66|
| Group |233.04|600.59|
| One initialization |75.536|479.451|
| Readers in one process |15|6|
| Longest reader outside acquisition |2.325|0.009|
| Single files |3921|5285|
| Directories |138|159|
| Module programs checked after discovery |124|142|
| Named entry checks |122|140|
| State records |12643|15802|
| Permission groups |6488|9083|
| Forms in each redundancy round |12059|15107|

Worker seconds sum elapsed case intervals, including any waits for
children. Same means identical relative file names and bytes under
the same case name. Exclusive includes renames. Modules overlap the
other rows. Check includes recorder setup and callbacks. Finish includes
the permission judgments. Rounds exclude deduplication. Drop times the
kept forms. Totals also include the remainder between these scopes.

| Revision and cohort | Cases | Total | Check | Finish | Round 1 | Round 2 | Drop |
|---|---:|---:|---:|---:|---:|---:|---:|
| Before all |4059|301.364|265.456|21.997|6.349|5.926|1.624|
| After all |5444|1193.093|823.560|31.908|168.358|166.792|2.460|
| Before same |3874|288.015|254.409|20.560|5.934|5.546|1.554|
| After same |3874|249.903|215.953|20.493|6.067|5.653|1.726|
| Before changed |5|0.253|0.224|0.024|0.003|0.002|0.000|
| After changed |5|0.305|0.245|0.049|0.005|0.004|0.002|
| Before exclusive |180|13.095|10.822|1.413|0.412|0.378|0.069|
| After exclusive |1565|942.885|607.363|11.365|162.286|161.135|0.732|
| Before modules |138|30.668|29.282|0.914|0.171|0.152|0.149|
| After modules |159|35.092|33.643|0.915|0.177|0.165|0.188|

Nested case-thread timers exclude callbacks on other threads (12640
state observations for 12643 records before). State observation took
22.899 then 393.489 worker seconds, including 11.828 then 376.864
in the repeated source judgments. Permission observation took 0.579
then 1.125. Across phases, judge_state took 23.203 then 873.314
(49398 then 77833 calls). These times overlap the table.

The new rel6-pos-instances-of-two-rounds-at-the-ceiling and
rel6-neg-instances-of-two-rounds-past-the-ceiling took 411.058 and
410.409 worker seconds. Each recorded four forms and 20 judge_state
calls (408.705 and 408.833 seconds), no certificate judgments.
The source repeat pair alone took 177.055 and 177.244 seconds, then
the two redundancy rounds took 78.098 and 77.591, 78.159 and 77.653.
The next case took 10.085 seconds. Even perfect partitioning across
machines leaves one such long case on the critical path.
[Earlier controls](../bounded-case-trials/README.md) in runs
51355358619 and 51359911646 found that omitting the test build's
contradiction question cut those cases from 420 and 418 to 4.3 and
1.7 seconds. That loses evidence. Keep the question in all walks.

## Trial criterion

Can a point already obtained from the given literals witness consistency
of the entire DER-1 problem before following individual cases? Compare
the same hosted unit part 1 binary with and without this shortcut,
counting trials and witnesses on the two long inputs. Require fewer
trials and less elapsed time on both, a shorter unit stage and the same
successful reader assertions. A point must satisfy all givens, a case
of each choice, each rule even without its join condition, and read
congruence. Failure to verify any of these gives no answer. Check the
decision separately against the independent reference before adoption.

## Integer point trial

[Run 52196402183](https://github.com/Ming-Research/Whitefoot/actions/runs/52196402183/job/161407793013)
at `6f5731e3c8` on four EPYC 9V45 vCPUs used one instrumented
binary, point first then control. All six readers passed in both arms
over identical lists of 5444 cases. Both test stages exited 0. Compare
only their 96.97 and 468.38 seconds since only the first build was cold.

| Case | Control s | Point s | Control trials | Point trials | Root hits | Hits after settling |
|---|---:|---:|---:|---:|---:|---:|
| Two rounds at ceiling |401.696|12.307|123825|0|650|0|
| Two rounds past ceiling |400.588|10.712|123840|0|650|0|

Each recorded 650 vacuity calls in both arms. Successful root
constructions counted on each case thread increased by four (1493 to
1497 and 1477 to 1481). Test whether nested workers account for the
difference by including them, comparing both cases' recorded results
and reversing the run order. Drop the second point check after settling
as it had no hits on either target. Require the same criteria, matching
records and passing reference comparisons with the root check alone.

## Root check alone

[Run 52197980023](https://github.com/Ming-Research/Whitefoot/actions/runs/52197980023/job/161412897021)
at `2dc1ccfb55` on four EPYC 9V74 vCPUs ran control then candidate.
Both test stages exited 0 (693.03 and 135.30 s), but the comparison
of raw Debug output differed at byte 97041 of the negative case.
The job failed before the reference checks. The probe counted roots
constructed successfully on a case's own thread and its nested workers.
For the positive case the control counted 1487 + 10 and the candidate
1497 + 0. For the negative case it was 1476 + 5 and 1481 + 0.
A case-thread count alone misses workers. The initial trial did not
measure them, so its exact split cannot be recovered.

[Run 52200097405](https://github.com/Ming-Research/Whitefoot/actions/runs/52200097405/job/161419672537)
at `65406b64aa` repeated that order on four Xeon Platinum 8573C
vCPUs. Raw differences in both cases were inside the spellings HashMap.
Sorting its key-value pairs, retaining every field of each function,
gave identical comparisons of the refusal, sorted state records,
permission groups and redundancy results (226985 bytes positive,
230740 negative). This explains the repeat's differences. The failed
job did not print the differing bytes. Both walks listed the same 5444
cases and all six readers passed. The reference decision, refutation
monotonicity and valuation tests passed (three tests, exit 0).
The comparison covers detailed records for the two slow cases only.

| Measure | Control | Root check |
|---|---:|---:|
| Unit test stage, exit 0 (s) |614.82|123.51|
| Positive case (s) |529.293|18.175|
| Negative case (s) |530.555|15.590|
| Positive roots, case + child |1486 + 11|1497 + 0|
| Negative roots, case + child |1476 + 5|1481 + 0|
| Positive case-thread trials |123825|0|
| Negative case-thread trials |123840|0|
| Vacuity calls on each case thread |650|650|
| Root witnesses on each case thread |0|650|

Use the root point only for problems with rules. Verify all given
literals, one whole alternative per choice including joins, and either
a false guard or all conclusions for every rule. This stronger check
needs no evaluation of the join conditions on rules. Unknown domain
values establish neither truth nor falsity. Equal reads at equal
subscripts must agree. Such an integer assignment survives DER-1
settling and supplies a surviving case for every item at both levels.
It establishes only non-refutation. Otherwise use the existing decision.

## Whole Gate baselines

The same 14 jobs ran in each linked Gate above. Elapsed includes queues
from first job creation through last job completion. Occupancy sums
execution only. Engine readings 38655, 38692 and 38838 respectively
give the following seconds.

| Gate | Unit 1 | Longest job | Gate elapsed | Occupancy |
|---|---:|---:|---:|---:|
| 52073649348 |316|359 (unit 4)|448|2995|
| 52093272671 |696|696 (unit 1)|773|3336|
| 52104725776 |711|711 (unit 1)|798|3362|

The paired trials time test execution only. One cold build followed by
reuse cannot price a new Gate. Compare the implementation with a cold
control at the same scope, identifying the machines, slowest jobs and
queues separately. Do not project a saving for every job from unit 1.

## Cold Gate replays with the root witness

[Control 52203654733](https://github.com/Ming-Research/Whitefoot/actions/runs/52203654733)
checked `8280f6fcff`. [Candidate 52203654769](https://github.com/Ming-Research/Whitefoot/actions/runs/52203654769)
checked `1dcf2a60d5` against the same base. Both replayed the full
Linux Gate on `ubuntu-24.04`, with the same Makefile recipes,
non-incremental gate builds and 1,320-second Linux command limit.
All 14 jobs passed on both sides, including both native adapter parts.
Job start, creation and completion times come from the GitHub Jobs
API. The unit stages come from the command logs and exited zero.

| Reading | Control | Candidate |
|---|---:|---:|
| Unit 1 CPU | EPYC 9V74 | EPYC 7763 |
| Unit 1 Rust build (s) | 156.22 | 175.99 |
| Unit 1 tests (s) | 683.14 | 178.24 |
| Unit 1 job (s) | 870 | 380 |
| Longest job (s) | 870 (unit 1) | 656 (unit 2) |
| Elapsed including queues (s) | 936 | 738 |
| Summed queue time (s) | 40 | 30 |
| Summed runner occupancy (s) | 3,568 | 3,045 |

The maximum queue for either replay was 3 seconds. Candidate
[unit 2](https://github.com/Ming-Research/Whitefoot/actions/runs/52203654769/job/161431294934)
spent 355 seconds in checkout and 284 seconds in its unit step.
Both unit 2 jobs ran on EPYC 9V74. Their Rust build and test times
were 162.81 and 119.30 seconds on the control and 156.04 and
128.08 seconds on the candidate. The recorded checkout accounts
for the candidate job's longer elapsed time. The release of the
critical job and lower runner occupancy are observed for this pair.
Job-to-job savings outside unit 1 include host and checkout
variation.

## Same-host cold unit part 1 on the newer main

[Run 52205665208](https://github.com/Ming-Research/Whitefoot/actions/runs/52205665208/job/161437457517)
ran `make check-group GROUP=unit SHARD=1/5` with fresh targets on one
four-vCPU Xeon 6973P-C, candidate `19e65117dc` first and control
`6d2e7c26ad` second. Both used the gate profile, nightly-2026-12-11,
LLVM 22.1.8 and the 1,320-second command limit. The toolchain was ready
before either timed command. The build, test and group commands all
exited zero, and all six selected readers passed in each arm.

| Stage (s) | Control | Candidate |
|---|---:|---:|
| Cold Rust build | 156.88 | 154.78 |
| Unit 1 tests | 606.95 | 124.48 |
| Build plus tests | 763.83 | 279.26 |
| Unit 1 recipe | 763.90 | 279.34 |

The focused [native adapter run 52205665188](https://github.com/Ming-Research/Whitefoot/actions/runs/52205665188)
on the same candidate confirmed acceptance at the two-round instance
ceiling and the REL-6 rejection beyond it. The whole-Gate comparison
above covers the prior base; the newer main adds static-check and Lean
changes outside the unit recipe. This unit 1 result supplies the
evidence for item #2164's unit 1 investigation.

## Complete Linux Gate on the read-pair tally base

The replay pair on [`5e8f0b6b0a`](https://github.com/Ming-Research/Whitefoot/actions/runs/52209530824)
and [`86e7cf4d83`](https://github.com/Ming-Research/Whitefoot/actions/runs/52209530831)
includes main's new read-pair tally on both sides. All 14 jobs
passed in both replays, including the full native adapter and the
six unit 1 readers. The CPU models and successful command times
below are from the job logs. Durations are in seconds. For jobs with
a separate Rust build, the command columns give build and test
stage times. Static and runtime give the whole group command.

| Matrix job | Control CPU | Candidate CPU | Control commands | Candidate commands | Control job | Candidate job |
|---|---|---|---:|---:|---:|---:|
| Unit 1 | EPYC 7763 | EPYC 9V45 | 168.86 + 903.33 | 108.63 + 89.01 | 1,101 | 221 |
| Unit 2 | EPYC 9V45 | EPYC 7763 | 125.42 + 87.23 | 195.80 + 161.76 | 235 | 384 |
| Unit 3 | EPYC 7763 | EPYC 7763 | 198.76 + 131.71 | 199.83 + 133.32 | 355 | 358 |
| Unit 4 | Xeon 6975P-C | EPYC 7763 | 163.95 + 90.45 | 193.46 + 130.39 | 284 | 351 |
| Unit 5 | EPYC 9V74 | Xeon 6975P-C | 156.43 + 314.65 | 150.32 + 134.08 | 495 | 309 |
| Corpus walk 1 | EPYC 7763 | EPYC 9V45 | 103.93 + 133.03 | 84.52 + 90.40 | 263 | 199 |
| Corpus walk 2 | EPYC 9V74 | Xeon 8573C | 91.53 + 106.46 | 110.34 + 123.26 | 223 | 260 |
| Corpus receipts | EPYC 9V74 | EPYC 9V45 | 90.51 + 146.04 | 73.16 + 107.81 | 265 | 206 |
| Corpus rest | Xeon 6973P-C | EPYC 9V45 | 99.25 + 81.85 | 101.65 + 90.70 | 208 | 220 |
| Static | EPYC 9V45 | Xeon 6975P-C | 81.20 | 70.41 | 126 | 146 |
| Runtime | Xeon 6973P-C | EPYC 7763 | 25.91 | 32.39 | 59 | 70 |

The longest job fell from 1,101 seconds (unit 1) to 384 seconds
(unit 2). The Jobs API gives elapsed including queues of 1,179
and 452 seconds, occupancy of 3,680 and 2,780 seconds, and summed
queues of 32 and 40 seconds. The maximum queue was 3 seconds on
each side. Unit 2 checkout took 11 and 10 seconds, respectively.
Unit 3 matched CPU model and its commands took about 3 seconds
more. The remaining matrix jobs used different CPU models. These
observations give no causal estimate for individual jobs outside
unit 1.

To check whether the whole-Gate result depends on faster hosts for
other jobs, charge each of the 13 jobs outside unit 1 its slower
observed duration in each replay pair, keeping checkout in those
durations. For unit 1 keep all of the control job's overhead and
subtract only the 484.56-second recipe saving measured on the same
Xeon 6973P-C in run 52205665208. On the earlier replay pair this
gives about 3,487 runner-seconds versus the observed control's
3,568 and a longest job of 656 versus 870 seconds, even with the
355-second checkout. On the replay pair with read-pair tallies the
same calculation gives about 3,494 versus 3,680 runner-seconds and
a longest job of about 616 versus 1,101 seconds. These are
sensitivity calculations using the measured same-host saving on
the earlier base. The elapsed times above are the measured
workflow results, including actual scheduling.
