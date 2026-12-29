# Runner choice for eight formal Lean parts (#2375)

## Question and decision rule

Can a formal check finish earlier on the same eight assignments by giving
a part one more draw of a standard runner before it starts work? Compare
the current split with handing off only an initial EPYC 7763, accepting
every second allocation. Also estimate how much assigning work by speed
could buy. Keep the shared-import placement of
[the previous experiment](lean-formal-load.md) fixed in the handoff arm.
Count no saving from sharing products between parts or between checks.

First compare the same modules within each run. For each plain Lake
`Built` line use its module name and seconds, converting milliseconds.
Report coverage and compare the median of ratios to each module's median
with the ratio of sums on the all-part intersection. Separate incomplete
jobs, misses, different starts and different checkouts. Do not infer
speed from job time alone.

Replay complete runs with the observed first placements, keeping work
and fixed costs on the original parts. Draw replacement speeds from the
observed population, including slow ones. Report sensitivity to the queue
and repeated slow assignments. Compare with an optimistic lower bound
for redistributing divisible work without extra imports or coordination.
Reject a candidate for live trials if typical elapsed time does not fall
even with short queues or if it needs more simultaneous runners, a longer
deadline or weaker evidence. A forecast does not establish a saving.

Before adopting a change, compare repeated complete workflows in
alternating order on the same checked commit, targets, timing input and
starting build. Include queues and the final report in elapsed time and
exclude queues from summed runner time. Require repeatable reductions in
both the slowest part and elapsed time beyond the spread of the paired
differences, with no increase in typical occupied time. Report every run
and any incomplete evidence separately. Stop for a decision if the inputs
cannot be matched or the gain is inconclusive.

## Job and stage records on December 29, 2026

[Run 52583499483](https://github.com/Ming-Research/Whitefoot/actions/runs/52583499483)
checked `ae584c9e35103b8f7a2ba667954f3504a296366c` for #1872 and #1890
(engine reading 44470 and the two lot verdicts). The following are
`timed_jobs` durations and `timed_steps` for `proof-build-part` joined
to `machines`, in seconds. Job time includes preparation and upload.

| Part | Processor | Queue | Build command | Job |
| ---: | --- | ---: | ---: | ---: |
| 0 | 7763 | 3 | 2604.888 | 2675 |
| 1 | 9V45 | 3 | 1549.644 | 1646 |
| 2 | 9V45 | 3 | 1559.985 | 1652 |
| 3 | 9V74 | 3 | 1948.235 | 2062 |
| 4 | 7763 | 3 | 2236.641 | 2304 |
| 5 | 6975P-C | 4 | 1487.763 | 1582 |
| 6 | 7763 | 3 | 2653.140 | 2717 |
| 7 | 7763 | 3 | 1748.937 | 1815 |

From first job creation through Test results the run took 3,300 s.
Total occupied time was 17,086 s, including scope, the parallel cache
test, the final check and results. Part 6 ended 562 s before the report.
There were **four** 7763 jobs. Part 7 finished before part 3. Keeping
every other CPU fixed puts an upper bound of 704.905 s on the reduction
in maximum build seconds here, even if every 7763 part finishes before
part 3. That bound excludes queue, setup and final check variation.

For a wider sample take the latest reading per GitHub run ID in the
inclusive interval 52483499483 to 52583499483 for `proof.yml`, sources
`full` and `search`. Join jobs by (work, at), steps by (reading, job)
for the same command as above. Keep runs with eight Lean part jobs.
Of 248 jobs in 31 runs, 230 reported a model and 59 reported 7763.
This includes failed runs and earlier versions of the scheduler.
Here are all runs with eight successful jobs, with whole seconds
truncated. The peaks are build commands and the queue is the largest
wait for an initial part. A dash means no 7763 was allocated.

| Run | Source | 7763 count | 7763 peak | Other peak | Queue |
| --- | --- | ---: | ---: | ---: | ---: |
| 52583499483 | full | 4 | 2653 | 1948 | 4 |
| 52573656672 | full | 1 | 2306 | 2162 | 4 |
| 52540132843 | search | 2 | 2532 | 2092 | 123 |
| 52540123585 | search | 3 | 2178 | 1570 | 221 |
| 52529804919 | full | 6 | 978 | 786 | 271 |
| 52529796350 | search | 3 | 968 | 811 | 334 |
| 52529787780 | search | 2 | 994 | 789 | 14 |
| 52529778849 | search | 0 | – | 743 | 173 |
| 52529770598 | search | 1 | 974 | 785 | 8 |
| 52521067570 | full | 1 | 876 | 920 | 3 |
| 52500520654 | full | 3 | 1921 | 1255 | 4 |
| 52500512459 | search | 0 | – | 1581 | 66 |

Nine of twelve peaks were on a 7763. Six runs had a queue over 30 s.
Under independent draws at p = 59/230, the chance of at least one
second 7763 among four handoffs is 1 − (1 − p)⁴, about 69%. Across
eight fresh first draws the chance that at least one gets two in a
row is 1 − (1 − p²)⁸, about 42%. Correlated allocation, unavailable
models and queue changes can all invalidate that assumption. A second
job that waits for **all** the first jobs before starting would add the
wait for the longest retained part to its own work.

## Constraints on the experiment

GitHub lists [standard runner labels](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)
by image and architecture with no model selector for the four-core
public Linux machines. A new allocation has no promised model.
[Reusable workflow matrices](https://docs.github.com/en/actions/how-tos/reuse-automations/reuse-workflows#using-outputs-from-a-reusable-workflow)
take a value from a successful call. A failed call's Lean rejection
therefore cannot rely on that output. Ordinary
[matrix job outputs](https://docs.github.com/en/actions/reference/workflows-and-actions/workflow-syntax#jobsjob_idoutputs)
can be combined, but order is unspecified. The current signal is
only ever set to true. GitHub supports
[YAML aliases](https://docs.github.com/en/actions/reference/workflows-and-actions/reusing-workflow-configurations#yaml-anchors-and-aliases)
for sharing steps between jobs.

At `ae584c9e35`, the formal job chain allows 10 + 100 + 90 + 5 minutes
inside 215. A handoff has to share the original part's time including
the second queue. The fast admission calculation in
`.github/proof-room.sh` only queries the calling workflow, fast.yml,
over its 170-minute window. It cannot reserve a replacement slot in
proof.yml. The full declaration in `wf-agents.toml` also starts earlier
commits and allows an ahead run. A trial must count all occupied jobs,
including a short first allocation, and preserve the peak per split.

## Same-module comparison on December 29, 2026

[Log inspection 52598192657](https://github.com/Ming-Research/Whitefoot/actions/runs/52598192657)
at `493e37b498` and
[sensitivity check 52598506567](https://github.com/Ming-Research/Whitefoot/actions/runs/52598506567)
at `a27872707b` read the jobs and zipped logs from the same ten runs.
Both jobs passed. The scripts are in `.github/workflows/tmp-lean-hosts.yml`
at those commits. Neither ran Lean. All observations are from attempt 1.
These are the three runs behind the initial report. For each, the
checkout matched across all parts and all eight parts and the final job
restored the chosen build. Tree IDs here are prefixes.

| Run | Checkout | Build | Timings | Elapsed | Occupied |
| --- | --- | --- | --- | ---: | ---: |
| [52583499483](https://github.com/Ming-Research/Whitefoot/actions/runs/52583499483) | ae584c9e35 | f12b0a9fe1 | cefb8f08aa | 3300 | 17086 |
| [52583468329](https://github.com/Ming-Research/Whitefoot/actions/runs/52583468329) | 6847006ffb | f12b0a9fe1 | cefb8f08aa | 2573 | 13238 |
| [52560365915](https://github.com/Ming-Research/Whitefoot/actions/runs/52560365915) | 405f2e9cc7 | c9707c70eb | c9707c70eb | 3620 | 18642 |

To reproduce the report, use successful parts only. In each run retain
`Built NAME (Xs)` entries in seconds for names on at least four such
parts. For each part sum its seconds over the retained names it built
and divide by the sum of the corresponding per-name medians. Each row
below gives that ratio and the number of contributing names. Estimates
are WHITEFOOT_PROOF_ESTIMATE. Build and job durations are seconds.
The different reference populations make these ratios local to a run.

| Run | Part | CPU | Estimate | Queue | Build | Job | Names | Ratio |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 52583499483 | 0 | 7763 | 1798.992 | 3 | 2604.89 | 2675 | 1357 | 1.3012 |
| | 1 | 9V45 | 1799.331 | 3 | 1549.64 | 1646 | 1251 | 0.7683 |
| | 2 | 9V45 | 1799.402 | 3 | 1559.98 | 1652 | 1282 | 0.7853 |
| | 3 | 9V74 | 1799.341 | 3 | 1948.23 | 2062 | 1332 | 0.9836 |
| | 4 | 7763 | 1799.137 | 3 | 2236.64 | 2304 | 1014 | 1.1890 |
| | 5 | 6975P-C | 1799.327 | 4 | 1487.76 | 1582 | 995 | 0.7941 |
| | 6 | 7763 | 1799.325 | 3 | 2653.14 | 2717 | 736 | 1.1426 |
| | 7 | 7763 | 993.682 | 3 | 1748.94 | 1815 | 600 | 1.1952 |
| 52583468329 | 0 | 9V45 | 1597.634 | 3 | 1300.40 | 1391 | 905 | 0.8197 |
| | 1 | 9V45 | 1597.894 | 3 | 1344.40 | 1432 | 884 | 0.8420 |
| | 2 | 6975P-C | 1597.554 | 3 | 1408.32 | 1486 | 880 | 0.8793 |
| | 3 | 9V74 | 1597.841 | 3 | 1505.66 | 1613 | 928 | 1.0309 |
| | 4 | 9V74 | 1597.858 | 3 | 1848.67 | 1922 | 878 | 1.2794 |
| | 5 | 7763 | 1597.836 | 3 | 1951.90 | 2018 | 774 | 1.3175 |
| | 6 | 9V74 | 1597.780 | 3 | 1644.67 | 1748 | 506 | 1.0182 |
| | 7 | 6975P-C | 818.491 | 3 | 930.42 | 1028 | 361 | 0.9532 |
| 52560365915 | 0 | 9V74 | 2478.410 | 2 | 2208.64 | 2323 | 1359 | 1.1001 |
| | 1 | 7763 | 2478.221 | 2 | 2953.10 | 3032 | – | stopped |
| | 2 | 6975P-C | 2478.178 | 3 | 1904.03 | 1983 | 1330 | 0.9547 |
| | 3 | 6975P-C | 2478.293 | 3 | 1818.43 | 1920 | 1322 | 0.9335 |
| | 4 | 9V45 | 2478.237 | 2 | 1868.65 | 1960 | 1329 | 0.9385 |
| | 5 | 6975P-C | 2478.169 | 3 | 1801.39 | 1901 | 1308 | 0.9339 |
| | 6 | 8573C | 2478.412 | 2 | 2437.35 | 2540 | 1367 | 1.2381 |
| | 7 | 9V74 | 2478.244 | 2 | 2257.16 | 2351 | 1318 | 1.1554 |

[Part 1](https://github.com/Ming-Research/Whitefoot/actions/runs/52560365915/job/162625921500)
hit its 2951 s deadline, exit 124. The previously unidentified
[part 6](https://github.com/Ming-Research/Whitefoot/actions/runs/52560365915/job/162625921575)
was a Xeon 8573C, exit 0. The 23 successful jobs reproduce the reported
ranges to two decimals. Part 7 in each of the first two runs had a
substantially smaller estimate. In the first, the median of per-name
ratios on names shared with any peer was 1.30 for part 0 and 0.814 for
part 1. On all 416 names common to the eight, those medians were 1.185
and 0.729. The same work took longer on the 7763 by either measure.
The variation within 9V74 in the second run illustrates why these wall
times, which also include contention, cannot predict a runner exactly.

## Replay, not an implementation timing

Keep the three specified runs and add nearby formal checks with short
and long queues. Of ten, seven have eight successful builds on matching
starts and a matching final restore. Exclude the stopped run above,
52573677361 (part 2 failed) and 52560336792 (parts 2 and 4 failed,
the latter before the build). The two runs beginning 525834 are
different checkouts. Never use them as before and after.

For this model take plain module names with positive times including
milliseconds, omitting suffixed products. Let f be the sum on the
all-eight intersection divided by a reference sum, and w the measured
build seconds divided by f. Treat w as fixed work. For each first
7763 draw one factor g independently with replacement and assign w × g
seconds. Charge 10 occupied seconds for the first job, plus a queue
of 3, 120 or 300 s to elapsed time alone. Keep initial start offsets,
setup, cache, upload and final work fixed. Shift final completion by
the change in latest part finish. Run 2000 draws in part order with
Python Random(run ID). This ignores any correlation between successive
allocations, extra downloads and load on other runs.

* A uses the eight factors of this run relative to their median.
* B draws from the other six runs, each normalized to its own median
  7763 time, including the run being predicted for the calculation of w.
  This assumes comparable 7763 performance across runs. All seven
  samples had at least one such machine. The sample overrepresents
  runs with these machines if applied to unselected checks.

Triples give peak build, elapsed and occupied seconds, with medians
per metric for the 3 s queue. Ranges give elapsed seconds at sorted
positions 200 and 1800. These are simulated spreads, not confidence
intervals. The observed peak is rounded here.

| Run | Common | Observed | A | A range | B | B range |
| --- | ---: | --- | --- | --- | --- | --- |
| 52583499483 | 416 | 2653,3300,17086 | 2630,3296,15444 | 2645–3417 | 2539,3199,15321 | 2645–3373 |
| 52583468329 | 348 | 1952,2573,13238 | 1849,2477,12730 | 2477–2586 | 1849,2477,12889 | 2477–2628 |
| 52573656672 | 465 | 2306,2918,15030 | 2162,2765,14703 | 2765–2931 | 2162,2765,14494 | 2765–2964 |
| 52540132843 | 1078 | 2532,3202,17180 | 2147,2848,16190 | 2792–3255 | 2476,3168,16267 | 2792–3290 |
| 52540123585 | 878 | 2179,2908,14597 | 2126,2906,13195 | 2342–2975 | 2109,2873,13379 | 2398–2970 |
| 52529804919 | 287 | 979,1638,8165 | 992,1662,7955 | 1633–1683 | 964,1642,7003 | 1514–1676 |
| 52529787780 | 291 | 994,1433,7115 | 809,1261,6743 | 1240–1446 | 950,1400,6772 | 1240–1439 |

Across runs the median of the seven elapsed savings is 96 s in A and
35 s in B. At 120 s queue it becomes 55 and −82 s. At 300 s it becomes
−125 and −262 s. Occupied savings at the median are 508 and 913 runner
seconds. On the 55-minute run, the two forecasts save 4 and 101 s with
a short queue and lose 113 and 16 s with a 120 s queue. Even at 3 s,
only 1242 and 1475 of 2000 draws finish sooner. Drawing the same
machine speed again costs the full handoff delay on a limiting part.

### Assigning by speed

With exact advance knowledge of w and f, pair descending w with
ascending f to minimize the largest product. For a more optimistic
comparison allow perfectly divisible work and unchanged total repeated
dependencies, giving sum(w) / sum(1/f). Both ignore communication.
The last column compares measured build seconds summed over the eight
jobs to eight times the divisible estimate.

| Run | Observed peak | Best whole-part peak | Divisible peak | Build sum / divisible sum |
| --- | ---: | ---: | ---: | ---: |
| 52583499483 | 2653 | 2517 | 1891 | 15789 / 15126 |
| 52583468329 | 1952 | 1817 | 1447 | 11934 / 11579 |
| 52573656672 | 2306 | 2069 | 1660 | 13774 / 13283 |
| 52540132843 | 2532 | 2484 | 1911 | 15851 / 15288 |
| 52540123585 | 2179 | 2060 | 1601 | 13364 / 12809 |
| 52529804919 | 979 | 958 | 893 | 7216 / 7143 |
| 52529787780 | 994 | 929 | 731 | 6025 / 5846 |

A barrier after allocation would add the wait for late runners,
publication and agreement on one assignment, partly hideable behind
setup. Every runner waiting adds occupied seconds. Even the whole-part
oracle saves only 136 build seconds on the highlighted run before those
costs. Reaching the divisible figure would require changing the parts.
Lake targets bring their transitive imports, charged on each machine
by `divide` in `.github/proof-sources.pl`. One cannot divide an individual
target this way. Moving leaves may repeat additional imports and change
the cache and product traffic. The divisible figure is a lower bound
only for the fixed-work model. It gives no measured gain for that design.

### Implementation cost

The ordinary matrix cannot start a successor per completed element
with a dependency on the matrix as a whole. Separate pairs would need
independent status and deadline propagation. A second job may see a
different cache. The existing readers in `.github/proof-join.sh` and
the Test results job in `.github/workflows/proof.yml` match job names
and artifact creation against the latest job start. Treating a short
first job as the producer could accept a stale file on rerun. The
current join can build missing products in the last job, so requiring a
missing product to fail an eight-part trial needs an explicit completeness
check. Preserving the early rejection signal, failed-part XML and every
required stage on a partial failure also needs live verification.

These results support investigating runner variation. They do not
establish the proposed ten-minute reduction or a reliable improvement
in end-to-end latency from one handoff.
