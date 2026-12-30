# Runner choice for eight formal Lean parts (#2375)

The [four complete checks](#complete-checks-on-december-2930-2026)
took 21 s and 3 s longer with a handoff in their two pairs. Keep the
existing allocation.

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

## Small Actions trials on December 29, 2026

[Success 52599284326](https://github.com/Ming-Research/Whitefoot/actions/runs/52599284326)
at `71911c5d0e` used eight independent job pairs, sharing steps with a
YAML alias. First job i alone could pass the work to i + 8. The first
job supplied an absolute deadline to the second. This trial controlled
the input model, including unknown on 4 and a second 7763 on every
handoff. Actual models are below. No real pair drew two 7763s.
The jobs simulated the build and produced small files and stage CSVs.
The table gives queue and occupied seconds for each actual job. Gap is
time between first completion and second creation.

| Part | First | Queue | Held | Gap | Second | Queue | Held |
| ---: | --- | ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 8573C | 3 | 4 | 0 | 6975P-C | 3 | 15 |
| 1 | 7763 | 2 | 3 | 1 | 6973P-C | 2 | 8 |
| 2 | 7763 | 2 | 4 | 0 | 9V74 | 3 | 8 |
| 3 | 9V45 | 2 | 3 | 1 | 9V45 | 3 | 8 |
| 4 | 6975P-C | 2 | 11 | | | | |
| 5 | 9V45 | 3 | 7 | | | | |
| 6 | 6975P-C | 2 | 10 | | | | |
| 7 | 9V74 | 2 | 7 | | | | |

All four second jobs took the work despite their controlled model.
Each started after its own first job finished. The four handoffs took
7, 6, 7 and 7 s from first start to second start. Peak occupancy was
eight by half-open runner intervals. The report matched all eight
products by original part, the stage directory by actual producer and
the unit by original part. It also checked synthetic timeout, cancellation,
skip and failure results, and advanced the producer's start past a real
product to check that it was refused. No rerun took place.

[Negative control 52599609767](https://github.com/Ming-Research/Whitefoot/actions/runs/52599609767)
at `a0f703258f` failed as intended. The report printed the following
outcomes before exiting 1. Peak occupancy was again eight.

| Part | Observation |
| ---: | --- |
| 0 | First job exited 17, job 8 skipped |
| 1 | Job 9 exited 1 on a simulated Lean diagnostic, its XML reported recurs and the combined rejected signal was true |
| 2 | Job 10 exited 124 on its inherited expired deadline |
| 3 | Job 11 was deliberately skipped after a successful handoff |
| 4 | Successful producer uploaded a stage but no product |
| 5 | Job 13 reached its one-minute job timeout, occupying 74 s, with both the API and needs reporting cancelled |
| 6, 7 | Direct success with both files |

The engine's temporary workflow response listed Lean part (0) through
(15), including the skipped jobs, and Lean model and proofs, with their
conclusions. Neither run has a row in the engine's timed table. The
mapping check and diagnostic check ran inside the trial's report.
These small trials did not exercise a real Lake join or formal
result ingestion. The 74 s observation also shows why setting
a job limit alone cannot enforce an inherited build deadline. The
admission script counts incomplete jobs of fast.yml only. A waiting
successor in proof.yml contributes zero to that query. Counting every
job name in a formal run as an occupied runner would overcount.

### Replay with the four observed delays

The second step of the successful report reruns A and B above. For
each handoff it independently samples one observed (first, gap, queue)
triple with replacement using Random(run ID + 1), adds all three to
the completion time and only the first to occupied time. Values are
candidate minus control seconds at sorted positions 200, median and
1800, followed by the count strictly worse out of 2000. The triplets
describe simulated changes in a run, including its final job.

| Run | Draw | Elapsed | Slower | Occupied | More |
| --- | --- | --- | ---: | --- | ---: |
| 52583499483 | A | −655,−10,110 | 758 | −2785,−1669,−599 | 82 |
| | B | −655,−107,67 | 497 | −2796,−1791,−800 | 12 |
| 52583468329 | A | −96,−96,7 | 279 | −847,−515,3 | 279 |
| | B | −96,−96,49 | 438 | −756,−355,45 | 438 |
| 52573656672 | A | −153,−153,6 | 237 | −1048,−334,3 | 237 |
| | B | −153,−153,40 | 442 | −925,−543,37 | 422 |
| 52540132843 | A | −410,−360,46 | 495 | −1842,−1003,−370 | 96 |
| | B | −410,−40,81 | 705 | −1793,−926,−44 | 170 |
| 52540123585 | A | −566,−9,60 | 760 | −2182,−1422,−571 | 75 |
| | B | −516,−42,55 | 447 | −2048,−1238,−445 | 30 |
| 52529804919 | A | −11,18,39 | 1694 | −583,−249,10 | 217 |
| | B | −130,−3,32 | 924 | −1647,−1200,−713 | 0 |
| 52529787780 | A | −193,−178,6 | 257 | −685,−385,−176 | 91 |
| | B | −193,−39,0 | 205 | −690,−356,−18 | 152 |

The median of the seven median elapsed savings is 96 s in A and 42 s
in B. The corresponding occupied savings are 515 and 926 s. Of 14,000
draws per model, 4,480 and 3,658 take longer (32.0% and 26.1%) and
1,077 and 1,224 use more runner time (7.7% and 8.7%). This sample
only measures the cost of transferring work with a short queue.
It does not measure the speed of a changed build or establish that
a second allocation is independent of the first.

## Complete comparison protocol

Run four independent formal checks in order A, B, B, A. Let each end
before starting the next. A uses the ordinary matrix. B changes only
the allocation of a part whose first machine identifies itself as an
EPYC 7763 before preparation. Give that part to one successor, whatever
its CPU. Charge the original absolute deadline to both jobs. Include
checks that transfer no work and those that get another 7763.

Use `ae584c9e35103b8f7a2ba667954f3504a296366c` in all four checks.
Freeze the source and configuration identities, timing input, chosen
starting state and indexed target and estimate arrays before comparing
placements. Use one exact formal restore if it is available consistently.
Otherwise plan all four cold with identical timing data. Reject a different
checkout, a changed plan, a missing required input, a mixed start or
an unexpected restore. Record the actual keys and digests on all eight
producers and at the join. Record failures, stops and incomplete checks
separately. Never substitute a later successful retry for a failed run.

Report each job's model, creation, queue, start, end and build command
seconds. Use the time from release of the parts at scope completion to
the last required producer's completion as the slowest logical part
time. Include the handoff, both queues and uploads. Report maximum
build command seconds separately. Elapsed spans first job creation
through Test results. Occupied sums all allocated job intervals, including
the short first jobs and cache cleanup, excluding queues and skipped
jobs. Record peak simultaneous part runners. Keep the mapping from
logical indices to producer names, products, stages and diagnostic XML
with the results. Verify the complete join and all five checks.

Compare runs 1 and 2, then 4 and 3, subtracting B from A. For both
slowest logical part and elapsed time require two positive savings and
a median saving greater than the absolute difference of the savings.
Require median occupied time in B no greater than in A. Report the raw
pairs and ranges. Examine common-module sums on each corresponding
part, actual first placements, queues and the final job for changes
large enough to explain the difference without the handoff. A result
within that uncertainty is inconclusive. Four runs can inform the
choice for this workload, without determining the general distribution
of runner allocations.

## Diagnostic upload control

[Run 52601654971](https://github.com/Ming-Research/Whitefoot/actions/runs/52601654971)
at `10682ade76`, attempt 1, used simulated inputs. The following strings
came through Actions job outputs to Test results, which also checked
the run's latest jobs and downloaded the identified artifacts.

| Job | Job ID | Result | Product ID | Stage ID | Other output |
| --- | --- | --- | --- | --- | --- |
| Lean part (0) | 162768824190 | success | 18177918531 | 18178504195 | build=true |
| Lean part (1) | 162768823758 | success | none | none | handoff=true |
| Lean part (9) | 162768878825 | failure | none | 18179570464 | build=true, rejected=true |

The direct product check passed. The successor exited 1 and Test results
read its `Lean part (9)/proof.seconds.csv` row
`proof,proof-build-part,part-1,1` and budget row with 10 in the last
column. Its `Lean part (9)/Lean part (9).xml` contained
`<error type="recurs" message="Whitefoot/Value.lean:6:2: type mismatch">`.
Lean model and proofs was skipped. The collector independently reported
rejection of an empty ID, another producer's stage ID, a repeated ID,
an expired record, a record before the producer's start and an absent
record. It printed that all controls were verified before exiting 1.
The workflow failure was intentional. The trial response showed the
individual job results. This exercised the trial collector only.

## Complete comparison inputs

[First control 52602429945](https://github.com/Ming-Research/Whitefoot/actions/runs/52602429945)
at `88b83234ab` missed the exact formal Lake key ending in
`f12b0a9fe15ae4d91ff9586c6a2f384be9e5c62b`. This fixes the comparison
to cold starts. Its timing cache hit was `proof-times-Linux-621223010cf1d413be4296600dd92001ca8c41cb`,
from the checked proof tree. The configuration was
`Linux-4650bdff405cbacd31168f8d35730db2344ebb5465e5924c8ec9e34d51aef629`.
The one-day input artifact 18179846217 froze the following SHA-256
digests. The sums file covers origin, split and times.

| File | Digest |
| --- | --- |
| origin | `70e4fe6baf7d22e937630cb252cd1b96d6eafa61ce50ee3430623a103b246134` |
| split | `542d0f649bc94980d49098176e97a29b23a6af16bf4ad1c6cfe90c750a649f76` |
| times | `a8fd45c9998a879b79a17081d3d3a9b271eb2b6e8dfa82f41f83d12240915470` |
| sums | `9e1f43e232f4843d47205f0d0359f85ca0bcd97caeddef2bfdd7b47e5c61125b` |

The 377 distinct targets in index order had group estimates in seconds
of 2384.994, 2384.910, 2385.045, 2384.766, 2385.351, 2385.366, 2385.155
and 2093.528. The first control and
[first candidate 52613880948](https://github.com/Ming-Research/Whitefoot/actions/runs/52613880948)
at `ab2ba77aa7` reported the same split and digests. Both joins counted
3,047 finished and 11 remaining modules. All five stages exited 0 in
each. Jobs 10 through 13 took over parts 2 through 5. Jobs 11 and 13
landed on 7763 again and built on that second host. Their deadlines
matched their first jobs' 1798584132 (Unix seconds).

## Complete checks on December 29–30, 2026

All four attempts passed, with peak simultaneous part runners of eight
in each. The [job records](lean-formal-hosts-2026-12-29.tsv) include
every allocated job. Numbers in the job column stand for `Lean part (n)`.
Job n ≥ 8 took over part n − 8. The short handoff jobs have no product,
stage or build time. The remaining successors were skipped. The scope
and report rows list the input and result IDs in the product column.
CPU models were recorded on the parts and final Lean job. Times are
UTC, with the end on the next day when it precedes the start. The
report's end uses its start plus the duration returned by the engine.
Queues and busy times are seconds. Build times come from the stage CSVs.

| Run | Arm | Last part | Slowest logical (s) | Max command (s) | Final Lean job (s) | Elapsed (s) | Occupied (s) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [52602429945](https://github.com/Ming-Research/Whitefoot/actions/runs/52602429945) | A1 | 0 | 3268 | 3209.499 | 549 | 3851 | 19502 |
| [52613880948](https://github.com/Ming-Research/Whitefoot/actions/runs/52613880948) | B1 | 5 | 3309 | 3251.465 | 525 | 3872 | 19860 |
| [52624949770](https://github.com/Ming-Research/Whitefoot/actions/runs/52624949770) | B2 | 3 | 2915 | 2860.974 | 604 | 3566 | 18673 |
| [52635551759](https://github.com/Ming-Research/Whitefoot/actions/runs/52635551759) | A2 | 5 | 3035 | 2980.563 | 488 | 3563 | 19603 |

B2 at `2b96ba1b2b` used the same workflow as B1. A2 at `aab5af9a06`
used the A1 matrix with the frozen input ID and digest. The three later
scope jobs regenerated the same split byte for byte. All producers
and joins checked the source, configuration, empty build directory and
input digests. In every run the join found all 7, 13, 14, 13, 33, 64,
43 and 190 target oleans in their respective products, with 3,047
modules finished and 11 left. Coverage, the full build with warnings
fatal, theorems, execution and syntax each exited 0. The cached label
on the final build refers to the joined products. The cleanup regression
ran in parallel. No formal cache was saved.

The final jobs reported syntax above its 10 s budget in all four runs
(14.179, 12.343, 17.371 and 11.762 s in run order). Execution exceeded
its budget in A1, B1 and A2 (37.455/35, 32.227/30 and 30.781/30 s).
The stages ran the same commands on the same source in both arms.
Neither includes the handoff. The readings show variation across
runners and give no grounds to change the budgets here.

| Metric (s) | A range | B range | A1 − B1 | A2 − B2 | Median saving | Absolute difference |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Slowest logical | 3035–3268 | 2915–3309 | −41 | 120 | 39.5 | 161 |
| Elapsed | 3563–3851 | 3566–3872 | −21 | −3 | −12 | 18 |
| Occupied | 19502–19603 | 18673–19860 | −358 | 930 | 286 | 1288 |

Median occupation fell from 19,552.5 to 19,266.5 runner seconds.
Both elapsed differences were negative. The slowest part changed in
opposite directions and its median saving was smaller than the spread.
The handoff fails the adoption rule. These two pairs do not estimate
how often a replacement helps on other workloads or restored builds.

### Placement and final job

The Built sums in the job records add plain module durations in seconds
(including milliseconds converted to seconds). Modules can overlap.
The collector hashed the sorted module names joined with newlines.
The deciding comparisons below match the full name-set hashes on each
corresponding part. Concurrent printing interleaved five other sums
(A1 parts 1 and 7, A2 parts 2, 4 and 6), left blank as dashes.

* In A1 the last part 0 ran on 9V74. In B1 it ran directly on 8573C.
  Its 1,894 modules summed to 10,606.595 and 9,024.548 s respectively.
  Part 5 went from 9V45 to a repeated 7763, with 1,582 modules summing
  to 5,882.674 and 11,071.889 s. It finished last in B1. The four
  successors waited 2–3 s each. No run shows how quickly those first
  hosts would have built their assigned parts.
* B2 moved parts 2 and 4 to 6975P-C and 9V74 after queues of 3 and 2 s.
  The last part 3 ran directly on 8370C. Its 1,713 modules summed to
  9,562.209 s against 8,496.968 s on A2's 8573C. A2 finished last on
  part 5. Even on 9V74 in both runs that part's sum was 10,173.866 s
  in A2 and 8,361.841 s in B2. Neither part changed hosts within B2.
  The 120 s improvement therefore cannot be attributed to the moves.
* Outside the slowest logical interval B2 spent 651 s against 528 s in
  A2. The last Lean job alone took 116 s longer on 9V74 than on 9V45,
  including a full build of 246.053 versus 179.761 s. B1's final job on
  9V45 took 24 s less than A1's on 6975P-C. Host and transfer variation
  matter at this scale. The trials include extra product checks and
  input transfers in both arms, so elapsed times describe this experiment.

### Result collection boundary

The engine returned each temporary job name and conclusion. The trial
join and report independently resolved the same mapping from run jobs
and artifacts. For B the successful producer supplied both decimal IDs
through job outputs. The collector checked the current run's listing,
name, expiry, latest producer start and ID uniqueness. The join checked
the checkout and logical identity in the product. The report checked
the stage directory under the actual producer. For example B1's
`Lean part (13)` supplied product 18187187439 and stage 18186174016.
Its `proof.seconds.csv` contained `proof,proof-build-part,part-5,3251.465`
and its budget was 5918. In result 18188263347 the report printed
`<testsuite name="p13" tests="0" failures="0" errors="0" skipped="0">`.
The [diagnostic control](#diagnostic-upload-control) covers rejection.

None of the four trials or the diagnostic control appeared in the
engine's `timed` table. Formal ingestion, mixed failures and reruns
retaining jobs from older attempts remain unverified. The experiment
checked the shared deadline before building and rejected late completion
in the collector. A stalled successor upload still had its own Actions
job timeout. The trial cannot establish a hard shared stop in that case.
Production scheduling, time limits and result handling stay unchanged.
