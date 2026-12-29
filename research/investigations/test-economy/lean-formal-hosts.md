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
