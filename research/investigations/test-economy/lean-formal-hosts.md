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
