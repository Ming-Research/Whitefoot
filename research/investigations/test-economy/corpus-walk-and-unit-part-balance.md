# Corpus walk and unit part balance

The Linux gate needs to complete each unit and corpus job in five minutes
while keeping the work of a merge round within its existing machine time.
This change uses recorded gate runs to select a distribution. Wall time on
each CPU model is checked in the ordinary merge gate and subsequent gate
runs.

## Corpus walks

On the EPYC 7763, corpus walk 2 took 300, 294 and 289 s in runs
49837904220, 50473585080 and 50475441911. The same model ran walks 1 and 3
in 226 to 233 s in the [job record](unit-and-receipt-job-rounds-2026-12.tsv).
Walk 2 also ran the changed-path receipt coverage test after its walk and
ledger tests. The coverage test checks every accepted manifest case twice
in isolation, using its first check's receipts on the second check under
other paths. Dividing the accepted cases over the three walks retains both
checks for each case. In the twelve full Gate runs ending with
[50520441143](https://github.com/Ming-Research/Whitefoot/actions/runs/50520441143)
in the engine's test records, whole coverage took 34.550 to 60.101 s.
At 45 s, an even split would remove about 30 s from walk 2 and add about
15 s to each of walks 1 and 3.

The merge check can compare the three coverage tallies with the number of
`accept` and `run` cases in the manifest. Each job should spend at most 25 s
on its coverage test, after the walk and ledger invocation.

## Unit jobs

The [job record](unit-and-receipt-job-rounds-2026-12.tsv) has unit 2 at
322 s on EPYC 7763 in run 49835675469 and at 324 s on the same model in run
50474835556. It took 322 s on Xeon 8370C in run 50474187160. On EPYC 7763,
unit 3 took 306 s in run 49839421204 and unit 4 took 286 and 251 s in runs
49833834944 and 50473585080. Unit 1 took 290 s on that model in run
49835675469. A
[previous run](unit-and-receipt-job-costs.md#limits-from-other-gate-runs)
recorded 317 s on the same model, with a 190.32 s cold build inside
the 293.13 s group and 23.87 s outside it. That job used the
[serial relation comparison](shared-unit-corpus-cost.md#which-historical-runs-exercised-todays-relation-comparison).

Unit 1 contains only readers of shared corpus results. Unit 2 contains the
pinned repair group, whose readers also share setup. Cycling every ordinary
test by sorted name sent about a third of the ordinary work to unit 2 in
addition to that setup. Cycling all ordinary tests only through parts 3 and
4 would give each more of the ordinary work and leave part 2 with spare
capacity. To use the available capacity, place the recorded slow tests
longest first, accounting for the repair work already assigned to part 2,
then cycle the remaining ordinary tests by sorted name.

The source for placement is [Gate run 50515497724](https://github.com/Ming-Research/Whitefoot/actions/runs/50515497724),
the full gate result of work 1522 at engine record 217. These queries give
the input rows and the repair group's starting cost, respectively.

```sql
SELECT e.name, t.millis
FROM timed_tests t JOIN tests_ever_reported e ON e.test = t.test
WHERE t.work = 1522 AND t.at = 217 AND e.unit = 'unittests src/lib.rs'
  AND t.millis >= 2500 AND e.name NOT LIKE 'driver::pinned_repairs::%'
ORDER BY t.millis DESC, e.name;

SELECT count(*), sum(t.millis)
FROM timed_tests t JOIN tests_ever_reported e ON e.test = t.test
WHERE t.work = 1522 AND t.at = 217 AND e.unit = 'unittests src/lib.rs'
  AND e.name LIKE 'driver::pinned_repairs::%';
```

Exclude the named corpus readers from the first result because they already
belong to part 1. That leaves 59 tests totaling 357.780 s. The 45 repair
tests in the second result total 121.391 s. These are sums of elapsed
per-test times, which include overlapping execution and shared
initialization waits. They estimate relative load. The libtest listing
determines which tests run. A stale duration affects only their placement.

Parts 2 through 4 average about 299 s on EPYC 7763 if the two observations
of part 4 count together as one part: `(322 + 306 + (286 + 251) / 2) / 3`.
At a fixed job cost of about 214 s, redistributing the remaining test time
over four parts would put parts 2 through 5 near
`214 + (299 - 214) * 3 / 4 = 278` s, with part 1 still near 290 s. A fifth
job would repeat a cold build costing 133 to 188 s per round. The
[earlier comparison](unit-and-receipt-job-costs.md) recorded part 1 at 229
and 281 s on EPYC 9V74, a 52 s spread, so the four-part estimate leaves
little margin on slow hosts.

Keep four unit jobs. Read the first ten gate runs after merge by CPU model.
Record each Linux unit or corpus walk job over 300 s with its model and
time. A crossing by unit 2 through 4 or a walk prompts reconsideration.
A crossing by unit 1 concerns the shared corpus readers or the cold build.
For each model with at least three observations, compare the medians of unit
2 through 4 and unit 1 for context.
