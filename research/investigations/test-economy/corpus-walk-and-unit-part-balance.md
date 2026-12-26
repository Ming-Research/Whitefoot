# Corpus walk and unit part balance

The Linux gate needs to complete each unit and corpus job in five minutes
while keeping the work of a merge round within its existing machine time.
This change uses recorded gate runs to select a distribution. Wall time on
each CPU model is checked in the ordinary merge gate and subsequent gate
runs.

The sections up to "The December rebalance" record the first distribution:
three walk parts and four unit parts. The gate now runs two walk parts and
five unit parts, and the unit durations come from the runs that section
names.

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

## The December rebalance (item #2078)

Six steps of the gate's test jobs read 20 to 38% slower on passed Linux jobs
from 2026-12-24 00:00 UTC than before, by CPU model.

### Why the steps grew

The compiler did not get slower on the same input. One run each compared the
compiler of `db42f3478` (2026-12-22) with that of `c47edade5` (2026-12-26
UTC):
checking the 3,384 `.wf` files of the old tree took 112.37 and 115.52 s
([51872688352](https://github.com/Ming-Research/Whitefoot/actions/runs/51872688352),
which also built `whitefootc` in 2 min 20 s and 2 min 57 s); over the old
cases the conformance walk took 190.45 and 190.92 s and the receipt walk
75.06 and 76.28 s
([51876417016](https://github.com/Ming-Research/Whitefoot/actions/runs/51876417016);
the new walk failed two cases whose required behaviour had changed). Over the
same time `compiler/src` grew from 21.49 MB (`2ab15dd34`) to 26.28 MB
(`c47edade5`), its `#[test]` count from 3,926 to 5,297 and the manifest from
3,296 to 3,721 cases.

| Step | Cause | From |
|---|---|---|
| `compiler/test-unit-shard` (+38%) | new unit tests: the 3,983 tests in both periods summed 1,251 then 1,211 s, the 1,395 later tests add 696 s ([per-test sums](#the-per-test-sums)) | rising over 12-23, no single commit |
| `check/unit-shard` (+30%) | the step above and the one below | as above |
| `compiler/test-build-unit` (+24%) | more code to compile (the two compiler builds above) | 12-23 12:00 to 12-24 06:00 |
| `compiler/test-corpus-rest` (+27%) | mostly new tests: 68 of them add 76 s (draft maps 30.6, busy driver 25.0, parallel 14.2, others 6.3); the 273 in both periods summed 233 then 260 s ([per-test sums](#the-per-test-sums)) | 12-23 evening: `ac5a5be0b` (PR1255), `c56283a93` (PR1272) |
| `compiler/test-corpus-walk` (+21%) | the walk began to generate code for every accept case, a check added on purpose: on one runner, two rounds, 164.31 and 164.93 s before against 222.44 and 215.59 s after, 3,321 then 3,342 cases ([51884277065](https://github.com/Ming-Research/Whitefoot/actions/runs/51884277065)); cases and ledger entries then grew | `38a552b40` (PR1164), 12-22 |
| `compiler/test-corpus-receipts` (+20%) | more and dearer accept cases; the old cases cost the same (above) | accumulating from 12-23, for example `e0ff08a2d`, `7456ff307`, `1aa6f7789` |

The dates of the gradual steps are those of passed Linux gate jobs, as a
ratio to each CPU model's mean before 12-24 in six-hour bins. Those steps are
attributed by the added tests and cases, not by bisection.

### The per-test sums

The sums compare the engine's per-test times of two sets of eight full gate
readings. Before: 25729, 25787, 25815, 25868, 25913, 25941, 26053 and 26109,
the latest with per-test times up to 2026-12-22 17:45 UTC. After: 34972,
35064, 35096, 35151, 35193, 35242, 35467 and 35529, of 2026-12-26 02:15 to
05:50 UTC. A test's time is its mean in a set. The unit group is the
library's tests; the corpus rest is the corpus target and `whitefootc` tests
without the walk, ledger, receipt walk and path coverage tests.

```sql
WITH runs AS MATERIALIZED (
  SELECT work, at, CASE WHEN reading <= 26109 THEN 'b' ELSE 'a' END p
  FROM timed
  WHERE source = 'full' AND workflow = 'gate.yml' AND reading IN
    (25729,25787,25815,25868,25913,25941,26053,26109,
     34972,35064,35096,35151,35193,35242,35467,35529)),
m AS MATERIALIZED (
  SELECT x.test, r.p, avg(x.millis) a
  FROM runs r CROSS JOIN timed_tests x ON x.work = r.work AND x.at = r.at
  WHERE x.millis IS NOT NULL GROUP BY x.test, r.p),
k AS MATERIALIZED (
  SELECT test, max(CASE WHEN p = 'b' THEN a END) b,
    max(CASE WHEN p = 'a' THEN a END) a
  FROM m GROUP BY test)
SELECT CASE WHEN e.unit = 'unittests src/lib.rs' THEN 'unit' ELSE 'rest' END g,
  sum(k.b IS NOT NULL AND k.a IS NOT NULL) n_both,
  sum(CASE WHEN k.a IS NOT NULL THEN k.b END) both_before_ms,
  sum(CASE WHEN k.b IS NOT NULL THEN k.a END) both_after_ms,
  sum(k.b IS NULL) n_new, sum(CASE WHEN k.b IS NULL THEN k.a END) new_ms
FROM k CROSS JOIN tests_ever_reported e ON e.test = k.test
WHERE e.unit = 'unittests src/lib.rs'
  OR (e.unit IN ('tests/corpus.rs', 'unittests src/bin/whitefootc.rs')
    AND e.name NOT IN (
      'conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path',
      'conformance::adapter::a_shared_proof_receipt_cache_reaches_every_declared_source_verdict',
      'conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules',
      'receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths'))
GROUP BY g;
```

The engine sets mix CPU models, so their 26 s rise in the corpus rest tests
of both periods was measured again on one Xeon 6975P-C runner, three rounds
([51910221522](https://github.com/Ming-Research/Whitefoot/actions/runs/51910221522)).
The corpus-rest tests present at `db42f3478` and at this work's head (268
names, 266 reporting) summed 199.4 s at `db42f3478` alone, 209.3 s at the head
alone and 208.9 s at the head with its 66 later tests. So they are 5% slower,
and running the new tests beside them does not lengthen them; the new tests
raise the part's wall time from 55.5 to 70.9 s (53.0 s at `db42f3478`). Of the
9.9 s:

- 1.9 s is `a_periodic_sleeping_reader_progresses_beside_one_busy_writer`,
  rewritten after `db42f3478` from two runs to 24 runs that each wait for a
  late byte (`7f821f0f8`, PR1526): more checked, on purpose.
- 1.3 s is the canonical corpus re-rendering, whose `.wf` files under `tests`,
  `lib` and `docs` went from 4,258 to 5,938.
- 0.6 s is the documentation examples, whose marked blocks went from 349 to
  369.
- The other 6.1 s is about 3% of the remaining tests, the size of the change
  the same-input compiler comparison found above; no one test carries it (the
  largest are container programs, 1.6, 0.9 and 0.5 s).

### What changed

No check was removed. The growth is in what is checked, so the change spends
the processors and machines differently.

1. The walk judged one case at a time on a four-processor runner. It now
   judges the manifest cases, the ledger entries and the ready lines on every
   processor. On one runner, walk part 2 of 3 took 74.46 and 70.46 s serial
   and 60.87 and 59.76 s with only the manifest cases in parallel
   ([51878076158](https://github.com/Ming-Research/Whitefoot/actions/runs/51878076158)).
2. A walk part is given up for a unit part: two walk parts and five unit
   parts. The unit jobs were the slowest, and the walk parts were not. This
   replaces "Keep four unit jobs" above.
3. The list of slow unit tests and the repair group's starting cost were
   refreshed. Each is the mean over the six full gate readings 34674, 34701,
   34778, 34825, 34886 and 34972 (2026-12-26 UTC, works 1999, 2069, 2073,
   1861, 1855 and 1882) of the engine's per-test times of the library's unit
   tests; the list holds those of 2.5 s or more that are not readers, and
   the repair group's cost is the mean of its tests' sum, 162.910 s. This
   replaces run 50515497724 as the source.

Unit part 1 still takes no test but its shared corpus readers. With twelve
slow tests added, it took longer in every one of four rounds on one EPYC 7763
runner: 155.5, 338.5, 149.8 and 160.5 s against 141.6, 133.9, 135.5 and
133.3 s at level `s`, and 129.1, 122.5, 124.2 and 122.2 s against 117.4,
110.3, 108.0 and 109.6 s at level 3
([51894540277](https://github.com/Ming-Research/Whitefoot/actions/runs/51894540277)).
The 338.5 s round is unexplained; its readers all took about 320 s.

### The level of the other unit parts

Level `s` builds the unit tests faster and runs them slower. The rule, fixed
before the reading: every hosted unit part takes `s` if the largest build
plus run over the five parts is at least 10 s lower than with parts 2 to 5 at
level 3, by more than the repeat spread, and no part's tests run more than 25%
slower. One EPYC 9V45 runner, two rounds, seconds
([51899572313](https://github.com/Ming-Research/Whitefoot/actions/runs/51899572313)):

| Part | Run at 3 | Run at `s` |
|---|---:|---:|
| 1/5 | 72.2, 78.3 | 85.2, 85.5 |
| 2/5 | 90.6, 88.3 | 100.4, 105.7 |
| 3/5 | 89.3, 90.4 | 100.2, 102.7 |
| 4/5 | 84.0, 86.0 | 93.4, 96.2 |
| 5/5 | 77.5, 80.9 | 85.2, 86.4 |

The build took 180.5 s at 3 and 158.7 s at `s`. The largest build plus run
was 271.1 and 270.9 s with only part 1 at `s`, and 259.1 and 264.4 s with all
at `s`: 12.0 s lower in the first round and 6.5 s in the second, 9.3 s on the
mean. That is under 10 s and the two rounds fall on both sides of it, so the
difference does not clear the repeat spread and parts 2 to 5 stay at level 3. Part 1 keeps `s`, which its own build plus run favours
(243.9 and 244.1 s against 252.8 and 258.8 s).

### Before and after

The same run built main's parts (four unit parts, three walk parts) and the
new ones. The largest build plus run over all unit and corpus jobs' parts fell
from 307.9 and 306.7 s to 271.1 and 270.9 s. The largest new corpus part was
219.9 s, so the walk parts are not what a merge waits for. Both sides judged
4,031 manifest cases, 4,452 ledger entries and 151 ready lines, and ran 5,380
unit tests.

Run [51907756419](https://github.com/Ming-Research/Whitefoot/actions/runs/51907756419)
ran each new part as its own hosted job after merging main. All passed, and
the longest job took 418 s (unit 2 of 5, Xeon 8370C, 256 s of it the build).
Over the eight full gates from `8f7e20a43` to `ae5e99760` (2026-12-26,
02:15 to 05:42 UTC) the longest unit or corpus job took 329 to 465 s, so one
run on mixed CPU models cannot show a difference of 36 s. The same run flipped one manifest expectation and one ledger target:
walk part 2 failed and named both.
