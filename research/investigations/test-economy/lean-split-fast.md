# Can a large fast Lean check build on several machines? (2026-12-25, item 2051)

An engineer who changes a Lean proof waits for the check `proof` of `fast.yml`,
which built on one of GitHub's standard machines. `lean-split-build.md` divides
the formal check over eight. This record asks how many machines a fast check
may take, how many checks may do so at once, and whether it saves enough.

## Load

From the engine's `timed` and `timed_jobs`: 24,909 jobs on GitHub's machines in
the three days before 2026-12-25 09:00 UTC. "Large" is a job of 10 minutes or
more.

| Day | `proof` jobs of `fast.yml` | Machine hours | Jobs of 20 min or more (hours) | Large jobs at once: median, p90, p99, most | All jobs, most at once |
| --- | ---: | ---: | ---: | ---: | ---: |
| last | 862 | 135 | 154 (70) | 2, 12, 24, 28 | 81 |
| one before | 1,295 | 252 | 283 (116) | 10, 17, 22, 24 | 50 |
| two before | 1,053 | 170 | 85 (33) | 4, 11, 18, 22 | 49 |

GitHub allowed the organization 60 jobs at once until 2026-12-24 and 120 since,
which probably kept the two earlier days near 50, so they show less demand than
there was. A `proof` job waited up to 334 s for a machine on 2026-12-23. Of 907
`proof` jobs since 2026-12-24 08:13 UTC, 572 took under 450 s, 156 s on average.

## Model

These are estimates, not readings. Each `proof` job gets a first job of 25 s
before it and begins 30 s later. One of 710 s or more, a build of 600 s, is
divided: N parts of 65 s plus the build's time multiplied by the ratio of
`lean-split-build.md` for N machines with mixed CPU models (494/980 for six),
then a last job of 162 s. A formal check of 450 s or more takes eight machines
and a last job. Sixteen jobs more run all day for the checks that the engine
makes before a work's turn: eight at once, two jobs each.

| Build (s) | Whole check on one machine (s) | On six (s) | Saved |
| ---: | ---: | ---: | ---: |
| 450 | 560 | 490 | 13% |
| 600 | 710 | 560 | 21% |
| 1,000 | 1,110 | 770 | 31% |
| 1,600 | 1,710 | 1,070 | 37% |

A build under 600 s saves too little, so the limit is 600 s.

With six machines, by day from the last:

| Early checks | Divided at once | Checks just begun counted | Hours saved | Divided, of those large enough | Most jobs at once | Seconds over 120 jobs |
| --- | ---: | --- | --- | --- | --- | --- |
| none | 8 | no | 23, 45, 23 | 222/284, 482/633, 332/369 | 132, 100, 83 | 61, 0, 0 |
| 16 jobs | 8 | no | 23, 45, 23 | the same | 148, 116, 99 | 352, 0, 0 |
| 16 jobs | 6 | no | 20, 35, 19 | 202/284, 394/633, 300/369 | 143, 106, 90 | 255, 0, 0 |
| 16 jobs | 4 | no | 16, 24, 14 | 167/284, 298/633, 241/369 | 128, 99, 90 | 85, 0, 0 |
| 16 jobs | **8** | **yes** | **20, 39, 20** | 204/284, 431/633, 305/369 | 129, 107, 98 | **74, 0, 0** |
| 16 jobs | 4 | yes | 11, 18, 9 | 134/284, 244/633, 179/369 | 124, 90, 80 | 14, 0, 0 |

Most of the time over 120 comes from checks that begin within seconds of each
other and do not see each other. Counting each check of the last 30 s as divided
(25 s in the model) removes more of it than a lower limit does.

## Machines and checks at once

The choice of six was made on an earlier model, in which the last job starts at
once (next section) and the early checks are left out:

| Machines | Divided at once | A build of 1,600 s (s) | Hours saved | Most jobs at once | Seconds over 120 jobs in three days |
| ---: | ---: | ---: | --- | ---: | ---: |
| 4 | 14 | 1,150 | 28, 60, 33 | 120 | 0 |
| **6** | **8** | **1,020** | 30, 60, 38 | 137 | 71 |
| 8 | 6 | 940 | 31, 58, 38 | 157 | 401 |

## An arrangement not taken

The job `proof` could start at once, build a share itself and then wait for the
others. By the earlier model that saves about 6, 14 and 11 hours more in the
three days, and a small check waits about 5 s more instead of 25 s. It needs a
second set of waits and limits beside that of the formal check, and every check
would ask GitHub's interface repeatedly, whose hourly limit all workflows share:
once it is used up small checks fail too.

## Criterion of the trial, written before it ran

At least six commits that engineers gave to `run_tests` for `proof`, from at
least four works, with a build estimated at 600 s or more; at least two between
600 and 800 s and at least two that fail with Lean errors. Both arms start
together from the same kept build. The undivided arm is the single job of today;
the divided arm runs from the start of `proof-start` to the end of `proof`.

- The division is merged only if the sum over all commits is at least 20% lower.
  Within 5 points of that, four commits are added once and all are judged.
- If the commits between 600 and 800 s together save under 10%, the limit is
  800 s.
- The Lean errors of the failing commits are the same in both arms.
- A small check takes at most 30 s more than today's single job on the same CPU
  model, or the division is not merged.
