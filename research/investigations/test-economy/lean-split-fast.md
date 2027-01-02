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

## First group of the trial

Trial commits of 2026-12-25 hold an engineer's tree with this work's `.github/`
and a temporary workflow, whose job `single` is main's job `proof`. Both arms
leave out the builds the commit itself had left, so they start where the
engineer's check did or from a build main kept. "Work" is the seconds of the
modules to build; seconds are GitHub's, from the start of `proof-start` (and of
`single`, the same second) to the end of `proof`.

| Commit | Work (s) | One machine (s), its CPU | Divided (s) | Slowest part | Joining | Saved | Result |
| --- | ---: | --- | ---: | ---: | ---: | ---: | --- |
| 9ea8b79597d2 (#1915) | 3,895 | 1,056, EPYC 9V45 | 841 | 523 | 89 | 20% | passes |
| 50b8d199e99f (#1918) | 4,849 | 1,446, Xeon 8573C | 944 | 708 | 138 | 35% | 8 errors |
| f0bd6833e422 (#1839) | 5,514 | 1,661, EPYC 9V74 | 1,087 | 742 | 139 | 35% | passes |
| 883b94b54e68 (#2046) | 4,851 | 1,195, EPYC 9V45 | 919 | 752 | 63 | 23% | 1 error |
| Together | | 5,358 | 3,791 | | | 29% | |

Runs 51766063224, 51766062005, 51766061996 and 51766062129. The errors of the two
failing commits, with file, line and column, are the same in the logs of
`single` and `proof`.

The other runs of that day:

- 51766063050, a build of 178 s of work, started no part and took 194 s against
  186 s, both on an EPYC 9V45. 51766062722, a build estimated at 259 s, took
  478 s against 482 s on another CPU model.
- 51766062097, whose `proof-start` fails: `proof` fails and says that no check ran.
- 51766064566 and 51766064292, with one divided check allowed at once: a check
  that began with the others counts 9, one that began and then slept 120 s counts
  the 4 divided ones, and both take one machine. 51766063081, with 0 s of
  waiting allowed, does so for its own wait of 2 s.
- The build that 9ea8b79597d2 kept after the joining leaves nothing to rebuild
  in a restore of it (the job `again` of 51766063224).

## Requests

The token may make 5,000 requests an hour, by `gh api rate_limit` in each job.
The counts are the requests the trials logged, in which each listing of one
command stands twice, so they may be up to twice the real number:

| Check | Requests |
| --- | ---: |
| under 600 s of work, and the single job of today | 4 |
| large, on one machine since its own first job waited (51766063081) | 6 |
| large, on one machine since too many others are divided (51766064566) | 10 |
| divided: 10 in `proof-start` and 28 in `proof` | 38 |

So a large check that stays on one machine makes 2 or 6 more than today. On main
the two listings of the last two rows are longer than in the trials: up to 673
runs of `fast.yml` were made within 170 minutes from 2026-12-22 to 2026-12-25,
7 pages instead of 1, and a busy day leaves about 430 marks of divided checks, 5
pages. That is 10 pages more, 20 requests if each is made twice.

The busiest hour of those days had 128 checks. On the busiest day of the table
above 633 of 1,295 checks were large enough to divide, which gives 63 of the 128.
The limit of eight lets at most about 40 checks of 12 minutes or more divide in
an hour, so 23 large ones stay on one machine: 40 x 58 + 23 x 30 + 65 x 4 =
3,270 requests. The hour from 09:20 UTC of 2026-12-25 had used 648 by 10:16,
these trials' own included. Together that is about 3,920. The job that deletes
superseded builds came later and is not counted. If a listing of `proof-room.sh`
is refused, one machine builds it all.

## Second group, chosen before it ran

The parts' products are 1.3 to 1.5 GB, and fetching them one after another took
most of the 63 to 139 s of the joining. They are now fetched at once, so
this group times the code that would merge and the first group a slower one.

No commit an engineer had just checked was estimated between 600 and 800 s from
the build its check would choose, so both arms are given another build that the
cache held:

| Commit | Start | Work (s) |
| --- | --- | ---: |
| c94b2e29503f (#1956) | the build of 7c4d4e9e5d10 | 2,438 |
| ac1190ce4503 (#1936) | the build of dfe9c682b9a0 | 3,133 |
| ef5af7440c41 (#2039) | the build of 7c4d4e9e5d10 | 2,586 |
| d6fc94999b73 (#2039) | the build of 7c4d4e9e5d10 | 3,122 |

One whose commit the engine's records do not show as an engineer's request for
`proof` is left out. The two groups are judged together by the criterion above.

The choice of the start takes only builds of the commit's own history or main's,
so it left the builds named here out, and every arm of the four built the whole
model from nothing. Two runs of a commit that was meant to be a small check found
its start gone from the cache and built 1,264 modules from main's build. All six
count: both arms began together and from the same state.

| Commit | Work (s) | One machine (s), its CPU | Divided (s) | Slowest part | Joining | Saved |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| c94b2e29503f (#1956) | all | 2,123, EPYC 9V74 | 1,220 | 931 | 67 | 43% |
| ac1190ce4503 (#1936) | all | 2,053, Xeon 8573C | 1,479 | 1,144 | 41 | 28% |
| ef5af7440c41 (#2039) | all | 1,954, EPYC 9V45 | 1,616 | 1,283 | 45 | 17% |
| d6fc94999b73 (#2039) | all | 1,822, Xeon 6975P-C | 1,395 | 1,155 | 42 | 23% |
| 9ebf222386a5 (#1879) | 6,052 | 2,087, Xeon 8573C | 1,202 | 966 | 25 | 42% |
| 9ebf222386a5 (#1879), again | 6,052 | 1,865, EPYC 9V74 | 1,378 | 1,135 | 25 | 26% |
| Together | | 11,904 | 8,290 | | | 30% |

Runs 51770438978, 51770440574, 51770439294, 51770437897, 51770439226 and
51770437795. Fetching the products at once cut the joining from 63 to 139 s to
25 to 67 s. The slowest part is on an EPYC 7763 in four of the six.

In 51770438747 part 0 was cancelled after 4 minutes: `proof` built the 158
modules left, ran every stage, and failed saying `not every Lean part passed: 0
ended in cancelled`.

## Third group, chosen before it ran

The criterion still lacks commits between 600 and 800 s, and a second small
check on one CPU model. Both arms may take only the builds named, which the cache
had used within the half hour before:

| Commit | Start | Work (s) |
| --- | --- | ---: |
| 421f67aa7e18 (#1936) | the build of 7f2c649931df, else of 517dbaf9ebb2 | 3,149 or 2,790 |
| a3917725acd2 (#1928) | the build of d3e9a7801195 | 2,779 |
| 5fc74af5e3f7 | the build of d3e9a7801195 | 2,785 |

A run whose start is gone counts in the sum and not in this group. Three
runs of a3917725acd2 from main's build of 20df90700dbd, 502 s of work, are the
small checks, compared on each CPU model that both arms met.

The same rule left these starts out too, which showed only now, and all six runs
built the whole model from nothing in both arms:

| Commit | One machine (s) | Divided (s) | Saved |
| --- | ---: | ---: | ---: |
| 421f67aa7e18 (#1936) | 2,705 | 1,686 | 38% |
| a3917725acd2 (#1928) | 1,803 | 1,576 | 13% |
| 5fc74af5e3f7 (#1864) | 1,849 | 1,557 | 16% |
| a3917725acd2, again | 2,869 | 1,583 | 45% |
| a3917725acd2, again | 2,241 | 1,805 | 19% |
| a3917725acd2, again | 1,923 | 1,551 | 19% |
| Together | 13,390 | 9,758 | 27% |

Runs 51775074120, 51775075407, 51775073823, 51775073314, 51775071537 and
51775074995. The times are from the jobs' logs, within 2 s of GitHub's. All pass.
The sixteen pairs of the three groups take 30,652 s on one machine and 21,839 s
divided, 29% less.

## Fourth group, chosen before it ran

A job before both arms now lists the cache and names one kept build, of any
commit whose sources the clone holds, and both arms start from it. The rule, not
a list made beforehand, is what is fixed, as entries leave the cache within the
hour. The commits are ones an engineer gave to `run_tests` for `proof`.

- For the limit the first rule was the passed build that leaves an estimate
  nearest to 700 s. For 421f67aa7e18, a3917725acd2 and db97f03d8c72 none of the
  23 kept builds left 600 to 800 s, and nothing was built (runs 51781563972,
  51781565021 and 51781564803): what a change reaches is either under about 400 s
  or over about 1,000 s. Neither did the kept builds or the last 60 states of the
  history for 41 commits engineers had checked. An estimate between comes from
  a build stopped part way, so the start is made as one leaves it: the
  kept build nearest to the commit, without the modules that a build of the
  smallest wider change (800 s or more) in the history would still have to make
  when 700 s are left, in the order of the imports. It is kept as a failed
  build's entry and so also tries a division that starts from one. The commits
  are 28eb4e4e2356 (#1862), a3071a2782e7 (#1861) and 4356a48b009a (#1974, fails).
  Every one that runs counts.
- For the small check: the passed build that leaves the most below 600 s, for
  a3917725acd2 (#1928) three times, compared on each CPU model both arms met.

| Commit | Work (s) | One machine (s), its CPU | Divided (s) | Slowest part | Saved | Result |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| 28eb4e4e2356 (#1862) | 2,800 | 979, EPYC 9V74 | 834 | 541 | 15% | passes |
| a3071a2782e7 (#1861) | 2,799 | 941, Xeon 8573C | 873 | 570 | 7% | passes, one part failed |
| 4356a48b009a (#1974) | 2,796 | 860, EPYC 9V74 | 550 | 422 | 36% | 1 error |
| Together | | 2,780 | 2,257 | | 19% | |

Runs 51782399713, 51782399737 and 51782400536. The three save more than 10%, so
the limit stays at 600 s. The error of the third is the same in both arms.

In the second, one part's download of the Lean installer met HTTP 503 in each of
its six attempts over 31 s, while the other machines got it. `proof` built the
56 modules left, and the check failed saying `not every Lean part passed: 0
ended in failure`. A divided check makes seven such downloads, an undivided
one makes one, so it meets this more often.

The three small checks, 156 s of work, ran at the same time from the same start:

| Run | One machine (s), its CPU | With `proof-start` (s), the CPU of `proof` |
| --- | --- | --- |
| 51782402072 | 231, Xeon 6973P-C | 226, Xeon 6975P-C |
| 51782400395 | 208, Xeon 6975P-C | 189, EPYC 9V45 |
| 51782401555 | 234, EPYC 9V74 | 225, Xeon 6975P-C |

Both arms met only the Xeon 6975P-C: 226 and 225 s against 208 s, 18 and 17 s
more. With the 8 s of 51766063050 that is within the 30 s allowed.

## Result

All nineteen pairs of the four groups, of fifteen commits from thirteen works,
take 33,432 s on one machine and 24,096 s divided, 28% less, against the 20%
required. The first three groups ran before the last changes of the
deadline and of the record after the joining. All ran before the division left
the modules outside the shared library to the last job (`lean-split-build.md`,
"A module outside the shared library"). None of the fifteen commits holds
`RunChecks/`, the modules that change is about, so it divides them as the
trials did.

## The jobs as they would merge, run once

After the trials the rule for the modules left to the last job, the roots in a
failed build's key, the count of modules the parts finished and the job that
deletes superseded builds came in. Run 51823119856 ran the jobs of `fast.yml` at
779d74360 once, copied as they are but for the trigger, the check asked for and
the list of jobs `results` waits for. The commit added one definition to
`Whitefoot.References`, which 1,088 of 1,513 modules import or are. It times nothing.

- `proof-start` found 5,505 s of work from main's build and gave six machines
  516 s each. All six passed.
- `proof` found that the parts had finished 1,081 modules, built the 7 left to
  it, among them those outside the shared library, and passed all six stages.
- The joined build was saved, and the job that deletes superseded builds started
  and was given that key and the commit. It had nothing to delete.

The start was a passed build, so the roots in a failed build's key are covered
only by the cases of `test-proof-check.sh`.

## Room by free machines (2026-12-26, item 2110)

### Why long checks still took one machine

The logs of `proof-start` of the 80 fast checks between 00:55 and 04:01 UTC
whose `proof` took 600 s or more with no part (run 51896933980 read them):

| Said | Checks |
| --- | ---: |
| 8 or more other checks are divided or have just begun, of at most 8 | 73 |
| the commit's check cannot build a part (older than the division) | 7 |

The count of `proof-room.sh` is of runs, not of machines: it holds a divided
run while its last job runs alone, and a run of the last 30 s that asks for
tests only.

### What the machines carried

From the engine's `timed` and `timed_jobs`, 2026-12-25 00:00 to 2026-12-26 04:15
UTC unless said:

- All recorded jobs on GitHub's machines, 00:00 to 04:15 on 12-26: over 80 at
  once for 524 s of 15,300 s, 100 at most.
- One check before a merge holds 31 jobs at once at most. Two rounds of 70
  and 50 held several checks.
- Jobs of other projects: 1.5 on average, 21 at most, over 10 for 465 s.
- Checks before a work's turn: 3 at most.

F below is the most jobs `fast.yml` may hold, the check's own parts
included, for it to divide.

### The rule replayed

An estimate, not a reading. The rule counts the unfinished jobs of every
unfinished run of `fast.yml`, and 6 more for a run whose `proof-start` has not
ended. The 152 large checks of 00:00 to 04:15 on 12-26 are placed at their
recorded starts over the recorded other jobs of `fast.yml`; each counts 6 more
for its first 25 s. A build is the job `proof`'s seconds less 110, or for a
divided one its longest part less 65 over 0.504. N machines take 25 s to start,
then N jobs of 65 s plus the build times 0.504 (six) or 0.649 (three,
`lean-split-build.md`), then one job of 162 s; one machine takes the build plus
133 s. A check takes six machines where the count and six are at most F, else
three by the same rule, else one.

| F | On 6 / 3 / 1 | Mean large check (s) | Jobs of `fast.yml`: mean, p99, most |
| --- | --- | ---: | --- |
| 60 | 77 / 20 / 55 | 1,168 | 39, 68, 70 |
| 66 | 93 / 13 / 46 | 1,124 | 42, 72, 77 |
| 70 | 99 / 16 / 37 | 1,098 | 44, 76, 80 |
| **72** | **103 / 13 / 36** | **1,088** | **44, 76, 82** |
| 75 | 110 / 10 / 32 | 1,072 | 45, 81, 85 |

With no division the mean is 1,513 s. With the limit of eight runs, replayed
without the runs of tests only that the script counted, it is 1,192 s with 83
divided and at most 70 jobs; 76 were divided as recorded. The jobs can pass F
because a check on one machine, and every other job, start regardless.

72 is taken: the most `fast.yml` held in the replay, 82, one check before a
merge, 31, and the checks before a turn, 3, are 116 of the 120, which leaves 4
for other projects (1.5 on average). At 75 the three are 119.

### Requests of the rule

Estimates. A large check asks for its own jobs, the queued and the running
runs, and the jobs of each other unfinished run: 19 runs on average and 33 at
most at once from 00:00 to 04:15 on 12-26 (1 + 2 + 19 = 22). Today it asks for
about 13 (its jobs, 7 pages of runs, 5 of marks), so about 9 more, and at most
80 large checks an hour make 720 more. "Requests" above puts the busiest hour
at 3,920 of 5,000, counting up to twice the real number; with 720 and the few
more divided checks it is about 4,800, and about 5,200 if the new requests are
counted twice too. The room is not sure in the busiest hour, so a check that
finds under 1,500 requests left (`gh api rate_limit`, which costs none) builds
on one machine: the joining and the results of every workflow use the same
allowance.

### The script on live runs

Run 51898719817 ran `.github/proof-room.sh` against the unfinished runs of
`fast.yml` on 2026-12-26, with a limit of 1,000 jobs so that it listed them
all. Over 32 runs it counted 51 jobs, each run's count that of the rule applied
to the job listing printed beside it: runs on one machine, with parts running
and with parts done. A matrix not expanded is listed as
`Lean part (${{ matrix.part }})`, completed and skipped, parts as
`Lean part (N)`, a skipped `proof-start` as completed, and a step with its
conclusion. No run in the snapshot was still choosing its start. It made 36
requests (its jobs, the allowance, 2 listings and 32 runs): more than the 22
estimated above for an average moment, at about the replay's most of 33 runs.
With the limit of 72 the listing stops once no size fits.

## More room in a busy period (2026-12-27, item 2211)

Can more large fast checks divide without adding pressure on the formal jobs?
Use the recorded arrivals from 02:00 to 04:00 UTC on December 27, including
the switch at 03:39, with jobs already in flight. Compare 72, 81 with 84
for the switch, 84 and 96. Count six, three and one, the jobs outstanding
including divisions yet to appear, and simultaneous runner demand alongside
the recorded formal jobs and their waits. Treat a new excess over 120 at
formal starts as grounds to lower the proposed limit. Prefer room for the
six formal workflows together even if their peaks did not coincide. The
comparison estimates allocation, without attributing a time gain to the
different workloads of checks that did and did not divide.

### Recorded jobs and decisions

The engine's `timed` and `timed_jobs` by work and record position, for jobs
on `github` created from December 26 at 23:10 through December 27 before
05:45 UTC, gave 811 distinct runs. This includes 170 minutes before the
window for jobs already in flight and 105 minutes after it for later jobs
of those runs. Use the recorded start and duration of each job. Runs still
open and absent from the engine's records at collection contribute no jobs.
Of Whitefoot's 221 fast `proof-start` jobs created in the two hours,
50 checks had six parts and 10 had three. For the undivided checks whose
`proof` ran at least 600 s, [run 52064960177](https://github.com/Ming-Research/Whitefoot/actions/runs/52064960177)
read the 54 start logs. Seven were below threshold by work or estimate.
The other 47 stopped at 72, reporting these counts before the new parts.

| Fast jobs counted | 70 | 71 | 72 | 74 | 75 | 76 | 77 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Checks | 21 | 3 | 3 | 4 | 4 | 9 | 3 |

These are lower bounds. The script stops listing when three no longer fit.
The switch [at 03:39](https://github.com/Ming-Research/Whitefoot/actions/runs/52051821140/job/160944431852)
waited 3 s, had 10,742 s of work left, reached 70, and ran its single
`proof` for 3,628 s. Work is the sum used to select the starting build.
It differs from the estimate of elapsed build time.

The 123 Whitefoot `full` jobs created in the window waited a median 2 s,
95th percentile 3 s, maximum 4 s. At most 21 ran at once. No other project
or separate precheck contributed running jobs in this sample. These are
the engine's records of concluded runs. They can miss external activity,
cancelled runs and checks still open at collection.

### Replaying 107 decisions

Keep arrivals fixed. Start with the 26 fast runs spanning 02:00 and include
every other recorded job as it arrives. Count Whitefoot's `fast.yml` including
the first static checks. Reconsider the 60 divided checks and the 47 known
refusals in order one second before each `proof-start` ended. A shorter
single-machine job could also have been refused. The largest start wait in
the sample was 4 s. Assume the recorded decisions to ask for room stand.

Count jobs from creation through queue and execution, excluding the deciding
job itself, at least one per other unfinished run. Add six for each other
start still deciding or awaiting its first granted part. At 64 decisions
this added jobs, at most 36. For simultaneous runner use count only from
start to end, excluding the end, at one-second resolution.

Keep the recorded jobs for an unchanged allocation. For a change use the
earlier replay's build estimate (single job less 110 s, or longest part less
65 s divided by 0.504 for six or 0.649 for three). From the first original
part or single job's creation, allow 3 s queue per stage. All new parts take
the longest part time, 65 s plus the estimate times the corresponding factor,
then the join takes 162 s. A new single job takes the estimate plus 110 s.
Move cleanup to proof completion and results to the last prerequisite,
preserving their waits and lengths. Keep formal jobs in place. The last
column samples total demand when formal jobs actually started.

| Limit | Six / three / one | Fast p99 / peak | All peak | Peak at formal starts |
| --- | ---: | ---: | ---: | ---: |
| Recorded | 50 / 10 / 47 | 79 / 84 | 94 | 87 |
| 72 | 45 / 12 / 50 | 75 / 79 | 93 | 90 |
| 81 | 59 / 7 / 41 | 82 / 86 | 103 | 95 |
| 81, switch 84 | 59 / 7 / 41 | 82 / 86 | 103 | 95 |
| 84 | 61 / 9 / 37 | 84 / 88 | 105 | 95 |
| 96 | 72 / 6 / 29 | 94 / 98 | 113 | 104 |

These estimates do not reproduce the exact listing times or predict queue
seconds. In particular the replay at 72 divides the 03:39 check. Moving
every decision to ten seconds before the end gives 45 / 13 / 49 at 72
and 59 / 6 / 42 at 81 with 84 for the switch. Giving every fast arrival an
extra three seconds before its first job is visible, counted as seven,
gives 46 / 7 / 54 and 58 / 6 / 43 respectively. Neither sensitivity puts
the proposed policy over 120. The two switch checks in the window get the
same allocations at 81 and 81/84 in these comparisons.

### Choice and limits

Use 81 with 84 for the switch. At 77 held, three fit at 81 and six at 84.
The difference gives a switch check a chance at three more machines.
Uniform 84 divides four more checks in the main replay but leaves only
36 jobs at admission. At 96 only 24 remain. The six full workflows at
`2f89f7b71f` can together ask for 35 by adding their separate maxima.
Gate has 11 Linux jobs, proof eight parts and cache, sanitizers eight and
reason, I/O hosts two and reason, map sanitizers two and design readiness
one. Their short jobs may miss one another and path selection can skip work.
Fast alone reached 86 in the proposed replay. Even 81 cannot guarantee 35
free places. A single build, the first static check, other projects,
prechecks and ahead checks can all start outside this admission decision.

The switch was told by the requesting work. Whitefoot's `ci.fast.work_input` names `work`.
The engine [formats the request's work number](https://github.com/Ming-Research/wf-agents/blob/2c765cd031414b4bedf5e45de4a96848d14a4551/crates/carry/src/host/github/fast.rs#L1947-L1953)
and [includes it in the fast dispatch](https://github.com/Ming-Research/wf-agents/blob/2c765cd031414b4bedf5e45de4a96848d14a4551/crates/carry/src/host/github/fast.rs#L3361-L3390).
[Run 52066263118](https://github.com/Ming-Research/Whitefoot/actions/runs/52066263118/job/160990455977)
read the actual dispatch for work 2211. It carried the string `2211`,
the requested commit and sender `ming-research-app[bot]`. GitHub lists the
same actor for the switch runs 52044411026, 52051821140 and 52058726613.
Only that actor with the exact work string `480` got 84. Unknown inputs
and other actors got 81. [Run 52065166750](https://github.com/Ming-Research/Whitefoot/actions/runs/52065166750)
shows that several trial refs coexist. Even a unique tip cannot distinguish
two works asking about the same commit.

Reading the dispatch identity cost no API requests. Raising the limit
can make the counter list more runs. At 70 held it stops at 72, while at
81 it continues if there are more runs to count. Keep the existing
single-machine fallback below 1,500 remaining requests.

The exception ended with the switch ("After the switch" below). To undo the
increase restore 72 and the corresponding boundary expectations.

## After a failed part (2026-12-28, item 2244)

After a part had failed, the job `proof` still built what no part had
finished, though nothing it found could make the check pass. The engineer read
the first error only when that job ended.

### What the wait was

The 323 failed divided checks of `fast.yml` created from 2026-12-28 03:42 UTC
to 18:50 UTC, with the seconds of each job and step as GitHub gives them:

| From, to | Median | Most | Total |
| --- | ---: | ---: | ---: |
| first failed part, end of the last part | 330 s | 1,327 s | 1,812 min |
| first failed part, end of `proof` | 578 s | 3,389 s | 3,535 min |
| the step `proof` alone, all five stages | 43 s | 3,227 s | 940 min |

Of the 940 minutes, 714 are in the 52 checks whose step took over 200 s. In 322
of the 323 the only step that failed in a part was its build.

Not running that step saves its 940 minutes. The first row, 1,812 minutes, is
the wait for the other parts, which go on so that one report has all their
errors: it stays, and so does the rest of the job, whose median is 116 s beside
the step and the toolchain: it restores the kept build and joins, saves and
names the results. The long jobs are not all builds: in run 52335048937 the job
took 1,612 s, of which a `git fetch` that stood still took 1,416 s.

### Why so much was left

The step built again what the parts had finished or found current, for two
reasons that the logs of two runs show.

- In run 52231251222 the last job restored another kept build than the parts
  had started from, main's newest, because the entry they used was gone. 1,096
  modules were then stale, of which the parts had made 578. It built 1,136 in
  1,503 s. All six parts had stopped at the same four errors of
  `Whitefoot/DescribeProof/Forms/Binding.lean`.
- In run 52335048937 the start was the same, but the files' times counted 1,661
  modules as unfinished. A module that Lake finds current gets no new file, so
  after a failed part nothing told it from one no part had reached. Lake found
  them current when asked, but the kept entry named them as unfinished to the
  next check.

### What the job does now

It puts the products together and runs `lake --no-build build`, which names
each module that is out of date and builds none. The kept record leaves out
those, what imports them and, where anything of the precompiled library is out
of date, every module outside the library that imports from it, because Lake
does not reach those and prints nothing. Without an answer from Lake the files'
times decide as before, and the report says so.

A hosted trial (run 52368874879) ran a copy of the three Lean jobs over a commit
with errors in two unrelated modules, divided over three machines. Two parts
failed. The step that joins the products and asks Lake took 8 s and the job
99 s, and it built no module. The report had the three errors once each and
listed 13 modules: two failed, seven that import one of them and four outside
the library, of which Lake had printed nothing. A build that started from the
entry kept there, with the errors taken out, built seven modules, all of them
listed, and passed all five stages. The other six were current again, because
taking the errors out gave back the sources of the build the trial had started
from.

## After the switch (2026-12-28, item 2216)

The kernel switch (item 480) merged on 2026-12-27 at 11:02 UTC, so the limit of
84 for it had no more use. Every request now has the limit of 81. Did the higher
limit divide more checks, and did the formal checks wait for it?

### Decisions under 81

From 2026-12-27 06:54 UTC, when item 2211 merged, to 2026-12-28 22:43, the
engine's `timed` and `timed_jobs` hold 2,387 fast Lean checks of Whitefoot whose
`proof-start` passed:

| Check | Number |
| --- | ---: |
| six parts | 643 |
| three parts | 65 |
| another number of parts | 7 |
| one machine, `proof` 600 s or more | 224 |
| one machine, `proof` under 600 s | 1,448 |

The engine keeps no reason for a check on one machine. [Run 52401913913](https://github.com/Ming-Research/Whitefoot/actions/runs/52401913913)
read the `proof-start` logs of the 224 long ones. Those of the 1,448 were not
read, and some of these may have met the limit too.

| Said | Checks |
| --- | ---: |
| three more jobs would pass 81 | 147 |
| the build is estimated under 600 s | 62 |
| under 600 s of work is left | 13 |
| the job waited 30 s or more for its machine (55 and 80 s) | 2 |

None said that a request failed or that too few requests were left. The jobs
counted at the 147 refusals, lower bounds because the listing stops once no size
fits:

| Fast jobs counted | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Checks | 43 | 21 | 23 | 9 | 19 | 13 | 13 | 6 |

The switch asked for four checks in this time: two took six machines and two
short ones took one. Whether the limit of 84 mattered to the two was not read.

### Waits of the formal checks

In the same time the checks before a merge had 1,575 jobs on GitHub's machines.
They waited 3.5 s on average, and 1,533 waited at most 4 s. The 35 that waited
10 s or more lie at three moments. The counts are samples taken while formal jobs
waited; `formal` includes a lot's search for the failing work, the first static
check and the checks before a turn.

| 12-28, UTC | Jobs | Longest wait | Running, all | Running, formal | Fast jobs running or waiting |
| --- | ---: | ---: | --- | --- | --- |
| 01:42 | 8 | 29 s | 75 to 78 | 24 to 28 | 53 to 59 |
| 17:00 | 25 | 109 s | 60 to 71 | 4 to 19 | 56 to 68 |
| 19:59 | 2 | 34 s | 120 to 127 | 75 to 83 | 45 to 47 |

The 112 jobs of checks before a turn waited at most 4 s, and the 380 of searches
at most 9 s. Taken at each of the 667 distinct times at which a job of a check
before a merge started, the fast jobs running or waiting were at most 87, and
over 81 at 28 of them. All running jobs were over 120 at 8 of them, with at
most 47 fast jobs.

So the sampled waits came with fewer fast jobs than even the old limit of 72,
and nothing here asks for a lower limit. This is what was recorded, not a
comparison with 72 under the same load. Jobs the engine does not record, such as
those of trial workflows, are missing, and the cause of the waits at 01:42 and
17:00, with far fewer than 120 recorded jobs, is unknown.

## A limit of 96 (2026-12-29)

Work checks were what the works waited for. Of the 29 works merged since 11:00
UTC on 12-29, 52% of the time from the first round to the merge was the wait for
their own checks, 17% the steps of the merge and 12% agents' rounds. Checks
of 30 minutes or more were 18% of the checks and 63% of the waiting.

From 11:00 to about 20:50 UTC, 108 completed fast runs took longer than 30 minutes: 43
had six parts, 19 three and 46 none. The `proof-start` logs of the 46 say why:
45 that three more jobs would pass 81, and one that it had waited too long for
its own machine.

The jobs of this repository and wf-agents running at each of the 180 minutes
from about 17:50 to 20:50 UTC, from the runs and jobs GitHub lists:

| Jobs running | Median | 90% | Most |
| --- | ---: | ---: | ---: |
| fast | 68.5 | 81 | 88 |
| all others | 5 | 21 | 31 |
| all | 77 | 96 | 118 |

Fast jobs were 78 or more in 31 minutes. Had they been at the limit in those
minutes, all jobs would have passed the organization's 120 in 6 minutes at 96
and in 1 minute at 90. This replay moves no start and does not say how many
checks would have been divided. Jobs other than fast waited 3 s at the median,
3 s at 90% and 4 s at 99%.

So 96 trades a wait of some formal jobs in a few minutes for more divided
checks. After it is on main, take the same counts again. Return to 81 if
the jobs of checks before a merge often wait two minutes or more.

## A limit of 300 (2026-12-31)

At 15:36 UTC fifteen works began at once, and five checks of 10,969 to 20,334 s
of estimated work were left on one machine each, because 95 fast jobs were held
(for example run 52992277648). Three such checks later
ended on one machine after 65 to 76 minutes.

The limit of 96 was set for an organisation that could run 120 jobs. Its plan
now names 500. From 13:10 to 16:10 UTC the two repositories ran up to 136 jobs at once,
and no job waited more than 17 s for its machine, the median 3 s (every job's
`created_at`, `started_at` and `completed_at` from GitHub). A check that waited 30 s or more for
its own machine is still not divided, which holds should GitHub give fewer.

## A wait of 300 s (2026-12-31)

GitHub gave fewer than the 500 of the plan. From 17:02:30 to 17:08:30 UTC, with
50 works open, the organisation ran exactly 172 jobs and 5 to 28 others waited,
at most 90 s; before and after it no job waited 8 s. GitHub Support says that a
new account's room grows over its first days.

In those minutes seven checks of 9,809 to 27,042 s of estimated work were left on
one machine each, because `proof-start` had waited 33 to 90 s (for example run
53004718955). Building each module once, eight machines spend about the machine
time that one does, so dividing does not make the shortage worse. One machine
took 65 to 76 minutes for such builds, eight took 18 to 31. A wait of a minute or
two is far less than that difference, so the wait that leaves a build to one
machine is now 300 s.

## The last job starts with the parts (2027-01-01)

Once the last part of a divided check had ended, the job that joins them took
142 s, the median of 30 checks, to get its machine, install Lean and restore the
kept build before it joined anything (each step's `started_at` and `completed_at` from GitHub). It now starts with the parts and waits for them.

One rebuild of some 3,159 modules ended 219 s after its last part (run
53214593411), against 385 s for the same rebuild before. The price is one machine
that waits, 754 s in that run, and the requests of the wait: one listing every 30
seconds, some 25 in that run, and 2,400 an hour should twenty such checks wait at
once.

## No limit on the jobs held (2027-01-02)

The 400 fast checks from 22:38 UTC of 2027-01-01 to 00:29 UTC, from each job's times
at GitHub: no job waited more than 80 s for its machine, and the median wait was 2
to 3 s in every ten minutes. In that time the limit of 300 jobs left three large
checks on one machine, which counted 300 to 311 jobs of the workflow as held (runs
53217360954, 53219121029 and 53219117170). At 00:28 they had run 51, 34 and 34
minutes and none had ended.

Each limit before, 72, 81, 84, 96 and 300, was raised for the same reason.
What is left are the check's own wait of 300 s, which shows a real shortage, and
the 1,500 requests kept for the joining. Dividing costs more machine time than one
machine does (`lean-machine-costs.md`), and checks that start together do not see
each other's parts: some 27 large ones at once would fill 500 machines, make other
jobs queue and take up to 3,200 requests an hour for their waits. That is accepted,
since in those two hours at most 311 jobs were held. The listing of every other
unfinished run, 32 requests in one trial, is gone.

## Eight machines where they are short (2027-01-02)

At 01:13 UTC, 16 minutes after the limit on held jobs was gone, GitHub ran 176 jobs of
the two repositories and 81 waited, up to 304 s; of the running ones 125 were parts of
fast checks. The jobs made from 01:00 to 01:10 waited 121 s in the median, those of the
hour before 3 s. So GitHub gives about 176 machines at once, near the 172 of
2026-12-31, and the hour before was close to it: 178 ran at 00:51. About 35 of the
jobs were of three trials sent at 00:59.

A wait of its own first job tells a check that machines are short, without asking for
any other run. From 15 s on it takes eight machines: one rebuild compiled in 1,074 s on
eight and 718 s on sixteen (`lean-machine-speeds.md`), which is 8,592 s of machines
against 11,488 s. 15 s is above the 3 s that a job waits while machines are free.

## Three machines instead of one (2027-01-02)

In the rush after 01:00 UTC four large checks were left to one machine each, because
`proof-start` had waited over 300 s: 325 s in run 53227579017 and 307 s in run
53228032249, and runs 53227489501 and 53228017755 of the same minutes. At 02:10 they
had run 50 to 61 minutes without an end. Three machines take about 30% less machine time
than eight (`lean-machine-costs.md`), though still more than one. How much sooner than one
they end was not measured.
