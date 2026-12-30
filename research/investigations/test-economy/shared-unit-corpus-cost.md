# Shared corpus cost in Linux unit part 1

## Historical Gate jobs

All six jobs ran the eleven shared readers in one process and passed. Build,
tests and group are the stage-end seconds with `exit 0` in the linked logs.
Whole-job seconds exclude queue time and come from the recorded job timestamps
in [unit-and-receipt-job-rounds-2026-12.tsv](unit-and-receipt-job-rounds-2026-12.tsv)
and the [December 16 engine sample](unit-and-receipt-job-costs.md#limits-from-other-gate-runs).

| Gate run and job | CPU | Whole job | Build | Tests | Group |
|---|---|---:|---:|---:|---:|
| [49791703972](https://github.com/Ming-Research/Whitefoot/actions/runs/49791703972/job/153400942087) | EPYC 7763 | 317 | 190.32 | 102.46 | 293.13 |
| [49835675469](https://github.com/Ming-Research/Whitefoot/actions/runs/49835675469/job/153555719198) | EPYC 7763 | 290 | 178.73 | 92.43 | 271.33 |
| [50474187160](https://github.com/Ming-Research/Whitefoot/actions/runs/50474187160/job/155741920215) | EPYC 9V74 | 331 | 192.52 | 111.52 | 304.26 |
| [50471946370](https://github.com/Ming-Research/Whitefoot/actions/runs/50471946370/job/155734918705) | EPYC 9V74 | 281 | 171.43 | 85.06 | 256.67 |
| [50474835556](https://github.com/Ming-Research/Whitefoot/actions/runs/50474835556/job/155743893372) | EPYC 9V74 | 234 | 136.07 | 78.00 | 214.42 |
| [50475441911](https://github.com/Ming-Research/Whitefoot/actions/runs/50475441911/job/155745791198) | EPYC 9V74 | 229 | 138.12 | 66.59 | 204.86 |

The 293 s cited for run 49791703972 is the `check/unit-shard` stage. The
whole job took 317 s. On the 331 s job the four earliest readers finished
after 87.629–87.661 s each. Their libtest times include sharing the same
initialization, so their durations cannot be added or treated as time spent
checking four separate readers. The relation reader took 23.421 s and the
type-property reader 5.913 s. On the 229 s job at the same checked revision,
the earliest four finished after 59.676–59.703 s, the relation reader took
5.054 s and the type-property reader 6.563 s.

## Attribution question

Which work on the unit part's critical path can be removed while running the
same eleven checks over the same corpus? Run the existing hosted `check-group`
recipe for unit part 1 with phase timestamps. Record the cold build, one corpus
initialization, and each reader's time acquiring the corpus and time outside
that acquisition. Also distinguish checking and recording each case from
judging its recorded forms again. Sums across workers describe concurrent
work, and whole-job elapsed comes from CI job timestamps.

Compare an optimization against the same source corpus, check selection,
assertions and cold gate settings. A change that saves time by discarding
evidence, produces different checked records or reader outcomes, duplicates
the initialization, or only moves work to other jobs is insufficient. Use
first-attempt job times on the slow CPU models to judge the 300 s target and
the sum of job execution times for the same whole-round scope to judge runner
occupancy. Record unmatched hosts and the variation between repetitions.

## What is inside the check and record time?

The [first phase reading](shared-unit-corpus-2026-12.tsv) on
[Xeon 6975P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/50555137121/job/155992749378)
puts 210.50 worker seconds inside the check and recording for 3,292
cases. The interval includes starting and finishing the recordings.
It ends before judging redundancy and releasing the kept forms.
The temporary workflow at `d6f966c3b` did not set Gate's
`CARGO_INCREMENTAL=0`. Its fresh target gives a phase reading but
cannot serve as the control for a Gate build change.

Run the same Linux part 1 check once on a fresh target with Gate's
incremental setting and the Makefile's local ThinLTO setting. Use the
eleven readers and the full ordered walk. Split the workers' time in
`case_records` by the innermost timed scope on each case thread. Show
the outer check, its syntax, resolution and semantic work, the recording
hooks inside it, each finish, the repeated redundancy judgment and
destruction separately. Count cases that can start nested workers and
report them separately because the calling thread can include a wait
while a child performs unmeasured work. Keep the reader measurements
separate from the case times. These timers add work. Use their shares
to choose a comparison, never as evidence of a saving.

In particular, does copying the inventory for each recorded function
cost enough to justify sharing one immutable copy within that inventory?
`state/recording.rs` keeps the callee, type, constant and contract tables
per form. Its two calls to `sources::judged` also build names that the
recording has already built. The permission recording keeps another
copy of each body and runs two judgments with independent summaries.
Compare these costs with forming relations under other sites, collecting
properties, building new states, actually judging them and checking the
source. Only immutable inputs at the same scope could be shared. Keep
the questions, both runs of every repeat check, comparisons, errors and
all per-case observations. Do not pursue a copy change on its own if
even removing the measured copies and their destruction would leave
most of the gap.

For a build alternative take account of the previous cold
[64-unit trial](unit-and-receipt-job-costs.md#unit-repeats-on-december-16)
and [level 1 trial](unit-and-receipt-job-costs.md#combined-unit-work-on-december-16).
Both lost on build plus tests in at least one order in part 2. They
do not establish a saving for part 1. Compare any new build choice
on the unchanged part 1 sources with a fresh target for each arm.
Require the same unfiltered test list, exact selections and successful
results, debug assertions and overflow checks, and a reduction in
build plus test time in both orders before a whole-job comparison.

## Which historical runs exercised today's relation comparison?

The two jobs over five minutes in the first table used the **serial**
comparison. In `0c096d2ce` (317 s), `alike_or_unbound` converted both
sides on every successful alternative. The 331 s and 234 s jobs were
[control replays](unit-and-receipt-job-costs.md#whole-round-replays-on-december-16-and-19).
Even though they checked out the same revision as the candidates,
`27b40b9c3:.github/workflows/tmp-1444-gate.yml` restored the serial loop
and repeated conversions. The [per-job rows](unit-and-receipt-job-rounds-2026-12.tsv)
identify each arm. The 290 s job on 7763 and the 281 s and 229 s jobs
on 9V74 used workers and one original conversion when needed, as merged
in `d9e2cb752`. They cover a different corpus from today's and give
little headroom at the high end. The 331 s job is evidence of cost on a
slow host but cannot establish a miss by the merged implementation.

## December 19, time inside the walk

[Run 50556412804](https://github.com/Ming-Research/Whitefoot/actions/runs/50556412804/job/155996704526)
at `f508471aa` used four logical processors on Xeon 6975P-C, Ubuntu
24.04, Rust nightly-2026-12-11. The cold build took 137.77 s and the
test stage 59.41 s, both exit 0. The group took 197.47 s and the
temporary job 221 s. All eleven selected tests passed in one process.
One initialization took 53.296 s for 3,292 cases, including 0.009 s
to enumerate them. The [reader times](shared-unit-corpus-2026-12.tsv)
outside acquisition were 5.906 s for properties, 3.856 s for relations
and at most 0.030 s each for the rest. The readers overlap.

The [case-thread scopes](shared-unit-phases-2026-12.tsv) are exclusive.
The 3,291 cases without nested worker reservations account for 212.808
worker seconds. The remaining case took 0.104 worker seconds on its
calling thread. The table below covers the former only.

| Work | Worker seconds |
|---|---:|
| Source check and driver remainder, including 12.061 lex/parse, 24.072 finalization and canonical audit, 33.336 resolution | 145.525 |
| Recording relations including forming the other sites (13.625) | 20.884 |
| Type property recording including placement and collecting formed types | 22.276 |
| Recording permissions during the check | 2.714 |
| Recording state, derivation and sources including kept inputs | 16.489 |
| Recording certificates | 0.106 |
| Permission finish including its two judgments (1.442) | 2.347 |
| Remaining finishes | 0.002 |
| Repeated redundancy judgment | 1.846 |
| Outer work and releasing forms and certificates | 0.619 |

The remainder includes work outside the timed hooks, including setting
up the analysis inputs. It is not a measurement of running with
recordings disabled. The relation row includes keeping contracts.
The state row includes 0.304 s copying contracts, 0.757 s copying
inventory tables and 0.187 s making names. Even adding all 0.599 s of
form destruction gives under two worker seconds. Keep the ownership
of recordings as it is. Sharing tables across inventories or cases
would need to distinguish their different type and function identities.

## Comparing property work and cold construction

The initialization retained 3,816,644 property records and 619,776
relation records. For each recorded property, `record_property_at`
answers the same question on the original table and two unchanged
copies, as well as a changed table. Can one original answer supply the
unchanged table and the input to the active deviation? Still apply the
deviation, compute every altered table's answer independently and keep
all records. In the property reader, can borrowed records compared by
all their fields replace cloning the collection and formatting each
record as a string for deduplication? Keep first occurrence order within
each case, including all distinct alternative answers and refusal data.

Use the existing part 1 stages with a fresh process per arm, first
unchanged, then sharing the original answer, then also borrowing and
deduplicating by value. Compare on one executable. Require a fall in
preparation for the first change and in the reader after acquisition
for the second, and a fall in the combined test stage against the
unchanged arm. Compare per-case refusals, record counts and fingerprints
before and after deduplication, plus the decisions and assertions of all
eleven readers. Time the reader separately from writing those details.
Repeat promising changes in reverse order. Drop a change if it fails to
reduce its own cost or changes an observation.

For a separate cold build screen, compare Cargo optimization for size
(`s`) with level 3, retaining the same gate assertions, overflow checks,
local ThinLTO off and incremental off. The hypothesis is that spending
less work on inlining might save construction time but also slow this
walk. Use the same combined property path for both builds and compare
the unfiltered lists with multiplicities. Reject on a longer build, a
longer build plus test stage, a test stage over 25% longer, or changed
evidence. The screen cannot attribute a difference to a particular
compiler pass. Use cold jobs without instrumentation to judge any winner.

### First order on EPYC 9V74

[Run 50557297840](https://github.com/Ming-Research/Whitefoot/actions/runs/50557297840/job/155999503699)
at `e641fba50`, four logical processors on Ubuntu 24.04, ran four
processes in this order. Each used the same group recipe. The last
column charges the same build to all processes using its executable.
The 569 s job is not a single Gate job. Times are in seconds.

| Optimization and change | Cold build | Preparation | Property reader | Relation reader | Test stage | Build + test |
|---|---:|---:|---:|---:|---:|---:|
| 3, control | 143.86 | 64.707 | 6.300 | 4.404 | 72.78 | 216.64 |
| 3, table | shared | 60.786 | 6.424 | 4.320 | 68.79 | 212.65 |
| 3, table and reader | shared | 59.837 | 2.647 | 4.320 | 64.97 | 208.83 |
| s, table and reader | 122.32 | 69.420 | 1.735 | 5.447 | 75.19 | 197.51 |

All builds and test stages exited 0. Each process initialized once,
selected and passed the same 11 of 3,826 tests, and read 3,292 cases.
The check asserted four calls of the property question per recorded
property in the control and two in each candidate, for 3,816,644 records.
The trace compares each case's name, first refusal, counts and ordered
fingerprints of all property fields before and after deduplication,
relation, state and permission group counts, and the reader's comparison,
exception and ledger results. The four inventories, traces and lists of
passes matched byte for byte within their kind. A fingerprint can miss
a collision. The actual deduplication compares entire records. The
test stage includes producing this evidence, which the reader times
exclude. To feed the same comparison loop, the control reader also
collected references into its cloned data.

Sharing the table answer shortened preparation by 3.921 s. Borrowing
and deduplicating by value shortened the reader by 3.776 s. Together
they shortened the test stage by 7.81 s. At `s` the build shortened by
21.54 s and tests grew by 10.22 s (15.7%), saving 11.32 s together.
Part 1 still selects only the same readers after the distribution
change at `565da8507`. The compiler library sources and conformance
inputs stayed the same between the two trials.

### Reverse order on Xeon 6975P-C

[Run 50558357725](https://github.com/Ming-Research/Whitefoot/actions/runs/50558357725/job/156002892728)
at `2072579d1` used four logical processors on Ubuntu 24.04 and ran the
same checks in the order below. As above, a reused level 3 executable
is charged its full cold build in the last column. The 526 s job ran
four test processes.

| Optimization and change | Cold build | Preparation | Property reader | Relation reader | Test stage | Build + test |
|---|---:|---:|---:|---:|---:|---:|
| s, table and reader | 124.27 | 61.095 | 1.577 | 4.498 | 65.79 | 190.06 |
| 3, table and reader | 140.24 | 51.635 | 1.906 | 3.523 | 55.49 | 195.73 |
| 3, table | shared | 50.785 | 5.008 | 3.640 | 57.07 | 197.31 |
| 3, control | shared | 52.255 | 5.376 | 3.461 | 58.91 | 199.15 |

All eight processes passed the same checks of initialization, question
counts, selected readers and results. Each of the three files compared
within each job also had the same SHA-256 in the two jobs. The 3,837
inventory lines include the 11 selected names. The 3,293 trace lines
include one summary.

Sharing one answer shortened preparation by 1.470 s in this order.
Changing the reader saved 3.102 s there. Together the changes cut the
test stage by 3.42 s. At `s` the build shortened by 15.97 s and the test
stage grew by 10.30 s (18.6%), saving 5.67 s together. Both changes to
the property comparison passed their individual criteria. The reader
now finishes before the relation comparison in both orders. Counting
all of its saving again as time off the job would overstate the gain.

The combination with `s` saved 19.13 s and 9.09 s against the respective
controls on build plus tests. It passes the cold build screen. It also
*lengthened* the test stage relative to the original controls by 2.41 s
and 6.88 s. Test-only and incremental runs would pay that cost without
the cold saving. Limit this build choice to the one hosted Linux part
that builds once and runs only those eleven readers. Keep the gate
profile, debug assertions, overflow checks and existing LTO setting.
The two orders used different CPUs. They do not measure repeatability
on either CPU or directly measure the size build on the slowest hosts.

Part 1 now has fourteen readers and still no other test. Level `s` for the
other hosted unit parts was measured and not taken
([the December rebalance](corpus-walk-and-unit-part-balance.md#the-level-of-the-other-unit-parts)).

## How much time must the job save?

The [34 Gate jobs](shared-unit-gates-2026-12.tsv) are the distinct
first runs of Linux unit part 1 in the engine's Whitefoot full checks
from the reading of `d9e2cb752` through that of `4fa035863`. Each
revision descends from `d9e2cb752` and has its relation reader.
Use `timed` with `source = 'full'`, `workflow = 'gate.yml'` and
`again = 0`, join `timed_jobs` on work and at, and take the job named
`unit 1 of 4 (ubuntu-24.04) of <commit>` once per run. The whole-job
column is its duration in seconds. The model, listing size, three
exit-0 stage times and two libtest times come from each job's log.
All selected and passed 11 tests. The last two columns can overlap
and include any wait to acquire the corpus. The test inventory changed
over this period, so these are operating conditions for the comparison.

| Model | Jobs | Min job | Median job | Max job |
|---|---:|---:|---:|---:|
| EPYC 7763 | 6 | 280 | 286.5 | 305 |
| EPYC 9V74 | 3 | 234 | 241 | 268 |
| EPYC 9V45 | 6 | 194 | 208 | 224 |
| Xeon 8370C | 1 | 308 | 308 | 308 |
| Xeon 8573C | 2 | 245 | 260.5 | 276 |
| Xeon 6973P-C | 2 | 201 | 204 | 207 |
| Xeon 6975P-C | 14 | 213 | 220.5 | 230 |

Two jobs went over 300 s. Both waited zero seconds for the host
toolchain after the build.

| Job | Whole | Build | Tests | Outside these two stages | Property | Relation |
|---|---:|---:|---:|---:|---:|---:|
| [Xeon 8370C](https://github.com/Ming-Research/Whitefoot/actions/runs/50500736835/job/155823429990) | 308 | 186.63 | 97.71 | 23.66 | 9.379 | 7.936 |
| [EPYC 7763](https://github.com/Ming-Research/Whitefoot/actions/runs/50494178067/job/155803326487) | 305 | 187.04 | 92.34 | 25.62 | 8.865 | 6.957 |

Estimate sensitivity by holding the time outside build and test fixed
and multiplying each stage separately by its candidate to control ratio
within one trial. The smaller saving, using the reverse order, gives
`308 - 97.71 × (1 - 55.49 / 58.91) = 302.3` s for the property changes
alone. With the size build the same estimate is
`308 - 186.63 × (1 - 124.27 / 140.24) + 97.71 × (65.79 / 58.91 - 1) = 298.2` s.
The corresponding estimates for the 305 s job are 299.6 and 294.5 s.
Using the first order gives 297.5 and 283.3 s for the 308 s job, 295.1
and 280.1 s for the 305 s job. Ratios need not transfer between CPUs.
Even in the combined case only 1.8 s remains in one estimate. Deciding
whether the job stays below the line needs uninstrumented cold jobs.

## Whole-round cost

The engine's full check of `565da8507` (work 1513, run 76, round 1)
shows how the cost is counted. All 38 jobs passed on the first attempt
and have durations. Sum each job's start-to-completion interval once,
including selection, setup, uploads and final results. Exclude queues.

| Workflow | Run | Jobs | Runner seconds |
|---|---:|---:|---:|
| Gate | 50556323521 | 14 | 2447 |
| I/O hosts | 50556323263 | 5 | 429 |
| Sanitizers | 50556323261 | 11 | 1714 |
| Proof | 50556323320 | 2 | 25 |
| Map sanitizers | 50556323294 | 4 | 154 |
| Design readiness | 50556323232 | 2 | 33 |
| Total | | 38 | 4802 |

Part 1 took 230 s on Xeon 6975P-C. The other jobs used 4,572 s and
queues accounted for 100 s separately. The map workflow ran two
sanitizer jobs, on Ubuntu 24.04 and macOS 15. Those two jobs put this
round in a separate scope from the other rounds below.

Six other first attempts ran the same set of jobs. Join the engine's
`timed` and `timed_jobs` by work and at for Whitefoot full checks,
grouped by work, asking and commit. Match the job names and platforms
after removing the revision and the path-selection reason from the
names. The Gate run identifies the round. Each round ran the following
jobs.

| Workflow | Executed scope | Jobs |
|---|---|---:|
| Gate | Four unit parts, five corpus parts, runtime and static on Ubuntu 24.04, plus selection, temporary workflow check and results | 14 |
| I/O hosts | Completion checks on Ubuntu 24.04 and Windows, plus selection, scope reason and results | 5 |
| Sanitizers | Linux ASan and TSan, each running programs and all three conformance parts, plus selection, scope reason and results | 11 |
| Proof | Selection and results | 2 |
| Map sanitizers | Selection and results | 2 |
| Design readiness | Design readiness and results | 2 |

The recorded first attempts in all seven rounds had passing results
and durations for every job in their scopes. The records contain no
retries for those rounds. Queues are summed separately, in seconds.

| Gate run | Revision | Part 1 (s) | Other jobs (s) | Runner total (s) | Queue total (s) |
|---|---|---:|---:|---:|---:|
| 50556923245 | `4fa035863` | 222 | 4733 | 4955 | 96 |
| 50520441143 | `9f5d3cb7c` | 222 | 4618 | 4840 | 82 |
| 50517332664 | `206da0f98` | 276 | 4449 | 4725 | 93 |
| 50507792139 | `a6accf207` | 224 | 4167 | 4391 | 90 |
| 50482943390 | `d9e2cb752` | 213 | 4365 | 4578 | 124 |
| 50479806240 | `5516c8839` | 234 | 4430 | 4664 | 99 |
| Median | | 223 | 4439.5 | 4694.5 | 94.5 |

The first two rounds spent the same time on part 1 and differed by
115 s overall. The first spent 147 s more on sanitizers, 40 s more on
I/O, 52 s less on the rest of Gate and 20 s less across the remaining
workflows. The spread across all six totals is 564 s. Jobs with the same
names can still have different hosts, revisions and test inventories.
These historical rows provide a baseline for a candidate merge check
with the same scope. A candidate merge check was pending when the
first-part comparisons below completed, so the whole-round cost of
the change remains undetermined.

## Decision and checks for the implementation

Use the single original answer and compare borrowed records by value.
The original answer is local to one occurrence, even when it is absent.
The active checker still supplies its own answer. The site exception
still tests the refused part and place. The array deviation still reads
the element. Each changed table still gets its own query, in entry order.
Keep the full recording and the first occurrence of each equal record
in each case in the reader. Iterating a set would lose that order.

Keep the independent judgments. In particular, the two permission
evaluations have separate summaries. In `judge_group` at `34717bfb1`
there is a separate weakness in comparing them. The fallback arm
`(first, _) => first` would mask a second error after a first success.
The runs above do not establish that this happened. A focused test of
the result pair can expose it without another corpus walk.

Limit the same-revision comparison to unit part 1. Pin the corpus and
test inventory, including the short regressions, in both arms. Restore
only the old property work and old build setting in the control workload.
Keep the short regressions on the same optimized helpers in both arms.
Compare cold, uninstrumented checks. Separately compare the full records
using the current manifest and listing. Run the short tests and static
checks in CI and the ordinary Gate on the revision for merge.

* Verify the build choice in both orders on the same property code.
  Retain `s` only if it still passes the cold screen. In the full jobs
  account for any newly exposed toolchain wait. A shorter Rust build
  can uncover part of the parallel installation.
* Require the first attempt of unit part 1 in the ordinary Gate on the
  revision for merge to take less than 300 s from job start to completion,
  including setup and reporting. Record CPU, image, cold build, toolchain
  wait, tests, group and whole-job times. If it misses, investigate the
  measured components. Keep time budgets and coverage intact.
* Use only existing records and ordinary merge checks for whole-round
  occupancy. Group by the jobs actually run across all six workflows,
  platforms and check scope, including selection and result jobs. Count
  each job once per run. Show part 1, the rest and their sum for each
  round, with medians for each comparable group. Report queues, failures,
  missing jobs and retries separately. Aim to keep the total from rising.
  Investigate any increase job by job, including host and revision
  differences. Mark the evidence insufficient where rounds cannot be
  compared. Do not start extra full rounds, even in reverse order.
* The 34-job sample contains only one Xeon 8370C. Waiting for two such
  jobs or three future merges would make the pre-merge decision depend
  on future work. Follow the
  [part balance study](corpus-walk-and-unit-part-balance.md#unit-jobs)
  and track every crossing and the distribution by model in the first
  ten ordinary Gate runs after merge. Report a
  slow model (7763, 9V74 or 8370C) as confirmed only with two independent
  candidate jobs below 300 s, no crossing and a lower median than a
  same-image control on that model. State which models lack evidence.
  Do not repeat full rounds to obtain a particular CPU.

## Does the whole-type recording need a second walk of reachable types?

At `34717bfb1`, `record_property_types` first checks that the original
table can describe every part reached from a formed type. Each of up to
six whole-type questions then enters `record_property_at` and does the
same walk. Each `all_reached` creates a pending list, a set and a result
list. Within that iteration the type inventory and the original table
are borrowed unchanged. A placement or other question from outside
the loop has no such prior check and still needs its own.

Compare the two property changes above at level 3 with and without
this repeated walk. Use one hosted unit part 1 executable and four
fresh processes in order repeat, once, once, repeat. Keep the first
check of each type and every individual question, old answer, table
query and exception. Count the raw records of the six questions. Use
the same inventory, per-case trace and outcome comparisons as above.
Require less preparation time and a shorter test stage in each order,
and matching evidence. Use the size of any gain to assess whether
level 3 alone merits a cold comparison on slow hosts. A difference on
one machine cannot establish that a whole job meets the target.

### Results on EPYC 9V74

[Run 50560424935](https://github.com/Ming-Research/Whitefoot/actions/runs/50560424935/job/156009492149)
at `2be1c295d` used four logical processors on Ubuntu 24.04. The cold
build took 142.24 s. All four processes used that executable. The 424 s
job includes all four checks. Each initialized once for 3,292 cases and
passed the same 11 of 3,826 tests. The inventory, per-case trace and
passed names matched byte for byte. Of 3,816,644 raw properties,
1,392,370 came from the six whole-type questions. The once path
avoided a repeat walk for each such record. Each question still made
two table calls. The trace has the same fingerprint limitations as in
the first property comparison.

| Order and walk | Preparation | Check worker sum | Property reader | Relation reader | Test stage |
|---|---:|---:|---:|---:|---:|
| 1, repeat | 59.996606 | 236.893253 | 2.037 | 4.899 | 65.22 |
| 1, once | 58.343246 | 230.295176 | 2.288 | 4.893 | 63.78 |
| 2, once | 60.192251 | 237.660398 | 2.264 | 4.932 | 65.44 |
| 2, repeat | 60.216579 | 237.725410 | 2.221 | 4.944 | 65.48 |

Preparation fell by 1.653 and 0.024 s, the test stage by 1.44 and
0.04 s. Both orders meet the stated screen, but the second difference
is too small to distinguish from ordinary variation. Remove the
repeated walks by sharing the private recording body between two
already guarded paths. Keep the outer check per formed type and the
ordinary guard for all other callers. This needs no persistent state,
switch or second recording algorithm.

Even applying the larger proportional stage reduction to the less
favorable level 3 estimate for the 308 s job gives
`308 - 97.71 × (1 - (55.49 / 58.91) × (63.78 / 65.22)) = 300.3` s.
This mixes observations from different hosts and is only a sensitivity
check. There is no measured basis to drop the cold build comparison.

## Cold builds with all property changes

The two jobs at `58eb9d45a` ran the ordinary unit part 1 recipe with
instrumentation removed. Each arm had a fresh Cargo target directory.
The control passed `CARGO_PROFILE_GATE_OPT_LEVEL=3` on the command
line. Both jobs used Ubuntu 24.04 image `20261129.29.1` and four
logical processors. Every arm selected 11 of 3,829 tests and passed
all 11. The toolchain wait was zero in all four arms.

| CPU and order | Optimization | Cold build (s) | Test stage (s) | Build and tests (s) | Group (s) |
|---|---|---:|---:|---:|---:|
| [Xeon 8573C, first](https://github.com/Ming-Research/Whitefoot/actions/runs/50562900043/job/156017256934) | `s` | 147.78 | 89.99 | 237.77 | 237.93 |
| Xeon 8573C, second | 3 | 173.04 | 73.39 | 246.43 | 246.52 |
| [EPYC 9V74, first](https://github.com/Ming-Research/Whitefoot/actions/runs/50562900043/job/156017257504) | 3 | 144.18 | 63.78 | 207.96 | 208.11 |
| EPYC 9V74, second | `s` | 116.60 | 77.59 | 194.19 | 194.27 |

The size build saved 25.26 and 27.58 s of compilation. Build and test
time fell by 8.66 and 13.77 s. The test stage grew by 22.6% and 21.7%,
within the 25% limit in both orders. Keep `s` for this hosted Linux
part. The table times each arm's group within a two-arm job. The
five-minute criterion applies to the entire job in a normal merge
check, including setup and uploads.

## Complete property comparison

On an EPYC 7763, the control and candidate used the same executable
at `dfc46d2d1` and optimization level 3. The control repeated the old
queries and type walks and cloned and deduplicated properties by
their formatted values. The candidate used the implementation's
property changes. Each process initialized once for 3,292 cases.
The complete inventory, the 11 selected and passing names and the
initialization log matched byte for byte. The per-case trace also
matched byte for byte. It included the first refusal and every field
of 3,816,644 raw property records and 2,694,119 distinct records, in
input and first-occurrence order respectively. The per-question
counts, uses of all three expected differences and ledger checks
agreed. Both ledger comparisons had empty unlisted and undecided sets.
The logged time includes writing and comparing the traces.
[Run 50563919652](https://github.com/Ming-Research/Whitefoot/actions/runs/50563919652/job/156020474018).

## Evidence on the three slow runner models

The ordinary Gate baseline here is the 34-job sample with the
parallel relation comparison. The trial and historical evidence
available before the candidate's merge check differs by model.

| CPU | Historical first-attempt Gate jobs | Candidate evidence |
|---|---|---|
| EPYC 7763 | Six jobs, 280 to 305 s | One two-process trace comparison at level 3, with recording overhead |
| EPYC 9V74 | Three jobs, 234 to 268 s | One uninstrumented size-build group of 194.27 s, within the two-arm job above |
| Xeon 8370C | One job, 308 s | No candidate observation |

The candidate still needs a normal merge check to verify the whole
job and count its round with the historical scopes above. The ten
ordinary Gate runs after landing provide the planned observation
window. Stability for a model requires two independent candidate
jobs under 300 s, no crossing in that window and a median below the
same-model, same-image control. The comparison jobs provide no such
pair on any of the three models.
