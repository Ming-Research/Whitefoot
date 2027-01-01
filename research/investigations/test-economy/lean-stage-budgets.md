# Lean stage budget evidence

## Historical checks

- The full [check of `cbd3bcb23dd4`](https://github.com/Ming-Research/Whitefoot/actions/runs/50476083784/job/155747862324) reached its 13,653 MiB cgroup limit during the wide build on Xeon 6975P-C. `Whitefoot.OverlapCaseProof.Judged` and `Whitefoot.FirstCaseWalk` each exited 137, and the build exited 1 after 234.09 s. The [repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/50476813376/job/155750083697) used the same restore key on EPYC 9V74, peaked at 12,325 MiB under a 13,935 MiB limit, and exited 0 after 526.69 s. The two hosts do not isolate what drove peak memory.
- Running `recompute-time-budgets.py against` on the repeat's logged stage records prints `the table has no budget for it` for `proof-build-cached-wide`, although the same log names `proof-build` as its 205 s budget row. A [regression test](https://github.com/Ming-Research/Whitefoot/actions/runs/50585173814/job/156086750397) fails on this missing historical comparison. Keep the original label for the sample even when the budget comes from another row.
- [Fast run 50485418738](https://github.com/Ming-Research/Whitefoot/actions/runs/50485418738/job/155776289435) predicted 93 of 589 modules and 179.032 of 611.508 s, so both estimates fell below a third. It used the 75 s narrow budget and took 294.44 s. The estimate already exceeded the selected row before the build started.
- The [fast check of the tree at `6bb1e2550`](https://github.com/Ming-Research/Whitefoot/actions/runs/50492071506/job/155796663969) restored the main key ending `28aa6e93` at 13:18:06 UTC and rebuilt 319 of 592 modules in 450.59 s. The [main proof push](https://github.com/Ming-Research/Whitefoot/actions/runs/50491945366/job/155796275566) restored the same key, rebuilt the same predicted set by count, and saved the exact requested key ending `e27493ea` at 13:26:40 UTC. The warmup window explains that check's fallback. `proof.yml` publishes the main Lean cache.
- The [W1433 multi-job trial](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621562) printed six successful command exits and was cancelled at the close of the wide arm. The [named fast proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50577708606/job/156063715310) completed a 1,172.73 s cold build and all subsequent stages. The multi-job request reached its overall deadline even with all six proof commands complete. See [ordinary fast checks](#the-three-clocks-in-ordinary-fast-checks) for the separate cancellation review.

## Original comparison criteria

Use timing records for discovery and command exit codes in Actions logs for budget eligibility. Group by stage, CPU model and cache/build layout. Keep fast and formal runs identifiable and retain the earlier samples as history. Replay the old and proposed classifiers against predicted scope, then compare those classifications with completed build times. Test both sides of any estimated-time boundary and cases with missing timing or source records. A cutoff that shifts ordinary narrow edits into the wide group without preserving sensitivity to their slowdowns fails the comparison.

The engine's O5102 and O5103 compare fast proof requests by the main commit they stand on. To attribute the shift, compare `9659a5b33^1`, `9659a5b33` and the combined-library layout on the same runner class with matched cache state and the same phase commands. Compare Lake's work (including any rebuild or link) with the time of the completed executables under the same inputs. Isolate only a difference that repeats and verify attribution by removing the suspected work with the checked outputs preserved. A shift that does not repeat under the matched build is evidence against attributing it to that source change alone.

## Reading the logs

The [stage readings](lean-stage-budgets.tsv) keep the printed seconds and
exit codes of the build, theorem table, case runner and syntax commands.
Prepend `proof-` to the logged build label in the table. The two ratios
are predicted rebuild / whole model, in modules and seconds. A dash means
no estimate. The timestamp is the log line for the end of the build,
which a trial can print after the command has ended. Open a job at
`https://github.com/Ming-Research/Whitefoot/actions/runs/RUN/job/JOB`.
Fast and formal are the named fast check and the full proof workflow.
The trials are selected combined-library controls from the
[rebuild investigation](lean-rebuilds.md), including several independent
restores in one job. Keep those controls separate from routine builds.
The split-library readings are historical examples and include failures.
Only an exit of zero for the individual command supplies a budget sample.
For the regular jobs, the last columns give coverage seconds and exit,
the proof job's result, restored source, number of distinct modules
reported built in the build stage, checkout and whether Lake linked
the coverage executable. Count `Built NAME (` lines, without targets
that have a colon, between the build's START and END. A failed job can
have partial counts. The trials lack this extra set of columns.
`main` denotes a push on main. Where available, `job_s` runs from
job start to completion and includes setup and the other checks.
It excludes queue time. A dash in a metadata field means unrecorded.

## Historical builds behind the reports

The 53 split-library examples deliberately include reported overruns
and failure controls. They give no estimate of the frequency of either.
Of 31 wide builds with exit 0 there are five on 7763, eleven on 9V74,
five on 9V45, eight on 6975P-C and two on 6973P-C. All exceeded
the cold allowance. Of seven narrow builds with exit 0, five exceeded
the narrow allowance. Preserve these as historical readings.

- The three W1121 builds in O5100 (50499758396, 50501035750,
  50502215482) all restored the same work key ending `w1121-`, with
  407, 546 and 546 modules predicted. They took 554.60, 596.68 and
  543.79 s. Their immediate inputs were the old fixed work cache.
  They cannot establish a delay publishing main. The 602-module
  count from 50495876266 is real, but its build exited 1, as did
  50491151611 with the 831.152 s whole-model prediction on 592 modules.
- Both W1283 jobs predicted 551/586 modules. The 902.12 s build on
  7763 in 50478158161 was a fast job with the former 900 s command
  limit and exited 124. The 823.08 s build on 8573C in 50476612915
  exited 1 with errors in `Fixtures/BindingApplicationProbes.lean`.
  Neither supplies a successful build. The latter's 53.17 s case
  command did exit 0 and remains an overrun.

## Where the two slow commands stopped

On the four-processor EPYC 7763 image in O5102 and O5103, the two
readings that reproduce both reported medians were failures. In
[50502366511](https://github.com/Ming-Research/Whitefoot/actions/runs/50502366511/job/155828313530)
on `5ecebdc46`, the build failed at `TypeProof/ScopeTypes.lean:1719`.
The theorem, run and syntax commands each invoked Lake, which tried to
build that module again and failed at the same argument. The log reports
9.2, 9.5 and 9.3 s for the module alone. In
[50504498662](https://github.com/Ming-Research/Whitefoot/actions/runs/50504498662/job/155834907871)
on `baebacd92`, each attempt spent 8.2 s on
`ConcurrencyProof/StepWalk.lean`, with argument errors at 781 and 784.
Neither job reached the theorem or syntax executable. The engine's
millisecond readings give (9908 + 8704) / 2 for syntax and
(9915 + 8788) / 2 for theorems, 9306 and 9351 whole milliseconds.

At 15:25:24 UTC on December 19 these were the only two such fast
readings from that base onward. Both are work edits beyond their
respective main bases `9659a5b33` and `0ab6371f2`. The first work
added ScopeTypes. Neither file changed in the main diff from `3cd2a79f1` to
`9659a5b33`. On the first parent's base, the same work and cache key
in [50501113163](https://github.com/Ming-Research/Whitefoot/actions/runs/50501113163/job/155824463413)
failed earlier in SelectedItems. Its 1.18 s per command is also a failed
compile. Timing successful copies of the two main trees would not
recreate either failure.

The control for discarding every stage of a failed job is
[50506143479](https://github.com/Ming-Research/Whitefoot/actions/runs/50506143479/job/155840039688).
A fixture failed, but both commands finished successfully in 3.45 s
(theorems) and 4.79 s (syntax). In the [memory failure](#historical-checks)
the theorem command even rebuilt both stopped modules and then passed
in 70.94 s. That time counts. Skipping commands after build failure
would lose results, and running a previously cached executable could
check the wrong source. The combined library also retries failed
dependencies, as [50584769970](https://github.com/Ming-Research/Whitefoot/actions/runs/50584769970/job/156085508425)
shows for OwnProofs.Common.

Correcting the path premise at 1719 in `7e36e307a` removed the failure
in [50503791733](https://github.com/Ming-Research/Whitefoot/actions/runs/50503791733/job/155832705549).
Correcting both StepWalk calls in `47c2541b2` exposed MemberOtherSteps
in [50504937575](https://github.com/Ming-Research/Whitefoot/actions/runs/50504937575/job/155836292657).
After the latter correction, `06d764de5` passed
[50505427958](https://github.com/Ming-Research/Whitefoot/actions/runs/50505427958/job/155837789574).
These checks verify the failure sites, on different CPUs. The later
7763 run 50507917681 of the second work passed both stages in 3.49 and
4.62 s. The two formal jobs on the exact parent and merge, 50499496771
and 50500736962, passed both stages on different CPUs.

The same distinction explains the two fast theorem readings at the
`a87fa6c53` boundary on 9V45. In 50585235399 Lake retried BindingReports
and TypeInterface (11 s for the latter), and in 50586672629 it retried
SecondCase (3.1 s). Each build and each theorem command exited 1.
Earlier 9V45 run 50579373377 repeated CallSteps (11 s) and 7763 run
50584790308 repeated ConstSources (28 s). These are actual costs of
failed attempts. A successful stage of the same job still counts.

The theorem readings for the latter alert are 12.417 and 3.744 s,
giving 8.081 s to whole milliseconds. For a control, take one reading
per fast run since 49700000000 with a successful proof job, a known
main base and both commands timed. Group by that base and logged
build label on four processors, image `ubuntu24 20261129.29.1`.
Use jobs completed by December 20 at 05:50:39 UTC. Times below are
engine medians in seconds, before and from each observed boundary.

| CPU and boundary | Restore | Jobs | Syntax | Theorems |
| --- | --- | ---: | ---: | ---: |
| 7763, `9659a5b33` | narrow | 8 → 15 | 4.743 → 4.927 | 3.450 → 3.446 |
| | wide | 13 → 34 | 4.717 → 4.8425 | 3.363 → 3.462 |
| | cold | 0 → 1 | — → 4.955 | — → 3.480 |
| | all | 21 → 50 | 4.719 → 4.8725 | 3.413 → 3.4615 |
| 9V45, `a87fa6c53` | narrow | 12 → 3 | 3.308 → 3.726 | 2.186 → 2.104 |
| | wide | 70 → 0 | 3.262 → — | 2.076 → — |
| | all | 82 → 3 | 3.269 → 3.726 | 2.0845 → 2.104 |

These control groups test persistence only. The shifts among successful
jobs are much smaller than either alert, with few later 9V45 jobs.
The logs trace the alert readings to compulsory rebuilds of broken
dependencies in work trees. They give no evidence of extra work in
the executables that could be removed while checking the same inputs.
Preserve the subsequent commands and their separate exit codes.

For cases, before `80de6beda`, the long loop
`inv1-pos-break-free-inner-continue-outer` accounted for 37.038 of
41.56 s on 6975P-C (50478164466), 45.074 of 50.01 s on 9V74
(50479422802) and 49.179 of 55.17 s on 8573C (50480003729).
The last two runs checked the same commit. The [same-source control](lean-headroom.md#row-preparation)
measured the saving from preparing rows without cutting iterations or
changing the 91 records. On the combined library 50586365879 on 8573C
spent 25.959 of 30.27 s in this case. The latter two builds are not
a controlled pair.

## Comparing absolute limits on the time estimate

Keep the strict one-third tests on both estimates. Compare additional
strict upper bounds on the predicted seconds, fixed at the current
smallest, middle or largest narrow budget or selected from the current
runner's narrow cell. Cache timings come from the producer, which can
be a different CPU. The numbers below use the 15 successful restores
logged as narrow in the combined-library trials and checks of #1433.
Actual time is used only to score a prediction.

| Added limit (s) | Moved to wide | Of these, within narrow budget | Still narrow and over |
| --- | ---: | ---: | ---: |
| None | 0 | 0 | 2 |
| 75 | 6 | 4 | 0 |
| 100 | 4 | 2 | 0 |
| 125 | 2 | 0 | 0 |
| Runner's cell | 6 | 4 | 0 |

The two 143 s predictions took 144.58 and 161.29 s on 7763. The four
other moves under the runner's cell are 107 s predicted and 60.80 s
actual on 9V45, 108 and 72.50 s on 6975P-C, and two predictions of
75.479 s that took 40.01 and 41.33 s on 9V74. A fixed 125 s also
separates the original 179.032 s prediction from small edits.
It can leave a prediction above a particular machine's narrow cell.
Retain the logged estimate and flag actual overruns there.

For the independent comparison, take the 22 successful builds logged
as narrow in the [routine sample](#routine-sample-on-the-combined-library).
An extra save opportunity is a fast job that succeeded and would now
qualify by build size. The number of distinct archives written and
their reuse are unknown.

| Added limit (s) | Moved to wide | Of these, within narrow budget | Still narrow and over | Extra save opportunities |
| --- | ---: | ---: | ---: | ---: |
| None | 0 | 0 | 13 | 0 |
| 75 | 17 | 4 | 0 | 12 |
| 100 | 14 | 1 | 0 | 10 |
| 125 | 14 | 1 | 0 | 10 |
| Runner's cell | 14 | 1 | 0 | 10 |

At 125 s the one move within budget is 50586949904. On 6973P-C
the prediction was 15/662 modules and 128.421 s, the build 18 modules
and 74.91 s against the unmapped maximum of 125 s. Two moves still
exceed the cold budget, 254.50 s against 235 and 205.95 s against
205 in 50586521669 and 50587201735. The same rule flags all five
overruns among seven historical split-library narrow examples.
In particular 50485418738 would still be over at 294.44 s against 205.

Use a fixed 125 s, the largest existing narrow allowance. Across the
two combined-library comparisons it moves all 15 overruns and one
within budget, against five within budget using the runner's cell.
There is no estimate in the routine sample between 100 and 125 s.
The earlier controls distinguish the two fixed choices. A higher
threshold chosen to keep the single 128.421 s prediction narrow would
fit that one host. No measurement supports that precision.

Keep the old strict thirds, the count fallback without a time estimate
and the wide classification without a source record. The added test
uses the prediction before the build, independent of later budget
changes. A 110 s prediction can still be narrow on a 75 s machine.
A slowdown there remains visible. Tables read after the run must
never change the label under which an observation was made.

The first fast check to meet the boundary,
[50592853801](https://github.com/Ming-Research/Whitefoot/actions/runs/50592853801/job/156110379471),
restored a work cache and predicted 139 of 674 modules and 146.393 of
732.456 s (4 processors, 665 of 674 previous module timings): inside both
thirds and above 125 s. Its log says `wide by estimated time over 125 s`.
The build ran as `proof-build-cached-wide`, held to the row of `proof-build`,
and exited 0 at 159.59 s against the 270 s of its CPU model's cell.

### Which slowdowns would still be reported?

Use the 15 earlier and 22 routine successful narrow builds above,
including distinct restores within one trial run. Freeze the TSV and
Linux budgets at `2e8e94994`. Select each allowance once from the
original CPU, module count and estimated time. Increase only the
observed build time by 30% or 100%. With the printed time in hundredths
`t` and allowance in seconds `b`, compare `130 * t > 10000 * b` or
`200 * t > 10000 * b` without rounding. Count a new report only if the
unscaled time fits that allowance. This isolates a build slowdown with
the same prediction. A job can already have an unrelated overrun.

Of the 37 builds, 22 were within the original narrow budget. Here is
how many of those 22 would newly exceed the selected allowance.

| Added limit | 30% slower | Twice as long |
| --- | ---: | ---: |
| None | 3 | 8 |
| 75 s | 0 | 0 |
| 100 s | 2 | 5 |
| 125 s | 3 | 7 |
| Runner's cell | 2 | 3 |

For example, 60.80 s in job 156051621535 of 50572614298 becomes
79.04 s at 30% growth. With 107 s predicted, the 125 s limit keeps
the 75 s allowance and detects the growth. The runner's cell selects
270 s. The lost doubling signal at 125 s is 50586949904, where
twice 74.91 s exceeds 125 s but fits 290 s.

Count the 15 original overruns separately. Each added limit leaves two
already over the cold allowance and brings 13 within it. Of those 13,
only 50586421016 and 50586532711 cross it at 30% growth. All 13 cross
it when doubled. For instance, a 30% increase from 182.48 s in
50586458836 still fits 290 s. A wider classification can hide growth
even when the original estimate exceeded the narrow allowance.

These are simulated crossings on selected builds. They cannot establish
that a past overrun was spurious or estimate the frequency of future
slowdowns. Repeat the comparison separately for any proposed budget
changes, keeping the original groups and identifying which crossings
change. Preserve the original times for all budget calculations.

## The three clocks in ordinary fast checks

The engine's Whitefoot fast job history through 50585264027 contains
2,365 passing and 2,525 failing proof jobs. For each reading, take the
earliest job creation and the latest job creation plus that job's queue
and running time. The longest observed span is 1,335 s in
[50518995257](https://github.com/Ming-Research/Whitefoot/actions/runs/50518995257).
The proof job queued for 3 s and ran for 1,321 s, including a
1,225.95 s wide build. The maximum queue of 718 s belongs to a
different request. These spans do not include engine dispatch time.

Jobs missing from that history matter. The GitHub Actions list of
cancelled fast dispatches since the proof job arrived in
`9cf791ea7` (2026-12-07 21:09 UTC) through 50585264027 includes nine
cancelled proof jobs. Check each job's annotations as well as its
start and completion. Seven have the old 20-minute job timeout
annotation (runs 47981114739, 47989601757, 48127918374, 49486601528,
49535850301, 49535852604 and 49535858204), even though the recorded
job spans are 25 minutes. The other cancelled dispatch in that
interval, 47937668078, skipped proof.

| Run | Proof queue (s) | Build exit 124 (s) | Proof start to cancellation (s) | Dispatch to completion of results (s) |
| --- | ---: | ---: | ---: | ---: |
| [50580381381](https://github.com/Ming-Research/Whitefoot/actions/runs/50580381381/job/156071999264) | 2 | 1262.03 | 1454 | 1464 |
| [50582552525](https://github.com/Ming-Research/Whitefoot/actions/runs/50582552525/job/156078701493) | 3 | 1262.13 | 1454 | 1465 |

Each later run stopped the build at its command deadline, started the
theorem stage, printed 150 s of progress there and was cancelled with
the **24-minute job** timeout annotation. Results succeeded. Both ran
the split library. A dash in a stage's time and exit columns means
there was no completed command in the log. A longer overall request
limit could not have completed either job.

The engine's elapsed time from request to answer (the moments of
`halted` and `done` for the corresponding call) was 1,349.140 s
for 50518995257 and 1,471.295 and 1,473.054 s for the two jobs in
the table. The last two have only the results job in the engine's
job history. The seven earlier calls took 1,516.054 to 1,537.980 s.
Those elapsed times include returning the answer, and overlap with
an overall cancellation cannot be excluded in the old jobs. The
annotations identify their job limit. W1433's trial call 60 took
1,525 s and has no ordinary fast timing row. There is no confirmed
case in this review of the 25-minute limit cutting off an ordinary
fast proof after a successful long build. Keep the three limits.

## Routine sample on the combined library

Fix the window before comparing the alternatives. In Whitefoot's engine
history use fast jobs based on `98fd0d02f` or later
(`base_time >= 1797742448000`) and full proof jobs from 50583130878.
Require build and coverage readings and job creation plus queue plus
duration at or before 1797745839000 (05:50:39 UTC on December 20).
Keep one per run. Check the corresponding command records in the
Actions logs. There are 44 fast and four formal jobs. Add the three
completed main pushes 50584494880, 50586421016 and 50586949904.

To recover the 51 jobs from the TSV, take `layout=combined`, omit
trials and runs before 50583130878 and omit the following later
controls. Runs 50586166644 and 50586196494 on 7763 ended their cold
builds before the cutoff but finished their jobs later (1,210.87 of
1,304 s and 1,196.07 of 1,294 s). Runs 50588040617, 50588081117 and
50588389910 are additional main, formal and fast checks. Keep these
five visible separately. Ordering by run number alone would mix
unfinished and completed jobs at the cutoff.

Of the 51 jobs, 35 succeeded. In 50586724693 and 50586973880 the build
succeeded and the theorem command failed. In 50587220562 the build
succeeded and the case command failed. The budget sample therefore
has 38 builds. The wide build in 50586652670 exited 1 after 489.79 s.
Its coverage command succeeded.

For each stage, filter to that command's exit 0, retaining the
original label. Deduplicate repeated logs by run, label and stage
end time. Each cell gives **count / median / maximum / formula result /
observed overruns**. The median, maximum and formula result are in seconds, using the
hundredths in the log's END lines. A dash means no eligible observation.
The formula result is descriptive for small samples. Take the latest
50 or all if fewer, use 1.1 times the maximum plus its excess over the
median, round up to 5 s and apply the 10 s floor. No class has reached
20 on this layout in this window.

| Stage | 7763 | 9V74 | 9V45 | 8573C | 6975P-C | 6973P-C | 8370C |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `proof-build` | 1/1232.78/1232.78/1360/1 | 3/910.09/955.04/1100/3 | 1/817.92/817.92/900/1 | 2/1063.265/1094.03/1235/2 | 7/798.93/819.65/925/7 | – | – |
| `proof-build-cached` | 3/111.97/254.5/425/1 | 4/96.76/205.95/340/2 | 3/164.64/165.41/185/3 | 2/152.215/220.22/315/1 | 8/168.55/182.48/215/6 | 2/42.41/74.91/115/0 | – |
| `proof-build-cached-wide` | – | 1/375.08/375.08/415/1 | – | – | 1/513.52/513.52/565/1 | – | – |
| `proof-theorems` | 4/3.58/3.69/10/0 | 8/2.805/3.18/10/0 | 4/2.19/2.37/10/0 | 4/3.035/3.14/10/0 | 14/2.39/2.52/10/0 | 2/2.51/2.61/10/0 | – |
| `proof-syntax` | 4/5.035/5.37/10/0 | 8/3.89/4.45/10/0 | 4/3.54/3.77/10/0 | 4/4.4/4.68/10/0 | 16/3.38/3.6/10/0 | 2/3.6/3.73/10/0 | – |
| `proof-runs` | 4/35.855/36.31/45/0 | 7/26.81/27.53/35/0 | 4/20.15/21.82/30/0 | 4/30.345/31.27/40/0 | 16/23.21/23.7/30/0 | 2/24.04/25.1/30/0 | – |
| `proof-coverage` | 7/4.18/4.47/10/0 | 11/1.17/3.67/10/0 | 6/0.955/3.03/10/0 | 6/2.235/3.93/10/0 | 18/0.98/3.08/10/0 | 3/1.03/1.05/10/0 | – |

The first five columns are mapped. In that order cold and wide are
judged at 235, 205, 270, 235 and 290 s, narrow at 125, 75, 75, 100 and
100 s, cases at 45 s and syntax, theorems and coverage at 10 s.
Unmapped CPUs use the largest Linux budget of the row, with a note.
All 14 cold builds and both successful wide builds exceeded their
allowance. No passing command in the four non-build groups exceeded
its budget in this sample.

For recalibration keep the build rows' main requirement in
`.github/time-budgets.txt`. Even the broader comparison above is
short. The main pushes alone give one cold 7763 (1,232.78 s), one
narrow 8573C (220.22 s) and one narrow 6973P-C (74.91 s). The next
main push 50588040617 adds one narrow 6975P-C (70.76 s). The model
now has over 650 modules compared with 233 to 253 in the December 8
controls. A single 7763 cold sample would yield 1,360 s, above even
the fast command limit. Neither that extrapolation nor a mix of wide
and cold times is sound evidence for an increase.

Retain the existing cells at this cutoff and submit the readings for
architect review. Recheck current logs by stage and model when setting
values. A changed workload keeps its old cells until enough comparable
runs arrive, as in [item 1546](time-budgets.md#two-overruns-of-repository-invariants-after-the-proof-test-changed-item-1546).
For a row with a qualifying class, recompute classes with at least 20.
An owner column (8573C or 6975P-C) still short takes the larger of the
largest recomputed class and its own formula, or that largest if empty.
Other short columns stay put. Do not seed a new row to bypass that
minimum. Wide remains its own series. After a classifier change keep
the earlier classification visible and collect the new populations
separately. A run over budget is evidence even when its job passed.

## Cache publication, coverage and actual rebuilds

The change in `proof/lakefile.lean` at `98fd0d02f` changed the shared
configuration digest prefix from `01e3f237` to `a74721c5` with the
same Lean toolchain. Both workflows include those two inputs in
the cache key. The coverage source diff changes comments and one
diagnostic. Coverage runs before the build. In all 20 cold jobs
in the sample Lake built the coverage executable during that first
command. None of the 31 restores linked it. In 50585074698 Lake
reported 567 ms for `Coverage`, 900 ms for `Coverage:c.o` and 137 ms
for `coverage:exe`.

On 6975P-C with four processors and the same Ubuntu image, the fast
job history from 49700000000 to the cutoff gives the following medians
by main base and build label. This view includes failed jobs for
attribution. The first five cold jobs gave 2.971 s. The sixth brings
the median to 2.973 s. Coverage on restores remains near its old time.

| Relative to `98fd0d02f` | Label | Jobs | Coverage (s) | Whole job range (s) |
| --- | --- | ---: | ---: | ---: |
| Before | narrow | 53 | 0.955 | 58–583 |
| Before | wide | 241 | 0.948 | 55–847 |
| From | cold | 6 | 2.973 | 856–896 |
| From | narrow | 9 | 0.967 | 55–263 |
| From | wide | 1 | 0.941 | 604 |

The formal comparisons below all passed on the first attempt.
The last column excludes queue time. Milliseconds come from the
engine readings, with the TSV giving the command log precision.
The wide row of 50588081117 was explicitly held to `proof-build`.
It contributes no cold sample.

| Run, head | CPU | Build | Predicted modules | Built | Coverage (s) | Build / budget (s) | Job (s) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 50583130878, `98fd0d02f942` | 9V45 | cold | — | 658 | 3.026 | 817.923 / 270 | 891 |
| 50585074698, `c4890ff7a443` | 6975P-C | cold | — | 659 | 2.993 | 798.927 / 290 | 873 |
| 50586458836, `db0e054b4a61` | 6975P-C | narrow | 140/662 | 142 | 0.975 | 182.479 / 100 | 264 |
| 50588081117, `5e9ceda803de` | 6975P-C | wide | 313/665 | 315 | 0.959 | 441.533 / 290 | 527 |

The two cold runs differ in CPU as well as source, so they cannot
isolate the effect of #1058. The wide run predicted 532.688/899.140 s.
The narrow formal run of #1519 restored main's `98fd0d02f` build and
predicted 217.814/945.017 s. It built 32 child fixtures. Fast run
50586537972 belongs to **W1282**, head `0af27a0c2147`. It restored
its work cache from 50585134892, predicted 139/670 modules and
143.954/656.436 s, built 141 modules including 28 child fixtures,
and took 176.319 s against 100 on the same CPU model (0.976 s
coverage, 263 s job). Both narrow readings fall below both thirds
and above 125 s. Replaying the added limit selects 290 s for both.

The cache timeline on December 20, UTC, separates an unpublished key
from a later lookup.

- Main push 50584494880 saved the `98fd0d02f` key ending `ed4902de`
  at 05:32:27.202. Fast 50586365879 had tried that key at
  05:32:09.569. Main push 50586421016 restored it at 05:33:06,
  then saved the `c4890ff7` key ending `524ba62e13` at 05:37:42.
- Fast 50586973880 restored that exact main key at 05:39:27,
  predicted 0/661 modules and built zero in 0.47 s. The work changed
  only the theorem list under `proof/`. The theorem command exited 1
  because line 518 names `Kernel.callAliasing`, absent from the model.
  The exact restore preserved the check. Push 50586949904 saved the key ending
  `2b14feff1e` at 05:41:10. Formal 50588081117 restored it.
- Our [first fast job](https://github.com/Ming-Research/Whitefoot/actions/runs/50586365879/job/156090393769)
  and [repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/50588389910/job/156096655786)
  at `9a95763f8603` both passed on 8573C. The repeat requested the old
  main key at 05:56:29 and used the exact work key. The prediction
  was 0/660 and no module built. Coverage fell from 3.792 to 1.241 s
  without relinking, build from 1,032.502 to 0.764 s and the job from
  1,122 to 102 s. This pair controls for checkout and CPU model.
- A cache listing around 05:59 showed three newer main builds,
  about 545 MB each. The listing cannot say why the older main key
  was unavailable or how many caches extra work saves would displace.
  These checks demonstrate both exact restore paths. There is no
  evidence here of a persistent failure to follow published main keys.

## Comparing a logged stage with a different table

The original stage label identifies the timings. `against` and `replay`
select the stage's own row when the comparison table has one, and the
logged budget row otherwise. For older samples that lack a recorded row,
the wide label falls back to the cold row. Replay can judge the wide event
from the earlier cold series while keeping wide durations out of the cold
budget. Run 50476813376 also ran cases over budget (47.62 s against 45),
so the job's aggregate overrun cannot establish that the wide comparison
worked. The CLI self-test checks both reported stages.

## Implementation cutoff and later controls

Use checks completed by 06:21:40 UTC on December 20 for the budget refresh.
The [supplementary stage readings](lean-stage-budget-refresh.tsv) contain
the later 6975P-C, 8573C and 7763 jobs located by the engine and the 6975P-C
main pushes that completed within that extension. Preserve the earlier
51-job cohort. For these processors add the supplementary readings to it,
keeping one per run, stage and end timestamp and only exit-0 commands.
The additional 6975P-C builds supply seven passing narrow and seven
passing wide readings, with no cold build. In particular, the 15 additional
fast narrow records in the engine are stage timings, not 15 successful
commands. The main and complete proof jobs remain identifiable in the TSV.
Keep the build budgets pending comparable main samples and treat the new
classifier as a boundary for future build windows.

For `proof-runs`, 6975P-C reaches 30 eligible observations (16 from the
original cohort and 14 from the extension). The median is 23.19 s and the
maximum 23.70 s. The rule gives 26.58 s before rounding up to 30 s. For
the 8573C owner column there are six observations, with median 30.655 s
and maximum 31.27 s. Its rule gives 35.012 s before rounding up to 40 s,
greater than the 6975P-C result. The architect independently recomputed
the two windows and approved the values of 30 s and 40 s in place of 45 s.
The 6975P-C `proof-syntax`,
`proof-theorems` and `proof-coverage` windows have 30, 28 and 43 eligible
observations and give the existing 10 s floor in all three. On 7763 the
27 coverage exits also give 10 s. Only 12 of the 20 later 7763 case
commands exited 0, for a total of 16 eligible observations. Each of the
other mapped models has fewer than 20 case observations even if every
candidate in the extension were eligible.

With 30 s and 40 s respectively, **none** of the original successful
`proof-runs` in these windows exceeds its allowance. Adding 30% would
report 25 of 30 on 6975P-C and 3 of 6 on 8573C, compared with zero under
45 s. The 8573C additions are 50585479330, 50588389910 and 50588739240.
For 6975P-C the five that still fit are 50584592857, 50585134892,
50587645979, 50587996821 and 50589171928. Doubling reports all observations
at either allowance. The two case-stage budgets have no effect on the
37-build replay. Replaying the implemented 125 s threshold on the original
37 gives the same 16 moves and the same crossings as the comparison above.

The following log controls keep the label printed at the time. Build and
job seconds use the engine's finer readings. `Built` counts distinct
colon-free Lake module names, including lines with warnings and information.
The estimates use the restored cache's timings. All were on four-vCPU
Ubuntu 24 image 20261129.29.1.

| Run | CPU and check | Restored source key suffix | Predicted / model, estimated s | Built | Logged label and build s / budget s | Job s |
| --- | --- | --- | --- | ---: | --- | ---: |
| [50588922434](https://github.com/Ming-Research/Whitefoot/actions/runs/50588922434/job/156098402080) | 7763 formal | main `694cc0f4` | 490/665, 660.947 | 492 | `proof-build-cached-wide` 851.727 / 235 | 953 |
| [50586196494](https://github.com/Ming-Research/Whitefoot/actions/runs/50586196494/job/156089908096) | 7763 fast | none | cold | 659 | `proof-build` 1,196.074 / 235 | 1,294 |
| [50589042966](https://github.com/Ming-Research/Whitefoot/actions/runs/50589042966/job/156098655348) | 6975P-C fast | W1071 `6fb85c96` | 345/667, 581.553 | 347 | `proof-build-cached-wide` 465.976 / 290 | 557 |
| [50590560344](https://github.com/Ming-Research/Whitefoot/actions/runs/50590560344/job/156103370687) | 9V74 fast | main `18c8d704` | 490/665, 526.844 | 492 | `proof-build-cached-wide` 644.611 / 205 | 741 |
| [50590460253](https://github.com/Ming-Research/Whitefoot/actions/runs/50590460253/job/156103217146) | 7763 formal | main `18c8d704` | 490/665, 526.844 | 492 | `proof-build-cached-wide` 815.125 / 235 | 921 |

All five builds exited 0 against `proof-build`. The other stages in the
last two jobs stayed within budget. O5254's 360/28 figures are import
reachability counts for the merged `TypeCells` change and W1147's edit,
respectively. The job logged 492 built modules against its chosen cache.
The two formal EPYC 7763 checks built the same number of modules from
different main caches and checked different commits. The two W1071 runs
use different source, runner and build category. Neither comparison
isolates a change's added build time.

On the same 7763 runner class, [PR1005's formal check](https://github.com/Ming-Research/Whitefoot/actions/runs/50591973673/job/156107802383)
restored main key `d632c6bd` and predicted 139/674 modules and
162.202/778.257 s. Lake built 141 modules. The old narrow build label used
125 s, and the stage exited 0 at 259.733 s in a 370 s job. The forecast
exceeds the new 125 s boundary while staying within both thirds. It
would select wide and still report an overrun against 235 s. In
50590460253 the forecast selected wide by module count and resulted in
492 built modules. The elapsed-time difference does not isolate the cost
of PR1005. The other five stages of the PR1005 check fit their budgets.

O5245 compares `proof-conformance` job records on 6973P-C around
`835619c05d14`. In [50588520507](https://github.com/Ming-Research/Whitefoot/actions/runs/50588520507/job/156097069190),
Lake predicted 627/681 modules and 834.114 s from main key `694cc0f4`.
It built 470 modules before exiting 1 at 502.314 s. The conformance
command then retried six failing dependencies and never reached the
executable. It exited 1 at 6.569 s. In [50589793463](https://github.com/Ming-Research/Whitefoot/actions/runs/50589793463/job/156101003799),
main key `18c8d704` gave a 123/666-module, 136.201 s forecast and Lake
built 125 modules in 175.080 s. It logged `proof-build-cached`, which
would select wide at 125 s. The command completed in 4.832 s without
Lake retrying dependencies. [50586480875](https://github.com/Ming-Research/Whitefoot/actions/runs/50586480875/job/156090749423)
used a W1317 cache, predicted and built two modules in 9.913 s and ran
conformance in 3.696 s. Its 9.760 s forecast stays narrow. Keep the
4.832 s successful reading, 0.037 s above the historical line. With
only one later success in the inspected engine cohort, that does not
establish a sustained regression. The 6.569 s command remains a failed
rebuild observation and contributes no conformance budget sample.

### Later 7763 conformance controls

The O5262 checks followed the fixed budget cutoff. In the three failed fast
checks the build failed in one fixture, and each Lake command after it built
that fixture again, failed on it again and never started the case runner.

All ran on EPYC 7763 with four processors and Ubuntu 24 image 20261129.29.1.
The reports of these checks keep only the end of each job log, so the whole
job logs were read from GitHub by a temporary workflow
([50612959521](https://github.com/Ming-Research/Whitefoot/actions/runs/50612959521)).
It counted the markers in the whole `proof-conformance` text of each job. The
failed timings use the precision printed in the job logs.

| Fast run | Predicted rebuild s | Build s | Conformance s | Failing module, its `Building` line in the build and in the conformance command |
| --- | ---: | ---: | ---: | --- |
| [50592734305](https://github.com/Ming-Research/Whitefoot/actions/runs/50592734305/job/156110021192) | 59.705 | 32.53 | 27.41 | `Fixtures.OwnershipCounterexamples`, 31 s and 26 s |
| [50592893448](https://github.com/Ming-Research/Whitefoot/actions/runs/50592893448/job/156110500067) | 157.990 | 233.22 | 9.89 | `Fixtures.Chapter6Testing`, 23 s and not read |
| [50593312806](https://github.com/Ming-Research/Whitefoot/actions/runs/50593312806/job/156111769120) | 8.119 | 6.21 | 6.22 | `Fixtures.RootArgumentsProbe`, 5.5 s and not read |

What the whole logs show, for each of the three jobs:

- The last line of each job says the build and the four commands after it
  exited 1 (`proof-build-cached`, `proof-theorems`, `proof-conformance`,
  `proof-runs`, `proof-syntax`).
- The build ends with one `✖ Building` line of the failing fixture, the
  fixture's name in Lake's list of failures and `error: build failed`.
- The conformance command prints more than 1,100 lines, most of them the logs
  that Lake replays for modules built earlier (`Replayed` lines with their
  warnings and notes). It then prints a `✖ Building` line of the same fixture
  with that fixture's own Lean errors, `Some required targets logged
  failures` and `error: build failed`, and exits 1. Its text has one
  `Building` line, one failure mark and none of the case runner's lines. The
  whole job log has no `conformance: the model agrees with every case it
  compares` line, which each of the four successful controls below prints once.
  The case runner did not run.
- The four commands took 27.30, 27.41, 27.02 and 27.50 s, 10.01, 9.89,
  10.01 and 9.91 s, and 6.22, 6.22, 6.21 and 6.22 s in the three jobs: the
  same time in each job, which is what the same failed compile would cost
  each time. That is a reading of the numbers, not a measured cause.
- A conformance text is 1,133 to 1,172 lines in the failed jobs and 1,205 to
  1,242 in the successful ones, so its length does not show whether cases
  ran. The marker above does.

The evidence stops at the printed lines: the logs do not say why Lake builds a
failed fixture again instead of reporting the earlier failure, and the
`Building` times of the retry in the second and third job were not read
(only the stage totals were).

On the same runner class the successful fast checks
[50593078797](https://github.com/Ming-Research/Whitefoot/actions/runs/50593078797/job/156111069011)
and [50593006945](https://github.com/Ming-Research/Whitefoot/actions/runs/50593006945/job/156110850849)
used the old narrow classification and took 5.377 and 5.396 s in
`proof-conformance` (5.38 and 5.40 s as printed). The formal checks
[50590460253](https://github.com/Ming-Research/Whitefoot/actions/runs/50590460253/job/156103217146)
and [50591973673](https://github.com/Ming-Research/Whitefoot/actions/runs/50591973673/job/156107802383)
took 5.427 and 6.043 s. All four exited 0 and printed their case verdict
summary. These later controls preserve the actual readings and show the cost
of retrying dependencies in the three failed commands.
Only commands exiting 0 qualify for the 06:21:40 UTC budget window, so
the three failed times are no sample. `proof-conformance` keeps its 10 s
budget. The comparison varies by work and rebuild scope, so it does not
isolate a change from PR1003 or PR1525.

### Merge-check overruns after the cutoff

Seven `proof.yml` jobs of six merge checks on December 20 reported a build over
its budget (O5269 to O5274). All started after the 06:21:40 UTC cutoff, so none
is in any budget window. The whole job logs were read by another run of the
temporary workflow
([50613197729](https://github.com/Ming-Research/Whitefoot/actions/runs/50613197729)).
The CPU is the engine's record; the logs ran the driver before the 125 s test,
which labelled by the two thirds only. Every job restored a cache of the same
configuration (`proof-lake-Linux-a74721c5...`); the column below gives the first
eight hex digits of the source part of its key.

| Obs | Job | CPU | Cache source | Changed since cache | Predicted / model, estimated s | Built | Build s (exit), label and budget it ran under | Under 125 s |
| --- | --- | --- | --- | ---: | --- | ---: | --- | --- |
| O5269 | [50593476736](https://github.com/Ming-Research/Whitefoot/actions/runs/50593476736/job/156112395524) | 9V45 | `5f6350cb` | 6 | 520/675, 541.796 | 483 | 479.34 (**exit 1**), wide, 270 | wide, unchanged |
| O5269 | [50594310207](https://github.com/Ming-Research/Whitefoot/actions/runs/50594310207/job/156114920753) | 7763 | `5f6350cb` | 6 | 520/675, 541.796 | 483 | 770.83 (**exit 1**), wide, 235 | wide, unchanged |
| O5270 | [50595631831](https://github.com/Ming-Research/Whitefoot/actions/runs/50595631831/job/156119023294) | 6975P-C | `5f6350cb` | 10 | 135/675, 136.012 | 137 | 161.84 (0), narrow, 100 | wide: 161.84 of 290 |
| O5271 | [50596206801](https://github.com/Ming-Research/Whitefoot/actions/runs/50596206801/job/156120829115) | 9V74 | `5f6350cb` | 28 | 137/677, 136.898 | 139 | 186.80 (0), narrow, 75 | wide: 186.80 of 205 |
| O5272 | [50596754674](https://github.com/Ming-Research/Whitefoot/actions/runs/50596754674/job/156122603873) | 8573C | `ff294477` | 26 | 149/677, 150.833 | 151 | 231.96 (0), narrow, 100 | wide: 231.96 of 235 |
| O5273 | [50597367695](https://github.com/Ming-Research/Whitefoot/actions/runs/50597367695/job/156124461751) | 6975P-C | `3433a69a` | 14 | 41/677, 128.883 | 44 | 107.73 (0), narrow, 100 | wide: 107.73 of 290 |
| O5274 | [50597929969](https://github.com/Ming-Research/Whitefoot/actions/runs/50597929969/job/156126252666) | 9V45 | `d515c7a6` | 13 | 161/678, 183.841 | 163 | 229.46 (0), narrow, 75 | wide: 229.46 of 270 |

The last column applies the strict 125 s test to the printed estimate and
holds the build to the row of `proof-build`, the 7763, 9V74, 9V45, 8573C and
6975P-C cells of which are 235, 205, 270, 235 and 290 s. It is a reading of
the logs, not a run of the changed driver on them.

- O5269 is not a build sample. Both attempts of the check stopped at the
  same module, `Whitefoot.TypeProof.Release`
  (`Whitefoot/TypeProof/Release.lean:145:4: unsolved goals`), at target 1654
  and 1686 of 2022, after 483 modules each. The first six of the ten `error:`
  lines of each job log are that error and `build failed` in turn for the
  build, `proof-theorems` and `proof-conformance`. The 7763 attempt took 1.61
  times the 9V45 attempt over the same modules. The job failed, so the overrun
  names a failed build. The checked commit, `3b724044e`, is not an ancestor of
  the main this work merged (`b67ce4cde`).
- The five others exited 0 and their jobs passed. Their estimates, 128.883 to
  183.841 s, are all above 125 s; the old rule ran each as narrow although the
  actual time was 0.84 to 1.54 times the estimate (161.84/136.012,
  186.80/136.898, 231.96/150.833, 107.73/128.883, 229.46/183.841). With
  the 125 s test each runs against its cold budget and none is over it. The
  least margin is O5272: 231.96 s against 235 s. A 1.3% slower build would
  report there.
- O5271, O5272 and O5274 are 91%, 99% and 85% of the cold allowance, O5270
  and O5273 are 56% and 37%. These are five controls of the classifier. None
  adds to a budget window or changes a table cell.
- The two O5269 attempts, O5270 and O5271 restored the same cache
  (`5f6350cb`) on four CPU models between 06:54 and 07:25 UTC. The modules
  changed since it was built were 6, 6, 10 and 28, and each job rebuilt
  the modules that depend on them. Whether a newer cache existed at 06:54 is
  not shown by these logs.

## Lean stage readings after the model grew (item 1610)

Question: after the recompute of item 1432, `proof-build-cached` and
`proof-build-cached-wide` still went over their cells in seven reports of
December 20 (O5294, O5296, O5315, O5317, O5323, O5330, O5333). Was the cell
sampled from the wrong builds (lots of two works, CPU models, cache hits), or
did the build get slower? The comparisons were fixed in the plan of the work
before the readings were read. A lot of two works is slower if its
actual/estimate exceeds that of single-work fast checks on the same CPU class
(the estimate adds the earlier times of the modules the build rebuilds, so it
holds the rebuilt modules fixed; seconds per built module do not and are listed
beside it). The environment is slower if modules whose whole import closure is
unchanged take longer than before. Memory pressure counts only where a log says
the limit was reached or a process was stopped.

### The readings

One read-only run of a temporary workflow
([50627244572](https://github.com/Ming-Research/Whitefoot/actions/runs/50627244572),
commit `d5cc89ae7`) printed one line for the build stage of each job log of
139 `proof.yml` runs (2026-12-19 12:03 to 2026-12-20 12:32 UTC) and of the
newest 420 of 998 finished `fast.yml` runs (364 jobs with a build stage,
05:29 to 12:50 UTC on December 20). It started no measurement and is removed
in the same change. [`lean-stage-readings-2026-12-20.tsv`](lean-stage-readings-2026-12-20.tsv)
holds the 503 builds (one job appeared twice and is listed once). Seconds,
exit, CPU model, logged cell, modules rebuilt, modules in the model, modules
changed since the cache, the two estimates, the classifier's text, the number
of `Built` and `Replayed` lines, and the stage's memory lines are printed in the
job log. Three columns are derived: `column` is the budget table's column of the
CPU model (`-` for the Xeon 6973P-C and the Xeon Platinum 8370C, which have
none), `class_under_125s_rule` applies the driver's present test to the printed
numbers (wide when 3 times the rebuilt modules exceeds the model, when 3 times
the estimate of the rebuild exceeds the estimate of the whole, or when the
estimate of the rebuild exceeds 125 s; commit `7d961373f` added the last and
reached main at 11:43 UTC, so a build logged `proof-build-cached` with an
estimate over 125 s counts as wide), and `counted_in` marks the readings the
rule counts for a row: exit 0, at least 650 modules, a mapped CPU model and the
newest 50 of the class.

By that class the 503 builds are 402 wide, 95 narrow and 6 from nothing; 325
ended with exit 0 (a failed build is a failing proof in the checked work, not a
sample of a build). The model grew from 267 module files at the end of
2026-12-08 to 357 (12-12), 583 (12-16), 631 (12-19) and 728 at the head of main
on December 20 (`git ls-tree`); the cells of `proof-build` were set at
`e41e8aa0b`, 234 files.

### What the seven reports were

Matched to the logs by the stage's seconds (to 0.01 s) and its cell.
"Class now" applies the 125 s test.

| Report | Run | CPU | Logged as | Class now | Seconds (exit) | Cell | Rebuilt / modules (changed) | Estimate s | Actual / estimate | Built lines | s per built |
| --- | --- | --- | --- | --- | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| O5333 | 50621914480 | 9V74 | wide | wide | 525.67 (0) | 205 | 315/690 (33) | 531.7 | 0.99 | 333 | 1.58 |
| O5330 | 50620744801 | 9V74 | wide | wide | 542.25 (0) | 205 | 315/684 (26) | 519.4 | 1.04 | 333 | 1.63 |
| O5323 | 50619794988 | 6973P-C | wide | wide | 416.16 (0) | 290 (no column) | 261/682 (29) | 437.7 | 0.95 | 287 | 1.45 |
| O5317 | 50618922448 | 7763 | narrow | wide | 344.65 (0) | 125 | 151/681 (16) | 218.7 | 1.58 | 178 | 1.94 |
| O5315 | 50617536579 | 7763 | wide | wide | 691.78 (0) | 235 | 315/680 (14) | 478.4 | 1.45 | 333 | 2.08 |
| O5296 | 50614158787 | 9V74 | wide | wide | 501.84 (**1**) | 205 | 338/678 (40) | 494.8 | 1.01 | 335 | 1.50 |
| O5294 | 50613050011 | 6975P-C | narrow | wide | 216.98 (**1**) | 100 | 170/674 (42) | 245.4 | 0.88 | 197 | 1.10 |
| O5294 | 50613551296 | 9V45 | narrow | wide | 201.05 (0) | 75 | 170/674 (42) | 245.4 | 0.82 | 206 | 0.98 |

- Five were wide builds held to the cells of `proof-build`, which were set for
  233 modules and not recomputed since. Their actual time was 0.95 to 1.04 of
  the estimate on 9V74 and 6973P-C and 1.45 on 7763: the build took what the
  estimate said, and the cell was the part that was out of date. 14 to 40
  modules that differed from the cache's source record led to 261 to 338
  modules rebuilt, because the changed modules are imported by many others.
- Three (O5317, O5294 twice) ran as narrow under the driver before the 125 s
  test, with estimates of 218.7 to 245.4 s; under today's driver they are wide.
  The narrow cells, 75 to 125 s, were never meant to hold them.
- O5296 and one report of O5294 are failed builds (exit 1, a failing proof); a
  failed build runs the independent modules to the end, and its time is listed
  because the engine reported it.

### Is a lot of two works slower

Wide builds, exit 0, at least 650 modules, with an estimate and built lines.
`engine` is the engine's `proof.yml` check of a lot (one or two works), `push`
is a push to main, `fast` is the check of a single work.

| CPU | engine: n, actual/estimate, s per built | fast: n, actual/estimate, s per built |
| --- | --- | --- |
| 9V74 | 3, 1.04, 1.58 | 23, 1.14, 1.26 |
| 9V45 | 2, 1.09, 1.10 | 25, 1.01, 0.98 |
| 6975P-C | 9, 0.92, 1.33 | 47, 1.00, 1.11 |
| 7763 | 5, 1.55, 1.71 | 22, 1.56, 1.65 |
| 8573C | 1, 1.54, 1.21 | 9, 1.28, 1.33 |
| all | 21, 1.07, 1.38 | 136, 1.08, 1.23 |

The actual/estimate of lots and of single works are equal (1.07 and 1.08 overall;
1.55 and 1.56 on 7763 and 0.92 and 1.00 on 6975P-C, the two classes with five or
more of both). The seconds per built module are higher in lots on four of five
classes (1.12 times overall), which this comparison cannot separate from which
modules a lot happens to rebuild. The criterion is not met: a lot of two works is
not slower than its estimate. The
largest difference between classes is the CPU: the median actual/estimate is
1.56 on 7763 (38 builds), 1.22 on 8573C (16), 1.14 on 9V74 (34), 0.98 on 9V45
(33) and 0.96 on 6975P-C (75), so the estimate, which comes from the cache's
build on whatever host built it, matches the faster classes.

### Why the wide cells had no data

A wide build was held to the cells of `proof-build`
(`run-check.pl --row proof-build`), which the recompute fills from builds from
nothing only. Those happen when no cache is restored. The logs hold six in 25
hours, with 665 to 667 `Built` lines: 7763 three (1196.07, 1210.87 and 1232.78
s), 8573C 1032.50, 9V45 817.92, 6975P-C 798.93, and none on 9V74. A class needs
20, so none reaches it, and the cells kept the values of 2026-12-08 (205 to 290
s). At the same time the wide builds, 402 in 25 hours, were counted by nobody.
The architect decided for the owner on 2026-12-20 that the wide build gets a row
of its own, set once from its readings, and that the cells of `proof-build`
stay until 20 builds from nothing exist; until then each rare build from
nothing is reported as 3 to 4 times over its cell.

### Per-module time: content or environment

A build from nothing of the model of 2026-12-08 (234 files) took 145 to 198 s on
the four classes timed and 220.9 s on 7763 at 225 modules; the model of
today (665 modules) takes 799 to 1233 s: 5.2 to 6.3 times the time for 2.8
times the modules, or about 0.6 to 1.0 s per module then and 1.2 to 1.9 s now.

Lake's per-module seconds (the modules are timed under 4-way parallelism),
summed over four of the six cold logs, one of each class, are 3099 s (8573C,
run 50586365879), 3532 s (7763, 50586196494), 2431 s (6975P-C, 50585074698)
and 2476 s (9V45, 50583130878) for 660 to 661 timed modules; the first three
built `a87fa6c53` and the last `23cf406cd`. The record of 2026-12-12
([`proof-build-costs-2026-12-12.tsv`](proof-build-costs-2026-12-12.tsv))
has 721.6 s for 277 modules, from the intervals Lake kept in a restored cache.

- 375 of the 661 modules of `a87fa6c53` are not in `4640f1df1` (the last push
  timed in that record); the 9V45 log has the same count. They take 65.0% to
  66.6% of the seconds on each class, 4.3 to 6.1 s a module against 2.9 to 4.3 s
  for the 285 older ones (2.6 s in the record of 2026-12-12).
- The ten slowest modules take 17.4% to 19.1% of the summed seconds (30.4% in
  the record of 2026-12-12), so the growth is in the many, not in a few. The
  top three on every CPU are `Whitefoot.FirstCaseWalk` (88 to 110 s),
  `Whitefoot.SecondCaseProof.Parses` (71 to 94 s) and
  `Whitefoot.OverlapCaseProof.Judged` (60 to 76 s); eight modules are in the top
  ten of all four logs. No proof defect shows in them beyond their size; they
  are not changed here.
- Same work on both sides: only 29 of the 290 module files of `4640f1df1` have
  the same source and the same imports' sources, recursively, at `a87fa6c53`
  (31 at `23cf406cd`), computed from `git ls-tree` and the `import` lines.
  28 of them (29 for 9V45) have a seed time in the 2026-12-12 record, which
  takes its intervals from a cache built on hosts it does not name. The modules
  that record timed in its builds were rebuilt for a change in their closure, so
  only one of the 89 modules of the push at `4640f1df1`, which ran on a 7763, is in
  the set (`Whitefoot.SyntaxProof.DeliveryGrammar`: 6.4 s then, 7.5 s on 7763
  now). On the 28 modules (42.5 s then) the sum is 54.8 s on 7763 (1.29 times),
  49.2 s on 8573C (1.16) and 37.2 s on 6975P-C (0.87), and on the 29 of 9V45
  (43.5 s then) 39.2 s (0.90).

The comparison is too small (28 modules, 42.5 s of 721.6 s) and the class of
the older seed is not recorded, so it cannot settle whether the environment got
slower, and no conclusion about the environment is drawn. What it does say is
that no uniform doubling shows on four classes; and that the growth of time per
module is explained by what was added (the 375 modules, each costing more than
the old ones) and the changes inside the old ones, which this data does not
separate.

### Memory

No log of the 503 prints that a stage reached its memory limit or that a
process was stopped. 98 builds peaked above 85% of their limit, up to 12963 of
13653 MiB (a `proof-build-cached` build of 6975P-C that passed), and 39 of those
failed with exit 1; `memory.peak` counts page cache, so neither the peaks nor the
failures show pressure. The seven reports peaked at 6121 to 11341 MiB of 13653
to 13935. No memory finding, and no rerun without the limit.

### Narrow builds that went over their cell

Under today's classifier 8 of 95 narrow builds were over their cell, and 2 of
the 52 that count (exit 0, 650 modules or more): 7763 246.86 s over 125 s
(estimate 122.2, actual/estimate 2.02) and 9V74 79.64 s over 75 s (estimate
66.2, 1.20). The six that failed are 9V74 148.83, 102.71, 98.40 and 123.62 s
over 75 s, 9V45 87.74 s over 75 s and 6975P-C 105.09 s over 100 s, with estimates
of 77.9 to 119.7 s.

- Seven of the eight (all but 7763) are on classes whose narrow cell, 75 to
  100 s, is under what the classifier admits as narrow, an estimate up to 125 s.
  Six of them are 9V74 and 9V45, which have 8 and 6 readings, too few for the
  rule that asks for 20; their cells keep their values and the overruns stay
  visible. The seventh, 6975P-C, has 22 readings and its cell is recomputed
  below.
- 7763: the estimate is 1.56 times too low on that class (above), because it is
  made from the build of the cache on whatever host built it. A limit scaled by
  the CPU model would be another classifier, and the driver does not know the
  CPU model. Not changed here, recorded as an observation.
- Cache lag is not a separate cause: the modules changed since the cache
  (4 to 42 in the eight and in the seven reports) are inside the count and the
  estimate the driver prints.

### The cells set

The wide row is new, set once by the rule over each class's counted readings;
the recompute tool run over the TSV gives the same cells and no further change.

| Column | Eligible | Counted | Median s | Max s | Rule s | Row's largest | Cell |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| epyc-7763 | 30 | 30 | 565.9 | 851.7 | 1225 | 1330 | 1225 |
| epyc-9v74 | 28 | 28 | 497.4 | 868.1 | 1330 | 1330 | 1330 |
| epyc-9v45 | 28 | 28 | 236.8 | 552.7 | 925 | 1330 | 925 |
| xeon-8573c | 13 | 13 | 289.9 | 722.5 | 1230 | 1330 | 1330 |
| xeon-6975p | 62 | 50 | 300.0 | 587.1 | 935 | 1330 | 935 |

The Xeon 6973P-C (8 readings) and the Xeon Platinum 8370C (5) have no column
and take the row's largest cell, 1330 s; their maxima, 536.0 and 789.8 s, are
under it. Of the 161 eligible wide readings, 156 were over the cell they ran
under and none is over the new cells. A wide build rebuilds a third of the
model or all of it, so each cell is 2.2 to 3.9 times its class's median (4.6
for xeon-8573c) and a 2-fold slowdown of a typical wide rebuild does not trip
it; this is the cost of one row for the whole range, and the plain rule's value
for it.

The narrow row follows the rule on the classes with 20 readings. The Xeon
6975P-C has 22 (median 27.9 s, maximum 99.8 s) and moves from 100 to 185 s;
the Xeon 8573C, an owner column with 6, takes the larger of its own 175 s and
the row's largest, 185 s; 7763 (10), 9V74 (8) and 9V45 (6) keep their cells.
The row of builds from nothing is not edited.

## Budgets that scale with the estimate (item 1616)

Question: can the budget of a restored Lean build report a build that took twice
as long as it should, on every CPU model, and not report one that did not slow?
The cells set in item 1610 were seconds, one wide cell for a rebuild of a third
to the whole model (2.2 to 3.9 times its class's median, 4.6 for xeon-8573c),
and the estimate the driver prints is 1.56 times too low on epyc-7763 (the
median actual/estimate of 38 builds, against 0.96 to 1.22 on the others;
above, "Is a lot of two works slower"). The comparison was fixed in the plan of
the work before it was run, on the readings already kept, and starts no
measurement: a way is better if it reports more of the builds made 1.5 and 2
times slower and no more of the builds as they were measured. Slowdowns are
the readings' seconds multiplied.

### The replay

The readings are the 196 of [`lean-stage-readings-2026-12-20.tsv`](lean-stage-readings-2026-12-20.tsv)
that exit 0, are of a model of at least 650 modules, a CPU model with a column,
and have an estimate of the rebuild. For each CPU model, its readings are
split twice: the first half in time sets the budget for the second half
("time"), and alternate readings set it for each other ("alternate"). The
budget is the rule of the tool, `spread_rule`, over the half's seconds, or over
the seconds normalized to an estimate plus 30 s of 100 s for a scaled row; a
scaled row's budget is its cell times the build's estimate plus 30 s over 100.
[`lean-budget-by-estimate.py`](lean-budget-by-estimate.py) `--replay` prints the table.

| split | way | readings | as measured | 1.5 times slower | 2 times slower |
| --- | --- | ---: | ---: | ---: | ---: |
| time | seconds rows | 99 | 1% | 10% | 36% |
| time | 4 wide sizes | 99 | 12% | 61% | 76% |
| time | shared scaled row | 99 | 0% | 25% | 80% |
| time | two scaled rows | 99 | 2% | 37% | 87% |
| alternate | seconds rows | 97 | 3% | 8% | 32% |
| alternate | 4 wide sizes | 97 | 3% | 35% | 68% |
| alternate | shared scaled row | 97 | 0% | 9% | 65% |
| alternate | two scaled rows | 97 | 3% | 19% | 75% |

(The cells are rounded up to 5 s as the tool does, so these shares differ by a
point or two from the unrounded rule.) Shares are of the readings a way
reports; the first column is the false reports. `seconds rows` is the table of
2026-12-20, `4 wide sizes` seconds rows by the size of the estimate, `shared
scaled row` one scaled row for narrow and wide builds, `two scaled rows` a
scaled row each.

- A scaled row reports 65% to 80% of the builds made twice as slow, against 32%
  to 36% of the seconds rows; four rows by size report 68% to 76%, and 12% of the
  builds as they were measured when the model had grown since the cells were set
  ("time"), because the cells are seconds.
- One scaled row reports none of the builds as measured in either split, and
  two scaled rows 2% to 3%: the narrow row has 3 to 13 readings per CPU model.
  The two rows report 75% to 87% of the builds made twice as slow.
- Built into the shipped table, the shared row's cells (the tool's output over
  the same samples) are within 245, 170, 145, 245 and 170 s for epyc-7763,
  epyc-9v74, epyc-9v45, xeon-8573c and xeon-6975p, and none of the 196 builds is
  over its budget, where 158 were over the budget their logs record. The two
  builds of the narrow class that had overrun their cells and exited 0, epyc-7763
  at 246.86 s (estimate 122.2 s) and epyc-9v74 at 79.64 s (66.2 s), are within
  373 and 164 s.
- The offset of 30 s: `--offset` replays the shared row with the estimate plus
  0, 15, 30, 60 and 90 s. Twice as slow is reported in 81%, 84%, 80%, 73% and
  66% of the builds by time and 62%, 59%, 65%, 69% and 63% by alternate
  readings; the builds as measured are reported in 1%, 1%, 0%, 0% and 0%. The
  data does not choose among 15 to 60 s by sensitivity; 30 s is the smallest
  offset that reports none as measured in both splits.

### What is given up

The estimate is the sum of the times of the modules in the build that made the
kept directory, so it follows the modules as they are. A change that slows
modules is reported by the check before the merge of the work that makes it,
which restores main's directory, and no longer once main has built it. A
change that slows modules a little at a time is not reported at all by this
row. Until item 1622 the builds from nothing, row `proof-build`, were what
showed the model's total, with the cells of 2026-12-08 until 20 of them existed
per class (six existed); item 1622 gave them an estimate too, so they no longer
show it (below, "Budgets for builds from nothing (item 1622)"). The seconds rows
reported the slowdown for as long as the cells stayed, and also every growth of
the model and every rebuild larger than the cell expected, which 5 of the 7
reports of item 1610 were.

### A build with no estimate

A restored directory with no source record or no usable timings has no estimate:
the driver runs it as `proof-build-unestimated`, class wide, with a row of
seconds that starts at the cells of `proof-build`. None of the 497 restored builds among the 503 readings was
one (every classifier text names an estimate), so the row has no readings; it
is not recomputed until 20 exist per class. Such a build was labelled wide
before this change and held to the wide row.

### The test of the driver on macOS

`.github/test-proof-check.sh` failed three timing cases on macOS before this
work (absolute-equal, absolute-chain-over, absolute-parallel-over; item 1616
observation O5375), and on the parent commit of item 1610. Cause, seen by
running the script on macOS and the shell there: `time_pairs 125 M{01..16}`
expands to `M1 ... M16` under macOS's bash 3.2, which does not zero-pad a brace
sequence, so the fixture gave modules `M10` to `M16` the 125 s timings and left
`M01` to `M09` at 1 s, and the log of absolute-equal read "estimated rebuild
125.000 s of 252.000 s" (the 125 s of M01 and seven of 125 s over a total of 1008
s of work, over 4 processors), not 500 s. Linux has bash 4, which pads. The
fixture now builds its names with `printf %02d` and fails on a name that is no
module of the tree, so a stem written the wrong way is named and does not
become a fixture of other modules. The whole script passes on macOS (19 s).

## Budgets for builds from nothing (item 1622)

Question: can the budget of a build from nothing grow with the model, and what
slowdown does it report once it does? The row `proof-build` held its cells of
seconds from 2026-12-08 (205 to 290 s), and the six builds from nothing of the
25 hours before took 799 to 1233 s, 3 to 4 times their cells ("Why the wide
cells had no data"). The cells wait for 20 builds of a class, and a build from
nothing happens about once a day. The comparison was set before the numbers
were read: a way is better if its budget follows the growth of the model and
reports no build as it was measured; what it can report is listed beside it.

### The growth

`git ls-tree -r -l COMMIT proof/` counts the module files (`.lean`, 4th field
bytes). `e41e8aa0b`, where the cells were set: 234 files, 4,626,943 bytes.
`a87fa6c5323a`, the model of the six builds: 661 files, 15,389,528 bytes. That
is 2.82 times the modules and 3.33 times the bytes. The builds from nothing took
145.2 to 147.0 s (6975P-C), 150.1 s (9V45), 165.0 and 197.9 s (8573C) at
`e41e8aa0b`, and 798.93 s, 817.92 s and 1032.50 s on the same three at
`a87fa6c53` and `23cf406cd`: 5.2 to 6.3 times; 7763 took 220.9 s at 225
modules (4,266,956 bytes at `7d2b357c2`) and 1196.07 to 1232.78 s now, 5.4 to
5.6 times. The time grew about 1.9 times faster than the module count and 1.6
times faster than the bytes (5.45 over 2.82 and over 3.33, on 6975P-C and 9V45),
because the 375 modules added take 4.3 to 6.1 s each against 2.9 to 4.3 s for
the 285 older ones ("Per-module time").

### The ways

| way | follows the growth | what it reports |
| --- | --- | --- |
| cells of seconds (as of 2026-12-08) | no | every build from nothing, 3 to 4 times over |
| cells of seconds raised once from the six readings | not for long | the 6 readings are 3 on 7763, 1 each on 8573C, 6975P-C and 9V45 and none on 9V74, and the model grows 2.8 times in 12 days |
| a budget in modules or in bytes | in part | content made heavier, as slowness: the builds of 2026-12-20 over the budget by 1.9 times (modules) or 1.6 times (bytes) if it fitted the builds of 2026-12-08 |
| the module times main's last passing build kept, as the estimate of the whole model, in the scaled row of the restored build | yes | what makes a build from nothing slower than main's own last build of the same modules: the machine, the toolchain or the parallelism; a slowdown main has already built is in the estimate |
| the same, with the times frozen when the cells were set and only new modules taken from the latest record | yes | the 285 older modules took 12% to 65% longer per module in 12 days (2.6 s to 2.9 to 4.3 s), content and environment not told apart, so all of it is reported as slowness, and the freezing is a step at each recompute |

The fourth way was taken. The growth of the modules' own seconds is what the
estimate follows, which the first three cannot do. The fifth reports the growth
of old modules as slowness without a way to tell it from a heavier proof, as the
estimate of the restored build would report a slowdown it has not yet built; it
is not taken for that reason and because it adds a step to each recompute.

### What a build from nothing is against the restored builds

The six builds give their module seconds only in Lake's logs ("Per-module time":
3099 s on 8573C, run 50586365879; 3532 s on 7763, run 50586196494; 2431 s on
6975P-C, run 50585074698; 2476 s on 9V45, run 50583130878). The estimate the
driver prints is the larger of the work over the processors and the longest
chain, and the work of a build from nothing is the sum of its modules' seconds,
over 4 processors (four on the hosted runners of the readings: lines 125, 402
and 573 above); the longest chain is not known from the logs and is left out, so
the numbers below are an approximation, not what the driver will print. With the
budget of the scaled row, a build's seconds over (estimate plus 30 s) times 100
are its seconds of the reference:

| class | build, s | module seconds / 4, s | seconds of the reference | cell | restored builds that rebuilt over half: median, largest |
| --- | ---: | ---: | ---: | ---: | --- |
| epyc-7763 | 1196.07 (1210.87 and 1232.78 on other runs, the same sum) | 883.0 | 131.0 (132.6, 135.0) | 245 | 140.1, 180.3 (12 builds) |
| xeon-8573c | 1032.50 | 774.8 | 128.3 | 245 | 100.1, 104.4 (3 builds) |
| xeon-6975p | 798.93 | 607.8 | 125.3 | 170 | 90.2, 108.2 (19 builds) |
| epyc-9v45 | 817.92 | 619.0 | 126.0 | 145 | 87.9, 95.3 (3 builds) |
| epyc-9v74 | none | | | 170 | 108.5, 126.0 (9 builds) |

(The restored builds are the readings of [`lean-stage-readings-2026-12-20.tsv`](lean-stage-readings-2026-12-20.tsv)
that exit 0, are of a model of at least 650 modules, a class with a column and
an estimate, and rebuilt more than half the modules, normalized as above.) The
builds from nothing are 28% to 43% above those medians on three classes and 6%
below on 7763; every one is under the cell its class has. The cell of 9V45 has
15% over its build, the smallest margin of the five.

The estimate also depends on the host that made it: for the one model of 661
modules at `c4890ff7a`, the whole-model estimate was 705.4 s, 749.1 s and
944.5 s (twice) in four readings of different classes, 34% from least to
greatest. The cells of the restored build, 245, 170, 145, 245 and 170 s, are
set from 196 such readings and hold that spread; the six builds from nothing
have no estimate of their own to set cells from.

### What was taken

The architect answered for the owner that the row `proof-build` takes the cells of `proof-build-cached`
(245, 170, 145, 245 and 170 s, epyc-7763, epyc-9v74, epyc-9v45, xeon-8573c,
xeon-6975p) as a scaled row of the same offset and reference, and keeps them
until 20 builds from nothing of a class exist; the rule over the six
approximate readings would give about 155, 155, 140, 155 and 155 s. It departs
from the rule that a new row is set from the runs it has because those six runs
have no estimate to set a scaled cell by; the readings above are the check that
no build from nothing is over its cell. The cells of the five classes are the
table's, and 9V74 has no reading of a build from nothing at all.

Main's passing build writes `proof/whitefoot-times`, one line of milliseconds and
module file for every module with an interval between Lake's setup and trace
files (the interval the restored build's estimate uses), and `proof.yml` keeps it
in an entry of its own, `proof-times-OS-HASH`, a few tens of kilobytes, which
stays after the Lake directory (hundreds of megabytes) has been replaced. A build
that restored no Lake directory takes the newest such entry, estimates the whole
model from it as every module to build, and runs as `proof-build`; without an
entry or with no module in it with a time it runs as `proof-build-unestimated`,
class cold, whose cells of seconds stay as they were.

### What is given up

The estimate is the times of the modules in main's last passing build, so a
slowdown that main has built is in the estimate of the build from nothing that
follows, and it is not reported. What a build from nothing reports against the
timings of main's last build is a machine, a toolchain or a degree of parallelism
that got slower than when main last built these modules. A slowdown a change
makes to modules, a little at a time, is reported by no row: the restored build's
estimate took it in at the next build of main, and the build from nothing's does
too. The accumulated slowing the item asked to report cannot be told from heavier
proofs in these numbers, and any estimate from per-module times has that limit.
The seconds of a build from nothing are still in every log, and their ratio to
the estimate printed with them is the quantity to read when its cell is
recomputed.

### What the runs can and cannot show before the merge

`proof.yml` and `fast.yml` run from main's files in the engine's checks, so the
new restore and save steps do not run in the check of this work. The driver and
its table run in `test-proof-check.sh` and `recompute-time-budgets.py
--self-test`. The cache steps are written as the Lake directory's are, and a
temporary workflow, since removed, ran them on a trial branch
([run 50703685407](https://github.com/Ming-Research/Whitefoot/actions/runs/50703685407)):
one job saved `proof/whitefoot-times` under the key proof.yml uses
(`proof-times-Linux-` and the hash of the sources), a second restored it by that
exact key (`cache-hit=true`, the saved content) and then, with a key no entry has
and the prefix `proof-times-Linux-` as the restore key, by the prefix
(`cache-hit=false`, the same key matched, the same content). The caches of a
trial branch are not visible to main, so the run left nothing in main's. What
only main can show is the first push to main after the merge, which should save a
`proof-times-` entry (`gh cache list`), and the first build from nothing after it,
whose log should have `estimated rebuild Y s of Y s ... every module to build`
and a normalized time under its class's cell.

## Parts of a build from nothing

A build that is divided over eight machines gives each part an estimate, and
the part's limit was its budget plus 300 s. The parts of a build from nothing
do not fit that on the two fastest classes, whose cells are the smallest. Work
2173 changes `proof/lakefile.lean`, which is in the name of every kept build, so
its checks start from nothing.

| Run | Commit | Estimate of a part | Parts that ended by themselves | Parts that were stopped |
| --- | --- | --- | --- | --- |
| [53057069513](https://github.com/Ming-Research/Whitefoot/actions/runs/53057069513) | 1059c47349 | 1137 s | six, 2063 to 2192 s | 9V45 at 1995 s, and one at 2287 s |
| [53063495713](https://github.com/Ming-Research/Whitefoot/actions/runs/53063495713) | 2e73d966bc | 1043 to 1055 s | five, 2130 to 2186 s | 9V45 at 1858 s, two 9V74 at 2126 and 2127 s |

In the second run no fixture of the change was built, since a module they all
import did not compile. So the time is that of the model as a whole. Why a part
takes about twice its estimate was not measured.

An undivided build from nothing without an estimate already has at least
2400 s. A part that restored nothing now has at least 3600 s, which is 1.6 times
the longest of these parts, and the job's own deadline still ends it. The limit
of a part that starts from a kept build, and every budget, are as they were, so
a slow part is still reported as over its budget. `test-proof-check.sh` checks
both limits and that both parts keep the same budget.
