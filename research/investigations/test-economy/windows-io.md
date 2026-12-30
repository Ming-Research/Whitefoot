# Windows I/O checks on hosted runners

## Questions and rejection criteria, December 12, 2026

Can the Windows job finish sooner with the same evidence, and how much
of that time comes from building Rust and from scheduling the checks?
The reference is `completion-windows` in `.github/workflows/io-hosts.yml`
at `7e1f4044c`, including the [reduced host diagnostic](time-budgets.md#windows-host-inventory-overrun-2026-12-11).

The [earlier pilot](https://github.com/Ming-Research/Whitefoot/actions/runs/48962443235/job/150594519631)
took 232.06 s to build with Cargo's default on four logical processors
and 285.42 s with two workers on the same Xeon 8573C. It left out the
programs and links. In [the combined comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48964751084/job/150601870595)
the sums of timed stages were 439.94 and 331.99 s. Both the worker
limit and local ThinLTO changed, and only the first build downloaded
dependencies. The 264.45 s for the longer of two jobs in the
[analysis](https://github.com/Ming-Research/Whitefoot/blob/603a7b06f2632cf7ff046a0e831ab552b3b4767a/research/investigations/test-economy/merge-jobs.md#windows-on-december-12)
is a projection before job overhead.

### Build settings

On a hosted Windows machine, fetch the locked dependencies once, then
build offline into empty targets with these settings in sequence.

1. Two Cargo workers, ordinary gate profile.
2. Cargo default, ordinary gate profile.
3. Cargo default, Rust local ThinLTO off.

Run the reverse order on another machine. Keep incremental compilation
off, retain optimization, debug assertions and overflow checks, use the
same two test threads, and give each arm its own driver output and link
cache. Run the original program filters and all three Whitefoot link
modes after each build. Compare sorted test names and outcomes, imports,
executions and the cache check. Discard a comparison with missing or
different evidence or without a worker contrast. Compare adjacent
settings on the same machine. Require a shorter build and shorter sum
of build, programs and links in both orders to credit a setting. Resolve
mixed results with another pair before selecting it. These trials
exclude setup and the native checks and do not estimate full job time.

### Scheduling

Compare the original job, a serial job with the selected build settings,
and the same settings with native checks running alongside program
construction on one machine. Include a pair of separate native and
program jobs with their own preparation. Keep the native controls and
the same program and link evidence. Check stage statuses, deadlines
and budget records, including any contention in the native build.
Reject a schedule that drops evidence, masks failure or depends on
relaxing a budget.

Record revision, runner image, CPU, queue delay, stage times, elapsed
time to all results and sum of occupied runner seconds, including setup,
checkout and result handling. Count overlapping time once for elapsed
time and once per occupied runner for usage. Compare like CPUs and
images and repeat comparisons before attributing a difference to
scheduling. Require a reduction against serial execution and report
whether the complete job reaches five minutes. Use two machines only
if they reduce both elapsed time and runner usage against the best
single-machine alternative, including the second machine's overhead.

### Same-machine scheduling trial

Screen the combination from the earlier pilot (default workers and
local ThinLTO off) while the build comparisons establish whether to
keep those settings. If the settings change, repeat the scheduling
comparison with the selected settings. Fetch the crates once and use
an empty target, native output directory and driver directory per arm.
Run serial then parallel on one machine and parallel then serial on
another. Start the native images and Rust construction together. Each
chain retains the order of its stages. Time both chains under the same
outer lock in each arm and compare the outer elapsed seconds, excluding
shared setup. Keep the original stage budgets, with the sum of the
enclosed limits as a provisional ceiling for the trial as a whole.
Require both orders to improve and compare case lists and stage exits.
If contention puts a stage over budget, check its serial time and try
starting the parallel section after image construction before selecting
the schedule. This trial cannot determine the cost of a second runner.

### Complete job comparison

Give each layout a separate result job with the ordinary sparse
checkout, JUnit conversion and artifact upload. Use the job timestamps
from the Actions API for these intervals, in seconds.

* Queue delay for each job runs from creation to start.
* Elapsed time starts at creation of the first Windows job and ends at
  completion of that layout's result job. Also report the interval
  from the first Windows start, and the Windows finish time separately.
* Sum the intervals from start to completion for each Windows job and
  its result job. Include post-checkout work. Keep the queues apart
  from runner use.

Run the original serial job and three alternatives with the pilot
settings on fresh checkouts. Keep a serial control, overlap the checks
on one runner and divide the same checks between two runners. The last
layout does setup and budget reporting twice and joins the results
once. Keep dependency downloads in the job. The common scope decision
and independent Linux I/O checks are outside this comparison. Use the
stage labels, test names and outcomes, control diagnostics and driver
outputs to check that the layouts did the same work. As in the paired
trial, recheck any layout whose build settings or schedule change.

### Failure controls

Use the same Windows wrapper, stage launcher and join as the complete
parallel job with small commands. Break the native side with a failed
pipeline, the program side with exit 17, then both. Check both statuses
and the return to the caller. Omit the two child rows from a temporary
table and require both entries in the combined record and a failing
branch verdict, with both commands still successful. Reject a join
that loses a status, loses a record or changes a command's exit on a
table error. Compare with a join that returns only the program status
and one that copies only the native record.

The [Windows controls](https://github.com/Ming-Research/Whitefoot/actions/runs/48970299827/job/150619342714)
at `5450a64cd` exercised the launcher and join from `56423ffcf` on
image `20261207.335.1`. The last-status variant returned 0 for the pair
(1, 0). The one-record variant retained only the missing image row.
The proposed join reported both statuses in each case.

| Native | Programs | Returned | Budget verdict |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 0 | 1 | 0 |
| 0 | 17 | 17 | 0 |
| 1 | 17 | 1 | 0 |
| 0 | 0 | 0 | 1 with both rows missing |

In the last case the verdict listed both `windows-test-images` and
`windows-corpus`. The successful commands also checked their own
timeouts and the program test thread count. This tests the propagation
of the settings, not the stopping of a process at its deadline.

## Timing evidence, December 12, 2026

The program comparison uses the seconds on each wrapper's `END` line.
The schedule comparison uses the outer `windows-checks` line for elapsed
time. The individual stages overlap in the parallel arm. The workflow
at each cited revision supplies the shell commands and their order.

### Variation in program time

In [the parallel-first job](https://github.com/Ming-Research/Whitefoot/actions/runs/48969706625/job/150617481263)
at `6e254f474` on an EPYC 9V74, the **serial** program step took
65.38 s against 65 s. Cargo reported 2.01 s and libtest reported
63.24 s. All 33 cases passed. The branch verdict listed the overrun.
The trial printed the captured output after each arm and there are no
per-test times in that log. By the wrapper's 30 s message six tests
had reported success. Two had still to report at 60 s. This does not
identify a cause or a slowest test.

On the same runner the parallel program step took 36.53 s, but its
build took 158.40 s against 134.23 s in serial. The build, cases and
links together took 211.17 s in parallel and 214.96 s in serial.
The complete serial arm of [the fresh job comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48969999133/job/150618398826)
on an EPYC 7763 ran the same program selection in 45.66 s. Keep the
65 s limit and include the slow observation in the comparison.

### Build settings on the same machine

[The builds](https://github.com/Ming-Research/Whitefoot/actions/runs/48969283869)
at `82aa83720` ran in table order on each machine. Both reported four
logical processors and image `20261207.335.1`. The 33 distinct passing
names matched the original selection in job 150618398659 in every arm.
All three Whitefoot link, execution and import checks passed, including
the check for a populated cache.

| EPYC | Job | Cargo workers | Rust local ThinLTO | Build | Cases | Links | Sum |
|---|---|---|---|---:|---:|---:|---:|
| 7763 | 150616146750 | 2 | default | 330.04 | 45.44 | 21.55 | 397.03 |
| 7763 | 150616146750 | default | default | 296.85 | 49.17 | 24.02 | 370.04 |
| 7763 | 150616146750 | default | off | 185.45 | 46.84 | 22.27 | 254.56 |
| 9V74 | 150616146459 | default | off | 148.84 | 34.51 | 15.25 | 198.60 |
| 9V74 | 150616146459 | default | default | 179.59 | 34.53 | 15.27 | 229.39 |
| 9V74 | 150616146459 | 2 | default | 239.21 | 36.45 | 15.20 | 290.86 |

Removing the worker cap saved 26.99 and 61.47 s over the three steps.
With default workers, disabling local ThinLTO saved another 115.48 and
30.79 s. Both met the build and sum criteria in both orders. Use both
settings for the Windows I/O job only. The spread leaves the size of
each saving uncertain. These pairs do not test changing the Rust test
thread count or the generated programs' link modes.

### Starting both builds together

[The scheduling trial](https://github.com/Ming-Research/Whitefoot/actions/runs/48969706625)
at `6e254f474` used the same image and processor count. Native is the
sum of its eleven stages including images. Elapsed includes the join.

| EPYC | Job | Order | Images | Native | Rust build | Cases | Links | Elapsed |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 7763 | 150617481102 | serial | 12.29 | 64.91 | 199.85 | 58.95 | 20.97 | 345.62 |
| 7763 | 150617481102 | parallel | 16.85 | 73.72 | 183.41 | 45.16 | 21.71 | 250.61 |
| 9V74 | 150617481263 | parallel | 9.99 | 66.14 | 158.40 | 36.53 | 16.24 | 211.41 |
| 9V74 | 150617481263 | serial | 9.10 | 60.71 | 134.23 | 65.38 | 15.35 | 276.39 |

Parallel elapsed time was 95.01 and 64.98 s shorter. The timed builds
and cases also varied between arms, so those differences include more
than the overlap. Both arms on each runner passed the same 33 cases and
three driver links. The wrapper reported all child stages successful,
including the three expected failures of bounded connect and the
initialization failure with exit 86. In the parallel arm on the 7763,
image construction exceeded its 15 s budget. The log shows Rust
construction started before the images finished. Competition for CPU
is a guess. Avoid that overlap and keep the 15 s limit.

### Native construction and later start, criteria

Before starting Rust, can native construction itself use the available
processors? Compare the same Make target on two workers and on the
reported logical processor count, with fresh output directories on the
same host, reversing order on a second host. Require identical image
names, successful import checks, a shorter construction in each order
and no overrun to change the count. Use the selected image build once
before starting the two chains. Recheck that layout with all programs,
links and native probes on fresh machines, counting preparation and
result handling as above. Reject it if the complete comparison loses
the gain against serial, requires a budget increase or loses evidence.

[Native construction](https://github.com/Ming-Research/Whitefoot/actions/runs/48971080781)
at `70de58100` used two EPYC 7763 runners with four logical processors
on image `20261207.335.1`. Each comparison produced the same ten image
names and passed the import checks in both arms.

| Job | Make workers in order | Build s in order | Imports s in order |
|---|---|---|---|
| 150621822006 | 2, 4 | 12.15, 9.33 | 1.73, 1.58 |
| 150621822171 | 4, 2 | 9.87, 12.01 | 1.72, 1.83 |

Using the processor count saved 2.82 and 2.14 s in these pairs and
kept construction under 15 s. Compare serial, one machine with a
parallel start after the images, and separate machines with that Make
setting and the selected Cargo settings. Take two fresh samples of the
later start. Keep downloads in the timed Windows jobs. The temporary
outer limit now excludes image construction, which keeps its own
budget and step timeout.

### Complete jobs with two Make workers

At `56423ffcf`, [run A](https://github.com/Ming-Research/Whitefoot/actions/runs/48969999133)
and [run B](https://github.com/Ming-Research/Whitefoot/actions/runs/48970509823)
used image `20261207.335.1` and four logical processors. Reference
keeps the two Cargo workers and the ordinary gate profile. The other
jobs use the selected Rust settings. Parallel starts both builds
together. Native and programs are the two jobs of the split.

Each row gives a job ID for the log of the individual stages, in
seconds. Setup sums the installation, Clang identity and diagnostic
stages. Probes sums the import check and the remaining native checks
after construction. Group is the outer wrapper including both builds
and both sets of checks where they overlap.

| Run | Job | Layout | CPU | Setup | Images | Probes | Rust build | Cases | Links | Group |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| A | 150618398659 | reference | 9V74 | 15.66 | 11.26 | 52.17 | 309.72 | 44.85 | 27.35 | |
| A | 150618398826 | serial | 7763 | 17.38 | 12.30 | 53.84 | 188.01 | 45.66 | 22.81 | |
| A | 150618398843 | parallel | 9V45 | 10.63 | 7.76 | 55.09 | 119.05 | 29.55 | 12.30 | 161.14 |
| A | 150618398848 | native | 7763 | 14.74 | 11.58 | 52.95 | | | | |
| A | 150618398880 | programs | 8573C | 13.03 | | | 148.44 | 35.16 | 15.85 | |
| B | 150620000096 | reference | 7763 | 14.00 | 12.15 | 52.36 | 318.20 | 69.48 | 21.09 | |
| B | 150619999819 | serial | 7763 | 15.09 | 11.85 | 52.54 | 181.67 | 43.62 | 20.57 | |
| B | 150620000035 | parallel | 9V74 | 15.55 | 9.91 | 55.79 | 150.47 | 37.24 | 17.21 | 205.27 |
| B | 150620000067 | native | 7763 | 16.68 | 11.73 | 52.46 | | | | |
| B | 150620000045 | programs | 9V74 | 13.05 | | | 148.42 | 35.54 | 15.82 | |

All layouts passed the same 33 distinct cases, the three links,
imports and executions, and the native checks including the three
connect controls (each exited 1) and the bridge control (86).
The only overrun in these complete jobs was the reference program
step in B, at 69.48 s. It ran the original commands in serial.
Libtest reported 69.11 s. The first case result, the file replacement
listing, appeared 18.47 s after the step started. Two threads ran
the cases and their individual durations are unknown. The corresponding
step in A took 44.85 s. Variation is present even without a change
to scheduling. Neither observation explains the overrun.

The following times include checkout and post-job work. Queues and
runner durations list the Windows job or jobs first (native then
programs for a split), then the result job. Windows is elapsed from
the first start through the last Windows completion. From start and
from creation end when the uploaded result is ready. Usage sums the
runner durations. The Actions API timestamps have second precision.

| Run | Layout | Result job | Queues | Runner durations | Windows | From start | From creation | Usage |
|---|---|---|---|---|---:|---:|---:|---:|
| A | reference | 150620691474 | 2, 3 | 485, 5 | 485 | 493 | 495 | 490 |
| A | serial | 150620126206 | 3, 3 | 365, 7 | 365 | 375 | 378 | 372 |
| A | parallel | 150619283773 | 2, 3 | 188, 13 | 188 | 204 | 206 | 201 |
| A | split | 150619511386 | 2, 3, 4 | 102, 234, 12 | 235 | 251 | 253 | 348 |
| B | reference | 150622432795 | 2, 2 | 510, 11 | 510 | 523 | 525 | 521 |
| B | serial | 150621692908 | 2, 2 | 351, 7 | 351 | 361 | 363 | 358 |
| B | parallel | 150621167600 | 2, 3 | 240, 10 | 240 | 253 | 255 | 250 |
| B | split | 150621130160 | 2, 2, 2 | 103, 232, 11 | 232 | 246 | 248 | 346 |

The serial job with the Rust changes took 363 s from creation against
525 s on the same CPU model in B. In B both layouts that overlapped
work ran the programs on a 9V74. The split finished 7 s sooner but
occupied runners for 96 s more. In A the CPU models differed and the
split cost more on both measures. These samples do not support adding
a machine. They do not establish that simultaneous builds fit the
image budget on a 7763.

### Starting after construction of the images

[Run C](https://github.com/Ming-Research/Whitefoot/actions/runs/48971312989)
at `1e683786c` used four Make workers. The two later-start jobs used
EPYC 9V74 runners with four logical processors on image
`20261207.335.1`. Both finished the images before starting the
parallel group. The import check and the Rust build started within
0.01 s of each other in both logs. The last native probe finished
before the Rust build ended in both jobs. Group now excludes images.

| Job | Layout | CPU | Setup | Images | Probes | Rust build | Cases | Links | Group |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 150622558831 | serial | 8573C | 12.70 | 7.12 | 56.31 | 146.93 | 36.55 | 17.30 | |
| 150622558901 | after-one | 9V74 | 13.98 | 6.66 | 51.97 | 151.30 | 35.28 | 15.40 | 202.25 |
| 150622558906 | after-two | 9V74 | 12.83 | 6.69 | 52.66 | 141.59 | 35.85 | 15.73 | 193.49 |
| 150622558866 | native | 9V74 | 14.07 | 6.84 | 52.25 | | | | |
| 150622558723 | programs | 9V74 | 34.20 | | | 153.12 | 35.15 | 15.52 | |

| Layout | Result job | Queues | Runner durations | Windows | From start | From creation | Usage |
|---|---|---|---|---:|---:|---:|---:|
| serial | 150623992808 | 2, 3 | 297, 7 | 297 | 307 | 309 | 304 |
| after-one | 150623720632 | 2, 3 | 242, 5 | 242 | 251 | 253 | 247 |
| after-two | 150623663585 | 2, 3 | 231, 5 | 231 | 239 | 241 | 236 |
| split | 150623942429 | 3, 2, 2 | 92, 287, 5 | 287 | 294 | 296 | 384 |

All four layouts ran the reference's 33 passing names,
three links and native controls. Both later starts finished within
every stage budget. On the same model the reference in A took 495 s
from creation and occupied runners for 490 s. The later starts saved
242 and 254 s from creation in these samples. The difference includes
runner variation. Neither establishes a five-minute bound on other
models or on a whole merge check.

The split program job spent 25.57 s installing llvm-mingw against 25 s.
It ran the same pinned installation before any checks or compilation,
on a fresh machine. The extra job repeats that installation. Treat the
overrun itself as runner variance and include it in both totals.

## Recommendation

Use one machine. Build the native images first with Make on every
available processor. Overlap the remaining native checks with the
program build, cases and links. Keep the selected Cargo settings for
all three commands and the two test threads for execution. The two
later starts in C finished 56 and 68 s before the serial control.
The control ran on a different model. The reversed same-machine
trials establish a gain from overlap for the earlier schedule, not
the exact gain after moving the image build. In C the split and both
later starts used the same CPU model. The split took 43 and 55 s
longer respectively and cost 137 and 148 more runner seconds.

The cost of one job is that the two chains share a log and need an
explicit join. Keep the same stage names, isolated shells, separate
budget records and a check of both return codes as in the failure
controls. No transfer of built products or new runner is needed.

For implementation, apply the Windows rule in `.github/time-budgets.txt`
to the measured maxima. A 9.87 s image build at the new worker count
still gives 15 s. The longest Rust build with the chosen settings,
199.85 s, gives 250 s in place of 400 s. For the new parallel group the
two exact samples alone give 255 s from 202.25 s, both on the 9V74.
Include the slower 7763 parallel sample of 250.61 s in the starting
estimate, giving 315 s. That sample included the image build in the
overlap. The estimate is provisional until the installed group runs
on more hosts. The stage limits remain independent of this group
limit. None of these estimates requires a raise.

## Implementation validation, December 12, 2026

The focused Windows workflow used the production job's steps on hosted
runners. It omitted the workflow's scope, Linux job and JUnit result job,
so its elapsed time ends at Windows job completion. The earlier complete
comparisons include the result upload.

| Commit | Windows job | CPU | Queue (s) | Runner (s) | Creation to completion (s) | Images (s) | Rust build (s) | Cases (s) | Links (s) | Group (s) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `8fe4179f2` | [150631300665](https://github.com/Ming-Research/Whitefoot/actions/runs/48974071072/job/150631300665) | EPYC 9V74 | 3 | 244 | 247 | 7.20 | 150.63 | 35.93 | 15.34 | 202.46 |
| `d9892640a` | [150632388967](https://github.com/Ming-Research/Whitefoot/actions/runs/48974415459/job/150632388967) | EPYC 9V74 | 6 | 269 | 275 | 6.76 | 154.60 | 38.12 | 17.40 | 210.56 |

Both jobs ran on image `20261207.335.1` with pinned Clang 22.1.8 and
four Make workers. In each job the chains started within 0.02 s of each
other after image construction ended. The last native check ended about
98 and 102 s before the respective Rust builds finished. Every original
stage appeared once and exited successfully. The sorted 33 case names
and outcomes matched the serial reference in run A, as did the names of
the ten native images and three linked programs checked for imports. The
route probes checked IOCP and the adapter, the three connect controls
exited 1 with the expected diagnostics, and the bridge control exited 86.
Both budget verdicts passed with no overruns. The bounded-send stage was
0.07 s faster and 0.68 s slower than the 2.86 s serial reference. The
bounded-connect stage was 0.40 s slower and 0.04 s faster than the 44.82 s
reference. Both stayed within their original stage limits.

On the 9V74, the maximum for the implemented group gives 265 s by the
Windows rule. Both jobs met five minutes from job creation. The 7763
measurement below sets the initial group budget across the two models.

The static check failed against the original workflow when it could not
find the parallel step or its child records [48973185070](https://github.com/Ming-Research/Whitefoot/actions/runs/48973185070).
It caught an omitted, duplicate and reordered invocation and a missing row
in runs [48974079971](https://github.com/Ming-Research/Whitefoot/actions/runs/48974079971),
[48974072652](https://github.com/Ming-Research/Whitefoot/actions/runs/48974072652),
[48974075530](https://github.com/Ming-Research/Whitefoot/actions/runs/48974075530)
and [48974085691](https://github.com/Ming-Research/Whitefoot/actions/runs/48974085691).
It caught a successful program chain masking the native failure, collection
after the waits losing an overrun on timeout, and the verdict omitting the
program budget record in runs
[48974077320](https://github.com/Ming-Research/Whitefoot/actions/runs/48974077320),
[48974083423](https://github.com/Ming-Research/Whitefoot/actions/runs/48974083423)
and [48974418930](https://github.com/Ming-Research/Whitefoot/actions/runs/48974418930).
The clean schedule and budget verdict passed static at `c9afa1b4a`
[48974675920](https://github.com/Ming-Research/Whitefoot/actions/runs/48974675920).

### Stage process cleanup

The first parallel launcher shared a process group between stages. A native
stage could exit zero and leave a child that disappeared before the program
chain ended. The regression fixture reproduced the missed failure in Linux
static CI and on GitHub's Windows runner. Both runs reached the assertion
for the native stage's exit status and failed it.
[Linux run](https://github.com/Ming-Research/Whitefoot/actions/runs/48982068835)
[Windows run](https://github.com/Ming-Research/Whitefoot/actions/runs/48982066107)

At `65970654d` each stage owns its command group, with one verification lock
for the whole job. Windows CI saw the leaked child fail the native stage
while the program chain finished successfully. It also checked that an
owner interrupt kills a stage that ignores TERM and that a nested deadline
preserves the completed native budget entry.
[Windows run](https://github.com/Ming-Research/Whitefoot/actions/runs/48985986603/job/150669441391)

### Windows timing after stage process isolation

The Windows job checked out `8aab9e81c` on an EPYC 7763 with four Make
workers. It ran the production steps, then ran the result job with only
Windows as its dependency. The Windows job queued for 3 s and ran for
309 s, completing 312 s after it was created. The result job queued for
3 s and ran for 14 s. It uploaded `test-results` in 1 s and finished
330 s after workflow creation, with 323 runner seconds used in total.
The original reference on this model in run B used 521 runner seconds
and took 525 s through result completion. Each layout used a different
hosted runner.
[Timing run](https://github.com/Ming-Research/Whitefoot/actions/runs/48990799415)

Native image construction took 10.72 s. The native chain finished
before the 193.58 s Rust build. The 33 passing program cases matched
the reference by name, and the cases and driver links took 45.46 s
and 21.14 s. Both chains exited zero. The 1 s budget verdict passed
with zero overruns. The 260.82 s group gives an initial budget of
330 s under the Windows rule. The Rust build maximum remains 199.85 s
across the comparisons and implementation runs, giving 250 s.
The Windows job missed the five-minute target by 12 s from job creation.

The maintainer dispatched the production workflow from `9796bf194`.
Both host jobs passed. The Windows job ran on EPYC 7763, queued for 3 s
and ran for 315 s, finishing 318 s after job creation and 333 s after the
workflow was dispatched. Image construction took 10.77 s. Rust built in
192.35 s, all 33 cases passed in 48.95 s and the links took 20.98 s.
The 262.92 s group still gives a 330 s initial budget under the Windows
rule. The verdict passed without an overrun, starting and finishing in
the same second at the Actions API's precision. This dispatch omitted
the call input, so Actions skipped result generation and upload.
[Production run](https://github.com/Ming-Research/Whitefoot/actions/runs/49001192056)

The full production dispatch from `9796bf194` passed both hosts and uploaded
`test-results`. On EPYC 9V45 the Windows job queued for 3 s and ran for 190 s,
finishing 193 s after job creation. It built the native images in 5.07 s,
built Rust in 113.65 s, ran the same 33 passing cases in 28.47 s and
completed the three link checks in 11.93 s. The parallel group took 154.40 s.
The Windows budget verdict passed without an overrun and finished in the
same second at the Actions API's precision. Linux was the last host to
finish. The result job queued for 2 s and ran for 11 s, with the artifact
upload finishing within one second. The upload was ready 271 s after
dispatch and the result job completed at 273 s. The five-minute target
held for this run and missed on the two EPYC 7763 samples above.
[Full production run](https://github.com/Ming-Research/Whitefoot/actions/runs/49002143551)
