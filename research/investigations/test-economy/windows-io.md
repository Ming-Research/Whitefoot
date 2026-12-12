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
