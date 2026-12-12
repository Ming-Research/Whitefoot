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
