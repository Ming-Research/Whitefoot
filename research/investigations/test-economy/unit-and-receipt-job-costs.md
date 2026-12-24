# Unit and proof-receipt job costs

## December 16 baseline evidence

The [merge-round replay](https://github.com/Ming-Research/Whitefoot/blob/792eae704/research/investigations/test-economy/merge-rounds.md)
already includes the unit changes from `b3482243b` and the receipt changes
from `973459eac`. These are the six first-attempt candidate jobs at or above
300 s. All six passed their checks. The whole-job and queue times come from
the [job timestamps](https://github.com/Ming-Research/Whitefoot/blob/792eae704/research/investigations/test-economy/merge-round-jobs-2026-12-16.tsv).
Build, tests and group are the successful stage end lines in each job's log.
Outside group is whole-job time minus the group stage, so it includes setup,
result upload and cleanup, with the rounding of the job timestamps. Times
are seconds.

| Scope and pair | Job | CPU | Job | Queue | Build | Tests | Group | Outside group |
|---|---|---|---:|---:|---:|---:|---:|---:|
| Wide 1 | [Unit 2 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49778983590/job/153357196195) | EPYC 7763 | 330 | 3 | 175.85 | 134.41 | 310.48 | 19.52 |
| Narrow 1 | [Unit 4 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49783869276/job/153374180639) | EPYC 7763 | 307 | 4 | 187.65 | 95.48 | 283.38 | 23.62 |
| Narrow 2 | [Unit 2 of 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49788001343/job/153388265631) | Xeon 8573C | 328 | 3 | 180.74 | 122.15 | 303.18 | 24.82 |
| Narrow 1 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49783869276/job/153374180431) | Xeon 8573C | 314 | 3 | 144.80 | 142.89 | 288.00 | 26.00 |
| Narrow 2 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49788001343/job/153388265648) | Xeon 8370C | 316 | 3 | 140.01 | 149.34 | 289.45 | 26.55 |
| Wide 3 | [Corpus receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49790950517/job/153398350183) | EPYC 7763 | 312 | 27 | 139.70 | 151.73 | 291.69 | 20.31 |

The unit part 2 jobs ran 1,268 tests each and the part 4 job ran 1,224.
Each receipt job reported 6,482 checks, 345,151 reused analyses and 4,200
publications. The slow unit builds consumed 176–188 s after rounding.
The receipt tests consumed 143–152 s on top of 140–145 s of cold build.
The receipt groups completed within 300 s and crossed that mark once the
other job steps were counted. Queue time affects the round's elapsed time
and is outside the whole-job figures.

The replay checked `6ca8291f`. Use the current production Gate for the next
control, since its timing collection and result validation differ from the
replay's. The historical phase totals locate the cost, but the different
host instances and the absence of finer phase totals leave specific causes
open.

## Comparisons to choose a change

For unit jobs, use the same source and a clean build per arm to distinguish
compiler build cost from test assignment. Compare assignments on the same
built executable, preserving shared initializations and the test inventory.
Count preparation and result handling in the standalone jobs. Reject an
assignment that fails to shorten the longest part or increases their combined
machine time.

For the receipt job, time the reverse and forward walks separately and
record whether batch trials publish and rerun. Preserve both walks through
one cache, the source verdicts and spans, the reuse and publication checks,
and the separate changed-path coverage. Compare any build change with a
cold target on both arms. The [previous target-selection trial](time-budgets.md#shared-receipt-checks-and-the-linux-corpus-assignment-2026-12-12)
found a 5.49 s gain on one processor model and a 7.10 s loss on another.
Require a shorter whole job and matching evidence before adopting a change.

Confirm the selected change with three same-source pairs per scope and
alternate which arm starts first. Keep the job inventory, runners, scope
selection, test outcomes and result collection comparable. The candidate
passes when every job is below 300 s, each scope's median sum of job times
does not increase, and each scope's median elapsed time including queues
falls. Report every miss, with its measured phase costs and any limit on
attribution.

## What can account for the misses?

The six logs above show the same Ubuntu 24.04 image, `20261129.29.1`.
The checkout step took about 4–9 s and the toolchain step about 9–11 s,
from the start of each step to the start of the next. The latter launches
the LLVM install and sets up Rust. Each wait for LLVM reported zero
seconds. This leaves little to gain by changing where the wait is placed.
Even eliminating all work outside the group would leave two unit jobs
over the limit.

The [other Xeon 8573C receipts job](https://github.com/Ming-Research/Whitefoot/actions/runs/49778983590/job/153357196129)
took 254 s on the same image and source, with 119.63 s of build and
117.86 s of tests, against 314 s, 144.80 s and 142.89 s in narrow pair 1.
Both jobs queued for 3 s. Matching the CPU model alone would leave a
60 s difference between two copies of the same job.

On EPYC 7763 the test stages of unit parts 2, [3](https://github.com/Ming-Research/Whitefoot/actions/runs/49786864012/job/153384334735)
and 4 took 134.41, 82.72 and 95.48 s in three different rounds.
In the two slow part 2 jobs the active repair test and the rejection
kind test finished together. Their times were 91.041 and 89.987 s in
wide pair 1 and 84.188 and 83.294 s in narrow pair 2. They read the same
`OnceLock` in `compiler/src/driver/pinned_repairs/harness.rs`, so adding
their times would count the wait as work.

## Focused comparisons for #1444

Use the current branch's code and manifest on hosted Ubuntu 24.04. Start
with one host per family. Install the pinned tools before both arms,
use the gate recipes with incremental compilation off, record the CPU
and image, and give each test process fresh scratch space. These trials
screen changes to the stages only. Repeat promising comparisons with
the order reversed before attributing a saving. Keep command exit status
and the existing assertions throughout.

* **Unit build.** Does dividing Rust code generation into 64 units
  shorten the cold build enough to offset any cost in the generated test
  executable? Compare part 2 under the existing hosted settings and
  with only the code generation count set, one empty Cargo target per
  build. Keep local ThinLTO off, optimization level 3, debug assertions
  and overflow checks. Reject if either the build or build plus tests
  fails to fall, or selected names and outcomes differ.
* **Unit assignment.** The [one-fifth trial](merge-jobs.md#distribution-result-on-december-12)
  moved enough work to make another part slower than the previous maximum.
  Try one quarter for part 2, using the ordinary-name cycle
  `2,3,4,2,3,4,3,4` against `2,3,4`. On one executable run part 1 once
  and parts 2–4 under both assignments, alternating the order between
  parts. Charge the same cold build to each part. Require a lower maximum
  and no higher sum over the four parts. Compare both sorted unions,
  keeping multiplicities, with the unfiltered libtest list and with
  each other for outcomes. Keep both groups of shared readers intact.
* **Receipts.** How much of the reverse walk can run before the first
  receipt access? The [warm traversal](merge-jobs.md#warm-traversal-on-december-12)
  found no publications in the forward batches it measured.
  Time both walks, the forward read-only trials and any writable retries.
  Compare today's serial reverse walk with starting consecutive
  single-source checks on the existing ordered workers. In the trial,
  each check must wait for its predecessor to finish before any receipt
  access, and before releasing its own successor even on an early return.
  Keep module cases in place and the forward walk unchanged. Use the same
  instrumented executable and a separate empty cache for each pair of
  walks. Compare each trace against the manifest order in both directions,
  then compare the full ordered verdicts including diagnostic locations,
  reuse, publication and both miss counts at each pass boundary. Reject on
  any difference, failure, or failure to shorten both the reverse walk
  and the combined test stage. The worker trial depends on work being
  taken in increasing index order. Check progress with a single worker
  and after early exits before considering a permanent change.

The [earlier build trial](merge-jobs.md#hosted-pilot-on-december-12)
saved only 7.01 s after tests by turning off local ThinLTO on the old
receipt walk. Keep the receipt build fixed for this first comparison.
For both families a winning stage comparison still needs cold whole-job
and round evidence with setup, upload, timing collection and queues.

## First stage trials on December 16

[Run 49802660146](https://github.com/Ming-Research/Whitefoot/actions/runs/49802660146)
used `ceccb7dd4` with the temporary workflow's instrumentation on
Ubuntu 24.04 image `20261129.29.1` and four logical processors. Each
job ran multiple arms. Its total time cannot test the whole-job target.

### Receipt walks

The [receipts job](https://github.com/Ming-Research/Whitefoot/actions/runs/49802660146/job/153438576033)
on EPYC 9V45 built once in 103.21 s. Both test stages exited 0.
Seconds for forward trials sum the read-only calls inside the forward
walk, excluding module checks and batch preparation.

| Arm in execution order | Reverse | Forward | Forward trials | Writable retries | Test stage |
|---|---:|---:|---:|---:|---:|
| Current | 71.667 | 25.758 | 24.855 | 0 | 98.15 |
| Overlap before receipt access | 36.363 | 26.356 | 25.472 | 0 | 63.47 |

The two ordered traces of 6,482 verdicts matched byte for byte, and the
IDs matched the eligible manifest entries backward then forward. In both
arms the reverse walk ended at 173,964 reuses, 4,200 publications, 4,881
keyed misses and zero keyless misses. The forward walk ended at 345,151,
4,200, 5,562 and zero. Its 21 batches covered 3,124 single-source cases
and spent zero seconds on writable retries. The 34.68 s test-stage saving
needs a repeat with the overlap arm first.

### Unit parts

In the [unit job](https://github.com/Ming-Research/Whitefoot/actions/runs/49802660146/job/153438566442)
on EPYC 7763 all seven test stages exited 0. Times are seconds. The
maximum and sum charge the same 166.82 s cold build to each part.

| Assignment | Part 1 tests | Part 2 tests | Part 3 tests | Part 4 tests | Maximum with build | Sum with builds |
|---|---:|---:|---:|---:|---:|---:|
| Current | 93.52 | 126.77 | 78.44 | 90.64 | 293.59 | 1,056.65 |
| Quarter | 93.52 | 113.05 | 100.83 | 86.61 | 279.87 | 1,061.29 |

The quarter cycle failed the sum criterion by 4.64 s. The job then
exited 1 while looking for the unfiltered executable under `gate/deps`,
a directory absent on this runner. There is no inventory comparison for
this trial and the second cold build never started. Discard the cycle.
Use Cargo itself to list the library tests in the build comparison.

### Next comparisons

Keep the current assignment. Complete the 64-unit comparison above on
part 2 with separate targets. Also test whether distributing the module
repair pairs on the existing ordered workers shortens the active
initializer and the whole part. The [earlier trial](merge-jobs.md#repair-checks-on-december-12)
changed only the single-source pairs. The module pairs have separate
scratch directories and run after them in the same initializer. Time
the two sections separately on one executable, with the same guarded
check per pair and the library graph checks left in order. Reject the
change unless the module section, initializer and whole test stage all
shorten and the ordered pair results, printed repairs and libtest
outcomes agree. Keep the test instrumentation identical for the build
comparison. Repeat successful comparisons in the opposite order.

## Second stage trials on December 16

Both jobs of [run 49806075158](https://github.com/Ming-Research/Whitefoot/actions/runs/49806075158)
passed on `edbf6fda5`. The source and manifest for the checks were
unchanged from the first trials. The image was again `20261129.29.1`.

The [receipt repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/49806075158/job/153450423081)
on EPYC 7763 ran overlap first after a 139.81 s cold build.

| Arm in execution order | Reverse | Forward | Forward trials | Writable retries | Test stage | Test user + system |
|---|---:|---:|---:|---:|---:|---:|
| Overlap before receipt access | 56.440 | 42.127 | 40.735 | 0 | 99.13 | 315.71 |
| Current | 105.536 | 41.261 | 39.909 | 0 | 147.33 | 266.65 |

Both stages exited 0 with the first trial's exact trace digest and counts
at both boundaries. All 21 forward batches again completed without a
writable retry. The stage saved 48.20 elapsed seconds while using 49.06
more CPU seconds across threads. The merge-round runner total counts the
time each job occupies its runner. The ordered reverse walk meets both
stage criteria in both orders. Keep it for the whole-job comparison.

The [unit job](https://github.com/Ming-Research/Whitefoot/actions/runs/49806075158/job/153450423571)
on Xeon 6975P-C ran the current assignment of part 2. Cargo's unfiltered
lists matched across builds, with the executable under
`gate/build/whitefoot/<hash>/out/`. All three test commands exited 0
and agreed on 1,268 results out of 3,728 listed tests, ordered repair
results and printed diagnostics. Both scheduling arms used one executable.

| Arm in execution order | Cold build | Active sources | 43 module pairs | Active initializer | Test stage |
|---|---:|---:|---:|---:|---:|
| Current | 136.71 | 26.63 | 34.34 | 60.97 | 89.31 |
| Ordered workers for module pairs | shared | 25.78 | 17.10 | 42.89 | 85.18 |
| 64 code generation units, serial pairs | 133.77 | 27.03 | 33.77 | 60.80 | 89.03 |

Overlapping module checks saved 17.24 s in those checks and 4.13 s in
the whole stage. With 64 code generation units the cold build saved
2.94 s and build plus tests saved 3.22 s. Repeat both with the other arm
first. These differences alone are smaller than the historical 30 s
miss of the slowest part.

### Repeated native builds in unit tests

In `compiler/src/backend/tests.rs` an ordinary link already uses the
[per-process library objects](../ordinary-host-values/BACKEND-TESTS.md#reusing-identical-native-objects-in-integration-tests).
A scripted link compiles the runtime sources again even where several
calls supply identical definitions. For example, the three malformed
records in `enumeration_records.rs` have different observers and the
same facility definitions. In `deterministic_target.rs` the substitutions
apply only to the ordinary library body.

Can the remaining immutable units be built once per ordered list of global
definitions in the test process? Compare current and reused builds in
parts 2–4 on one hosted executable with fresh processes and directories.
Keep part 1's corpus-only assignment unchanged. Alternate the order across
parts. Keep the same toolchain, C11 options, headers, unit language, heap
selection, input order and cleanup. Keep the restricted child units, floor,
custom library body, each emitted module, observer, link and execution
fresh. Count requests and actual constructions of eligible units, and
compare the existing helper's native build and run counts per test.
The native build times include parallel work and cannot give the stage
elapsed time. Require fewer constructions, identical per-test counts of
requests, builds and runs, the same names and results including repair
checks, a shorter longest affected test stage and no increase in their
sum. Repeat a positive comparison in reverse order. Use independent cold
builds including setup and reporting to judge a selected combination.

## Unit repeats on December 16

The [EPYC 9V74 job](https://github.com/Ming-Research/Whitefoot/actions/runs/49808827332/job/153460105937)
at `3d1c6bf65` ran the 64-unit build first, then the default build
with parallel module pairs first. All commands exited 0. The unfiltered
lists and part 2's test and pair results matched. The job used four
logical processors on the same Ubuntu image. Times are seconds.

| Part 2 | Build | Active sources | Module pairs | Active initializer | Test stage | Build + tests |
|---|---:|---:|---:|---:|---:|---:|
| 64 code generation units | 131.73 | 29.02 | 38.04 | 67.06 | 99.30 | 231.03 |
| Default, module workers | 133.36 | 28.98 | 19.23 | 48.21 | 92.50 | 225.86 |
| Current, same default build | 133.36 | 28.07 | 38.10 | 66.17 | 97.45 | 230.81 |

The 64-unit build failed the combined criterion by 0.22 s. The module
workers shortened both the initializer and the test stage in both orders.
Keep the default build for the comparison combining the two test changes.

The same job tried reusing objects with module pairs serial in both arms.
Part 3 ran reuse first. The test stages exited 0 with matching test names
and outcomes, per-test helper counts and part 2 repair results.

| Part | Current tests | Reuse tests | Eligible requests | Object builds with reuse | Native build / run helper calls per arm |
|---|---:|---:|---:|---:|---:|
| 2 | 97.45 | 91.69 | 169 | 53 | 164 / 120 |
| 3 | 60.28 | 54.85 | 166 | 53 | 196 / 128 |
| 4 | 68.71 | 61.07 | 179 | 40 | 162 / 117 |

The longest stage fell from 97.45 to 91.69 s, the sum from 226.44 to
207.61 s. There were 146 object constructions for 514 requests. The
helper counts cover calls through the timed helpers, a subset of native
executions. The ordinary libtest outcomes still decide each test.

### Combined part 2 and cold build question

Repeat the object comparison in reverse order. On the same default build,
also measure part 2 with object reuse and module workers together. Keep
the combination only if it improves the test stage over each change alone
with the same evidence. The effects may overlap.

The [earlier optimization trial](time-budgets.md#kept-optimization-level-3-for-the-gate-profile)
did not justify a change to the gate profile. The hosted unit parts now
build the library tests separately with local ThinLTO off. Would level 1
for these parts alone recover enough construction time to help with
the remaining margin? Screen the combined part 2 on fresh targets at
levels 3 and 1, level 3 first. Keep the same assertions, overflow checks,
locked dependencies and test selection. Reject level 1 if the cold build
or build plus tests fails to shorten, if the test stage grows by more
than the earlier trial's 25% limit, or if the lists, results or helper
counts differ. A positive screen needs the reverse order and evidence
over all four parts before recommending a change to hosted settings.

## Combined unit work on December 16

The [Xeon 6973P-C job](https://github.com/Ming-Research/Whitefoot/actions/runs/49812329806/job/153472374188)
at `2a7d8f245` had four logical processors and the same Ubuntu image.
Both cold targets listed the same 3,728 tests through Cargo. The job
compared the selected names and outcomes, per-test helper counts, and
the ordered repair results and printed repairs in part 2. All matched.
The table shows seconds in execution order. All rows above the last
one used the same executable, built in 137.73 s.

| Part | Arm | Module pairs | Active initializer | Test stage | Eligible units built / requested |
|---|---|---:|---:|---:|---:|
| 2 | Reuse objects | 34.21 | 59.28 | 82.28 | 53 / 169 |
| 2 | Reuse objects and module workers | 17.43 | 42.78 | 76.32 | 53 / 169 |
| 2 | Module workers | 17.37 | 44.25 | 81.00 | 169 / 169 |
| 2 | Current | 36.25 | 61.91 | 89.81 | 169 / 169 |
| 3 | Current | | | 52.87 | 166 / 166 |
| 3 | Reuse objects | | | 47.39 | 53 / 166 |
| 4 | Reuse objects | | | 52.99 | 40 / 179 |
| 4 | Current | | | 59.75 | 179 / 179 |
| 2 | Both changes at level 1 | 22.53 | 56.93 | 93.24 | 53 / 169 |

Reuse alone lowered the longest of these three test stages from 89.81
to 82.28 s and their sum from 202.43 to 182.66 s in the reverse order
comparison. Native build and run counts were again 164 and 120, 196
and 128, and 162 and 117. With module workers too, the longest of the
three fell to 76.32 s and the sum to 176.70 s. Part 2 saved 13.49 s,
4.68 s more than the better single change. At level 1 the cold build
took 123.73 s, saving 14.00 s, but tests took 16.92 s longer. Build
plus tests rose from 214.05 to 216.97 s. Keep level 3.

Keep the current assignment and compare both unit changes together in
cold jobs. Reuse can stay in the test process, with one immutable object
per runtime unit and ordered global definition list. This relies on the
same embedded sources and headers, compiler and options within a process.
The custom library body and restricted units have their own arguments
and stay outside this table. The module pairs retain individual panic
handling and table order. They can use the compiler's existing workers
without introducing another thread pool. The combined result comes
from one host. A test stage saving on that host cannot be subtracted
from a historical job time to infer a pass.

## Limits from other Gate runs

These are distinct successful jobs selected for having taken at least
300 s from recent engine full checks. They show where the proposed
changes may leave a miss. They do not estimate its frequency. Use the
engine's job and queue durations once per GitHub run and job, and the
linked logs for phases. All four used Ubuntu image `20261129.29.1` and
reported a zero-second wait for LLVM. Times are seconds.

| Revision | Job | CPU | Job | Queue | Build | Tests | Group | Outside group |
|---|---|---|---:|---:|---:|---:|---:|---:|
| `45c84734b` | [Receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49809438729/job/153462685970) | Xeon 8573C | 318 | 160 | 148.09 | 143.63 | 291.92 | 26.08 |
| `ac47f43f5` | [Unit 2](https://github.com/Ming-Research/Whitefoot/actions/runs/49806424723/job/153456415632) | Xeon 8370C | 345 | 3 | 181.77 | 137.62 | 319.75 | 25.25 |
| `0c096d2ce` | [Unit 1](https://github.com/Ming-Research/Whitefoot/actions/runs/49791703972/job/153400942087) | EPYC 7763 | 317 | 4 | 190.32 | 102.46 | 293.13 | 23.87 |
| `173b5385c` | [Unit 4](https://github.com/Ming-Research/Whitefoot/actions/runs/49788575732/job/153390233818) | EPYC 7763 | 308 | 3 | 185.77 | 95.88 | 282.04 | 25.96 |

The receipts job had both a long queue and a long execution. Even the
3 s queue for unit 2 accompanied a job that needed more than 45 s of
savings. In unit 1 the first four shared readers took 82.96–82.99 s
each. The comparison of relation formations took 19.11 s. The same
test took 18.87 s in the first stage trial. Timing the comparison
itself will separate it from any wait for the shared recording.

### Part 1 question

In `compiler/src/driver/tests/relation_formation.rs` each recorded
relation that formed at its original site is compared with its
formations at the other sites. Can the existing workers do these
independent comparisons per case after the shared recording is ready?
Keep all cases, comparisons, old and new outcomes, limit checks, failure
messages and the other ten readers. Compare the original loop with
the same site checks distributed over cases on one executable in both
orders. Record the time after the recording is ready, the test stage
and the per-case comparison counts and disagreements. Keep the change
only if both times fall in both orders, the traces agree, and all eleven
test results match. The time for the recording itself may vary between
processes. Do not add times of readers waiting for that recording.

### Part 1 result on December 16

The [EPYC 7763 job](https://github.com/Ming-Research/Whitefoot/actions/runs/49817241934/job/153489695028)
at `bd9247bc3` used four processors on the same Ubuntu image, with a
175.09 s cold build. Each run used a fresh process. The first column
of times measures from availability of the case records through the
comparison and classification loops. It excludes formatting the trace
and the final report. The test stage includes the shared recording,
all eleven tests and the trace. Times are seconds in execution order.

| Arm | After recording | Relation test | Test stage | Stage user + system |
|---|---:|---:|---:|---:|
| Current 1 | 17.998 | 18.046 | 96.74 | 329.69 |
| Workers 1 | 10.124 | 10.175 | 89.79 | 349.30 |
| Workers 2 | 10.235 | 10.277 | 88.32 | 345.42 |
| Current 2 | 17.534 | 17.585 | 95.74 | 329.93 |

All four runs passed the same eleven tests and matched byte for byte on
case paths, record and comparison counts per case, the total formed by
both checkers, classifications, expected limits and disagreements. Each
covered 3,241 cases, 2,444,960 site comparisons and 611,185 relations
formed by both. The stage fell by 6.95 and 7.42 s in the two orders,
using 19.61 and 15.49 more CPU seconds across threads. Keep just the
per-case comparison of other sites on the existing workers. Leave the
shared recording, classification, sorting and assertions alone. The
576 s job included four runs and is not a single Gate sample.

### Can part 1 avoid repeating the same conversion?

For every other site that forms the relation, `alike_or_unbound` calls
`at_one_version` on both sides. The original side is the same throughout
the record. In `unversioned`, the struct update clones the read even
though only its copyable domain is taken from that clone. Try computing
the original side once per record, on its first successful alternative,
and taking the domain directly. An all-refusal record must still perform
no conversion. Keep the same comparison for each successful alternative
and the same test of each refusal.

The manifest and the checker changed since the first comparison. On one
new executable compare the unchanged serial loop, the measured worker
approach, the reduced serial loop and the reduction with workers, then
reverse the order. Start a fresh process per arm. Require identical
per-case record, comparison and successful alternative counts, the same
classifications, limits and failures and all eleven test outcomes. Count
original-side conversions separately. Compare the elapsed time after
the recording, the whole test stage and its user plus system seconds.
Prefer the reduced serial loop if it matches or beats workers alone in
both orders on stage elapsed time with lower CPU cost. Consider combining
the changes if that shortens the stage and the comparison in both orders
over workers alone without adding CPU cost. Report any tradeoff.

### Reusing the original relation on December 16

The [four-way comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/49821757003/job/153505745388)
at `710b9089a` used four logical processors on EPYC 9V45, Ubuntu 24.04
image `20261129.29.1`. One 132.43 s cold build served eight processes.
The table gives seconds in execution order. The first time covers the
comparison and classification loops after the shared recording. The
other two cover the whole test stage, including that recording.

| Arm | After recording | Test stage | Stage user + system |
|---|---:|---:|---:|
| Current 1 | 11.706 | 66.19 | 227.27 |
| Workers 1 | 6.034 | 61.77 | 238.34 |
| Reduce once, serial 1 | 7.390 | 62.84 | 228.66 |
| Reduce once, workers 1 | 3.863 | 60.70 | 232.66 |
| Reduce once, workers 2 | 4.234 | 61.24 | 237.45 |
| Reduce once, serial 2 | 7.234 | 64.32 | 235.03 |
| Workers 2 | 6.055 | 62.99 | 244.72 |
| Current 2 | 10.920 | 62.10 | 215.34 |

All eight processes passed the same eleven tests. Their traces matched
byte for byte on paths, records and counts per case, classifications,
limits and disagreements. All 3,276 cases together had 2,473,512 site
comparisons, 1,574,051 successful alternative formations and 618,323
relations formed by both checkers. Reducing the original only on the
first successful alternative cut its conversions from 1,574,051 to
393,544 in both schedules. The trial changed the read copy at the
same time, so it gives no separate timing for that change.

The reduced serial loop used 9.68 and 9.69 fewer CPU seconds than
workers alone but took 1.07 and 1.33 s longer. Keep the reduction
**with workers**. Against workers alone, the combination saved 1.07
and 1.75 s of stage time and 5.68 and 7.27 CPU seconds. Against the
current serial code, it saved 5.49 and 0.86 s of stage time while
using 5.39 and 22.11 more CPU seconds. The shared recording and the
other tests also varied between processes. This single runner cannot
settle the cold-job comparison. The extra state is one value local
to a record, discarded before comparing the next record.

## What goes into the whole-job comparison

The selected changes are parallel site comparisons with one original
conversion per record that needs it in part 1, module repair pairs on
workers in part 2, reuse of identical scripted objects in parts 2–4,
and starting independent work before the reverse walk's first receipt
access. Use the current group inventory, assignment, cold profiles,
setup and budgets. Take the time of each job on a fresh runner through
result collection. Match CPU and image where possible and report the
limits of unmatched comparisons. Keep CPU seconds distinct from elapsed
runner occupancy. The focused runs cannot settle any whole-round target.

The stage trials through `bd9247bc3` precede two changes now included
in `fc5467098`. Main at `8bc85a920` includes the [sanitizer work](merge-rounds.md),
with a Rust build overlapping LLVM installation and parallel sanitizer
cases. Keep it on both sides. The preceding `66a37afba` changed the
checker, added a repair pair and added 35 manifest cases. At this merge
the manifest has 719 accepts, 1,682 rejects and 875 runs, so the two
walks should report 6,552 checks. This is an inventory prediction.
Recompute the expected order from the pinned manifest and compare
both arms' actual counters at both boundaries. Do not assert the old
6,482 checks or the old reuse totals on new sources.

Follow the [same-source round method](merge-rounds.md#comparison-and-criteria)
with the current production workflows. Fix the revision, fixtures and
new regression tests in both arms. Restore only the execution changes
under study in the control after scope selection. Keep the Rust test
list identical, since adding an ordinary test can move later names
between parts. Include every selected job and the real preparation and
result steps. The Gate now verifies the merged archive by ID and digest.
Batch dispatches validate their base and record the attempt. A trial
push does not establish that a real batch dispatch has a valid receipt.
Check that separately with the scope and result tests and the engine's
pre-merge run. Publish the per-job timestamps, stage costs and all
misses, including those outside the four unit parts and receipts.

Main at `b4ac07fd6` now records the runner in `machine.csv` beside
hosted stage timings through `.github/junit.py`. Use this when present
for both arms and retain the logs where that optional report is absent.

### How to distinguish the two arms

Run the focused regressions against repeated conversion, repeated
construction and a missing completion signal separately from the timed
pairs. In both timed arms the same regressions exercise the same
optimized helpers directly, with isolated inputs and object storage.
They must pass in both. In the temporary control, change only the
following calls in the measured workloads after scope selection.

| Workload | Control | Candidate |
|---|---|---|
| Other sites in the recorded corpus | Serial loop with the original recursive read copy and conversion on every successful alternative | Workers with the domain copied directly and one original conversion per record with any success |
| Active module repair pairs | Serial guarded checks in table order | The same guarded checks on workers |
| Eligible scripted runtime units | Send each source to the original clang link command | Stage one object per request from the process's table |
| Reverse receipt walk | Check each case serially | Start consecutive single-source checks together and keep receipt access in order |

Count the work in these calls separately from the regression fixtures.
For each record with a formed original and `k` successful alternatives,
require `k` original conversions in the control and one if `k > 0` in
the candidate, zero otherwise. Count actual conversions and compare
their totals with the expected counts derived from the records. Require
the same comparisons and verdicts. For each test process compare the
multiset of eligible requests by test, unit and ordered definitions.
Count source inputs compiled by successful control links and successful
object builds inside candidate initializers. Expect one per request and
one per distinct key in that process respectively. Both reductions must
be visible over the workload. Record the module and reverse walk paths
actually taken and compare their ordered results. A missing or
contradictory count or two copies of the same path invalidate the
comparison. Keep the attempt and explain the discrepancy.

### How to judge the whole receipt job

Within each scope, keep the three original pairs. For each pair subtract
the control receipt job's duration from the candidate's. Measure from
job start through completion, including setup, cold build, tests, upload
and cleanup. Keep the queue separate. Require the median of the three
differences to be strictly negative in **each** scope, with matching
receipt evidence. This tests the receipt change independently of the
round maximum, runner total and elapsed time. Keep the existing
whole-round criteria.

Publish both durations and the difference for all six pairs, both
medians, and phase and host data for each tie or increase. Retain slow
passing pairs even when the processors or images differ. State what
the measurements leave unresolved. A shorter test stage alone cannot
establish a shorter job.

## Whole-round replays on December 16 and 19

Every replay checked `dc0214ea8`, which holds the four execution changes
and their regression tests. The workflow definitions were pinned at
four commits: [`d94773f0d`][wide-candidate] and [`5707c00c9`][wide-control]
for the wide scope, [`f06cfe2f4`][narrow-candidate] and
[`27b40b9c3`][narrow-control] for the narrow scope. Each of the six engine
merge workflows ran on a trial push, as in [merge rounds](merge-rounds.md).
The wide scope feeds `.github/change-scope.sh` the path
`compiler/tests/conformance/adapter.rs` and so runs the I/O and sanitizer
jobs. The narrow scope feeds it this record's path and skips both.
The control restores, after scope selection and in the groups that run the
tests, the four serial paths of the table above. The candidate runs the
shipped code. Both arms add the same counters and the same summary step.
Every round used the image `ubuntu24` 20261129.29.1 on four vCPUs. Wide
pairs 1 and 2 ran on December 16 between 07:31 and 08:04 PST. The other
rounds ran on December 19 between 01:34 and 02:24 PST. Arm order alternates
in each scope.

One attempt is excluded. Run [49832185064][excluded] at `3797822fa` failed
six Gate jobs (static, runtime and four corpus jobs) because the summary
step read the arm variable in groups that set none. `5707c00c9` fixed that
step, and every pair below used the fixed definitions.

### Rounds

Duration is job start to completion, which includes setup, build, tests,
result upload and cleanup. Elapsed is the earliest job creation to the last
completion, queues included. A round has 36 successful jobs in the wide
scope and 26 in the narrow scope. All twelve rounds ran each job once and
every job succeeded. [The per-job table](unit-and-receipt-job-rounds-2026-12.tsv)
holds every job's creation, start and completion time and, for Gate groups,
the CPU model.

| Scope | Pair | Arm | Gate run | Longest job | Longest (s) | Job-time sum (s) | Elapsed (s) | Receipt job (s) |
|---|---:|---|---|---|---:|---:|---:|---:|
| Wide | 1 | Control | [49833834944](https://github.com/Ming-Research/Whitefoot/actions/runs/49833834944) | corpus receipts | **314** | 4,891 | 373 | 314 |
| Wide | 1 | Candidate | [49835675469](https://github.com/Ming-Research/Whitefoot/actions/runs/49835675469) | unit 2 of 4 | **322** | 4,734 | 525 | 208 |
| Wide | 2 | Candidate | [49837904220](https://github.com/Ming-Research/Whitefoot/actions/runs/49837904220) | corpus walk 2 of 3 | **300** | 4,819 | 361 | 269 |
| Wide | 2 | Control | [49839421204](https://github.com/Ming-Research/Whitefoot/actions/runs/49839421204) | corpus receipts | **309** | 4,624 | 408 | 309 |
| Wide | 3 | Control | [50471368555](https://github.com/Ming-Research/Whitefoot/actions/runs/50471368555) | corpus receipts | **300** | 4,673 | 339 | 300 |
| Wide | 3 | Candidate | [50471946370](https://github.com/Ming-Research/Whitefoot/actions/runs/50471946370) | unit 1 of 4 | 281 | 4,554 | 320 | 198 |
| Narrow | 1 | Control | [50472483048](https://github.com/Ming-Research/Whitefoot/actions/runs/50472483048) | corpus receipts | **305** | 2,399 | 355 | 305 |
| Narrow | 1 | Candidate | [50473077496](https://github.com/Ming-Research/Whitefoot/actions/runs/50473077496) | unit 3 of 4 | 274 | 2,280 | 321 | 259 |
| Narrow | 2 | Candidate | [50473585080](https://github.com/Ming-Research/Whitefoot/actions/runs/50473585080) | corpus walk 2 of 3 | 294 | 2,358 | 341 | 194 |
| Narrow | 2 | Control | [50474187160](https://github.com/Ming-Research/Whitefoot/actions/runs/50474187160) | unit 1 of 4 | **331** | 2,520 | 375 | 318 |
| Narrow | 3 | Control | [50474835556](https://github.com/Ming-Research/Whitefoot/actions/runs/50474835556) | unit 2 of 4 | **324** | 2,324 | 360 | 235 |
| Narrow | 3 | Candidate | [50475441911](https://github.com/Ming-Research/Whitefoot/actions/runs/50475441911) | corpus walk 2 of 3 | 289 | 2,304 | 329 | 178 |

### Paired receipt jobs

| Scope | Pair | Control (s) | Candidate (s) | Candidate − control (s) | Control CPU | Candidate CPU |
|---|---:|---:|---:|---:|---|---|
| Wide | 1 | 314 | 208 | −106 | EPYC 7763 | Xeon 6975P |
| Wide | 2 | 309 | 269 | −40 | Xeon 8573C | EPYC 7763 |
| Wide | 3 | 300 | 198 | −102 | Xeon 8573C | Xeon 6975P |
| Narrow | 1 | 305 | 259 | −46 | EPYC 9V74 | EPYC 7763 |
| Narrow | 2 | 318 | 194 | −124 | EPYC 7763 | Xeon 6975P |
| Narrow | 3 | 235 | 178 | −57 | Xeon 6973P | EPYC 9V45 |

The median difference is **−102 s in the wide scope and −57 s in the narrow
scope**. All six differences are negative, and no pair tied. No pair has
matching CPUs, so the table does not isolate the code from the host. On
EPYC 7763, the one model that ran both arms, the control took 314 and 318 s
and the candidate 269 and 259 s, a median of 52 s less. The two focused
trials above saved 34.68 and 48.20 s of test stage.

### Job-time sums by pair

Job-time sums split between the four unit parts with the receipt job,
which the changes touch, and all other jobs, which run identical code in
both arms. Seconds, from [the per-job table](unit-and-receipt-job-rounds-2026-12.tsv).

| Scope | Pair | Unit parts and receipts, control | Candidate | Difference | Other jobs, control | Candidate | Difference | Whole round difference |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Wide | 1 | 1,421 | 1,252 | −169 | 3,470 | 3,482 | +12 | −157 |
| Wide | 2 | 1,339 | 1,145 | −194 | 3,285 | 3,674 | +389 | +195 |
| Wide | 3 | 1,244 | 1,138 | −106 | 3,429 | 3,416 | −13 | −119 |
| Narrow | 1 | 1,249 | 1,182 | −67 | 1,150 | 1,098 | −52 | −119 |
| Narrow | 2 | 1,385 | 1,104 | −281 | 1,135 | 1,254 | +119 | −162 |
| Narrow | 3 | 1,236 | 1,050 | −186 | 1,088 | 1,254 | +166 | −20 |

The five changed jobs used less in all six pairs. The other jobs turn the
whole-round difference positive in wide pair 2 and offset most of the
saving in narrow pair 3 (−20 s of the −186 s).

### Workload evidence

The counters identify the paths each arm took. All twelve rounds agree.

| Workload | Control | Candidate |
|---|---|---|
| Relation comparison, 3,276 cases | 1,574,051 original conversions, serial | 393,544 conversions, one per record with a successful alternative, on workers; 618,450 records, 2,473,512 site comparisons, 1,574,051 successful alternatives |
| Module repair pairs | serial, 43 pairs end `Ok` | workers, the same 43 pairs end `Ok`, same trace |
| Scripted runtime objects | one link compile per request: 169, 166 and 179 requests | one build per distinct key: 53, 53 and 40 for the same requests |
| Reverse receipt walk | serial, 6,552 checks | ordered batch, 6,552 checks in the same order. Counters (reused and recorded analyses, then keyed and keyless misses) are the same in both arms after the reverse pass, 176,247 and 4,234, then 4,928 and 0, and after the forward pass, 349,751 and 4,234, then 5,622 and 0. The forward pass makes 21 batch calls and none retries |

The relation trace, module trace, native request trace and receipt trace
hash the same in both arms. The unit inventory has 3,740 tests. In every
round each test ran once across the four parts, and the 4,018 JUnit entries
of the Gate hash the same in all twelve rounds. Each scope's job names and
counts match across its six rounds.

The regression controls ran in [run 49830032760][controls] on `05ec06f76`.
Each deliberate defect fails its test with the intended cause: an unequal
formation, an unguarded module pair, no scripted object reuse, an unordered
receipt load, no completion signal on unwind, and a panic injected into
the final receipt input. [Run 50477434939][conversion] at `352bbb840` adds
the control for repeated original conversion: with the original converted at
every successful alternative, the relation test fails with 3 conversions
where it expects 1, and the shipped code passes. [Run 50480886570][order]
counts how often the ordering tests fail without ordering, six runs each.
With the receipt load unordered, and again with load, store and miss
reporting all unordered, the three-input serial-walk test failed in all 12
runs and the reader test in all 12. A variant of the serial-walk test over
36 inputs failed in none of its 12 runs, and it takes 2.9 s, so it was
removed. With the ordering in place all three passed in all 6 runs.
[Run 49830032445][fast] passes the twelve tests of the change at `dc0214ea8`.

### Criteria

The receipt job difference is the condition for adopting the receipt
change. The longest job, the job-time sum and the elapsed time are the
targets of the item. Each miss is reported with its job, host and
control times.

| Criterion | Wide | Narrow |
|---|---|---|
| Receipt job median difference below zero | Met, −102 s | Met, −57 s |
| Every candidate maximum below 300 s | **Missed** in two rounds: 322 s and 300 s. The other round was 281 s | Met: 274, 294 and 289 s |
| Median candidate job-time sum no higher than the control | **Missed**: 4,734 s against 4,673 s | Met: 2,304 s against 2,399 s |
| Median candidate elapsed time below the control | Met: 361 s against 373 s | Met: 329 s against 360 s |

Every control round had a job of 300 s or longer; the wide pair 3 control
had exactly 300 s. Four of the six candidate rounds stayed below 300 s.

The misses and what the data says of them:

- **Wide pair 1, candidate: unit 2 of 4 took 322 s.** It ran on EPYC 7763.
  The three unit jobs on that model took 251, 290 and 322 s with the
  candidate and 286, 306 and 324 s with the control. On the other models
  the unit jobs had medians of 190 to 283 s in both arms, and one control
  job on a Xeon 8370C took 322 s. Unit 2 of 4 itself took 324 s on EPYC
  7763 and 322 s on Xeon 8370C in two control rounds, and 230 to 310 s on
  the other models. The runs did not control which model a
  job received. The round's elapsed time of 525 s is queue, not work: unit 1
  and unit 3 waited 183 and 186 s for runners.
- **Wide pair 2, candidate: corpus walk 2 of 3 took 300 s.** It ran on
  EPYC 7763 and its group is outside this change. Corpus walk 2 of 3 also
  took 294 and 289 s on that model in two narrow candidate rounds, so the
  group is a next target. In the control rounds it took 279 s on EPYC
  7763 and 195 to 295 s on the other models.
- **Wide median sum, +61 s.** In the unit and receipt jobs the candidate
  used 169, 194 and 106 s fewer in the three wide pairs, and 67, 281 and
  186 s fewer in the narrow pairs. The other jobs differ by 12, 389 and
  −13 s in the wide pairs and by −52, 119 and 166 s in the narrow pairs. The
  wide pair 2 candidate had 389 s more in jobs that run identical code in
  both arms. The largest are corpus walk 2 of 3 (88 s, on EPYC 7763), three
  sanitizer jobs (60 to 69 s each), the two I/O jobs (45 and 25 s) and
  corpus rest (30 s). The logs do not name those sanitizer and I/O hosts.
  This leaves variation outside the changed code unresolved. The medians
  compare different pairs, and the pair 2 outlier decides the wide miss.
- **Unit parts 2 to 4.** The longest test stage among them fell in four of
  six pairs, rose in wide pair 1 (287 to 295 s) and tied in narrow pair 1
  (250 s). The medians went from 275 to 231 s (wide) and from 298 to 232 s
  (narrow). The sum of the three stages rose in narrow pair 1 (627 to 670 s)
  and fell in the other five pairs. Hosts differ between arms, so this
  does not apportion the change among the four edits. In wide pair 1 the
  candidate's unit 2 ran on EPYC 7763 and the control's on Xeon 8573C; in
  narrow pair 1 unit 3 moved from EPYC 9V74 to Xeon 8573C. The same-host
  comparisons in the trials above decide the effect of object reuse on
  these stages.

The candidate rounds leave little room for moving tests among the four
parts. Where unit 2 of 4 shared a model with another part in its round,
it took 23 to 33 s longer in four comparisons and 29 s less in one. On
EPYC 7763, unit 1 of 4 took 290 s in the round where unit 2 of 4 took
322 s. One part on one model varied by 52 s (unit 1 of 4 on EPYC 9V74,
229 and 281 s), so three pairs could not show that a reassignment keeps
EPYC 7763 under 300 s. A fifth part would add one more cold build to
every round, 133 to 188 s in the recorded jobs, against the runner-total
target. Unit parts on the slowest models remain a next target with corpus
walk 2 of 3.

### Limits

The pairs differ in CPU model and the control and candidate rounds ran
minutes apart, so queue length and host mix move the totals. The study did
not control the CPU model. The replays do not establish that a real batch
dispatch has a valid receipt; the engine's check of the merge commit does.
This record does not claim the whole-round target is met in the wide scope.

[wide-candidate]: https://github.com/Ming-Research/Whitefoot/commit/d94773f0d5ebd2b3ac5a29be97832ff9a6508624
[wide-control]: https://github.com/Ming-Research/Whitefoot/commit/5707c00c936749e83adb5dc2368906a0e2b24e81
[narrow-candidate]: https://github.com/Ming-Research/Whitefoot/commit/f06cfe2f4487b1f6154c57e44c0d48d8563d9695
[narrow-control]: https://github.com/Ming-Research/Whitefoot/commit/27b40b9c3e22c357810d944f30e1e23113407fc6
[excluded]: https://github.com/Ming-Research/Whitefoot/actions/runs/49832185064
[controls]: https://github.com/Ming-Research/Whitefoot/actions/runs/49830032760
[fast]: https://github.com/Ming-Research/Whitefoot/actions/runs/49830032445
[conversion]: https://github.com/Ming-Research/Whitefoot/actions/runs/50477434939
[order]: https://github.com/Ming-Research/Whitefoot/actions/runs/50480886570

## ThinLTO off for the corpus parts, 2026-12-24 (item 1977)

Written before the runs.

The step `compiler/test-build-corpus` grew with the compiler crate, and the
five Linux corpus parts still pay Rust's local ThinLTO, which the unit parts
turn off. The [December 16 receipts pair](#first-stage-trials-on-december-16)
saved 28.13 s of build and added 21.12 s of tests, when that part's tests took
far longer than now.

**Question.** For each hosted Linux corpus part (`walk-1/3`, `walk-2/3`,
`walk-3/3`, `receipts`, `rest`), does `CARGO_PROFILE_GATE_LTO=off` shorten the
cold build by more than it lengthens the tests?

**Comparison.** One hosted `ubuntu-24.04` runner per part, two empty target
directories, `make -C compiler test-build-corpus` and then `test-corpus` for
that part, once with the `gate` profile as it is and once with only
`CARGO_PROFILE_GATE_LTO=off`. Optimization level, debug assertions, overflow
checks and test selection are the same. The order of the two arms alternates
from part to part.

**Rejection.** Reject if in any part the passed, failed or ignored test names
differ between the arms, if any part's build does not take less time with
ThinLTO off, or if build plus test seconds summed over the five parts do not
fall.

### Result: adopted

[Run 51563095475](https://github.com/Ming-Research/Whitefoot/actions/runs/51563095475)
ran the comparison on `936156edb`. In every part the reported names and
outcomes were the same in both arms. Seconds of the two stages:

| part | CPU | first arm | build, ThinLTO | build, off | tests, ThinLTO | tests, off |
|---|---|---|---:|---:|---:|---:|
| walk-1/3 | Xeon 6975P-C | ThinLTO | 137.51 | 101.71 | 81.55 | 87.44 |
| walk-2/3 | EPYC 9V74 | off | 138.58 | 104.20 | 96.84 | 104.46 |
| walk-3/3 | EPYC 9V45 | ThinLTO | 110.89 | 82.79 | 70.88 | 74.33 |
| receipts | EPYC 9V74 | off | 143.00 | 108.49 | 86.84 | 99.71 |
| rest | Xeon 6975P-C | ThinLTO | 138.15 | 103.70 | 70.77 | 70.13 |
| sum | | | 668.13 | 500.89 | 406.88 | 436.07 |

The build fell 24 to 26% in every part and build plus tests fell from
1,075.01 to 936.96 s (12.8%), so none of the rejection criteria holds. Each
part is one pair on one host; no pair ran on EPYC 7763 or Xeon 8573C. The
root Makefile now turns local ThinLTO off for the hosted Linux corpus parts.
