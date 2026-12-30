# Five minutes for the longest job before a merge

For #851, can the same checks run with the longest job under 300 s,
without increasing total runner time or moving the wait to another job?
Count a run shared by several changes once. Separate the maximum job
duration per round, the sum of job durations, and elapsed time including
queues and dependent jobs. Keep rounds with and without the I/O and
sanitizer jobs separate.

## Two rounds from the merge queue

Times from the engine's `timed_jobs` for the first requests of the full
workflows. Job seconds run from start to completion. The elapsed column
runs from the creation of the first job to the finish of the last. It
includes runner queues and jobs before and after the longest one. It
excludes waiting for the merge slot and the merge itself.

| Revision | Scope | Longest job | Seconds | Elapsed s | Total job-min |
|---|---|---|---:|---:|---:|
| `358b6a11a24a` | including I/O and sanitizers | Windows | 483 | 509 | 100.80 |
| `edd13ac61f22` | without either | unit 3 | 443 | 500 | 55.27 |

In the [I/O run](https://github.com/Ming-Research/Whitefoot/actions/runs/48520838840),
Windows was created at second 13 and queued for 2 s. The results job was
created at second 498, queued for 4 s and ran for 7 s. In the
[other round's gate](https://github.com/Ming-Research/Whitefoot/actions/runs/48574834263),
unit 3 was created at second 35 and queued for 3 s. The final job was
created at second 482, queued for 3 s and ran for 15 s. A limit on the
longest job does not give the same limit on elapsed time.

Four jobs **in the same passing round** on `358b6a11a24a` exceeded the
target even counting only the build and tests shown. The remainder is
job seconds less those components, including checkout, setup and result
handling. In Windows it also includes the native probes. Build and test
times use the log fields described below.

| Job | ID | CPU | Job s | Build s | Test s | Remainder s |
|---|---|---|---:|---:|---:|---:|
| [unit 4](https://github.com/Ming-Research/Whitefoot/actions/runs/48520838878/job/149063089359) | 149063089359 | 6973P-C | 373 | 218.57 | 142.36 | 12.07 |
| [receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/48520838878/job/149063089274) | 149063089274 | 7763 | 355 | 139.60 | 204.77 | 10.63 |
| [tsan conformance 1/3](https://github.com/Ming-Research/Whitefoot/actions/runs/48520838875/job/149062945573) | 149062945573 | 7763 | 330 | 137 | 167.64 | about 25 |
| [Windows](https://github.com/Ming-Research/Whitefoot/actions/runs/48520838840/job/149062966124) | 149062966124 | 7763 | 483 | 312.23 | 44.21 cases + 20.56 links | 106.00 |

The implication for Windows is arithmetic. Even if all the 106 s could
be removed, the remaining 377 s need to fall by more than 77 s. With the
cases and links unchanged, keeping everything in one job would leave
less than 129.23 s for a build on that runner.

## Frequency across runners

Whitefoot, December 8 00:00 through December 12 02:05 PST (end excluded),
2026. Take `timed` readings of `source = 'full'` and `again = 0`, keeping
the first reading of a GitHub run ID. Join `timed_jobs` by work and
position, filter by job creation in that window, then take jobs whose
own result passed. A job can pass when another job in its round failed.
The columns count jobs, including all parts of each family.

| Job | Count | At least 300 s | Minimum s | Median s | Maximum s |
|---|---:|---:|---:|---:|---:|
| Windows | 21 | 21 | 345 | 425 | 497 |
| unit | 223 | 198 | 256 | 332 | 451 |
| corpus receipts | 56 | 25 | 238 | 296 | 393 |
| sanitizer conformance | 126 | 39 | 230 | 287.5 | 379 |
| corpus rest | 56 | 3 | 184 | 237.5 | 309 |
| sanitizer programs | 42 | 1 | 191 | 248.5 | 300 |
| Linux I/O | 21 | 0 | 172 | 220 | 259 |

For the round comparison take the same readings, group by work, request
and commit, and apply the window to creation of the **first** job, keeping
the rest of that round even across the cutoff. Require six workflows with
six distinct run IDs, all 14 gate jobs passing and no failed result among
the jobs with a verdict. Count a skipped job in neither time nor results.
The three medians in each row are computed separately.

| I/O and sanitizers | Rounds | Longest job min / median / max s | Median job-min | Median elapsed s | Longest job by family |
|---|---:|---|---:|---:|---|
| both | 15 | 356 / 428 / 497 | 96.22 | 479 | Windows 12, unit 3 |
| neither | 33 | 325 / 414 / 451 | 51.15 | 469 | unit 32, receipts 1 |

Taking each family's longest job **within each round** gives the
following minimum, median and maximum in seconds across those rounds.
For example, the 323 s figure includes the slowest of all eight sanitizer
jobs each time, even when Windows took longer.

| Family | Both (15 rounds) | Neither (33 rounds) |
|---|---:|---:|
| unit | 320 / 375 / 434 | 325 / 414 / 451 |
| corpus receipts | 243 / 294 / 359 | 238 / 298 / 393 |
| corpus rest | 197 / 248 / 298 | 206 / 238 / 309 |
| Windows | 352 / 408 / 497 | absent |
| sanitizers | 301 / 323 / 379 | absent |

At least one unit part reached 300 s in every round. In every round with
I/O and sanitizers, Windows and at least one sanitizer job did too.
Receipts reached 300 s in 5 of the 15 and 16 of the 33. The remaining
corpus part reached it in two rounds without I/O and sanitizers.
The median of each round's largest runner queue was 4 s in both groups.
The maximum was 4 s with both and 783 s without either. That queue was
for the 19 s final gate job in
[48544058185](https://github.com/Ming-Research/Whitefoot/actions/runs/48544058185).

For the longest job in each round, break out the time before its
creation, its own runner queue and the time from its completion until
the last job finished. Break duration ties by earlier creation, then
name. The last interval can include other concurrent jobs, dependent
jobs and their queues. These are separate medians, so adding them to
the median longest job need not give the median elapsed time.

| I/O and sanitizers | Creation delay s | Own queue s | Time left s | Maximum time left s |
|---|---:|---:|---:|---:|
| both | 13 | 3 | 17 | 36 |
| neither | 31 | 3 | 20 | 802 |

An arithmetic bound on what one change could achieve, keeping all other
job durations fixed, is to set a family's time to zero and take the
maximum again. With unit free, only 16 of the 33 narrower rounds and
none of the 15 wider ones would be under 300 s. With receipts and
corpus rest free too, all 33 narrower rounds would, and still none of
the wider ones. Even with Windows free as well, all 15 would still
have a sanitizer job of 300 s or more. Outside those four families the
largest job was 245 s in the narrower rounds and 246 s in the wider
ones. This calculation assumes no contention change and predicts no
particular speedup.

### CPU of the longest job

For each of the 48 rounds above, match its longest job to the Actions
log by run ID and job name. The engine's machine label for these jobs
is `github`. Read Linux's model name or Windows's processor name in the
log instead. The 7763, 9V74 and 9V45 are EPYC, the others Xeon.
Use the inner `== END` times for build and tests, including the driver
links with the Windows cases. Subtract both from that job's duration
to get other time, including Windows native probes. Take medians of the
three components separately, rounding to 0.01 s. These distributions
condition on being the longest job. They cannot tell how often a CPU
was assigned or its effect on identical work.

| I/O and sanitizers | Job | CPU | Rounds | Job min / median / max s | Build s | Tests s | Other s |
|---|---|---|---:|---:|---:|---:|---:|
| neither | unit | 9V74 | 4 | 336 / 402 / 440 | 223.95 | 157.30 | 17.11 |
| neither | unit | 8573C | 3 | 359 / 406 / 434 | 230.63 | 144.08 | 16.48 |
| neither | unit | 8370C | 3 | 421 / 423 / 446 | 225.63 | 179.56 | 16.32 |
| neither | unit | 7763 | 19 | 372 / 414 / 451 | 239.15 | 171.77 | 14.82 |
| neither | unit | 6975P-C | 2 | 325 / 326 / 327 | 183.40 | 116.04 | 26.57 |
| neither | unit | 6973P-C | 1 | 374 / 374 / 374 | 222.26 | 136.21 | 15.53 |
| neither | receipts | 9V74 | 1 | 384 / 384 / 384 | 145.24 | 215.84 | 22.92 |
| both | unit | 8573C | 2 | 428 / 431 / 434 | 250.54 | 168.56 | 11.91 |
| both | unit | 7763 | 1 | 397 / 397 / 397 | 213.51 | 172.44 | 11.05 |
| both | Windows | 9V74 | 4 | 383 / 406.5 / 425 | 239.82 | 53.58 | 105.25 |
| both | Windows | 9V45 | 1 | 356 / 356 / 356 | 193.10 | 45.15 | 117.75 |
| both | Windows | 8573C | 1 | 389 / 389 / 389 | 231.69 | 51.06 | 106.25 |
| both | Windows | 8370C | 1 | 493 / 493 / 493 | 307.14 | 68.02 | 117.84 |
| both | Windows | 7763 | 5 | 455 / 480 / 497 | 304.65 | 65.09 | 106.66 |

In 34 of the 35 rounds led by unit, build and tests alone reached
300 s. The [exception](https://github.com/Ming-Research/Whitefoot/actions/runs/48038832657/job/147382867509)
took 182.25 + 113.32 = 295.57 s before other time. Of the 12 led by
Windows, eight reached 300 s for just the build, cases and links,
including four whose build alone reached 300 s. Splitting off setup
or native probes alone cannot meet the target for those eight.

As a separate check, the first four complete rounds after the cutoff
all passed without the I/O and sanitizer jobs. In order, the longest
job took 375 s (receipts), 356 s, 358 s and 446 s (unit), with elapsed
times of 425, 396, 404 and 504 s (gate runs 48961924992, 48963774058,
48964419076 and 48965079320). They are outside the tables above.

## Where the time went on edd13ac61f22

These are existing Actions logs, in seconds. The December 10 gate
[48574834263](https://github.com/Ming-Research/Whitefoot/actions/runs/48574834263)
checked this revision. The December 10 and 11 nightly runs
[48617643876](https://github.com/Ming-Research/Whitefoot/actions/runs/48617643876)
and [48862451472](https://github.com/Ming-Research/Whitefoot/actions/runs/48862451472)
ran the gate, both I/O hosts and both sanitizers together on that same
source. The nightly runs failed the final budget verdict in static, and
the second also in Windows. Their timed commands below finished. Neither
nightly run counts as a passing merge check.

The span runs from the first to the last log timestamp of one job. It
includes setup and teardown visible in the log and misses time outside
the log, including the runner queue. Use job start and finish times for
the target. Build and tests are the inner `== END` times, excluding the
enclosing group. For sanitizers the two share a stage, so the split uses
Cargo's rounded `Finished` and libtest's `finished in`. For Windows the
test column covers the shared program cases alone.

| Run | Job ID | Job | CPU | Span | Build | Tests |
|---|---|---|---|---:|---:|---:|
| gate | 149252871320 | unit 1 | 9V74 | 326.3 | 201.89 | 107.32 |
| gate | 149252871180 | unit 2 | 7763 | 383.7 | 237.71 | 134.87 |
| gate | 149252871199 | unit 3 | 7763 | 436.1 | 249.98 | 173.43 |
| gate | 149252871125 | unit 4 | 6975P-C | 362.4 | 209.23 | 129.11 |
| gate | 149252871193 | corpus receipts | 6975P-C | 302.7 | 124.68 | 155.98 |
| Dec 10 nightly | 149407284406 | unit 3 | 6975P-C | 345.7 | 210.31 | 115.05 |
| Dec 10 nightly | 149407284502 | corpus receipts | 7763 | 359.9 | 144.11 | 208.81 |
| Dec 10 nightly | 149407043313 | tsan conformance 2/3 | 7763 | 330.5 | 142 | 163.61 |
| Dec 10 nightly | 149407043510 | asan conformance 1/3 | 9V74 | 311.1 | 130 | 148.54 |
| Dec 10 nightly | 149407036358 | Windows | 8573C | 473.3 | 304.12 | 41.13 |
| Dec 11 nightly | 150257077807 | unit 4 | 8573C | 454.9 | 268.40 | 177.36 |
| Dec 11 nightly | 150257077900 | corpus receipts | 7763 | 365.3 | 149.66 | 207.61 |
| Dec 11 nightly | 150256838602 | tsan conformance 3/3 | 8573C | 318.8 | 140 | 153.40 |
| Dec 11 nightly | 150256930058 | Windows | 9V74 | 506.1 | 316.53 | 35.70 |

Windows spent another 19.61 and 15.71 s on the driver links, 49.09
and 44.99 s on the bounded connect test and 10.06 and 44.52 s recording
the host. Splitting off all the native probes would still leave each
of these two builds alone over 300 s. In the two nightly runs the
sanitizers' programs jobs spanned 189.3 to 273.8 s (149407043593,
149407043786, 150256838455, 150256838817). The conformance jobs above
show why the programs jobs alone would give an incomplete answer.
The sanitizer workflow waits for its toolchain before compiling. The
gate overlaps installation with the build (`TOOLCHAIN_READY` in the
root Makefile). The saving from overlapping them in sanitizers is unmeasured.

### What the unit times include

The four unit logs above report 931, 931, 931 and 930 selected tests
out of 3,723. In order, the parts include the refuted obligation,
permission refusal, state construction and type property tests.
All four read the same process-local `OnceLock` in
`compiler/src/driver/tests/kernel_corpus.rs` through `corpus()`.
Each process initializes it separately. In parts 3 and 4 the pinned
repair and rejection kind tests both read the active pair run in
`compiler/src/driver/pinned_repairs/harness.rs`, also once per process.
The time of a reader can include waiting for the initializer. Adding the
reported seconds of all readers would count overlapping time repeatedly.
Grouping readers in the same process would remove repeated initializations.
The effect on the slowest job needs a run.

In contrast, the receipt test in `compiler/tests/conformance/adapter.rs`
checks cases in reverse and then forward order against one cache. All
three receipt jobs above reported 6,474 checks, 344,680 analyses reused
and 4,195 recorded. Splitting this sequence among independent caches
loses the cross-case check described in
[the original partition study](time-budgets.md#the-slowest-gate-groups-run-in-parts-2026-11-25).

## First comparisons, specified before running

1. Does disabling Rust's local ThinLTO help a cold hosted job once its
   tests are counted? Run Linux unit 3/4 and corpus receipts, each on one
   runner with two fresh targets, the ordinary gate and just
   `CARGO_PROFILE_GATE_LTO=off`. Keep optimization level, debug assertions,
   overflow checks and the test selection. Record build and test seconds
   separately. Reject the change for a group if their sum does not fall
   or a result changes. The [fast build](fast-check.md) used retained
   incremental state and cannot settle this question.
2. Does letting Cargo use the Windows runner's available parallelism
   shorten the cold build? Compare a two-worker limit with the default on one
   runner, using separate targets and the same locked dependencies. If
   only two processors are available there is no contrast. Reject this
   lever if the build does not shorten. The [earlier trial](time-budgets.md#tried-and-withdrawn-the-windows-build-on-every-processor)
   compared different runners.

These first pairs screen ideas. They exclude setup from the comparison,
prefetch dependencies, and time the Windows build alone. The second
build can benefit from a warm filesystem. Repeat promising pairs in
reverse order and check the whole jobs before crediting a gain.

### Hosted pilot on December 12

[Run 48962443235](https://github.com/Ming-Research/Whitefoot/actions/runs/48962443235)
used the temporary workflow at `a1d52d979`. The compiler, library,
specification, tests and ordinary workflows were unchanged from
`edd13ac61f22`. Each pair ran on one machine. Read the inner stages'
`== END` seconds. The sum excludes the outer wrapper.

| Job ID | CPU | Trial in execution order | Build s | Tests s | Sum s |
|---|---|---|---:|---:|---:|
| 150594519564 | 7763 | unit 3, base | 242.33 | 165.55 | 407.88 |
| 150594519564 | 7763 | unit 3, off | 178.34 | 185.97 | 364.31 |
| 150594519362 | 9V74 | receipts, off | 90.56 | 190.70 | 281.26 |
| 150594519362 | 9V74 | receipts, base | 118.69 | 169.58 | 288.27 |
| 150594519631 | 8573C | Windows, default on four logical processors | 232.06 | unmeasured | |
| 150594519631 | 8573C | Windows, two jobs | 285.42 | unmeasured | |

The sorted name and outcome lists of the two unit runs matched, with
931 distinct passes per arm. Construction fell by 63.99 s and execution
rose by 20.42 s. The 43.57 s net reduction (10.7%) left the part over
300 s before setup.

Both receipt runs passed and reported the same 6,474 checks, 344,680
analyses reused and 4,195 recorded. Disabling local ThinLTO saved 28.13 s
of construction but added 21.12 s of checks in that pair, leaving 7.01 s
(2.4%) before setup. The Windows pair differed by 53.36 s (18.7%).
Neither result establishes a job under 300 s. The Windows pair does not
measure the native probes, program cases or links.

## Keeping readers together, criterion before the comparison

Compare the current sorted round robin with moving the tests in the
kernel corpus, property table, relation formation and redundancy corpus
modules to part 1 and the pinned repairs module to part 2. Leave every
other name at its original position. The unit suite still runs in four
processes. This is a trial of assignment alone.

Each hosted runner builds the ordinary gate unit executable once, then
runs the same part number under both assignments, alternating order by
part. Compare the union of reported names including multiplicity and
outcomes between arms. Reject a mismatch or failure. Report each part's
seconds, the sum, the maximum, and the maximum after charging each part
its own build once in both arms. If the sum falls but the maximum with
build does not, this assignment saves work but fails as a way to shorten
the round. Even a fall in both would need a whole job comparison on
another set of hosts. The inside of the second process can benefit from
a warm filesystem.

### Assignment result on December 12

[Run 48963115472](https://github.com/Ming-Research/Whitefoot/actions/runs/48963115472)
at `82b2c621a` used the same compiler, tests, library and specification
as the cold-build pairs. Its temporary workflow made a copy of
`.github/shard-tests.pl` with only `partition` changed. It used separate
scratch roots and ran the original assignment first in parts 1 and 3,
the grouped assignment first in parts 2 and 4. The sorted libtest
result lines, keeping name, outcome and multiplicity across all four
parts, matched exactly with 3,723 distinct passes in each arm.

Read `compiler/test-build-unit` and `compiler/test-unit-shard` end times.
The last two columns charge the same cold build to each assignment on
that runner. Neither column includes setup.

| Part | Job ID | CPU | Build s | Base tests (count) | Grouped tests (count) | Base test s | Grouped test s | Build + base s | Build + grouped s |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 150596673845 | 7763 | 249.28 | 931 | 946 | 138.97 | 153.79 | 388.25 | 403.07 |
| 2 | 150596673890 | 6975P-C | 200.28 | 931 | 954 | 95.19 | 70.99 | 295.47 | 271.27 |
| 3 | 150596673878 | 9V74 | 206.82 | 931 | 911 | 130.20 | 50.71 | 337.02 | 257.53 |
| 4 | 150596673487 | 6975P-C | 206.31 | 930 | 912 | 126.61 | 44.79 | 332.92 | 251.10 |
| Sum | | | 862.69 | 3,723 | 3,723 | 490.97 | 320.28 | 1,353.66 | 1,182.97 |

Reject this assignment. The test stages saved 170.69 s in total
(34.8%, or 2.84 job-min), but the longest test stage grew from
138.97 to 153.79 s and the longest build plus tests grew from
388.25 to 403.07 s. Part 1 had less than 50.72 s left for tests
and setup after construction if it was to finish under 300 s.

The module boundary groups unrelated work with the readers. In part 1,
`every_certificate_is_judged_beside_the_old_checker_and_its_target`
took 23.386 s and uses its own `certificate_corpus()` in
`compiler/src/driver/tests/kernel_corpus.rs`. The independent
`blocked_compute_matches_independent_oracles_at_runtime_dimensions`
also ran here (23.870 s). These timings identify work that could move.
They do not measure the saving from moving it. The parts ran on
different CPU models and the tests in each process overlap.

## Can the slow parts fit together? Criteria before the comparison

One more hosted screen addresses three gaps. Each comparison uses the
same source for both arms, cold Cargo targets, the gate profile and the
existing checks. Reject an arm with a failed command, lost test or
changed verdict. Do not add savings from separate experiments.

* **Unit.** Reserve part 1 for just the eleven readers of `corpus()`.
  Place the pinned repair tests in part 2. Deal the other sorted names
  round robin to parts 2 through 4. On each runner compare current
  assignment and construction, the new assignment on the same executable,
  and the new assignment with Rust local ThinLTO off. Alternate which
  build comes first. Charge a build once per part per arm, as above.
  Reject a configuration if either the maximum or the sum fails to fall
  from current, or the sorted name and outcome lists differ. A maximum
  of 300 s or more rules out the target even before setup in this sample.
* **Windows.** Run the native checks once. On this same Windows host
  compare the ordinary two-worker Rust build, program tests and driver
  links with the same three steps using Cargo's default worker count
  and Rust local ThinLTO off. Run the ordinary build first, with a
  fresh target and separate link output for the second. Keep two test
  threads and all three WF link modes. Reject a combination whose
  three-stage sum does not fall. Charge the same setup and native
  stages once per arm and show whether the three stages alone or the
  total timed stages still reach 300 s. These sums omit job overhead.
* **Sanitizers.** On two hosts run TSan conformance part 1/3 with the
  current sequence, and with the same Rust build overlapping the LLVM
  install, waiting for the installer before testing. Record CPU, job,
  install, build and test times. Reject a schedule that starts a test
  before the required toolchain is ready or builds the tests twice.
  Check whether the candidate job took under 300 s. A difference across
  machines cannot establish the saving from overlap.

These are small trials of feasibility. A successful screen still needs
ordinary hosted jobs and both scopes of full rounds, with control and
candidate order reversed and CPU models reported.

### Unit parts on December 12

[Run 48964751084](https://github.com/Ming-Research/Whitefoot/actions/runs/48964751084)
at `71feabdff` reserved part 1 for the eleven readers and put the pinned
repairs in part 2 as specified above. Parts 1 and 3 built with local
ThinLTO off first. On the normal executable, parts 1 and 2 ran the
current assignment first, parts 3 and 4 the reserved assignment first.
In each arm the sorted libtest names and outcomes, keeping duplicates,
were the same 3,723 distinct passes. The reserved distribution was
11, 1,266, 1,223 and 1,223 tests. The unit timing fields are the same
as in the earlier assignment comparison, in seconds.

| Part | Job ID | CPU | Normal build | Off build | Current tests | Reserved tests | Reserved tests, off |
|---|---|---|---:|---:|---:|---:|---:|
| 1 | 150601870713 | 7763 | 241.86 | 182.87 | 138.75 | 90.53 | 105.36 |
| 2 | 150601870605 | 7763 | 237.64 | 176.93 | 139.97 | 121.49 | 133.44 |
| 3 | 150601870619 | 6975P-C | 192.88 | 151.12 | 108.51 | 60.13 | 66.63 |
| 4 | 150601870652 | 6975P-C | 195.26 | 142.89 | 118.84 | 49.10 | 52.22 |

| Build plus tests | Part 1 | Part 2 | Part 3 | Part 4 | Maximum | Sum |
|---|---:|---:|---:|---:|---:|---:|
| Current | 380.61 | 377.61 | 301.39 | 314.10 | 380.61 | 1,373.71 |
| Reserved | 332.39 | 359.13 | 253.01 | 244.36 | 359.13 | 1,188.89 |
| Reserved, off | 288.23 | 310.37 | 217.75 | 195.11 | 310.37 | 1,011.46 |

Both alternatives reduced maximum and sum. The combination saved
70.24 s on the maximum and 362.25 s in total (6.04 job-min), but
part 2 still exceeded 300 s before setup. Two readers of the active
repair pairs reported 90.843 and 90.772 s in that part. Their shared
initialization runs pairs in sequence (`checked` in
`compiler/src/driver/pinned_repairs/harness.rs`). Two independent
derivation probes reported 24.752 and 21.833 s alongside them.
Measure how much work can move off part 2 before adding concurrency
within the pair run. The two faster parts also had different CPUs.
Part 1 had only 11.77 s left for everything outside build and tests.

### TSan part 1/3 on December 12

Both TSan jobs of the same run used the ordinary
`test-corpus-tsan` recipe with the conformance filter and shard 1/3.
Both passed. Job time runs from Actions start to completion, with a
separate 3 s queue for each. Installation runs to the installer's status
file timestamp, in whole seconds. Cargo and libtest report the two
inner times.

| Job ID | CPU | Install s | Wait s | Cargo build s | Tests s | Job s |
|---|---|---:|---:|---:|---:|---:|
| 150601870583, serial | 9V74 | 16 | 16 | 129 | 155.38 | 312 |
| 150601870483, overlap | 7763 | 16 | 0 | 139 | 166.75 | 319 |

The overlapping job waited for and checked the installer after the
build. Cargo reported 0.01 s on the test command after the first build.
The two wrapper stages took 139.91 and 166.87 s, already 306.78 s.
Overlapping setup alone missed the target here. The different CPUs
preclude attributing the 7 s job difference to the schedule. Only
one of the eight sanitizer parts was exercised by this probe.

In the 15 complete wider rounds above, the slowest sanitizer job was
always a conformance part (seven ASan, eight TSan, all three positions
of each represented). For those 15 jobs, the median installer wait in
the log was 14 s, Cargo build 134 s and libtest 162.15 s. Subtracting
the **entire** recorded wait from each job, keeping everything else
unchanged, leaves 12 of 15 at 300 s or more, including all eleven on
EPYC 7763. The [379 s job](https://github.com/Ming-Research/Whitefoot/actions/runs/48057325732/job/147446241577)
waited 18 s and spent 160 s building and 184.88 s testing. Parallel
execution of independent cases within a part remains unmeasured.

### Which conformance checks reach a sanitizer?

At `8ffff1b01`, count the records with an `id` in
`tests/conformance/manifest.jsonl` in file order, omitting blank lines,
comments and coverage annotations as `compiler/tests/conformance/corpus.rs`
does. The 3,237 distinct cases include 703 accepts, 1,662 rejects and
872 runs. In `compiler/tests/conformance/adapter.rs`, `reach` checks or
compiles before it asks whether the case needs execution. An accept or
reject checks source and returns before instrumenting any program.
The three ordinary gate walks already check all these expectations.
The programs filter in `.github/workflows/sanitizers.yml` excludes
source-only tests but does not affect the conformance walks.

For each sanitizer, take every third case from each starting position.
Compare the run IDs in each part with the IDs obtained by first selecting
the runs and then taking every third run.

| Part | Source checks | Runs in current part | Runs if selected first | Runs entering from another part |
|---|---:|---:|---:|---:|
| 1 | 791 | 288 | 291 | 206 |
| 2 | 789 | 290 | 291 | 200 |
| 3 | 785 | 294 | 290 | 200 |

Filtering after partitioning removes the same 4,730 source checks across
the two sanitizers while keeping each part's executable inputs and order.
Filtering first would move 606 of the 872 runs to different parts,
confounding the time comparison. These are counts, not measured savings.

Compare the existing serial walk with the same walk omitting only the
source-only checks in each unnamed sanitizer part. Keep setup, compilation,
the program jobs and the serial order fixed. Check the ordinary gate's full
ID list and each sanitizer's actual ordinary and `--par` executions against
the manifest, retaining multiplicities. Reject any missing, duplicated or
unexpected execution, a changed verdict or a lost report. Measure complete
jobs on matched CPU models and compare both maximum and total job time
before introducing any concurrency change.

### Windows on December 12

[Job 150601870595](https://github.com/Ming-Research/Whitefoot/actions/runs/48964751084/job/150601870595)
of the same run used a Xeon 8573C with four logical processors. The
sorted names and outcomes matched, with 33 distinct program tests
passing in each arm. The plain, cached ThinLTO and full-LTO WF links,
imports and executions passed in both arms. Times are the wrapper's
seconds for each step.

| Rust build | Build | Cases | Links | Three steps | With common steps |
|---|---:|---:|---:|---:|---:|
| Two workers, ordinary gate | 290.22 | 40.15 | 18.41 | 348.78 | 439.94 |
| Default workers, local ThinLTO off | 181.07 | 41.01 | 18.75 | 240.83 | 331.99 |

The three steps saved 107.95 s in this pair. Only the first arm
downloaded crates, and the second could benefit from warm files.
The comparison does not distinguish those effects or the two settings.
Even the faster arm exceeded the target with the common steps included.
Of the 91.16 common seconds, 23.62 went to toolchain and host steps,
67.54 to native images and probes, including 49.67 for bounded connect.

If the two sets of checks ran beside each other and each paid the same
23.62 s setup, the longer set would have taken 264.45 s and the sum
355.61 s before job overhead. This is arithmetic on one host. A second
host would pay for a second checkout, setup and verdict and might have a
different CPU. Compare actual jobs, including those costs, before using
this split. The program checks and driver links can use one Cargo target
on their host. The native checks need their own images and all their
controls, including the three deliberate failures of bounded connect.

## Two different receipt checks

The 393 s [receipt job](https://github.com/Ming-Research/Whitefoot/actions/runs/48544058185/job/149143637547)
on EPYC 9V74 took 155.60 s to build and 220.86 s to test. At those
build and other costs, over 93 s would have to come out of the test
for this job to fit. Both directions of its walk use the **same** cache.

The slowest test of `rest` in the two narrower rounds where that job
reached 300 s was instead
`receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths`.
It uses a pair of directories per accepted case, copies only receipts
and requires no fresh analysis under the new display paths. It already
distributes cases across workers (`compiler/tests/receipt_coverage/mod.rs`).
On EPYC 7763 the
[309 s job](https://github.com/Ming-Research/Whitefoot/actions/runs/48019563025/job/147317233822)
took 133.32 s to build and 160.79 s to test, including 64.227 s for
this test. The
[306 s job](https://github.com/Ming-Research/Whitefoot/actions/runs/48529715889/job/149093926902)
took 150.25 s to build and 136.68 s to test, including 63.188 s for
it. Both times the second walk part ran on Xeon 6975P-C and took
under 171 s for its group stage (jobs 147317233787 and 149093926817).
Moving the independent test to a walk part with the case selector
cleared is worth comparing. Its seconds overlap other tests now, so
subtracting them from `rest` would overstate what is known.

### Can single-source checks share the warmed cache? Criteria before running

Keep the reverse walk serial. Compare the forward walk in manifest order
with processing each contiguous stretch of single-source cases on
available workers and reading back results in manifest order. Leave
module programs in place, alone, because the module path also uses
cached interface and composition verdicts (`compiler/src/driver.rs`).
The single-source path through `check_with_cache` uses proof receipts.
A new receipt can affect what a later case sees.

Use a fresh shared cache per arm on the same hosted executable, serial
first. Measure the two directions separately. Reject parallel work on a
stretch if either arm records any receipt on that stretch, or if the
declared source verdict, span, ordered diagnostics, number of checks,
reuse, recording or miss counts disagree. Reject it as a speedup if
the time for both directions together fails to fall. Charge the same
build to each arm, reporting whether that sum alone reaches 300 s.
This screen cannot establish an order-independent result for future
cases or measure the effect of changing build settings.

### Warm traversal on December 12

[Job 150603351552](https://github.com/Ming-Research/Whitefoot/actions/runs/48965219851/job/150603351552)
at `8a436345b` used a Xeon 8370C with four workers. The instrumented
test ran in the temporary workflow's checkout. Both arms made 6,474
checks. Every verdict matched the manifest including span assertions,
and the ordered verdicts including diagnostics were equal between arms.
After the reverse walk each reported 173,731 reuses, 4,195 records and
4,876 misses, none keyless. After both walks each reported 344,680
reuses, 4,195 records and 5,557 misses, none keyless. Neither arm
published any new receipt in the 21 single-source stretches of the
forward walk. The 117 module cases each ran alone on that pass.

| Forward walk | Reverse s | Forward s | Both s | With 151.93 s build |
|---|---:|---:|---:|---:|
| Serial | 105.63 | 100.44 | 206.07 | 358.00 |
| Parallel stretches | 107.42 | 49.27 | 156.69 | 308.62 |

The paired walks saved 49.38 s but still missed 300 s with the build
alone added. The wrapper timed **both** arms in one invocation, so
363.4 s against the 360 s test budget and 515.7 s against the 515 s
group budget describe the experiment. No ordinary stage needs a raise
on this evidence. The second arm ran with a fresh receipt cache but a
potentially warmer filesystem. A parallel traversal must enforce the
no-publication property where it relies on it. An unchanged counter
on this revision cannot guarantee that property on later changes.

## What the comparisons establish

None establishes a full round under five minutes. A useful change must
reduce the longest job with setup included and keep total job-minutes
from rising. Compare both scopes separately on the same test inventory.
Report actual elapsed time as well as runner queues and the time before
and after the longest job. Keep build and transfer prerequisites visible.
An earlier hosted cache comparison took 228 s cold and 225 s warm
([partition study](time-budgets.md#the-slowest-gate-groups-run-in-parts-2026-11-25)).
Adding parts also repeats construction. Neither the fast workflow's
retained build nor deleting tests gives a control for a full cold run.

## Unit assignment with less work in the repair part

Does giving the repair part one fifth of the ordinary names instead of
one third improve on the reservation in run 48964751084? Compare the
cycles 2,3,4 and 2,3,4,3,4 on the same hosted executable per part, with
local ThinLTO off for both. Keep part 1 unchanged and run it once. For
parts 2–4 alternate which cycle runs first, with separate scratch roots.
Charge each part's cold build once to each arm. Compare the maximum
and sum of build plus test seconds across the three affected parts.
Reject the longer cycle if the maximum does not fall, the sum rises,
any command fails or the full sorted lists of names and outcomes differ.
Report the effect of the unchanged part on the maximum separately.

Then compare the selected assignment and build against the unmodified
gate at `b98b807f7`. Use independent cold Linux jobs with the gate's
setup, overlap, build, listing, exact test execution, budget verdict
and JUnit upload. Compare all four job durations per arm from GitHub's
start and end times, including setup and reporting. Require a lower
maximum, no higher sum and the same complete inventory and outcomes.
Record CPU models, stage times and the rest of each job separately.
The runner pool determines CPU placement. A comparison across models
cannot isolate the effect of a change on one machine. Report every
job reaching 300 s, even if the family improves.

### Distribution result on December 12

[Run 48969821388](https://github.com/Ming-Research/Whitefoot/actions/runs/48969821388)
at `243c175c3` used the same executable for both cycles in each
part. The three-position cycle ran first in parts 2 and 4 and second
in part 3. Times below are seconds from the first
`compiler/test-build-unit` and each `compiler/test-unit-shard` end line.
Part 1 ran once. Its separate unfiltered libtest listing contained
3,723 distinct names. The sorted passes across each arm matched this
listing exactly, keeping duplicates in the comparison.

| Part | Job | CPU | Build | Tests 2,3,4 | Tests 2,3,4,3,4 | Counts in order |
|---|---|---|---:|---:|---:|---:|
| 1 | 150617848164 | 9V45 | 146.42 | 67.43 | 67.43 | 11 / 11 |
| 2 | 150617848356 | 9V74 | 162.16 | 107.89 | 87.39 | 1266 / 777 |
| 3 | 150617848436 | 8573C | 197.40 | 89.39 | 92.51 | 1223 / 1468 |
| 4 | 150617848406 | 9V45 | 135.70 | 53.01 | 73.46 | 1223 / 1467 |

Giving part 2 fewer tests saved it 20.50 s but increased the maximum
from 286.79 to 289.91 s in part 3. The sum over parts 2–4 went from
745.55 to 748.62 s. Adding part 1 gives 959.40 and 962.47 s with the
same maxima. Keep the shorter cycle. This comparison rejects the longer
one on these hosts and does not establish a ranking on every CPU.

### Cold unit jobs on December 12

[Run 48970589118](https://github.com/Ming-Research/Whitefoot/actions/runs/48970589118)
at `f96b94289` ran the unit steps of the Linux gate in eight fresh
jobs, with checkout pinned to `b98b807f7` or `9b7db62d6`. Both used the
same compiler, inputs, tests, toolchain and budget rows. The intervening
main merge changed Lean and its research record. The candidate grouped
the readers, used cycle 2,3,4 and disabled Rust local ThinLTO for the
hosted Linux unit parts. Both built the optimized gate profile with
incremental compilation off and debug assertions and overflow checks on.
Each job installed LLVM alongside compilation, reported its slowest
tests, judged budgets and uploaded JUnit. These are individual jobs,
excluding queue time and the separate gate selection and final jobs.

Job seconds are GitHub's `completed_at` minus `started_at` on attempt 1.
Build and test seconds are the two compiler stage end lines as above.
Other seconds are the remainder of the job, including setup and reporting.

| Arm | Part | Job | CPU | Job s | Build | Tests | Other | Passes |
|---|---:|---|---|---:|---:|---:|---:|---:|
| Baseline | 1 | 150620250684 | 7763 | 378 | 232.70 | 131.07 | 14.23 | 931 |
| Baseline | 2 | 150620250701 | 6975P-C | 324 | 202.18 | 97.30 | 24.52 | 931 |
| Baseline | 3 | 150620250650 | 7763 | 429 | 244.57 | 169.44 | 14.99 | 931 |
| Baseline | 4 | 150620250731 | 6975P-C | 349 | 200.00 | 123.22 | 25.78 | 930 |
| Candidate | 1 | 150620250521 | 8573C | 306 | 197.11 | 94.66 | 14.23 | 11 |
| Candidate | 2 | 150620250760 | 6975P-C | 280 | 159.62 | 94.95 | 25.43 | 1266 |
| Candidate | 3 | 150620250635 | 6975P-C | 241 | 154.04 | 66.55 | 20.41 | 1223 |
| Candidate | 4 | 150620250706 | 6975P-C | 238 | 157.62 | 54.52 | 25.86 | 1223 |

The maximum fell from 429 to 306 s and the sum from 1,480 to 1,065 s
(24.67 to 17.75 job-minutes). Build totals were 879.45 and 668.39 s,
tests 521.03 and 310.68 s, other work 79.52 and 85.93 s. Parts 2 and 4
had matching CPU models across arms. CPU placement differed elsewhere,
so the difference in maxima includes machine variation. For each job
the JUnit testcase names matched its logged passes, with no failures or
skips. In both arms the sorted union with multiplicities matched the
unfiltered 3,723 names from job 150617848164 on the same compiler sources.
Part 1 missed five minutes by 6 s.

### Checks on the comparison

The unit-part checks in `.github/shard-tests.pl` read libtest's own list
and use exact names. On the old distribution the synthetic listing
without a required reader was accepted
([48969541040](https://github.com/Ming-Research/Whitefoot/actions/runs/48969541040))
and the complete listing gave the wrong first part
([48969535340](https://github.com/Ming-Research/Whitefoot/actions/runs/48969535340)).
The longer cycle failed the selected distribution's second part
([48970591375](https://github.com/Ming-Research/Whitefoot/actions/runs/48970591375)).
The two compiler submakes both lacked the hosted setting before the
change ([48969537837](https://github.com/Ming-Research/Whitefoot/actions/runs/48969537837)).
Selecting by Actions and Linux alone also changed a self-hosted build
([48970107363](https://github.com/Ming-Research/Whitefoot/actions/runs/48970107363)).

[Run 48970870594](https://github.com/Ming-Research/Whitefoot/actions/runs/48970870594/job/150621142484)
exercised seven deliberate changes to the checks' inputs or implementation.
The tests detected three unit parts, the build setting reaching a whole
unit group or the corpus group, accepting a duplicate, accepting short
results, losing a failing child's status and moving new repair tests to
part 3. Both unmodified checks passed in the same job.

## Can bounded parallel checks shorten the two shared initializations?

Measure the corpus initializer and its case walk in part 1, the active
and draft repair checks in part 2, and the whole test stage in each.
The time libtest reports for several readers can include the same wait.
Compare the current fixed chunks of cases with the compiler's ordered
worker helper, and the sequential single-source repairs with the same
helper running one pair per item. Leave module and library checks alone.
Keep each part on one hosted executable with two fresh processes and
scratch roots. Reverse the order on a second host. Reject a change if
the tests or their outcomes differ, or if either its own measured work
or its whole test stage fails to fall in both orders. Include a cold
build per host. This measures the test stage with instrumentation.
Any selected change still needs a complete job comparison.

### Repair checks on December 12

[Run 48971407940](https://github.com/Ming-Research/Whitefoot/actions/runs/48971407940)
at `f66e0b291` compared the original `checked` loop against
`crate::in_parallel` around the same guarded single-source check. Both
orders passed the same 1,266 tests per process. The ordered results and
printed diagnostics for the 439 active and 27 draft pairs matched byte
for byte. The initializer timers cover `checked` alone. The test stage
includes all the other work of part 2. Times in seconds are ordinary /
parallel after one cold build on each host.

| Job | CPU | First | Build | Active | Draft | Test stage |
|---|---|---|---:|---:|---:|---:|
| 150622868228 | 9V74 | ordinary | 148.80 | 28.76 / 29.69 | 2.92 / 1.64 | 101.38 / 103.26 |
| 150622868010 | 6975P-C | parallel | 146.37 | 25.80 / 25.53 | 2.70 / 1.34 | 87.49 / 89.33 |

The draft pairs alone finished sooner in both orders. The whole part
took longer in both, so keep the sequential loop.

### Corpus checks on December 12

Part 1 in the same run replaced contiguous chunks with the existing
ordered worker helper for the case walk. Both arms checked 3,237 cases
and passed the same eleven tests. The inner timer covers `over_cases`,
the outer one the body of the shared initializer in `kernel_corpus.rs`.
Seconds below are fixed chunks / worker assignment. Both verbose builds
showed `-C opt-level=3 -C lto=off` and `-C debug-assertions=on`, with
no incremental directory. The gate profile also sets overflow checks.

| Job | CPU | First | Build | Walk | Initializer | Test stage |
|---|---|---|---:|---:|---:|---:|
| 150622868384 | 6975P-C | fixed | 151.19 | 58.10 / 50.89 | 58.11 / 50.90 | 71.11 / 63.89 |
| 150622868325 | 7763 | worker | 180.98 | 85.30 / 78.22 | 85.32 / 78.24 | 104.46 / 97.53 |

Use the ordered helper in `over_cases`. Each worker takes the next
case when free and results return in input order. The walk and the full
test stage both fell in both orders. The second caller is the separate
certificate check in part 3. The initial screen did not time it.

Repeat the complete eight-job comparison against `b98b807f7` with the
same criteria and the arms listed in reverse order. Compare the
certificate check against the unchanged fixed-chunk implementation
on the same executable as well. Require the same case selection,
results and assertions. Report any cost in part 3 separately and keep
the worker change only if the complete unit family still improves.

### Certificate checks on December 12

[Job 150625210577](https://github.com/Ming-Research/Whitefoot/actions/runs/48972160111/job/150625210577)
on EPYC 9V45 built the instrumented library tests at `f66e0b291` in
128.01 s. Four fresh processes ran the same exact certificate test
on that executable. Each walk returned 118 records and the comparison
against the old checker and the target passed every time.

| Assignment in run order | Walk (s) | Test command (s) |
|---|---:|---:|
| Fixed chunks | 7.93 | 8.11 |
| Ordered workers | 4.21 | 4.31 |
| Ordered workers | 4.20 | 4.31 |
| Fixed chunks | 7.98 | 8.11 |

The second caller also improved in both orders. This test ran alone.
The timings exclude contention from other tests in part 3.

### Cold unit jobs with the ordered walk on December 12

[Run 48972160111](https://github.com/Ming-Research/Whitefoot/actions/runs/48972160111)
at `46fdcf6dd` repeated the first cold comparison with the candidate
listed first. The eight jobs used separate runners with Ubuntu 24.04
image 20261129.29.1. Each log confirmed checkout of `b98b807f7` or
`9312f884d`. Both revisions used the same test inputs and production
compiler. The candidate combined reader grouping, the 2,3,4 cycle,
local ThinLTO off and the ordered case walk. All steps passed on
attempt 1, including the budget verdict and JUnit upload. The times
use the same definitions as the first comparison. The separate
certificate experiment above is outside the four jobs of each arm.

| Arm | Part | Job | CPU | Job s | Build | Tests | Other | Passes |
|---|---:|---|---|---:|---:|---:|---:|---:|
| Baseline | 1 | 150625210726 | 6975P-C | 324 | 206.61 | 94.01 | 23.38 | 931 |
| Baseline | 2 | 150625210862 | 9V45 | 266 | 167.76 | 86.00 | 12.24 | 931 |
| Baseline | 3 | 150625210910 | 7763 | 453 | 257.62 | 180.17 | 15.21 | 931 |
| Baseline | 4 | 150625210728 | 6975P-C | 338 | 193.53 | 120.74 | 23.73 | 930 |
| Candidate | 1 | 150625210953 | 8573C | 294 | 190.36 | 86.92 | 16.72 | 11 |
| Candidate | 2 | 150625210856 | 6975P-C | 273 | 156.12 | 90.95 | 25.93 | 1266 |
| Candidate | 3 | 150625210945 | 7763 | 305 | 190.29 | 96.39 | 18.32 | 1223 |
| Candidate | 4 | 150625210788 | 8573C | 227 | 153.78 | 59.59 | 13.63 | 1223 |

The maximum fell from **453 to 305 s**. Part 3 on EPYC 7763 was
longest on both sides. The sum fell from 1,381 to 1,099 s (23.02 to
18.32 job-minutes). Build totals fell from 825.52 to 690.55 s and
tests from 480.92 to 333.85 s. Other time rose from 74.56 to 74.60 s.
Part 2 took 7 s longer, including 13.69 s more outside the two stages.
Only part 3 matched CPU models. These are observed family totals,
and the difference between the two cold comparisons cannot isolate
the worker change. The two order comparisons above measure it directly.

Each JUnit file's test names matched the logged passes for its job.
Neither arm had failures, errors or skips. Sorting each four-file
union without deduplication gave exactly the 3,723 distinct names in
the unfiltered libtest listing from job 150617848164. The only change
under `compiler/` or `tests/` since that listing at `243c175c3` in
the candidate was the body and comment of `over_cases`. All eleven
corpus readers ran in part 1, all 43 pinned repair tests in part 2
and the separate certificate check in part 3.

Keep the change under the unit comparison criteria. Part 3 spent
286.68 s building and testing and 18.32 s on the rest, finishing
5 s above 300 s. The longest individual test there was
`generated_flows_close_incrementally_like_the_complete_closure`
at 26.006 s, overlapping other tests. This comparison establishes
no five-minute bound. The later main merge at `95ee9bcc1` added
three conformance cases and edited a fourth. Both timed revisions
precede those inputs.

All eight jobs stayed within the existing stage budgets. The build,
unit part and combined check keep their existing labels. No CPU class
has the 20 runs of the new execution needed to tighten those rows.
`recompute` in `.github/recompute-time-budgets.py` leaves a row
unchanged when no class qualifies.
