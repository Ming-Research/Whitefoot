# Five minutes for the longest job before a merge

For #851, can the same checks run with the longest job under 300 s,
without increasing total runner time or moving the wait to another job?
Count a run shared by several changes once. Separate the maximum job
duration per round, the sum of job durations, and elapsed time including
queues and dependent jobs. Keep rounds with and without the I/O and
sanitizer jobs separate.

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
   shorten the cold build? Compare two jobs with the default on one
   runner, using separate targets and the same locked dependencies. If
   only two processors are available there is no contrast. Reject this
   lever if the build does not shorten. The [earlier trial](time-budgets.md#tried-and-withdrawn-the-windows-build-on-every-processor)
   compared different runners.

These first pairs screen ideas. They exclude setup from the comparison,
prefetch dependencies, and time the Windows build alone. The second
build can benefit from a warm filesystem. Repeat promising pairs in
reverse order and check the whole jobs before crediting a gain.
