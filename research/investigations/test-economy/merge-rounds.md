# Merge rounds with all four CI speedups

## Comparison and criteria

Work #1073 measures the combined effect of the unit, receipt, Windows I/O
and sanitizer changes. The question is whether they cut the time people
wait for a complete merge check without increasing runner occupancy or
leaving a job at five minutes.

Compare two arms at a single pinned candidate revision with the current
test and case inventory. The control restores the previous execution
steps for the four changes. Keep other workflow steps, including result
upload and scope selection, on the same revision. Apply the control only
in the jobs that execute the checks after scope selection.

| Area | Control execution |
|---|---|
| Unit | The previous unit assignment and gate build settings, with the `over_cases` walk divided into fixed contiguous chunks that different workers check in parallel. |
| Corpus receipts | The previous corpus assignment and sequential shared-cache walk in reverse and then forward manifest order. |
| Windows I/O | The previous Cargo settings and the native and program checks in series, using the same checks and link modes. |
| Sanitizers | LLVM installation completes before the Cargo invocation, and each shard walks its cases in order with one worker. |

Use the production workflow job inventory and setup on GitHub-hosted
runners. Each arm checks the same representative paths with respect to
the same base. The wide scope includes both I/O and sanitizer jobs and
the narrow scope skips both. Run three pairs per scope and alternate
which arm starts first. Verify each arm's case membership, test verdicts,
and job inventory, including the scope and results jobs. Record runs
with missing jobs, unintended scope or failed checks and exclude them
from the passing pairs.

For each round, take the maximum and sum of job durations from start to
completion, including setup and results. Measure elapsed time from the
creation of the first job to the completion of the last, including runner
queues and dependent jobs. Record the run, attempt, checked revision,
runner CPU and image where available, and the longest job. Report the
three measures separately. The candidate passes the target when every
longest job is below 300 seconds, the median sum does not increase and
the median elapsed time drops in each scope. Report the actual values
for every miss. The older complete rounds in [the initial study](merge-jobs.md)
provide historical context for the paired comparison.

The focused sanitizer comparison retains each conformance shard's input
and both executable modes. A positive comparison has complete coverage,
the same verdicts, one cold Rust build per job, installer and Cargo work
that actually overlap, and a shorter candidate job on a comparable runner.
Report CPU or image differences with any limit they place on attribution.

## Results on 2026-12-16

Every replay checked `6ca8291f9634096b72f2b98e915a8ac613b1da93`.
The workflow definitions were pinned separately for the wide runs at
[`f253ed1bc`][wide-candidate] and [`394cc1d0a`][wide-control] and
the narrow runs at [`d68b8ed37`][narrow-candidate] and
[`17b615606`][narrow-control], with the candidate listed first in each
scope. The control applies its gate patch after group selection. The
patch restores the fixed-size contiguous slices and one scoped thread
per slice from `b3482243b^1`. It restores receipt traversal and corpus
assignment from `973459eac^1`, including the shared-cache walk backward
then forward. The Windows control uses the earlier sequential steps
from `bc18acd9f^1` with the current explicit Rust setup. The sanitizer
control completes LLVM installation before Cargo and sets the shard's
worker count to one. Both arms use the pinned revision's case sources,
assertions, and result jobs.

The replay invokes the engine's six merge workflows on GitHub-hosted
runners through the same trial-branch push mechanism. It feeds the
production scope rules one representative changed path against the pinned
revision. The wide scope uses `compiler/tests/conformance/adapter.rs`.
The narrow scope uses this research record. Both paths leave the proof
and map sanitizer scope decisions with only their scope and result jobs
to run. The campaign alternates which arm runs first in each scope.
An [early preflight][preflight] on `f1e18271d` was excluded because
GitHub rejected workflow expressions in Gate, proof and map sanitizers.
The table uses complete first attempts after the expression fix in
`f253ed1bc`.

Each arm had 36 successful jobs in a wide round and 26 in a narrow round.
The corresponding first-attempt job inventories and conclusions agreed.
Comparing the multisets of test names and verdicts printed by the
harnesses gave 4,005 matching entries per Gate replay, 34 per wide I/O
replay, and 426 per wide sanitizer replay. The sanitizer running-case
inventory check below separately reads the actual child launches.

All times in the table are seconds. Longest is the maximum of job
completion minus job start. Runner total sums those durations. Elapsed
starts at the first job's creation and ends at the last completion.
The [job timestamps](merge-round-jobs-2026-12-16.tsv) contain all six
run IDs for each row, including the skipped jobs. The end of each round
was the Gate verdict job. Its queue was 43 seconds in wide candidate 1
and 2 or 3 seconds in every other round. The longest individual queue
was 69 seconds for [corpus rest in wide candidate 3][queue].

| Scope | Pair | Arm | Longest job | Longest | Runner total | Elapsed |
|---|---:|---|---|---:|---:|---:|
| Wide | 1 | Control | [Unit 4 of 4][wc1] | 447 | 5,638 | 505 |
| Wide | 1 | Candidate | [Unit 2 of 4][wa1] | **330** | 4,596 | 412 |
| Wide | 2 | Control | [Windows I/O][wc2] | 363 | 5,702 | 413 |
| Wide | 2 | Candidate | [Unit 3 of 4][wa2] | 284 | 4,462 | 333 |
| Wide | 3 | Control | [Unit 4 of 4][wc3] | 460 | 5,835 | 517 |
| Wide | 3 | Candidate | [Corpus receipts][wa3] | **312** | 4,424 | 399 |
| Narrow | 1 | Control | [Unit 2 of 4][nc1] | 421 | 2,965 | 477 |
| Narrow | 1 | Candidate | [Corpus receipts][na1] | **314** | 2,485 | 376 |
| Narrow | 2 | Control | [Unit 1 of 4][nc2] | 432 | 3,020 | 481 |
| Narrow | 2 | Candidate | [Unit 2 of 4][na2] | **328** | 2,494 | 382 |
| Narrow | 3 | Control | [Corpus receipts][nc3] | 366 | 2,842 | 413 |
| Narrow | 3 | Candidate | [Unit 4 of 4][na3] | 293 | 2,354 | 340 |

The wide median runner total fell from 5,702 to 4,462 seconds and median
elapsed from 505 to 399 seconds. The narrow median runner total fell from
2,965 to 2,485 seconds and median elapsed from 477 to 376 seconds. Two
candidate rounds in each scope missed the strict 300-second maximum,
as marked above. All four misses were in the Gate matrix. The maximum
sanitizer job duration was 229, 244 and 264 seconds in the three wide
candidate rounds, compared with 340, 353 and 303 in the controls.

### Sanitizer jobs

Nine same-job pairs landed on the same CPU model and Ubuntu 24.04 image
`20261129.29.1` within their respective rounds. These candidate jobs
took 39 to 97 fewer seconds including setup. Pair members still ran on
different instances of the hosted runner. [Job timestamps and host data](merge-round-jobs-2026-12-16.tsv)

The candidate installed LLVM during the Rust build in the timestamped
[wide pair 1 TSan][overlap-1], [wide pair 2 ASan][overlap-2], and
[wide pair 3 ASan][overlap-3] jobs. In each job the installation status
file was written after Cargo started and before it exited. After the
toolchain validation step the test invocation reused the executable,
with Cargo reporting 0.01 seconds of preparation. On the later
[production recipe replay][sanitizers-current], all eight jobs and the
timing-file collection passed, and the eight jobs took 185 to 276 seconds.
The [replay with the corrected installer deadline][sanitizers-deadline]
also passed all eight jobs and the timing-file check. Each recipe ran
the corpus executable from its build step. The [shared Make recipe
replay][sanitizers-make] confirmed reuse and timing collection for ASan
programs and a TSan conformance shard after both paths adopted the
same Cargo command.

The first [instrumented shard run][shard-validation] matched each child
launch against its independently selected manifest entry for both
sanitizers. The three shards ran 292, 293, and 288 cases per sanitizer
in both ordinary and parallel modes. Removing one child record failed
each shard's inventory check. A second [instrumented run][overlap-validation]
measured from `ProgramChild::spawn` returning to `wait_with_output`
returning. Those intervals overlapped for independent cases by 5.1 ms
in ASan and 1,005.1 ms in TSan. The end timestamp includes reaping and
output collection. The [programs and failure controls][programs-validation]
matched all 210 selected test results including an ignored test. They
also observed installer status 37, Cargo status 101, a failing test
status 101, and the report scanner failing after a successful test
invocation that contained a UBSan report. In the [job-level controls][prerequisites],
the installer failure stopped the toolchain check and the Rust compile
error stopped the Cargo build. Both jobs failed and skipped the
`Sanitized corpus` step.

The new Cargo-build budget uses the successful build stages of the three
wide candidate rounds. The Linux rule adds the maximum's distance above
the median to 1.1 times the maximum, then rounds up to 5 seconds. The
owner-added Xeon columns use the largest class budget when it exceeds
their calculated values.

| CPU class | Samples | Median (s) | Maximum (s) | Row (s) |
|---|---:|---:|---:|---:|
| EPYC 7763 | 2 | 136.895 | 138.47 | 155 |
| EPYC 9V74 | 4 | 114.19 | 132.60 | 165 |
| EPYC 9V45 | 2 | 92.555 | 95.91 | 110 |
| Xeon 8573C | 1 | 142.03 | 142.03 | 165 |
| Xeon 6975P-C | 15 | 108.29 | 110.29 | 165 |

[wide-candidate]: https://github.com/Ming-Research/Whitefoot/commit/f253ed1bc648856764b40576af27f2db3a7b346c
[wide-control]: https://github.com/Ming-Research/Whitefoot/commit/394cc1d0a29a615e83ca9773ef4754d6691f0b14
[narrow-candidate]: https://github.com/Ming-Research/Whitefoot/commit/d68b8ed37eaede279a954974ddfd077e6f28d7d7
[narrow-control]: https://github.com/Ming-Research/Whitefoot/commit/17b615606f7da33846767c7229feef6e77d54b08
[preflight]: https://github.com/Ming-Research/Whitefoot/actions/runs/49777827356
[queue]: https://github.com/Ming-Research/Whitefoot/actions/runs/49790950517/job/153398350114
[wc1]: https://github.com/Ming-Research/Whitefoot/actions/runs/49780503768/job/153362501493
[wa1]: https://github.com/Ming-Research/Whitefoot/actions/runs/49778983590/job/153357196195
[wc2]: https://github.com/Ming-Research/Whitefoot/actions/runs/49785362635/job/153378980330
[wa2]: https://github.com/Ming-Research/Whitefoot/actions/runs/49786864012/job/153384334735
[wc3]: https://github.com/Ming-Research/Whitefoot/actions/runs/49792343225/job/153403165119
[wa3]: https://github.com/Ming-Research/Whitefoot/actions/runs/49790950517/job/153398350183
[nc1]: https://github.com/Ming-Research/Whitefoot/actions/runs/49782191043/job/153368338681
[na1]: https://github.com/Ming-Research/Whitefoot/actions/runs/49783869276/job/153374180431
[nc2]: https://github.com/Ming-Research/Whitefoot/actions/runs/49789343791/job/153392822527
[na2]: https://github.com/Ming-Research/Whitefoot/actions/runs/49788001343/job/153388265631
[nc3]: https://github.com/Ming-Research/Whitefoot/actions/runs/49794200880/job/153409520525
[na3]: https://github.com/Ming-Research/Whitefoot/actions/runs/49795672521/job/153414654341
[overlap-1]: https://github.com/Ming-Research/Whitefoot/actions/runs/49778983662/job/153357070270
[overlap-2]: https://github.com/Ming-Research/Whitefoot/actions/runs/49786863982/job/153384171327
[overlap-3]: https://github.com/Ming-Research/Whitefoot/actions/runs/49790950516/job/153398173159
[sanitizers-current]: https://github.com/Ming-Research/Whitefoot/actions/runs/49797012740
[sanitizers-deadline]: https://github.com/Ming-Research/Whitefoot/actions/runs/49803286090
[sanitizers-make]: https://github.com/Ming-Research/Whitefoot/actions/runs/49805962198
[prerequisites]: https://github.com/Ming-Research/Whitefoot/actions/runs/49803285894
[shard-validation]: https://github.com/Ming-Research/Whitefoot/actions/runs/49776183614
[overlap-validation]: https://github.com/Ming-Research/Whitefoot/actions/runs/49797012408
[programs-validation]: https://github.com/Ming-Research/Whitefoot/actions/runs/49777827935/job/153352972150
