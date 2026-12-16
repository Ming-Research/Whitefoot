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
