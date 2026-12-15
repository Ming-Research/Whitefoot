# A Lean file that takes all of the runner's memory in the proof check

The check `proof` (`.github/proof-check.sh`, run by `proof.yml` and by the `proof` job of `fast.yml`) builds the Lean
models with `lake build` on a GitHub-hosted runner. This record asks what happens there when one Lean file needs more
memory than the runner has, and how the check can fail and name that file instead (item 1206).

## What happened (2026-12-15)

Two runs of the fast workflow's check `proof` for item 1175 ended with no result:

| Run | Commit checked | Step `proof` | Later steps |
|---|---|---|---|
| 49491059251 | `b09f9b1f4` | 07:47:23 to 07:47:48, failure | skipped, also those with `!cancelled()` |
| 49491378236 | `e48e0c255` | 07:49:30 to 07:50:10, failure | skipped, also those with `!cancelled()` |

The step and job times are from the runs' public job lists (`GET /repos/Ming-Research/Whitefoot/actions/runs/<run>/jobs`).
Each job's only failure annotation is "Process completed with exit code 143." The job page also shows "The runner has
received a shutdown signal", as item 1175's record says. Both commits have the same `proof/`. The commit is the one
named in the engine's `timed` table for the run; the run's own `head_sha` is the commit of `main` whose workflow file
ran. Exit code 143 is a TERM (`.github/run-check.pl` reports a TERM as 143). The step was not stopped by
`run-check.pl`'s deadline, which is 900 s in that job. The job ended as a cancelled job does: the runner was still able
to skip the later steps and complete the job.

Item 1175's record (`research/investigations/places-and-progress/FIRST-CASE-PROOF.md` on its branch, "Measurement 3")
found the file that caused it. Commit `73d3476c8` differs from `e48e0c255` in `proof/` only by replacing one theorem
of `proof/Fixtures/ArrivalOrderProbe.lean`, `newestFirst_execution`. In that commit the file builds to its end (run
49492274377, whose exit 1 is the file's own reports, which are written as error messages). A commit with no such file
passes (`4de08e6aa`, run 49492278960). The theorem states `Execution` of a closed list of 29 machines. Its proof is a
term the elaborator must compare with that statement.

What was not known: that memory was what ran out, and which mechanism can stop such a file without stopping the
runner.

## What Lean 4.35.0 and Lake provide (source, not measured)

- `lean -M`/`--memory=<MiB>` sets the runtime's limit (`src/Lean/Shell.lean`, `Internal.setMaxMemory`). The runtime
  checks it only in `check_memory`, called from the C++ `check_system` (`src/runtime/interrupt.cpp`), once every 200
  calls on each thread, against the process's peak and then current RSS (`src/runtime/memory.cpp`). C++ code calls
  `check_system`; Lean code such as `Meta.isDefEq`, which checks heartbeats, does not.
- Lake's `weakLeanArgs` passes arguments to `lean` for each module without changing the module's trace
  (`src/lake/Lake/Config/LeanConfig.lean`). Lake logs `Lean exited with code N` for a `lean` that exits with a code
  other than 1 or without an error message (`src/lake/Lake/Build/Actions.lean`, `compileLeanModule`). It also logs the
  module as failed.

## Questions and criteria (written before measuring)

The instrument is [proof-memory-probe.sh](proof-memory-probe.sh). A commit of the measurement puts it in place of
`.github/proof-check.sh` and names its mode in `.github/proof-memory-mode`. The fast workflow's check `proof` then runs
it on a hosted runner. Each phase runs in a cgroup v2 child of the root whose `memory.max` is MemTotal minus 2 GiB and
whose `memory.swap.max` is 0. A sampler reads each process's peak RSS every 0.1 s. The report goes out as check
annotations.

1. **Is the stop memory?** The tree of `b09f9b1f4` is built by `lake build` in the cgroup (mode `probe`). The answer is
   memory if the cgroup records an OOM kill (`memory.events` `oom_kill` at least 1), the sampled peak of the `lean`
   compiling `Fixtures/ArrivalOrderProbe.lean` reaches at least 90% of the limit, and the job ends through its own
   step rather than a runner shutdown. The answer is not memory if the build ends without that kill, or if the runner
   shuts down again while the cgroup is below its limit. Anything else is unexplained and is reported as such.
2. **Which limit makes the file a failed stage that names it?** On the same tree:
   (a) the cgroup of question 1 around the whole build;
   (b) RLIMIT_DATA of 4 GiB (`ulimit -d`) on each process of `lake build Fixtures.ArrivalOrderProbe`, after (a)
   (mode `probe`);
   (c) Lean's `--memory=4096` for every module of the library `MachineFixtures`, given by `weakLeanArgs` (mode
   `lean-memory`).
   A candidate passes if the step ends by itself, the build exits non-zero, and the build's output names
   `Fixtures/ArrivalOrderProbe` as a file or a module. A candidate that passes and also prints a Lean error at
   `file:line:column` reports more than one that names only the module.
3. **How much memory does the model itself need?** `main`'s `proof/` at `f4f438101` is built from nothing, and each of
   the six stages runs in a cgroup (mode `normal`). For each stage the record keeps the cgroup's peak, and for each
   process its peak. A limit on the whole check is usable only if the largest stage peak is at most half of it. A
   limit of L on each process is usable only if L is at least twice the largest peak of one `lean` process, and if L
   times the most `lean` processes seen at once stays under the whole check's limit.

The kernel's OOM log and the state of `systemd-oomd` are recorded as well. They are for the record only and decide
nothing.

## Results

Not yet measured.
