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

## Results (2026-12-15)

Three runs of the fast workflow's check `proof`, one for each mode, on commits of item 1206's branch that were reverted
after the runs:

| Mode | Commit | Run, job | Runner |
|---|---|---|---|
| `normal` (main's `proof/` at `f4f438101`) | `1777c2b27` | 49531800804, 152497766635 | AMD EPYC 9V45, 4 processors, MemTotal 15,983 MiB, 3 GiB swap file |
| `probe` (`proof/` of `b09f9b1f4`) | `d3094e373` | 49531797665, 152497755502 | Xeon 6975P-C, 4 processors, MemTotal 15,701 MiB, 3 GiB zram |
| `lean-memory` (the same, with `--memory=4096`) | `75aaf4b0b` | 49531805080, 152497780499 | Xeon 6975P-C, 4 processors, MemTotal 15,701 MiB, 3 GiB zram |

The numbers below are from each job's first annotation (`GET /repos/Ming-Research/Whitefoot/check-runs/<job>/annotations`)
and from the end of the step's output as the engine returned it. GitHub kept only the first of the report's
annotations, and the middle of the report is in neither. The lines lost are the output lines of the RLIMIT_DATA phase
and the per-file peaks below the tenth or twelfth largest. On all three runners `sudo` worked, `/sys/fs/cgroup` was
cgroup v2 with the memory controller enabled for the root's children, the job ran in
`/system.slice/hosted-compute-agent.service`, and `systemd-oomd` was inactive.

### 1. The stop is memory

In mode `probe`, `lake build` ended by itself after 123 s with exit 1. Its cgroup recorded `oom_kill 1`, and
`memory.peak` reached the limit, 13,653 MiB. The kernel log names the process: "Memory cgroup out of memory: Killed
process 4577 (lean) total-vm:25059236kB, anon-rss:13791220kB, file-rss:1133380kB", in the cgroup `whitefoot-pm-build`.
The sampler's peak for `Fixtures/ArrivalOrderProbe.lean` was 14,575 MiB of RSS, which counts file pages that the
cgroup also counts. That is more than 90% of the limit. The file's RSS grew from 3,284 MiB to 14,555 MiB between 105 s
and 123 s of the build, about 0.6 GiB/s. Lake reported the file and went on:

```
✖ [974/975] Building Fixtures.ArrivalOrderProbe (21s)
trace: .> LEAN_PATH=… lean …/proof/Fixtures/ArrivalOrderProbe.lean -o …
error: Lean exited with code 137
- Fixtures.ArrivalOrderProbe
error: build failed
```

The step then ran its later phases and its report, and the job completed. By the criterion, the stop of runs
49491059251 and 49491378236 was memory: the same tree needs more memory than the runner has. The run in mode
`lean-memory` shows the same thing, with the same anon-rss at the kill. What sent the runner its TERM in the two
stopped runs is not shown by these runs. It was not `systemd-oomd`, which was inactive. The kernel's own OOM killer
sends KILL, not TERM. It may have been the runner's hosted agent: a guess.

### 2. Which limit makes the file a failed stage that names it

- (a) The cgroup around the whole build: **passes**, in both runs that reached it. The stop came quickly in mode
  `probe` (`memory.events` `max 313`), but in mode `lean-memory` the process stayed at the limit for about 72 s
  (`max 97300`; RSS flat at 14,582 to 14,601 MiB from 348 s to 420 s, MemAvailable 1,260 to 1,304 MiB) before the
  kill. That the kernel spent this time reclaiming file pages the process then read back is a guess. The runner went
  on in both. The least
  MemAvailable seen, 1,254 MiB and 1,279 MiB, is what the 2 GiB left outside the cgroup gave the rest of the machine.
- (b) RLIMIT_DATA of 4 GiB on `lake build Fixtures.ArrivalOrderProbe`: **fails**. The phase ended with exit 134
  (SIGABRT) after 7 s, with the cgroup's peak at 513 MiB. It stopped a process that was using an eighth of the limit,
  so the limit was reached by address space the process reserved, not by memory it used: a guess, consistent with the
  killed `lean`'s total-vm of about 24 GiB against about 14 GiB resident. Its output lines are among those lost, so whether it named
  the file is not known.
- (c) Lean's own `--memory=4096`, which Lake passed (the trace line shows `lean --memory=4096 …`): **fails**. The file
  grew to 14,614 MiB, three and a half times the limit Lean was given. The cgroup's OOM kill stopped it after 95 s,
  and Lake reported "Lean exited with code 137". This is consistent with the source, where the runtime checks the
  limit only in C++ `check_system`. Where this file's memory was allocated was not measured.

### 3. How much memory the model needs

In mode `normal`, every stage passed. The cgroup peaks were: coverage 212 MiB, build 11,392 MiB, theorems 263 MiB,
conformance 128 MiB, runs 176 MiB and syntax 167 MiB. The build took 400 s with the sampler running, which is not a
timing measurement. The least MemAvailable was 4,378 MiB, and at most 4 `lean` processes ran at once. The largest
peaks of one process were:

| File | Peak RSS (MiB) |
|---|---|
| `Whitefoot/FirstCaseWalk.lean` | 11,403 |
| `Whitefoot/SyntaxProof/Select.lean` | 8,959 |
| `Whitefoot/SyntaxProof/WorkedRender.lean` | 4,698 |
| `Whitefoot/FirstCaseDivisionWalk.lean` | 3,759 |
| `Whitefoot/SyntaxProof/TablesModel.lean` | 3,005 |
| `Whitefoot/SyntaxProof/GrammarDataKernel.lean` | 2,924 |
| every other file seen | at most 2,730 |

Neither limit meets the criterion of question 3. The build's peak is 82% of the whole-check limit of 13,935 MiB, not
at most half. A limit on each process would have to be at least 22.8 GB, twice `FirstCaseWalk.lean`, which is more
than the runner has. The criterion fails because the runner itself is nearly full, not because of the limit's value.
Main's build already uses 11.4 GB of a 16 GB machine in one file. Select.lean and FirstCaseWalk.lean overlapped from
231 s to 243 s of this build, while each was below its own peak. Had their peaks met, they would have needed about
20 GiB.

### What follows

Only a limit on the stage's processes together (a) keeps the runner running and still names the file, through Lake's
own report of the module it stopped. A per-process limit cannot do both. Lean's own option misses this file, and
RLIMIT_DATA stops at reserved address space and cannot bound four processes together. A whole-check limit of
MemTotal less 2 GiB, with no swap, changes the outcome only for a build that needs more memory than that. On these
runners such a build would otherwise use all but the last 2 GiB of the machine, and the same tree with no limit
stopped the runner twice. The headroom that question 3 asked for does not exist on a 16 GB runner, with or without a limit. That is
a matter for the model's proofs or for the runner, apart from this item.

## The cost of the limit: questions 4 to 6 (written before measuring)

A limit changes the outcome of a build that needs more than the limit but less than the point at which a runner with no
limit stops: such a build passes with no limit and fails with one. The runs above do not show where that point is.
Mode `hog MIB RESERVE SWAP` of the instrument measures it with one process that reads MIB MiB from `/dev/urandom`,
which neither zram nor the swap file can compress, at 512 MiB/s, close to the arrivals probe's 0.6 GiB/s, and keeps
it for 30 s. Each size runs in a job of its own, since a size may stop the runner. Each job has one of three outcomes:
*completed* (the hog printed `done`), *killed* (the hog ended with exit 137 and the job ended by itself), or *runner
stopped* (the step ended with exit 143 and the later steps were skipped, as in runs 49491059251 and 49491378236).

4. **Where does a runner with no limit stop?** Sizes 15, 16 and 17.5 GiB with no cgroup. The band that the limit
   costs reaches up to the largest completed size and ends below the smallest size that was killed or that stopped
   the runner.
5. **Can the cgroup allow swap?** The limit of MemTotal less 2 GiB with `memory.swap.max` `max`, for 15 GiB (twice) and
   17.5 GiB. The plan lets the stage use swap if each 15 GiB hog completes and the 17.5 GiB hog completes or is
   stopped by the cgroup (`oom_kill` at least 1), each job ending by itself with a least MemAvailable of at least
   1 GiB. Otherwise swap stays off. A result holds for the kind of runner it ran on (zram or swap file), which the
   results name.
6. **Can the runner be left less than 2 GiB?** A limit of MemTotal less 1 GiB, no swap, for 15 GiB. The plan reserves
   1 GiB if the cgroup stops the hog (`oom_kill` at least 1) and the job ends by itself with a least MemAvailable of
   at least 0.5 GiB. Otherwise it keeps 2 GiB. The 1 GiB reserve together with swap is not measured, so the plan
   takes at most one of the two changes, the one that gains more memory for a build.
