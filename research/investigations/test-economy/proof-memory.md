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

## Results of questions 4 to 6 (2026-12-15)

The first batch of these runs (commits `22b7d5525` to `b0bc11ddb`) ran no phase: the instrument compared its whole mode
line, not its first word, with the mode names. Commit `1ef260fa5` corrected that, and the second batch, below, ran
each phase. Each job is the `proof` job of the fast workflow run named.

| Mode | Commit | Run, job | Runner | Outcome |
|---|---|---|---|---|
| `hog 15360 none 0` | `e9fe06ff0` | 49535850301, 152511831525 | not reported | runner stopped |
| `hog 16384 none 0` | `78f721490` | 49535852604, 152511836803 | not reported | runner stopped |
| `hog 17920 none 0` | `f97ba0c7f` | 49535858204, 152511864824 | not reported | runner stopped |
| `hog 15360 2048 max` | `01bf8446a` | 49535863242, 152511875334 | Xeon 6975P-C, zram, MemTotal 15,701 MiB | killed by the kernel's global OOM killer |
| `hog 15360 2048 max`, second run | `4917fab51` | 49535868109, 152511888767 | Xeon Platinum 8573C, swap file, MemTotal 15,982 MiB | completed |
| `hog 17920 2048 max` | `dc7bc8b16` | 49535874908, 152511909329 | a swap-file runner (inferred below) | killed by the cgroup |
| `hog 15360 1024 0` | `5b628666f` | 49535879491, 152511924182 | Xeon 6975P-C, zram, MemTotal 15,701 MiB | killed by the cgroup |

**4. With no limit, every size stopped the runner.** In all three jobs the step `proof` started (12:05:39 to
12:05:40) and never ended. Each job's only annotation is "The job has exceeded the maximum
execution time of 20m0s", and the engine cancelled the run at 25 minutes. The runner did not report again, so these
jobs left no report and no result. This is a second way a runner with no limit is lost, beside the shutdown signal of
runs 49491059251 and 49491378236. Neither gives a result. The smallest size measured, 15 GiB, is about 1.4 to 1.7 GiB
above the limit of MemTotal less 2 GiB (13,653 to 13,940 MiB on these runners). So the band of builds that the limit
fails and that might pass with no limit is at most that wide. Whether a build within it passes with no limit is not
measured. Every build that needs 15 GiB or more lost the runner here.

**5. Swap in the cgroup is safe on one kind of runner and not on the other.**

- *zram runner, 15 GiB.* The cgroup filled its 13,653 MiB and then 3,019 MiB of swap. MemAvailable fell to 0 MiB. The
  kernel's global OOM killer, not the cgroup's, killed the hog ("constraint=CONSTRAINT_NONE … global_oom … Killed
  process 2325 (perl)"). zram keeps the pages it swaps in RAM outside the cgroup, and this data cannot be compressed.
  The job ended by itself, so the runner survived, but with no memory left.
- *Swap-file runner, 15 GiB.* The hog completed: 1,513 MiB went to swap, the least MemAvailable was 1,139 MiB, and the
  phase took 83 s. The same size took 36 s in a cgroup with no swap and a 1 GiB reserve, which killed it.
- *17.5 GiB.* Swap filled (3,071 MiB). The cgroup killed the hog and then also `timeout`, a second, small process of
  the phase (`oom_kill 2`). The least MemAvailable was 1,151 MiB. The report's first lines are lost. The runner is
  inferred to be a swap-file one: the sampled peak of 13,912 MiB is above the zram runners' limit of 13,653 MiB, and
  the kill was the cgroup's, not the global one.

By the criterion swap stays off: one of the two 15 GiB runs did not complete and left the machine no memory. A job
cannot choose its kind of runner. On a swap-file runner swap would have let a build of up to about 16.6 GiB pass (13,934 MiB plus 3,071 MiB), but
slowly, and the same commit would then fail on a zram runner. Above that, the cgroup's kill can take a second process
with it. In a build that process could be Lake itself, which then reports no file.

**6. A 1 GiB reserve leaves too little.** The cgroup killed the hog at 14,677 MiB, and the job ended by itself, but
the least MemAvailable was 203 MiB, under the criterion's 0.5 GiB. The reserve stays 2 GiB. With it, the least
MemAvailable seen in this record is 1,139 MiB.

## What was built from this record

Answer (a) of question 2, with no swap and the reserve of 2 GiB, is `.github/proof-check.sh`'s memory limit on each
stage (item 1206). Its tests are the memory section of `.github/test-proof-check.sh` and the stopped-`lean` cases of
`.github/proof-summary.pl --self-test`. The hosted runs of the check `proof` on a commit holding both this change and
the `proof/` of `b09f9b1f4` are named in the item's report.

## `SecondCaseProof/Parses.lean` reaches the limit (2026-12-22)

Question (item 1737): the check `proof` stops `Whitefoot.SecondCaseProof.Parses` at its memory limit. How much
memory does that module need, and what runs beside it?

**The failed runs.** The logs of runs 51043939184, 51061494477, 51079580274, 51082186789 and 50822965621 each show
the build stage reaching 13,653 MiB on a Xeon 6975P-C and the kernel stopping that module (`Lean exited with code
137`). Run 50822965621 is `proof.yml` on `b73af16ca`, whose rerun passed (50824800902), so that unexplained failure
had the same cause. Run 51087839293 (EPYC 7763, limit 13,935 MiB) passed with a build stage of 1,226.6 s, under the
fast check's 1,260 s stop.

**What runs beside it.** A temporary workflow (commit `b5d6fb65a`, run 51106353236, EPYC 9V45) checked out the failed
commit `bb6b28a8e`, restored main's cache and ran the check while a sampler (`proof-module-memory.py` at that commit)
read each `lean` process every 0.2 s. It rebuilt 734 of 926 modules and passed, with a stage peak of 9,012 MiB.
Peak anonymous and resident memory of one process, in MiB (resident includes mapped `.olean` files, which processes
share):

| Module | Anonymous | Resident |
|---|---|---|
| `Whitefoot/SecondCaseProof/Parses.lean` | 6,891 | 8,538 |
| `Fixtures/SecondCaseWalk.lean` | 4,645 | 6,376 |
| `Whitefoot/TypeProof/InputArgumentRefine.lean` | 3,571 | 4,208 |
| `Whitefoot/FirstCaseWalk.lean` | 3,426 | 4,979 |
| `Whitefoot/FirstCaseDivisionWalk.lean` | 2,765 | 4,311 |
| `Whitefoot/OverlapCaseProof/Judged.lean` | 2,419 | 3,959 |

While Parses ran in that build, the sum of anonymous memory peaked at 7,602 MiB: Parses 6,891,
`OwnProofs/Overlap` 324, `Fixtures/Lowering` 255, `Fixtures/RowsRealized` 132. The largest sum of the build,
8,316 MiB, was without Parses (the two first-case walks, `Judged` and `FirstCaseProof/Division`). Which modules
overlap is the scheduler's, so a failed run had a heavier set beside Parses than this one (inferred).

**Where its memory goes.** `lake lean` on copies of the module, peak resident memory and wall time (runs 51106353236,
EPYC 9V45, and 51111136321, Xeon 6975P-C; absolute times of the two are not comparable):

| Copy | Run | Peak (MiB) | Time (s) |
|---|---|---|---|
| imports only | first | 1,749 | 1.5 |
| `unboundBytes_lines` alone | first | 8,530 | 27 |
| `secondFacts` alone | first | 2,577 | 8 |
| `unboundFacts` alone | first | 2,541 | 8 |
| the module as it is, two runs | first | 8,530 | 37 to 39 |
| with `set_option Elab.async false`, two runs | first | 8,522 | 37 |
| `unboundBytes_lines` through a per-line lemma | second | 2,329 | 4 |
| the whole module with that lemma | second | 2,580 | 17 |
| `OverlapCaseProof/Judged.lean` as it is | second | 3,957 | 38 |
| `Judged` with that lemma | second | 2,170 | 16 |

The memory is one theorem: `decide +kernel` on `unboundBytes = linesBytes secondCaseUnboundLines` makes the kernel
join every line into one string and decode it. `Elab.async false` does not change the peak. Rewriting with
`linesBytes ls = ls.flatMap (fun l => bytesOf l ++ [10])` first leaves the kernel to decode one line at a time.
`exact rfl` instead stops at the maximum recursion depth.

**The change.** `linesBytes` in `proof/Whitefoot/FirstCase.lean` is now defined as that per-line expression, which is
equal to the old one for every list, so no theorem's statement or proof changes. A temporary workflow (commit
`d8cc58cfa`, run 51113387460, Xeon 6975P-C, limit 13,653 MiB) restored main's cache and ran the check on the changed
tree under the same sampler. It was a wide rebuild: 213 of 945 modules, estimated 356 s. The build stage passed in
355 s with a stage peak of 7,199 MiB.

| Module | Anonymous before | Anonymous after | Resident after |
|---|---|---|---|
| `Whitefoot/SecondCaseProof/Parses.lean` | 6,891 | 939 | 2,587 |
| `Whitefoot/OverlapCaseProof/Judged.lean` | 2,419 | 623 | 2,163 |

The two builds rebuilt different trees on different hosts, so only the per-module columns are compared. In the
changed tree the heaviest single processes are `Fixtures/SecondCaseWalk.lean` (4,643 MiB anonymous),
`FirstCaseWalk` (3,429), `FirstCaseDivisionWalk` (2,762), `FirstCaseProof/DivisionClosure` (2,717) and
`FirstCaseProof/FactsClosure` (2,664). Four of these running at once would come near the limit; in this build the
largest sum was 6,448 MiB.

## One module stopped in divided builds (2026-12-31)

In runs 53089194872 and 53091766607 (`1ff13c92e3`) the full check ended with exit code 137 for
`Fixtures.SecondCaseJoint`. In the second run four parts report that code, and only one of them also reports reaching
its limit, of 13,934 MiB. `.github/proof-share.pl` gives a machine the exit status of the machine that built the
module, so the other three repeat that one stop.

Run 53095030502 compiled the module alone on a hosted runner, over the build of each commit, and read the process's
peak RSS with `/usr/bin/time`. The RSS counts the mapped files of the imports.

| What is compiled | `8a940baf8d` (main) | `1ff13c92e3` |
|---|---|---|
| the module as it was | 9,257 MiB | 8,750 MiB |
| its imports and definitions, without a walk | 3,472 MiB | 3,309 MiB |
| the walk with both kinds of evidence | 9,218 MiB | 9,086 MiB |
| the walk with the evidence of the rows alone | 6,096 MiB | 5,955 MiB |
| the walk with the evidence of the history alone | 7,745 MiB | 7,604 MiB |

The walk is now checked in two modules, `Fixtures/SecondCaseNodes.lean` for the rows and `Fixtures/SecondCaseJoint.lean`
for the history, and `walk_join` gives the whole walk. The second imports the first, so the two do not run at the same
time. Above the imports, the largest need of one process falls from about 5.6 GiB to about 4.2 GiB. Each figure is one
compilation. This lowers what the module adds to a build; it does not bound what Lake runs beside it.
