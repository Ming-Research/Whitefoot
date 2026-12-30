# Time budgets for daily and CI verification

The owner asked that every command run in daily work and every CI job finish
in a time its content justifies, and that a gate stop ordinary changes from
making them much slower. This record measures where the time goes, states
what is reasonable for each command, records the changes made to reach it and
the gate that holds it, and lists what is left.

Measurements below come from three sources, named where used:

- **Hosted CI.** GitHub-hosted `ubuntu-24.04` (four processors) and
  `macos-14` runners. The per-stage times are the `== END <label>` lines of
  gate runs 36407050293, 36481999094, 36509424729, 36520371629 and
  36545788212 on main and 36556965634 on the workflow-simplification
  branch, all 2026-09-28 to 09-29, and the six runs are of different
  revisions; the history uses all 106 successful `gate.yml` runs on main
  since 2026-09-03.
- **Local container.** The four-core Linux container this work ran in, at
  revision 1355610115's compiler sources, under `setpriv` without
  `dac_override`.
- **Serial profile.** Every unit and corpus case run on one test thread on
  that container, so each gap between completions is one case's wall time.
  That run kept `dac_override`, so three permission-denial corpus cases
  stopped early at their precondition check; their times are lower bounds.

## History: how the gate got slower

Median wall time of a successful main gate run per week: 3.3 min (week of
08-31), 8.1, 9.1, then 5.0 and 5.1 after PR #66 regrouped the jobs on 09-16.
The regrouping cut job-minutes per run from about 44–54 to about 15–17, and
since then the longest job has been `unit`, the only one still growing: on
ubuntu 3.2–3.7 min on 09-22/23 and 4.2–4.6 min on 09-29. Over that week the
compiler's `src` grew from 190,446 to 242,761 lines (+27%) and its `#[test]`
count by 20%. Wall-clock excursions to 12–27 min before the regrouping were
macOS runner queueing, not job time.

## Where the time goes

**Hosted gate, per job and stage** (seconds, range over the six runs; the
unit job still built the ordinary compiler first):

| Job | Stage | ubuntu | macOS |
|---|---|---|---|
| static | `repository-invariants` | 12.7–13.8 | 14.1–15.9 |
| static | `compiler/lint` (clippy, cold) | 20–59 | 18–44 |
| static | whole group | 38–77 | 40–72 |
| unit | `compiler/build` (ordinary library and CLI) | 43–74 | 64–91 |
| unit | `compiler/test-build-unit` | 68–102 | 109–157 |
| unit | `compiler/test-unit` | 51–85 | 58–73 |
| unit | whole group | 162–253 | 238–322 |
| corpus | `compiler/test-build-corpus` | 44–78 | 57–94 |
| corpus | `compiler/test-corpus` | 55–86 | 51–78 |
| corpus | whole group | 100–165 | 109–172 |
| runtime | whole group | 9–12 | 5–8 |

Every other static stage takes under 3 s on ubuntu and 6 s on macOS. Other
workflows: `io-hosts` completion-linux 61–75 s (its `linux-runtime` stage
26–31 s); completion-windows 204–251 s, of which the Rust build and program
cases step is 157–212 s; `compute-regression`, when it compares, 250 s, two
cold compiler builds taking 81 and 76 s of it.

**Compilation dominates and grows with the crate.** The compiler is one
dependency-free crate of 243,000 lines, built with optimization. The unit job
built it twice: once as the ordinary library for the CLI binary and its tests,
once in test mode for the library's own tests. Compilation was 148 of 211 s of
the unit group on ubuntu and 197 of 268 s on macOS in run 36554345394, on the
workflow-simplification branch.

**Unit cases are processor-bound.** Run serially, the 1,870 library cases and
21 CLI cases take 243 s in total; the slowest is 6 s, and the backend modules
that compile and run native programs account for most of it (`ranges` 38.6 s
over 26 cases, `deterministic_target` 24.8 s over 15). The same cases took
126 s on two threads and 63.5 s on four in the local container: close to
linear.

**Corpus cases are bounded by the conformance driver.** Serially the 93 cases
take 227 s, and two of them, the conformance adapter's cases
`a_shared_proof_receipt_cache_reaches_every_declared_source_verdict` (62 s)
and `the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path`
(78 s), each walk every conformance case on one thread. No thread count brings
the corpus stage below its longest walk: 78 s on this container. The hosted
runners are faster, and their corpus stage of 51–86 s is bounded the same way
by the same walk.

**Local runs used half the processors.** `run-check.pl` defaulted Cargo jobs
and the test pool to two, to leave capacity for interactive work and other
agents' commands. The host-wide lock it also takes already lets only one
verification command run at a time, so on the four-core container `make check`
left two processors idle: it took 678 s from a target that had to rebuild the
crate. The removed CI comment recorded the other side of that choice: a cold
`whitefootc` build took 72.6 s at two jobs and 43.1 s at four on a
four-processor host, with peak memory 1.27 and 1.37 GB.

## What is reasonable

Judged by what each command does, on a four-core host:

| Command | Content | Reasonable | Status |
|---|---|---|---|
| `make static` | reads the tree; small scripts, their self-tests and the design lint's tests | under 30 s | 21 s locally for the whole static group, clippy warm |
| `make -C compiler lint` | clippy over every target | under a minute cold, seconds warm | 18–59 s cold in CI, 16 s after an edit |
| `make -C compiler build` / `test-build` after one edit | incremental rebuild of the edited crate | tens of seconds | see [daily loop](#daily-loop) |
| hosted gate, end to end | two cold optimized builds per OS, 1,900 unit and 93 corpus cases, runtime fixtures | the slowest job under 5 min | 4.3–5.7 min before this change, 3.5–3.9 min after |
| `make check` locally | the same, in sequence, on one host | a few minutes warm, under 10 cold | 11.3 min with a rebuild before this change, 3.0 min warm after |
| `io-hosts`, `compute-regression` | platform builds and fixtures; a paired performance comparison | under 5 min each | within |

The gate's time is mostly construction the language project needs (an
optimized compiler with assertions, native programs) and processor-bound
cases, so the aim is to remove work that checks nothing, use the processors
the host has, and then hold each stage to its current cost so growth becomes
a decision instead of a drift.

## Changes

Each criterion below was set in the working session before its measurement
ran, but committed with or after the result, so this record cannot show the
order; read them as exploratory. The Windows trial had no criterion.

### Use every processor locally

`run-check.pl` no longer sets Cargo jobs or the test pool, so both take their
own default, every processor available to the process, which also honors a
container's processor quota; a caller, such as a person sharing the host with
interactive work, still names fewer. On this container Rust's available
parallelism, `nproc` and the online count are all four, and it has no
processor quota, so the measurements below, taken while the wrapper set four
from the online count, are the same setting. Criterion: adopt if unit and corpus
case execution on the four-core container drops by at least 30% against two
threads with every case passing. Result, from the same warm target:
`compiler/test-unit` 126 s → 63.5 s (−50%), `compiler/test-corpus`
122 s → 84 s (−31%, held at the conformance walk), 248 s → 148 s together
(−40%), every case passing. The whole warm `make check` took 182 s.
`gate.yml` had set both to the runner's processor count in a step of its
own; that step is removed, since Cargo and the harness default to the same
count there.

### Run the CLI's tests with the corpus

The CLI's 21 tests link the ordinary library. In the unit group they forced
`compiler/build` and a second build of the library, which the corpus group
builds anyway for its harness. They now run in the corpus group, and the unit
group builds only the library in test mode. Expected: the unit job loses its
`compiler/build` stage, 43–74 s on ubuntu and 64–91 s on macOS, and the
corpus job gains the CLI harness build and its 3–5 s of cases. Local `make
check` builds the same artifacts as before. Criterion: the hosted unit job
falls by at least 40 s on both runners while the corpus job grows by at most
20 s. Result, job wall times of runs 36559339945 and 36560712129 against the
median of the six earlier runs:

| Job | ubuntu before | ubuntu after | macOS before | macOS after |
|---|---|---|---|---|
| unit | 279 s | 209 s, 208 s | 288 s | 235 s, 168 s |
| corpus | 169 s | 128 s, 183 s | 166 s | 191 s, 157 s |

The unit job fell by 53–120 s, meeting the criterion on both runners. The
corpus half was missed on the first sample, 25 s more on macOS; a second
sample was then added, and the two average 13 s less on ubuntu and 8 s more
on macOS, a basis chosen after the first sample. Both corpus samples lie
inside the job's earlier range, and the longest gate job is now under four
minutes.

### Tried and withdrawn: the Windows build on every processor

This trial had no criterion set before it. The Windows program step builds
the compiler at two Cargo jobs. At Cargo's
default of every processor, run 36559339981's build took 175 s against a
step of 157–212 s before, of which the cases take about 18 s: no
measurable gain on one sample, so the step keeps its two jobs. The next run,
back at two jobs, took a 285-s Windows job against 251 s at every processor
and 204–251 s before, so this runner's variance exceeds any difference the
setting makes; reopen with several samples if the Windows job becomes the
longest.

### Kept: optimization level 3 for the `gate` profile

Compilation is the largest and growing cost, so a lower optimization level
for the `gate` profile was measured. Criterion: adopt a lower level only if,
summed over cold construction and case execution of the unit and corpus
groups, it saves at least 20% and neither group's cases run more than 25%
slower. Each level was built from an empty target on the four-core container
with CI's settings (incremental off, four jobs, four test threads); every
case passed at every level.

| `opt-level` | library tests, build | corpus and CLI, build | library cases | corpus and CLI cases | total |
|---|---|---|---|---|---|
| 3 (current) | 125.7 s | 71.0 s | 65.9 s | 83.3 s | 345.9 s |
| 2 | 115.1 s | 74.6 s | 70.3 s | 81.2 s | 341.2 s |
| 1 | 97.5 s | 61.2 s | 75.6 s | 91.0 s | 325.3 s |

Level 1 builds 19% faster but runs the cases 9–15% slower, 6% overall;
level 2 saves 1.4%. Neither meets the criterion, so the profile keeps level
3.

### Stop a program that never finishes

A budget reads a stage's time after the stage ends; a program that never
ends leaves nothing to read. On the spawn branch
(`claude/pensive-ramanujan-bfyunw`), a change to the waiting-context runtime
made four backend unit tests run programs that waited without end: one in
`cost_shape` and three in `deterministic_target`, all on the scripted
deterministic host, which never completed a request the change had started
waiting on. Those tests ran their programs with `Command::output`, which
waits without limit. The local gate was stopped by hand after almost half an
hour, short of the command's 30-minute deadline, which would have stopped
the whole command with the unit suite's summary and failure list unwritten
and the later groups unrun. Stable libtest printed that each test had been
running for over 60 seconds, and never stopped one.

Only the program suites, and the Windows-only native suite, ran each
program as an owned process: its own
process group, both outputs drained, and a 60 s deadline
(`compiler/tests/support/process.rs`). The backend unit tests, the two
command-line tool tests that run a built program, and the conformance
adapter waited without limit. All of them now use that owned process and its
one `PROGRAM_DEADLINE`: the backend tests through `BoundedOutput` in
`compiler/src/backend/tests.rs`, the tool's tests through `run_command`, and
the adapter directly. The adapter reports a case whose program ran past the
deadline as `Verdict::Stopped`, which the corpus keeps apart from every
verdict, so the case fails by name. The tests' calls of the host C compiler,
`grep` and `awk` that do not go through `run_command` run no program a test
compiled and still wait without limit.

No choice among alternatives was measured here, so no criterion was set:
the limit is the program suites' existing one. It stops only a program that
has run far past any recorded program's time. Run alone, the slowest unit
case took 6 s, compilation included
([where the time goes](#where-the-time-goes)), and every conformance case's
program exited within about 5 ms (the fourth change below). At
revision 9f4370b4a on the local container, the unit group passed 1,870
tests in 57.0 s and none reached libtest's 60-second report; the corpus
group passed the 21 CLI tests, and 93 tests in 68.4 s, where libtest's
report appeared only for
`the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path`,
one of the two tests that walk every conformance case. Five changes
made at 8973802b0, which differs only in the stop message's form, and then
reverted show what the tests observe:

- With `output_within` given an hour instead of its limit,
  `owned_children_capture_both_channels_and_enforce_their_deadline` waited
  30.08 s for a 30-second sleep and failed.
- With `PROGRAM_DEADLINE` at one millisecond, 1 of the 12 `cost_shape` and
  `deterministic_target` tests that run a program failed with `TimedOut`
  (3 in a run of the first version, 3e18aee3d). The others had exited by
  the first poll after the deadline, about 5 ms after the start, since the
  owned process reads a program's exit status before its deadline. The same change stopped the
  corpus group's own runtime compilations, which also use `run_command`,
  before any case ran.
- With `run_command` panicking instead of running its command, both CLI
  tests failed there.
- With the adapter's limit alone at one millisecond, the conformance walk
  still passed: each of the 467 cases that run a program had exited by the
  first poll after that limit. With every case's program then replaced by a
  30-second sleep under a 100 ms limit, the walk failed in 116 s and
  reported each of the 467 as `Stopped`, by name.

The deadline holds only where a test uses the owned process: nothing
refuses a new test that runs its program with `Command::output`, which
`docs/todo.md` records.

## The gate

### Per-CPU Linux budgets and report-only macOS overruns

The owner ruled on 2026-10-13 that Linux budgets are per CPU model. For each
stage and model, take the maximum of at least its 20 most recent recorded runs,
add 10%, and round up to 5 s. The prior 10 s floor remains; it was not part of
this ruling. It can affect only stages whose measured maximum is below about
9 s; larger-stage budgets are unchanged by the floor. Models with fewer than
20 recorded runs have no column. An unmapped model uses the stage's largest
Linux class value, remains held to it, and is named in the printed and recorded
note. macOS keeps its reference values but reports overruns without failing the
verdict. Windows rows retain their existing policy. A stage without a row for its host fails
on every host; the wrapper still preserves the command's own exit status.

The per-class numbers live in `.github/time-budgets.txt`; the following sample
records their measurement evidence. Rows outside this sample keep the former
Linux values in all three CPU columns until per-CPU runs are recorded.

#### Per-CPU sample on 2026-10-13

The supplied extraction covers gate jobs from 197 Linux `gate.yml` runs
created from 2026-10-13 00:32 to 07:28 UTC. Cancelled runs are excluded;
over-budget runs are included. Recorded stage counts differ because not
every job reaches every stage. The tables below
retain the supplied aggregate data after the scratch TSV inputs are removed.

For each AMD class, every sampled stage has at least 20 observations. Each
cell is **count / median / maximum / budget**; all times are seconds. The
budget uses all recorded observations in this sample, with the 10% margin,
5 s rounding and 10 s floor. The former Linux budget is the table's value
before this change.

| Stage | Former Linux budget | EPYC 7763 | EPYC 9V74 | EPYC 9V45 |
|---|---:|---:|---:|---:|
| `check/corpus` | 335 | 103 / 280.7 / 323.7 / 360 | 34 / 221.6 / 288.3 / 320 | 24 / 181.6 / 197.8 / 220 |
| `check/runtime` | 30 | 101 / 18.8 / 20.8 / 25 | 40 / 15.4 / 19.8 / 25 | 26 / 12.2 / 13.6 / 15 |
| `check/static` | 85 | 105 / 53.9 / 71.4 / 80 | 36 / 48.0 / 73.2 / 85 | 26 / 40.2 / 54.7 / 65 |
| `check/unit` | 325 | 85 / 284.5 / 346.8 / 385 | 46 / 224.8 / 288.7 / 320 | 31 / 186.6 / 201.4 / 225 |
| `compiler/lint` | 55 | 91 / 29.5 / 46.5 / 55 | 29 / 26.3 / 50.3 / 60 | 23 / 19.3 / 33.3 / 40 |
| `compiler/test-build-corpus` | 135 | 103 / 98.2 / 119.4 / 135 | 34 / 80.2 / 100.8 / 115 | 25 / 68.0 / 75.7 / 85 |
| `compiler/test-build-unit` | 175 | 87 / 148.6 / 158.8 / 175 | 46 / 120.3 / 155.5 / 175 | 31 / 104.1 / 115.4 / 130 |
| `compiler/test-corpus` | 205 | 103 / 182.3 / 210.0 / 235 | 33 / 143.3 / 188.3 / 210 | 23 / 114.2 / 124.3 / 140 |
| `compiler/test-unit` | 150 | 83 / 136.2 / 194.6 / 215 | 45 / 103.5 / 133.5 / 150 | 30 / 82.5 / 90.4 / 100 |
| `conformance` | 10 | 91 / 0.7 / 0.7 / 10 | 29 / 0.5 / 1.0 / 10 | 23 / 0.4 / 0.8 / 10 |
| `design-lint` | 10 | 93 / 1.8 / 2.1 / 10 | 30 / 1.9 / 2.6 / 10 | 23 / 1.4 / 1.7 / 10 |
| `guidance` | 10 | 96 / 0.2 / 0.2 / 10 | 31 / 0.1 / 0.4 / 10 | 23 / 0.1 / 0.3 / 10 |
| `performance-instrument` | 10 | 91 / 0.3 / 0.3 / 10 | 29 / 0.3 / 0.6 / 10 | 23 / 0.2 / 0.6 / 10 |
| `readme-translation` | 10 | 96 / 0.3 / 0.3 / 10 | 31 / 0.3 / 0.6 / 10 | 23 / 0.2 / 0.5 / 10 |
| `repository-invariants` | 25 | 105 / 20.4 / 20.7 / 25 | 36 / 19.1 / 20.3 / 25 | 26 / 18.0 / 18.3 / 25 |
| `source-size` | 10 | 96 / 0.5 / 0.6 / 10 | 31 / 0.4 / 0.6 / 10 | 23 / 0.4 / 0.4 / 10 |
| `spec-archives` | 10 | 96 / 0.7 / 0.8 / 10 | 31 / 0.8 / 1.3 / 10 | 23 / 0.6 / 0.8 / 10 |
| `spec-prose-integrity` | 10 | 96 / 0.1 / 0.1 / 10 | 31 / 0.1 / 0.1 / 10 | 23 / 0.1 / 0.1 / 10 |

The Intel model names are exactly `INTEL(R) XEON(R) PLATINUM 8573C`,
`Intel(R) Xeon(R) Platinum 8370C CPU @ 2.80GHz`, and
`Intel(R) Xeon(R) 6973P-C`. Their per-stage counts are:

| Stage | Xeon 8573C | Xeon 8370C | Xeon 6973P-C |
|---|---:|---:|---:|
| `check/corpus` | 13 | 16 | 6 |
| `check/runtime` | 14 | 7 | 9 |
| `check/static` | 21 | 6 | 3 |
| `check/unit` | 19 | 10 | 3 |
| `compiler/lint` | 19 | 5 | 2 |
| `compiler/test-build-corpus` | 13 | 16 | 6 |
| `compiler/test-build-unit` | 19 | 10 | 4 |
| `compiler/test-corpus` | 12 | 16 | 6 |
| `compiler/test-unit` | 18 | 9 | 3 |
| `conformance` | 19 | 5 | 2 |
| `design-lint` | 19 | 5 | 3 |
| `guidance` | 19 | 5 | 3 |
| `performance-instrument` | 19 | 5 | 2 |
| `readme-translation` | 19 | 5 | 3 |
| `repository-invariants` | 21 | 6 | 3 |
| `source-size` | 19 | 5 | 3 |
| `spec-archives` | 19 | 5 | 3 |
| `spec-prose-integrity` | 19 | 5 | 3 |

Xeon 8573C has 21 observations for `check/static` and
`repository-invariants`; its other sampled stages have fewer than 20.
No Intel model has 20 observations for every sampled stage, so the owner
kept all three without columns. They use each stage's largest AMD budget,
with a note naming the CPU model; they remain held to that budget.

This is one morning's sample, not evidence of a long-term
trend or an attribution of compiler cost. Recompute from at least 20 recent
per-class stage runs when a budget trips or suite growth changes the work.

#### macOS sample on 2026-10-13

A separate supplied extraction covers 44 completed `gate.yml` runs with
macOS jobs, created from 2026-10-13T04:34:30Z to 2026-10-13T07:18:50Z. Its
stage samples come from both `== BUDGET` and `== OVER BUDGET` lines; an
overrun prints only the latter. The extraction summarizes only stages whose
recorded budget is at least 60 s. The 90th percentile uses linear
interpolation; all times and budget references below are seconds.

| Stage | Count | Minimum | Median | 90th percentile | Maximum | Recorded budget references | Exceeded |
|---|---:|---:|---:|---:|---:|---|---:|
| `check/corpus` | 44 | 207.7 | 290.2 | 350.8 | 380.9 | 340, 360 | 4 |
| `check/static` | 44 | 32.5 | 78.2 | 98.2 | 105.4 | 125 | 0 |
| `check/unit` | 44 | 222.4 | 340.4 | 396.3 | 420.2 | 425 | 0 |
| `compiler/lint` | 43 | 21.4 | 39.4 | 56.4 | 61.4 | 75 | 0 |
| `compiler/test-build-corpus` | 44 | 87.6 | 129.3 | 154.0 | 170.6 | 175 | 0 |
| `compiler/test-build-unit` | 44 | 142.5 | 220.7 | 262.4 | 282.7 | 300 | 0 |
| `compiler/test-corpus` | 44 | 118.9 | 162.0 | 193.8 | 214.1 | 185, 205 | 5 |
| `compiler/test-unit` | 44 | 79.4 | 122.4 | 136.4 | 149.8 | 175 | 0 |

Recorded references include both older and newer values where budgets changed
across these runs. The exceedance counts use the line kind, rather than
comparing rounded seconds: an `== OVER BUDGET` line counts even when its
printed time equals its budget after rounding. The supplied extraction has
one such Linux observation, 140.0 s against 140 s.

Every macOS sample reports `Apple M1 (Virtual)`. The corpus group's maximum
380.9 s is 1.83 times its minimum 207.7 s; the unit group's maximum 420.2 s
is 1.89 times its minimum 222.4 s. The sample spans multiple revisions on
main and work branches, so it does not attribute that spread solely to host
variation or establish a causal performance change. The intended 80 runs
over three days were not reached: of 996 completed runs in the three-day
listing, the extraction fetched the newest 140 logs within its API budget,
and 44 had macOS jobs. This one morning cannot establish a long-term trend.

This rule supersedes the Linux budget size and fixed 10 s raises, and macOS
enforcement, in the historical account below. It does not change the diagnosis:
inspect the change, the slowest cases and the host; fix an attributable cause
or bring a raise to the owner, and rerun once when attribution is unclear. A
reported macOS overrun does not hold the revision back. AGENTS.md "Checks" owns the
current procedure.

#### Unit group recompute on 2026-10-21

After the diagnostics change that lets one check list every incomplete `match`
(Whitefoot#444) merged to the main line, the gate's `compiler/test-build-unit`
stage ran over its budget on three CPU models: 193.7 s against 175 s on EPYC
7763 (run 39521731772), 142.0 s against 130 s on EPYC 9V45 (run 39541773155)
and 186.1 s against 185 s on Xeon 8573C (run 39542057962). The EPYC 7763 stage
was already near its budget before the merge: 19 of the 64 recorded executions
on that CPU before the merge (2026-10-21T00:30:26Z) in the window below were
above 175 s, up to 193.5 s. Those are runs of many branches at different
revisions, so they say how noisy the stage was, not how much the merge added;
the added time comes from the paired builds.

**Cause.** A temporary workflow on the branch of Whitefoot#497 built the unit
test binary cold on one hosted runner per job, alternating revisions in rotated
order, and dropped each job's first round, in which the base builds first into
a cold cache. `base` is the merge base 0d5ba0057, `cand` the merge commit,
`twin` a second checkout of `base` (the noise control), `prod` the merge
commit without the change's two test modules (`semantic/tests/match_sites.rs`,
`driver/diagnostic/tests/match_sites.rs`), and, in the last run, `sem` the
merge commit without the driver test module and `drv` without the semantic one.
Mean wall time as a ratio to `base`:

| Run | Host | Rounds | twin | cand | prod | sem | drv |
|---|---|---:|---:|---:|---:|---:|---:|
| 39530565940 | EPYC 7763 (1) | 4 | 1.012 | 1.040 | 1.004 | | |
| 39530565940 | EPYC 7763 (2) | 4 | 0.999 | 1.039 | 1.005 | | |
| 39530565940 | EPYC 7763 (3) | 4 | 1.002 | 1.035 | 1.006 | | |
| 39524889282 | EPYC 7763 | 5 | 1.004 | 1.042 | | | |
| 39524889282 | EPYC 9V74 | 5 | 1.009 | 1.033 | | | |
| 39524889282 | Xeon 8370C | 5 | 0.981 | 1.034 | | | |
| 39536092382 | Xeon 8573C (1) | 4 | 0.999 | 1.040 | | 1.019 | 0.993 |
| 39536092382 | Xeon 8573C (2) | 4 | 1.003 | 1.048 | | 1.027 | 0.999 |
| 39536092382 | EPYC 9V74 | 4 | 0.987 | 1.054 | | 1.012 | 0.998 |

Xeon 8370C has no budget column; its rounds are noisy (twin 0.904 to 1.006,
cand 0.949 to 1.095) and its 95% intervals, 0.927 to 1.034 for the twin and
0.967 to 1.101 for `cand`, overlap, so it supports the direction only.

The merge makes the cold build 3.3% to 5.4% longer, about 6 s on a 154 s base
on EPYC 7763. On EPYC 7763 the 95% interval of `cand` over `base` in run
39524889282, 1.031 to 1.053, lies above the twin's, 0.995 to 1.013; on EPYC
9V74 in the same run the intervals, 1.012 to 1.054 and 0.989 to 1.029,
overlap and the means differ in the same direction. The production code is
within the twin's noise (`prod` 1.004 to 1.006, 0.4% to 0.6% over `base`), so
the added time is in the new tests. The semantic test module alone costs 1.2%
to 2.7% and the driver module alone about nothing, while together they cost
4.0% to 5.4%: the cost does not follow the lines of test code (418 and 73),
and which compilation unit lengthens was not located, because the instrument
that would show it (a compiler self-profile) was not run. The 5.4% upper bound
is the noisiest host (EPYC 9V74 in run 39536092382, twin 0.927 to 1.031 over
rounds). The tests are the cases the change's acceptance and review require, so
they are kept.

**Recompute.** The owner approved raising the unit group's budgets by the
rule above on 2026-10-21; the rule is applied as written. The recorded runs are
every execution of the `unit (ubuntu-24.04)` job of `gate.yml` runs of any
branch created from 2026-10-14T01:06:58Z to 2026-10-21T07:02:42Z that printed
`== END <stage>: <seconds> s, exit 0 ==` for the stage: cancelled runs are
excluded, over-budget executions are included, the first attempt of a re-run is
included, and a job that a later attempt carried over unchanged (re-running only
the failed jobs keeps the other jobs, with the same job start time) counts once,
under its first attempt. The CPU model is
the first `model name` line of that attempt's job log. The window starts where
Xeon 8573C, the scarcest class, has at least 20 observations of each stage
(20, 21 and 20), ends at the newest run with a unit job in the data, and holds
revisions before and after the merge. The runs and
executions are listed in
[unit-group-runs-2026-10-21.tsv](unit-group-runs-2026-10-21.tsv), from which
each count, median and maximum below can be recomputed. They were taken from the
GitHub API: the runs listed with `created=<start>..<end>` (418 runs), then for
each attempt the jobs of `runs/<id>/attempts/<n>/jobs` and the job log of the
`unit (ubuntu-24.04)` job; no request failed. The file holds only the four CPU
models with a budget column. Each cell is the maximum plus 10%, rounded up to 5
s.

Each cell is **count / median / maximum / rule / earlier**, in seconds, with
the run and attempt that hold the maximum; the new value is the rule value.

| Stage | EPYC 7763 | EPYC 9V74 | EPYC 9V45 | Xeon 8573C |
|---|---|---|---|---|
| `check/unit` | 141 / 327.1 / 366.3 (39544796974 a2) / **405** / 385 | 64 / 258.7 / 334.0 (39546951274 a1) / **370** / 320 | 61 / 214.6 / 244.0 (39541773155 a2) / **270** / 225 | 20 / 306.0 / 321.5 (39542057962 a2) / **355** / 385 |
| `compiler/test-build-unit` | 147 / 168.5 / 202.5 (39544796974 a2) / **225** / 175 | 70 / 139.1 / 181.3 (39184302472 a1) / **200** / 175 | 62 / 117.9 / 142.0 (39541773155 a2) / **160** / 130 | 21 / 168.1 / 186.1 (39542057962 a2) / **205** / 185 |
| `compiler/test-unit` | 141 / 156.0 / 176.8 (39493437202 a1) / **195** / 215 | 64 / 119.3 / 155.8 (39546951274 a1) / **175** / 150 | 61 / 94.4 / 106.0 (39494847475 a1) / **120** / 100 | 20 / 135.3 / 143.2 (39509413316 a2) / **160** / 215 |

Three cells fall: EPYC 7763 `compiler/test-unit` (215 to 195), Xeon 8573C
`check/unit` (385 to 355) and Xeon 8573C `compiler/test-unit` (215 to 160). The
earlier values came from other windows: the 2026-10-13 sample, whose EPYC 7763
`compiler/test-unit` maximum was 194.6 s, and, for the Xeon 8573C column, values
borrowed from the largest class of the row before the CPU had 20 observations
of its own (the column's `compiler/test-build-unit` value, 185, was a single
Xeon run). The rule gives the lower values over this window.

The EPYC 7763 `compiler/test-build-unit` maximum, 202.5 s, is the second
attempt of the push to the main line of a commit (ed1a544b8) that changed no
Rust source. The rule takes the maximum of the window, so one slow host sets the
budget: 225 s is 34% above that stage's median of 168.5 s, against a merge cost
of about 4%. How the rule treats such outliers belongs to the budget-method
study, not to this change.

A CPU model without a column uses the stage's largest class budget (405, 225
and 195 s for the three rows). The models seen in the window, Xeon 8370C (10, 11
and 10 executions) and Xeon 6973P-C (8 each), stay within them: their largest
readings are 348.1, 191.6 and 156.4 s on Xeon 8370C and 282.7, 162.7 and 119.9 s
on Xeon 6973P-C for `check/unit`, `compiler/test-build-unit` and
`compiler/test-unit`.

This is one week of runs on mixed revisions and branches; the paired builds are
measurements on hosted runners on that day and say nothing about other hosts.

### Historical policy and earlier measurements

**Mechanism.** `.github/time-budgets.txt` gives each labeled stage a
wall-time budget per hosted runner class. `run-check.pl` compares every
stage's wall time with its budget when the stage ends and never changes the
stage's own exit status, because some steps read it: the slowdown control of
`compute-regression` expects its command to fail, and the identical-image
control reads any failure as an inconclusive host. `gate.yml`,
`io-hosts.yml` and `compute-regression.yml` name a record file in
`WHITEFOOT_TIME_BUDGET_RECORD`; the wrapper appends to it every stage over its
budget or without one for its host, or an unreadable table, and a final
verdict step in each job, `run-check.pl --budget-verdict`, fails on a
nonempty record after
every stage has run. The record must be an absolute path the wrapper can
open before the stage starts, so a bad record stops the command at once
instead of changing a finished stage's status. Without a record, as in
local runs, the wrapper only
prints the comparison, because a local host is not the runner the budgets
were measured on. The Windows steps do not run under the wrapper and have no
budget; their step timeouts stay at 5 and 8 min, and the Windows and Linux
io-hosts jobs' timeouts go from 30 and 45 min to 10.

**Budget size.** 1.25 times the slowest run recorded, rounded up to 5 s,
and never under 10 s. For the gate the runs are seven of this branch whose
compiler source is identical, so their differences are the runners': gate
runs 36559339945, 36560712129, 36561430806, 36563489487, 36564932966,
36565698118 and 36622323588, at 0692767b3 through a6d011f86. For `io-hosts`
they are the main runs 36509424727, 36520371632 and 36545788231, this
branch's first three, and its runs 36563489571, 36564932651, 36565698067,
36622323301 and 36623591270; for `compute-regression`, run 36545746305 and
this branch's three.

Across the seven identical gate runs a stage's slowest run was 1.3–1.55
times its fastest for the builds and cases, and 1.75 (ubuntu) and 3.0
(macOS) times for clippy. The ubuntu runs clustered near their slowest with
a tail of faster ones: `check/unit` took 181–187 s in four runs and 123–162 s
in three, `check/corpus` 155–159 s in four and 103–125 s in three. Whether
the faster runs had faster machines is not known: the gate's host record did
not print the processor model until this change added it.

The first budgets were 1.5 times the slowest of nine runs of different
revisions, whose spread mixed growth with noise. Measured against identical
source, 1.5 let a typical ubuntu `check/unit` run (181 s) grow by 57%, and
the fastest of the seven (123 s) by more than double, before its stage
tripped. The owner asked whether that margin was too wide and ruled for 1.25
with a judgment on every overrun (the gate, below).

A budget at 1.25 times the slowest of seven samples can still trip on
noise. Leaving each of the seven gate runs out in turn and holding it to
1.25 times the slowest of the other six, no build or case stage tripped; the
clippy stage tripped twice (28.9 s against 25 s on ubuntu, 60.1 s against
50 s on macOS), and with it `check/static` on macOS once (92.0 s against
90 s), in two of the seven runs. An occasional clippy overrun that the
judgment reads as runner variance is expected. Slowest runs, in seconds:

| Stage | ubuntu | macOS |
|---|---|---|
| `check/static` | 49.3 | 92.0 |
| `repository-invariants` | 18.5 | 22.5 |
| `compiler/lint` | 28.9 | 60.1 |
| `check/unit` | 187.2 | 222.6 |
| `compiler/test-build-unit` | 105.6 | 147.7 |
| `compiler/test-unit` | 81.9 | 76.6 |
| `check/corpus` | 159.4 | 201.3 |
| `compiler/test-build-corpus` | 75.7 | 104.4 |
| `compiler/test-corpus` | 84.7 | 96.5 |
| `check/runtime` | 12.6 | 6.6 |
| `linux-runtime` | 37.5 | |
| `performance-candidate-compiler` | 88.9 | |
| `performance-baseline-compiler` | 80.9 | |
| `performance-null` | 34.7 | |
| `performance-slow-control` | 41.8 | |
| `performance-comparison` | 33.9 | |

Every other stage's slowest run was under 6.6 s, so its budget is the 10-s
floor.

**The corpus group on macOS, raised by 10 s.** On main at `032a0f665`
(Whitefoot run 38190993768), with every test passing, the corpus job on
macos-15 took 365.8 s of `check/corpus`'s 330 s: 177.2 s of
`compiler/test-build-corpus`'s 165 s and 188.1 s of `compiler/test-corpus`'s
175 s. Over the 35 most recent corpus jobs on macos-15 the group's median was
291 s, its 90th percentile 340 s and its longest 365 s, with six above 330 s;
the same revision varied widely, 338 s and then 244 s on a rerun of #368, so
the overruns are mostly runner variance with some growth of main. The owner
approved the rule's raise of 10 s on the status board on 2026-10-12 (card
coord-devspeed-macos-corpus-budget): `check/corpus` to 340 s,
`compiler/test-build-corpus` to 175 s and `compiler/test-corpus` to 185 s on
macOS; ubuntu is unchanged.

**`check/runtime` on macOS, raised to 30 s.** On macOS hosted runners the
stage overran 20 s five times on changes that touched none of its code:
23.2 s on Whitefoot#298, 20.5 s on #311, 20.7 s on #312, 27.0 s on #333
and 21.4 s on #340, whose same compiler code had taken 14.6 s and 12.3 s on
earlier runs; reruns passed each time. A third overrun is no longer read as
noise, so the owner approved a raise of 10 s, to 30 s, on the status board
on 2026-10-10 (item gran-ci-runtime-macos); ubuntu stays at 20 s.

**`linux-asan-ubsan` raised to 20 s.** io-hosts' completion-linux job
builds and runs the completion runtime under AddressSanitizer and
UndefinedBehaviorSanitizer. The stage took 9.11 s on main at `a3205af0b`
and overran its 10-s floor on three PRs: 10.31, 10.31 and 10.0 s on
Whitefoot#343, which grows `keyed_table.c`; 10.1, 10.3 and 10.8 s on #344
and 10.5 s on #347, which change no C code, where an earlier commit of #347
took 9.0 s. The stage runs at its floor on the hosted runners whatever a
change adds, so the owner approved a raise of 10 s, to 20 s, on the status
board on 2026-10-11 (item firn-gap-scan-bound).

**`check/runtime` on macOS, raised to 20 s.** The concurrent map's test
(`compiler/src/backend/concurrent_map_test.c`, three builds) took the stage
to 15.3 s at `2adfc64c0`; once its locked-read and narrowed-hash builds ran
only the tests their change reaches, it took 13.2 s at `ec0bb2e99` and
12.4 s at `c5cdcfc9f`. 1.25 times 13.2 s, rounded up to 5 s, is 20 s, which
the owner approved. On ubuntu the stage took 21.1 s at `2adfc64c0`, which
changed no runtime code, and 20.3 s at `ec0bb2e99`, passed at `cbee9f341`
and `c5cdcfc9f`, and took 16.4 s locally, so its budget stays at 20 s and
the two overruns read as runner variance.

**`check/runtime` lowered to 10 s on ubuntu and 15 s on macOS.** The group
compiled its C one file at a time, about two thirds of the stage, and the
map test's builds held the ubuntu stage at 16.2 to 21.1 s through PR #202.
At `32bf48bd3` the group builds its executables with every processor before
it runs its cases one at a time, and the stage took 5.91 s on ubuntu and
9.33 s on macOS. 1.25 times those, rounded up to 5 s and not under 10 s,
gives 10 s and 15 s.

**`check/runtime` on ubuntu, raised to 15 s.** The stage took 11.8 s,
10.0 s and 10.7 s of its 10 s on ubuntu at the three heads of PR #208 before
`cea9188d4`, whose halved statements brought it back under. The shared-state
redesign's runtime (`keyed_table.c`, holds kept in a statement's frame,
exchanges of two tables' entries, counts under a whole hold and guard
watches, with their tests in `concurrent_map_test.c` and
`shared_object_test.c`) took the stage from 25.96 s and 24.06 s to 26.49 s
and 25.96 s on the 14900K, pinned to four CPUs, about 5% more. 1.25 times
the slowest ubuntu run, 11.8 s, rounded up to 5 s, is 15 s, the next step
above 10 s, which the owner approved on 2026-10-03 as a slight raise; macOS
stays at 15 s.

**`compiler/test-corpus` on ubuntu, raised to 145 s.** The stage took
114.2 s of its 110 s on ubuntu at `5d641c49d`, the shared-state redesign
merged with main, with all 22 and 128 tests passing, against 102.9 s for
22 and 115 tests on main at `a1de2b1ba`: the redesign adds 13 corpus tests,
among them firn's connection and server command cases. 1.25 times that
run, rounded up
to 5 s, is 145 s, which the owner approved on 2026-10-03 and confirmed on
2026-10-04 as a slight raise; macOS stays at 125 s.

**`check/corpus` on ubuntu, raised to 265 s.** With firn's second batch of
commands (PR #212) the corpus group took 207.5 s and 209.4 s of its 200 s
on ubuntu at `c8168dc18` and `825244c60`, every test passing (136 at the
second), against 193.3 s at the redesign's head `cb05ed6ae`; the batch adds
firn's string, key, list, set, hash and sorted-set network cases and their
replay suites, and `compiler/test-corpus` inside the group stayed within its
145 s (125.1 s). 1.25 times the slower run, rounded up to 5 s, is 265 s,
which the owner approved on 2026-10-04 (Q37, "37 agreed", translated from Chinese); macOS stays at 255 s.

**Every gate stage recomputed over main's runs on mixed processors.** On
2026-10-05, 42 gate runs failed with 64 failed jobs, and 59 of those jobs
failed only their verdict step: each stage's own checks passed, and the
stage took longer than its budget. The other five were a clippy refusal of
dead code, the English-artifact check, each on both hosts, and a two-map
audit of the concurrent map that main has since fixed. The host record's
processor model shows why the overruns came and went. The hosted ubuntu
runners drew six processor models, and on one model a stage took about
1.6 times as long as on another (medians over the 70 ubuntu unit jobs and 71
corpus jobs of the last 100 gate runs, all branches; seconds):

| Processor | unit jobs | `compiler/test-build-unit` | `compiler/test-unit` | `compiler/test-corpus` |
|---|---:|---:|---:|---:|
| AMD EPYC 7763 | 45 | 121 | 105 | 128 |
| AMD EPYC 9V45 | 11 | 85 | 65 | 80 |
| AMD EPYC 9V74 | 6 | 124 | 98 | 103 |
| Intel Xeon Platinum 8370C | 5 | 121 | 100 | 129 |
| Intel Xeon Platinum 8573C | 2 | 107 | 82 | 106 |
| Intel Xeon 6973P-C | 1 | 97 | 66 | 104 |

The EPYC 7763 ran most jobs, and on it `compiler/test-unit` had reached its
105 s budget: main took 107.3 s at `a23a3f1f4`, 111.3 s at `bfe5d652b` and
106.9 s at `97b477e14`, so every branch failed that stage whenever it drew
that processor, whatever it changed. The September budgets came from seven
runs whose processor was not recorded; at that time `compiler/test-unit` took
58–81 s over 1,880 cases, and on 2026-10-05 it took 65 s on the 9V45 and
105 s on the 7763 over 1,964. Part of the difference is growth: one
witness test added in PR #231 took 11.8 s alone, which PR #239 splits. The
macOS runners, all `Apple M1 (Virtual)` with three processors, varied as
widely within one model: `compiler/test-unit` took 56–137 s on main's
revisions. PR #227's faster checker did not shorten `compiler/test-unit`
(107.4 s and 103.8 s on the 7763 after it), whose slowest cases compile,
link and run native programs; it shortened firn's cold front end from 24.2 s
to 3.7 s on the 14900K.

Each gate stage's budget is again 1.25 times its slowest run, rounded up to
5 s, now over the 22 gate runs from 2026-10-05 08:27 to 2026-10-06 00:07
UTC whose head is a commit of main, so that no branch's own cost enters the
sample: runs 37283770911, 37284883461, 37291288915, 37298227841,
37300734558, 37302833541, 37303357044, 37376326396, 37379405859,
37379598126, 37379967022, 37380266404, 37381952614, 37381969387,
37381975146, 37383619959, 37383653548, 37389666607, 37390062583,
37390583584, 37391117333 and 37392246769. Every slowest ubuntu run was on an
EPYC 7763. Seconds:

| Stage | ubuntu slowest | ubuntu budget | macOS slowest | macOS budget |
|---|---:|---|---:|---|
| `check/static` | 66.8 | 65 → 85 | 99.8 | 120 → 125 |
| `compiler/lint` | 43.4 | 40 → 55 | 58.5 | 80 → 75 |
| `design-lint` | 1.7 | 10 | 9.9 | 10 → 15 |
| `check/unit` | 249.9 | 235 → 315 | 315.2 | 280 → 395 |
| `compiler/test-build-unit` | 138.3 | 135 → 175 | 212.2 | 185 → 270 |
| `compiler/test-unit` | 111.3 | 105 → 140 | 137.4 | 100 → 175 |
| `check/corpus` | 240.8 | 265 → 305 | 261.7 | 255 → 330 |
| `compiler/test-build-corpus` | 107.8 | 95 → 135 | 128.4 | 135 → 165 |
| `compiler/test-corpus` | 139.7 | 145 → 175 | 137.3 | 125 → 175 |
| `check/runtime` | 12.9 | 15 → 20 | 14.4 | 15 → 20 |

The owner approved this table on 2026-10-05. The other gate stages keep
their budgets, which their slowest runs stay under. These values replace the separate raises proposed in PRs #230
(`compiler/test-unit` 115 s and `check/unit` 250 s on ubuntu) and #237 (the
macOS column over 29 to 30 runs of 2026-10-04 and 2026-10-05), which drop
their budget edits. A budget that covers the slowest processor lets a change
grow a stage on the fastest by about twice before it trips, so a branch
still reads its stage times against main's on the same processor; a budget
column per processor model remains in `docs/todo.md`.

**`performance-candidate-compiler` raised to 130 s.** `compute-regression`
builds the candidate compiler first and the merge-base compiler second, each
cold at two Cargo jobs in its own target directory, and the first build is
the slower one whichever compiler it builds. Across the 30 runs before 2026-10-06
01:00 UTC that built both, the candidate took longer than the baseline every time, by a median of 12%. In
PR #239's run 37394287196, whose two compilers build the same `whitefootc`
source because the PR changes only a test file, the candidate took 120.9 s
and the baseline 90.7 s. Two dispatched runs on an EPYC 7763 of main's
source separate the build order from the compiler built: in run 37395372973,
in the workflow's order, the first build took 101.6 s and the second 93.2 s;
in run 37395370468, with the two build steps swapped, the first took 107.2 s
and the second 93.2 s. The owner set the budget directly to 130 s on
2026-10-05, about 10 s over that slowest run, in the same ruling that fixed
every later raise at 10 s; `performance-baseline-compiler` then kept 105 s, over its slowest run of 97.3 s. Why the first cold build is
slower was not measured then; an untimed warm-up before both builds would
remove the difference instead of covering it. The section "The first compiler
build's extra time (2026-11-25)" below measures it.

**`performance-baseline-compiler` raised to 115 s.** The baseline build
compiles main's source, which no pull request changes, yet it overran 105 s on
four branches with different changes, Whitefoot#346, #355, #358 and #359, at
105.0 to 108.5 s, and every re-run passed. Main's cold build grows with main,
so the owner approved a raise of 10 s, to 115 s, on the status board on
2026-10-11 (card coord-budget-baseline-raise).

**`compiler/test-corpus` on ubuntu, raised to 185 s.** The stage's time
depends on the hosted runner's processor: an AMD EPYC 9V45 host ran it in
109.6 s (main, run 38214030096), while Intel Xeon Platinum 8370C, AMD EPYC
7763 and AMD EPYC 9V74 hosts took 170.0 to 178.6 s (main runs 38238443040
and 38303779039; Whitefoot#394 and #400, the latter a research-only change).
Main itself kept 2 s of margin, so any change landing on a slow host failed.
The owner approved a raise of 10 s, to 185 s, with `check/corpus` on ubuntu
to 315 s, on the status board on 2026-10-12 (card ci-corpus-budget-raise).
Per-processor budgets would restore the sensitivity this raise gives up.

**`compiler/test-build-unit` on macOS, raised to 300 s.** Four pull requests
that did not change the Rust test build took 282.7, 290.4, 282.5 and 321.9 s
against 270 s on 2026-10-12; a 10-s raise would not have covered three of
them. The owner approved a raise of 30 s, to 300 s, with `check/unit` on
macOS to 425 s, on the status board on 2026-10-12 (card
coord-ci-budget-1012), and asked whether macOS speed also depends on the
host assigned, to lower the budget or split it by host once known.

**`check/runtime` on ubuntu, raised to 30 s.** The same main code ran the
stage in 12.1 s on an AMD EPYC 9V45 host (run 38303779039), 14.6 s on an
AMD EPYC 9V74 (run 38306929562) and 19.1 and 19.3 s on AMD EPYC 7763 hosts
(runs 38310976155 and 38314210000), with only a budget-file change merged
between the 14.6-s and 19.1-s runs; three pull requests that do not touch
the runtime, Whitefoot#383 and #399 twice, took 20.6, 20.0 and 20.1 s on
EPYC 7763 hosts against 20 s on 2026-10-12. The stage is its group's only
labeled stage. The owner approved a raise of 10 s, to 30 s, on the status
board on 2026-10-12 (card ci-runtime-budget-raise).

**The corpus stage on macOS, raised to 205 s.** On 2026-10-13 three consecutive
main merges failed the gate only because `compiler/test-corpus` overran its
185 s on macos-15, with every case passing: 203.5 s (run 38326724649, a
research-only change), 196.6 s (run 38331202789) and 192.2 s with
`check/corpus` at 360.4 s of 340 s (run 38332455808). Over the 58 main runs
from 2026-10-10 to 2026-10-13 the stage took 110.8 to 203.7 s, mean 146.7 s;
the four runs over 185 s were spread over three days, the ubuntu stage rose
and fell with it, the runner images did not change, and the ten slowest
cases were the same in fast and slow runs, so no change of main explains the
overruns. The rule's 10-s raise would not have covered 203.5 s, so the owner
set the budget directly, approving a raise of 20 s, to 205 s, with
`check/corpus` on macOS to 360 s, on the status board on 2026-10-13 (card
macos-corpus-budget-raise); ubuntu is unchanged.

**The corpus stage on ubuntu, raised to 205 s.** On 2026-10-13 three pull
requests failed the gate only because `compiler/test-corpus` overran its
185 s on ubuntu-24.04, every case passing and each re-run passing: 188.4 s on
a change to gate workflow messages only (#415), 185.4 s on a change adding
conformance cases (#406, 144.6 s on the round before) and 185.9 s on a
backend change adding no corpus case (#417, 183.6 s on the same commit
earlier). Eleven recent ubuntu runs took 137.3 to 185.9 s, a spread of about
35% for the same work, matching the macOS finding above that no change of
main explains the overruns. The owner set the budget directly, approving a
raise of 20 s, to 205 s, with `check/corpus` on ubuntu to 335 s, on the status
board on 2026-10-13 (card linux-corpus-budget-raise), so both hosts carry the
same corpus budget.

**The unit stage on ubuntu, raised to 150 s.** On 2026-10-13 four pull
requests failed the gate only because `compiler/test-unit` overran its 140 s
on ubuntu-24.04, every test passing: 140.4 s on a change to the corpus budget
file only (#422), 142.7 s (#417), 142.9 s (#393) and 145.4 s (#420). Recent
ubuntu runs of the stage split by host into a fast group (77.4 to 103.5 s) and
a slow one (131.3 and 132.9 s on main, 133.7 to 136.6 s on branches), and the
ten slowest cases were the same in both, so the overruns are host variance on
a stage main already runs within 5% of its budget. The rule's 10-s raise
covers the slowest run seen; the owner approved it, to 150 s, with
`check/unit` on ubuntu to 325 s, on the status board on 2026-10-13 (card
linux-unit-budget-raise).

**The candidate's images, back to 10 s.** `performance-candidate-images`
builds the five formal kernels with the candidate compiler right after the
two cold compiler builds. On PRs #278 and #289 it overran its 10-s floor on
first attempts, at 10.6 to 21.3 s, while every re-run passed at 2.2 to 5.5 s,
the paired comparison passed every time, and the identical baseline stage
right after it took about 2 s; the owner raised the budget to 20 s on
2026-10-09. A temporary workflow (run 37890815236, twelve hosted jobs after
the same two compiler builds) then timed the image build twice per job after
three preparations: with none the first build took 4.3 to 28.7 s, after a
`sync` (itself 0.0 to 0.5 s) 2.8 to 16.6 s, and after a one-file clang
warm-up (itself 2.7 to 8.8 s) 4.9 to 12.8 s, while the second build took 2.0
to 3.4 s in every job. The first build's extra cost is therefore neither
writeback nor clang's start alone; the likeliest reading is the native
toolchain's first use paging in from a cold disk, an inference the
experiment does not measure, and it did not find which construction phase
owns the delay or whether a smaller preparation would suffice. A whole build
was sufficient in every sampled job, so `compute-regression.yml` builds the
images once, untimed, before the timed stages; the stage then took 2.7 s in
run 37892608427, and its budget returns to the 10-s floor (PR #300). The
first-use cost now falls in the untimed warm-up and no budget covers it.

**The placement control's two stages, 10 s and 45 s.** The code-placement
change (PR #252) added `performance-shifted-images`, which links the
candidate's images again behind 32 bytes of padding, and
`performance-placement-control`, which compares them with the candidate's.
The shifted images took 1.8 s at `d4f67df6`, and the control 26.1 s at
`1bfe9449` and 34.0 s at `d4f67df6`. The shifted images take the
10-s floor; 1.25 times 34.0 s, rounded up to 5 s, is 45 s, the budget of
`performance-null`, the same campaign over the same images.

**Judging an overrun.** A stage over its budget fails the job's verdict
step, and the author then reads the change against the stage: added cases,
fixtures or work on the stage's path, and the job's ranking of slowest cases
and its host. A cause found is fixed, or its raise goes to the owner; an
approved raise adds 10 s to the stage and to the group stage that contains
it, if any, so an overrun of more than 10 s still needs its cause found. When
the reading is unclear, the job runs once more; and when the change plainly
cannot slow the stage, as a prose-only change cannot slow a build, the
overrun is reported as runner variance in the validation handed back and
does not hold the revision back. AGENTS.md "Checks" states the steps.

**Why this form.**

- Job `timeout-minutes` alone stops a stuck job; set at budget size it kills
  the job mid-stage and loses the results and the ranking of slowest cases,
  and a 15-minute limit on a 4-minute job let the unit job grow by more
  than a quarter in a week unnoticed.
- A per-case limit would need per-case times, which stable Rust's test
  harness does not report; the gate's existing ranking of completion gaps
  gives only a lower bound, which suits diagnosis rather than a verdict.
- A paired comparison with the merge base, as `compute-regression` does for
  WF programs, would build and run everything twice per push to detect what a
  fixed budget detects at no extra cost.
- Deterministic proxies such as the number of native images built are immune
  to runner noise but miss a slower compiler or a slower case, and need
  counters in every harness.

**Diagnosis when a budget trips.** The job summary already lists the ten
largest gaps between case completions, and `WHITEFOOT_TEST_TIMINGS` records
the shared helpers' phases per case.

### The map sanitizers

`map-sanitizers.yml` runs the concurrent map's test under AddressSanitizer
(`map-asan`) and ThreadSanitizer (`map-tsan`) on every push that changes the
map's runtime or its test. Three runs on Whitefoot#311's branch (37918319834,
37920968896, 37924587182) took, on ubuntu-24.04 and macos-15:

| Stage | linux runs (s) | macos runs (s) | budget linux | budget macos |
| --- | --- | --- | ---: | ---: |
| map-asan | 17.9, 13.5, 21.1 | 13.1, 11.6, 9.1 | 30 | 20 |
| map-tsan | 25.2, 21.1, 24.9 | 33.7, 23.7, 19.3 | 35 | 45 |

Each budget is 1.25 times the slowest run, rounded up to 5 s.

**`map-tsan` on ubuntu, raised to 45 s.** By 2026-10-11 the linux stage
took 23 to 39 s across branches, and main's own source overran 35 s. Five
interleaved dispatched rounds of main and Whitefoot#355's branch, on
ubuntu-24.04 in the same hour (runs 38177118636 through 38178759524), took
29.84, 34.75, 36.35, 35.36 and 29.75 s on main, two over budget, and 34.45,
29.74, 35.56, 23.23 and 34.86 s on the branch, so the overruns were runner
variance and not that change's cost. The owner approved a raise of 10 s, to
45 s, on the status board (card gran-map-tsan-budget-raise, option A); macOS
stays at 45 s.

### macOS runner queue

Every successful `gate.yml` run created between 2026-10-11 12:04Z and
22:53Z, 58 runs of 4 groups on each platform, read from the Actions API
(each job's `created_at`, `started_at` and `completed_at`). Twelve Linux
and nine macOS jobs, re-run attempts, report a start before their creation;
those waits count as zero:

| Platform | Jobs | Job run, median / max (min) | Slowest job's wait per run, median / mean / max (min) |
| --- | ---: | --- | --- |
| ubuntu-24.04 | 232 | 2.4 / 5.6 | 0.2 / 1.8 / 12.0 |
| macos-15 | 232 | 3.0 / 7.1 | 3.3 / 6.7 / 37.5 |

A run's wall from its first job's creation to its last job's completion had
a median of 8.4 minutes and a maximum of 43.6.

The wait follows load. By the hour the run was created, the slowest macOS
job's wait per run (job creation to start, minutes):

| Hour (UTC) | Runs | Median | Max |
| --- | ---: | ---: | ---: |
| 12 | 10 | 5.5 | 11.4 |
| 13 | 4 | 2.3 | 7.0 |
| 14 | 8 | 3.1 | 5.3 |
| 15 | 7 | 0.9 | 2.4 |
| 16–20 | 9 | 0.1–0.2 | 0.2 |
| 21 | 13 | 13.6 | 37.5 |
| 22 | 7 | 10.3 | 26.8 |

Measured instead from the run's creation to its slowest macOS job's start,
which adds the selection job and any later re-run of failed jobs, the median
is 5.4, the mean 9.6 and the 21Z and 22Z medians 15.9 and 22.4; the
coordinator's count over 55 of these runs gave a median of 5.1, a mean of 8.7
and a maximum of 39.7, and its earlier 13.5-minute mean covered the 25 most
recent runs, all in the busy hours. Several sessions pushed work branches in
those hours, and every push queued four macOS jobs; the macOS wait, not the
jobs, made the slow runs. From this, the gate runs macOS only where its
answer decides a merge (a ready pull request, `main`, a manual run) and checks
both platforms per revision in a final job
([decision](../../../design/decisions/development/verification.md)).

### Gate only where a pull request is open

Read from the Actions API on 2026-10-12: `gate.yml` had 408 runs in the 24
hours to 11:07Z, at most 41 created in one UTC hour. Its 359 push runs on
branches other than `main` created between 2026-10-11 11:54Z and 2026-10-12
11:05Z were compared with each branch's pull requests: 235 were for a branch
with a pull request open when the run was created (created no later than the
run and not closed before it), and 124, about a third, for a branch with
none. Every one of these branches was named `claude/`, so a branch name could
not have told the two apart. `io-hosts.yml` ran on the same pushes.

From this, a push to a branch without an open pull request runs one deciding
job and skips every check ([decision](../../../design/decisions/development/verification.md)).
Two properties of GitHub, documented rather than measured here, shape the
rule. GitHub starts no pull request run while the pull request conflicts
with its base, so pull request events cannot be the only trigger. And a
session opens its pull request seconds after the first push, while that
push's run may wait minutes for a runner before it decides; a push run that
counted every pull request open when it decided would usually check that
head a second time beside the opening's run. The push run therefore counts
only pull requests created no later than itself: a run is created after its
push, so this errs only toward checking a head twice. A conflicting pull
request opened after its branch's last push gets no run of its own either;
that head cannot merge until `main` is merged into it, and the push that
does so is checked.

### Xeon Platinum 8573C column, candidate-compiler budget and cached baseline compiler (2026-10-13)

The owner directed three changes on the status board on 2026-10-13 (option A of
the baseline-overrun card): cache the merge-base compiler per main commit
(`compute-regression.yml`), raise `performance-candidate-compiler` to 145 s on
every Linux class, and add a column for the CPU model
`INTEL(R) XEON(R) PLATINUM 8573C` (the exact `model name` in `/proc/cpuinfo`
and `lscpu`, upper case as printed). That model has fewer than the 20 runs a
class needs; the column is owner-directed and rests on the runs below.

Evidence, fetched from the logs of runs in Ming-Research/Whitefoot on
2026-10-13 (28 `compute-regression.yml` runs, whose jobs log `lscpu`, and 32
`gate.yml` Linux jobs from 8 runs, which print the model in the budget note;
three jobs ran on the 8573C):

| Row | Value (s) | Source | Column value |
|---|---:|---|---:|
| `check/unit` | 299.78 | gate run 38474299036, job 115561159609 | 385 (largest class; rule gives 330) |
| `compiler/test-build-unit` | 164.83 | same job | 185 |
| `compiler/test-unit` | 134.89 | same job | 215 (largest class; rule gives 150) |
| `check/runtime` | 21.14 | gate run 38476457958, job 115568648358 | 25 |
| `performance-candidate-compiler` | 130.96 | compute-regression run 38472638551, job 115555356423 | 145 (owner-set) |
| `performance-baseline-compiler` | 119.05 | same job | 135 |
| `performance-candidate-images` | 2.80 | same job | 10 (floor) |
| `performance-baseline-images` | 2.70 | same job | 10 (floor) |
| `performance-null` | 27.85 | same job | 45 (largest class; rule gives 35) |
| `performance-slow-control` | 35.67 | same job | 55 (largest class; rule gives 40) |
| `performance-shifted-images` | 2.80 | same job | 10 (floor) |
| `performance-placement-control` | 27.64 | same job | 45 (largest class; rule gives 35) |
| `performance-comparison` | 27.65 | same job | 45 (largest class; rule gives 35) |

The rule value is the single run's time plus 10%, rounded up to 5 s with the
10 s floor. One run is far fewer than the 20 the rule asks for, so a column
value never goes below the row's largest earlier Linux class value: one run
can show that a class needs more, not that it needs less. Only
`compiler/test-build-unit` and `performance-baseline-compiler` rise above it. A third 8573C job, gate run 38474311163 job 115561211669, failed
its unit test build after 25.6 s and is excluded. Every other row has no run on
this CPU in the sampled logs and takes its largest earlier Linux class value;
the earlier sample above counts 21 observations of `check/static` and
`repository-invariants` on this model but its maxima were not retained.

`performance-candidate-compiler` across the 28 compute-regression runs, in
seconds (cold builds only; runs of 15 to 36 s are failed early builds and are
left out): AMD EPYC 7763 116.2 to 146.2 (nine runs), AMD EPYC 9V74 94.0 to
128.7, AMD EPYC 9V45 85.7 to 102.8, Intel Xeon 6973P-C 93.3 to 112.7, Intel Xeon
Platinum 8370C 118.9, Intel Xeon Platinum 8573C 131.0. The 7763 maximum, 146.2
s, is above the owner's 145 s.

`performance-baseline-compiler` over the same runs: 87.2 to 121.4 s, the 8573C
run 119.05 s. The cache in `compute-regression.yml` removes this build from a
pull request run whose merge base was built on main with the same toolchain;
a run that finds no cache still builds it, and that cold build is report-only
(`WHITEFOOT_BUDGET_REPORT_ONLY`), since the 115 s row is exceeded by a cold build
(126.8 s and 127.0 s on the cache-miss runs of 10-20).

### Recomputing the Linux budgets (2026-10-21)

Gate runs kept failing on a time budget that no change had earned: the budgets
of 2026-10-13 had not been recomputed since, while the stages kept growing. The
rule of the ruling above is unchanged (the owner chose to keep it and
recompute the table, on the card of item wf-gate-budget-noise); this section
records why the table was stale and how it was recomputed.

**The failures.** The gate of main at commit b59f94622 (run 39615818017) failed
only on `compiler/test-corpus` on EPYC 7763: 238.4 s against a 235 s budget,
every test green. Three attempts of the gate of one open pull request failed in
the same group: the first, on EPYC 7763, took 243.9 s in `compiler/test-corpus`
and 365.0 s in `check/corpus` (budgets 235 s and 360 s); the second, also on
EPYC 7763, 238.5 s in `compiler/test-corpus`; the third, on EPYC 9V45, 238.9 s
in `check/corpus`, 90.0 s in `compiler/test-build-corpus` and 148.8 s in
`compiler/test-corpus` (budgets 220 s, 85 s and 140 s). Each of these times is
below the new budget of its cell in the table below.

**Sources.** The `== END <label>` lines of the job logs of 596 `gate.yml` runs
created from 2026-10-13 to 09:51 UTC on 2026-10-21 (2,466 jobs, 5,265 stage
lines; reruns counted once) and of 63 `sanitizers.yml` runs (287 jobs; the
workflow's first run was created at 01:46 on 10-21, and these are all that
finished by 09:51). Only stages that exited 0 count. The runs fall on five days (10-13, 10-14, 10-19,
10-20, 10-21); the listing has no gate run from 10-15 to 10-18. The sample is
not every run since 10-13. Every finished run created from 10-14 00:00 to
10-21 09:51 UTC is in it (500 runs). 10-13 is covered in part: the API lists at most 1,000 runs for a query,
so the listing taken on 10-21 reached back only to 12:08 on 10-13 (the early
morning of 10-13 is not in it), and of that day's 481 finished runs in the
listing 95 are in the sample; the other 386 were not reached before the
collection stopped at GitHub's API rate limit. A class with 50 runs in the
sample takes its newest 50 and is not affected by the missing 10-13 runs; a
class with fewer (the Xeon column, and the static group on EPYC 9V74 and EPYC
9V45) might have had more runs, and a larger maximum. The sanitizer rows have
fewer than 50 runs because the workflow is new, not because runs are missing.
The scratch inputs are not
kept; `.github/recompute-time-budgets.py collect` rebuilds them (`--since` and
`--until` fix the window), and prints the oldest run it keeps so that a cut
like this one shows. The tables under "New budgets" and the replay below are
the tool's output on these inputs. The noise, correlation, overrun and growth
figures were computed from the same inputs with throwaway scripts that are not
in the repository.

**Noise is modest.** The same stage on the same commit and CPU class, run more
than once, differs little. Pooled standard deviation of the log time within a
commit, over the 11 or 12 commits on EPYC 7763 with two or more runs of the
stage: `compiler/test-build-unit` 5.9% (largest ratio between two runs of one
commit 1.19), `compiler/test-unit` 1.6% (1.05), `check/unit` 3.6% (1.10),
`check/runtime` 3.7% (1.13). A budget 10% above the maximum of many runs
absorbs most noise of that size. Stages of one job move together on a slow
host: within one job, the log of a stage's time over its class median
correlates 0.98 to 1.00 between `compiler/lint` and `check/static`, 0.67 to 0.94
between `compiler/test-build-unit` and `compiler/test-unit`, and 0.58 to 0.89
between `compiler/test-build-corpus` and `compiler/test-corpus` (the four
mapped classes, 10-13 to 10-21).

**The table was stale.** 227 stage runs that exited 0 took longer than the
budget logged for them between 10-13 and 10-21. Against the median of the same
stage and class on the same day, 152 (67%) had a budget below 1.08 times that
median (a typical run was already within 8% of the limit), 35 (15%) took more
than 1.25 times the median (a slow host), and 40 (18%) were the rest
(percentages rounded). The stage medians on EPYC 7763 rose from 10-13 to
10-21: `check/corpus` 311.3 to 329.8 s (+6%), `compiler/test-corpus` 206.1 to
216.3 s (+5%), `compiler/test-build-corpus` 103.9 to 111.7 s (+8%), medians of
38 to 45 runs on 10-13 and of 100 to 106 on 10-21. A rule that takes the maximum of old runs and adds 10%
falls behind growth of that size within days.

**The tool.** `.github/recompute-time-budgets.py` applies the rule to the
logged stage times: `collect` stores them (outside the repository), `table`
prints each Linux cell's runs, median, maximum, old and new budget and with
`--write` rewrites the table, and `replay` judges the recorded jobs as a table
recomputed every few days would have, with every stage of a job scaled by a
slowdown as a control. A class column with 20 or more runs is recomputed from
its newest 50 (all of them if fewer). A cell with fewer keeps its value, except
in the column the owner added for a model with too few runs (the Xeon column,
`OWNER_COLUMNS` in the script), where it takes the larger of the row's
recomputed class values and the column's own runs by the rule, the treatment
that column received on 2026-10-13. `--keep` leaves rows alone. Its
self-test runs in `make repository-invariants`, checks that `OWNER_COLUMNS` are
classes of the real table, and runs `recompute` with the shipped owner columns
and window; a temporary workflow ran the self-test against nineteen
deliberately faulty copies of the script (margin, minimum run count, floor,
rounding, failed runs counted, owner-column rule, slowdown scaling, window,
repeated attempts counted, jobs without a CPU model, largest class taken as
smallest, recompute period, first day judged, logged budget, a cell with too
few runs outside the owner's column recomputed like it, no owner column, a
misspelled owner column, no default owner column in `recompute`, and a changed
default window) and each was rejected.

**New budgets.** Rows recomputed with the 50 newest runs per class (the Linux
columns only; macOS and Windows are untouched). The three unit-group rows
(`check/unit`, `compiler/test-build-unit`, `compiler/test-unit`) were
recomputed the same day in "Unit group recompute on 2026-10-21" above, from
every attempt of the unit job, and are left as that section set them. Cells
whose budget is 10 s and stays 10 s are omitted. The `programs` sanitizer rows have
fewer than 20 runs in every class and keep their provisional 475 s.

| stage | class | runs | median s | max s | old | new |
|---|---|---:|---:|---:|---:|---:|
| `check/static` | epyc-7763 | 50 | 63.6 | 86.3 | 80 | 95 |
| `check/static` | epyc-9v74 | 23 | 61.4 | 69.1 | 85 | 80 |
| `check/static` | epyc-9v45 | 39 | 51.8 | 71.8 | 65 | 80 |
| `check/static` | xeon-8573c | 14 | 61.4 | 74.0 | 85 | 95 |
| `repository-invariants` | epyc-7763 | 50 | 24.3 | 24.6 | 25 | 30 |
| `repository-invariants` | epyc-9v74 | 24 | 22.5 | 24.1 | 25 | 30 |
| `repository-invariants` | epyc-9v45 | 40 | 21.1 | 21.6 | 25 | 25 |
| `repository-invariants` | xeon-8573c | 15 | 22.8 | 23.1 | 25 | 30 |
| `compiler/lint` | epyc-7763 | 50 | 33.7 | 56.6 | 55 | 65 |
| `compiler/lint` | epyc-9v74 | 23 | 32.4 | 38.8 | 60 | 45 |
| `compiler/lint` | epyc-9v45 | 39 | 26.3 | 46.0 | 40 | 55 |
| `compiler/lint` | xeon-8573c | 14 | 33.9 | 46.4 | 60 | 65 |
| `check/corpus` | epyc-7763 | 50 | 331.1 | 360.7 | 360 | 400 |
| `check/corpus` | epyc-9v74 | 50 | 259.3 | 346.8 | 320 | 385 |
| `check/corpus` | epyc-9v45 | 50 | 214.1 | 240.1 | 220 | 265 |
| `check/corpus` | xeon-8573c | 29 | 305.1 | 326.1 | 360 | 360 |
| `compiler/test-build-corpus` | epyc-7763 | 50 | 112.0 | 134.8 | 135 | 150 |
| `compiler/test-build-corpus` | epyc-9v74 | 50 | 93.8 | 126.6 | 115 | 140 |
| `compiler/test-build-corpus` | epyc-9v45 | 50 | 77.9 | 92.2 | 85 | 105 |
| `compiler/test-build-corpus` | xeon-8573c | 30 | 112.3 | 123.8 | 135 | 140 |
| `compiler/test-corpus` | epyc-7763 | 50 | 218.1 | 231.6 | 235 | 255 |
| `compiler/test-corpus` | epyc-9v74 | 50 | 169.1 | 221.1 | 210 | 245 |
| `compiler/test-corpus` | epyc-9v45 | 50 | 134.5 | 147.8 | 140 | 165 |
| `compiler/test-corpus` | xeon-8573c | 29 | 190.5 | 204.1 | 235 | 225 |
| `check/runtime` | epyc-7763 | 50 | 23.9 | 26.1 | 25 | 30 |
| `check/runtime` | epyc-9v74 | 50 | 19.3 | 26.9 | 25 | 30 |
| `check/runtime` | epyc-9v45 | 50 | 16.1 | 18.8 | 20 | 25 |
| `check/runtime` | xeon-8573c | 38 | 24.0 | 26.1 | 25 | 30 |
| `compiler/corpus-asan-conformance` | epyc-7763 | 39 | 252.9 | 290.6 | 415 | 320 |
| `compiler/corpus-asan-conformance` | epyc-9v74 | 14 | 213.6 | 274.6 | 415 | 415 |
| `compiler/corpus-asan-conformance` | epyc-9v45 | 16 | 174.5 | 194.8 | 415 | 415 |
| `compiler/corpus-asan-conformance` | xeon-8573c | 5 | 229.6 | 245.4 | 415 | 320 |
| `compiler/corpus-tsan-conformance` | epyc-7763 | 50 | 256.3 | 302.3 | 415 | 335 |
| `compiler/corpus-tsan-conformance` | epyc-9v74 | 12 | 222.7 | 283.9 | 415 | 415 |
| `compiler/corpus-tsan-conformance` | epyc-9v45 | 10 | 183.4 | 214.4 | 415 | 415 |
| `compiler/corpus-tsan-conformance` | xeon-8573c | 5 | 250.4 | 266.3 | 415 | 335 |

Six listed cells keep their value. `repository-invariants` on EPYC 9V45 does
by the rule. `check/corpus` on the Xeon has 29 runs and so follows the rule on
its own maximum (326.1 s, giving 360 s) rather than taking the 400 s of EPYC
7763. The four `conformance` sanitizer cells of EPYC 9V74 and EPYC 9V45 have 10
to 16 runs of their class (the workflow is new): the rule sets no value from so
few, and only the column the owner added takes the row's recomputed value, so
they keep their provisional 415 s.

Seven cells fall: `check/static` and `compiler/lint` on EPYC 9V74 (85 to 80 and
60 to 45, 23 runs each; the earlier values rested on the 10-13 sample, whose
maxima were 73.2 s over 36 runs and 50.3 s over 29, so the new `compiler/lint`
value is below that earlier maximum), `compiler/test-corpus` on the Xeon (235 to
225, now 29 runs), and the `conformance` sanitizer cells of EPYC 7763 and the
Xeon, from the provisional 415 s to 320 s and 335 s. The Xeon has 5 runs of each
of those two rows, whose own maxima (245.4 s and 266.3 s) give 270 s and 295 s,
less than the row's recomputed 320 s and 335 s that it takes.

**Replay.** Jobs of the gate runs from 2026-10-19 (1,077 jobs; a stage is
judged once 20 runs of its class precede its recompute period, which leaves
850 jobs for a daily recompute and 810 for one every three days). A job is over
when any judged stage exceeds the budget. The first row is the budget the job
actually ran against, from its log.

| Budgets | +0% | +5% | +10% | +20% | +30% | +50% | +100% |
|---|---:|---:|---:|---:|---:|---:|---:|
| table as logged | 12.1% | 40.4% | 67.4% | 83.2% | 95.5% | 99.6% | 100% |
| rule, recomputed daily | 0.4% | 1.1% | 4.7% | 32.8% | 70.2% | 90.6% | 99.8% |
| rule, recomputed every 3 days | 0.7% | 2.5% | 10.4% | 46.4% | 72.2% | 90.7% | 99.8% |

The columns are the slowdown applied to every stage of the job together; the
+0% column is the share of jobs that exceeded a budget with no change at all.
The logged table's share at +0% is the false alarms the table in force raised;
with the rule recomputed daily it is 3 jobs of 850. The rule's replay says what
the table would have caught at a given age, not that the 2026-10-21 table
will stay this fresh: it needs recomputing as the stages grow.

**What this does not do.** A 10% slowdown of every stage of a job is caught in
4.7% of jobs: a budget set from the maximum of recent runs plus 10% cannot see
a change smaller than the spread of its own samples, and the maximum is raised
by the occasional slow host (one `check/corpus` run on EPYC 7763 took
428 s on 10-21, against a median of 330 s). Seeing a change of 10% on a fast host needs paired measurement,
as `compute-regression.yml` does. Raising a budget stays the owner's decision
(AGENTS.md "Checks"); this recomputation applies the ruled rule to all rows at
once, under the owner's ruling on that card.

To recompute again:

```sh
python3 .github/recompute-time-budgets.py collect --repo Ming-Research/Whitefoot \
    --workflow gate.yml --workflow sanitizers.yml --since <date> [--until <time>] \
    --samples <file>
python3 .github/recompute-time-budgets.py table --samples <file> \
    --keep check/unit --keep compiler/test-build-unit --keep compiler/test-unit --write
python3 .github/recompute-time-budgets.py replay --samples <file> --from <date> --every 1
```

`collect` makes about seven GitHub requests per run; the quota is shared with
every other session, so collect in parts.

### Recomputing again after the main line turned red (2026-10-23)

The merge of Whitefoot#508 turned the gate on `main` (merge commit a675796,
run 39898785271) red: on an Intel Xeon Platinum 8573C host `compiler/test-corpus`
took 226.3 s against its 225 s budget. That cell had been lowered from 235 s by
the recompute above, from the 29 runs of that stage on that CPU through 09:51
UTC on 10-21 (median 190.5 s, maximum 204.1 s). The 21 runs on that CPU since
then have a median of 216.6 s and a maximum of 236.3 s, and 4 of them took more
than 225 s. The other classes moved the same way: of 78 runs on EPYC 7763 since
then, 5 took more than 255 s (the slowest 270.0 s), and EPYC 9V74 and EPYC 9V45
each have one run over their `compiler/test-corpus` budget. Why the stage grew
was not traced to commits; the corpus grew with the cases `main` gained in those
two days (inferred).

**Sources.** The earlier samples plus the group jobs (static, unit, corpus,
runtime; the sanitizer jobs) of the 466 finished `gate.yml` runs and 457
finished `sanitizers.yml` runs created from 09:51 UTC on 10-21 until the
collection on the morning of 10-23 (the last stage row ends at 04:17 UTC):
2,000 jobs. The collection used the tool's own log parser but downloaded
only the logs of the jobs that run stages, to spare the shared GitHub quota
(`collect` downloads every job's log and yields the same stage rows). The
scratch samples are not kept.

**How far behind the table was.** Of the 3,899 stage runs of the mapped CPU
classes in these runs that have a row in the table and exited 0, 15 (0.4%, in 13
of 1,703 jobs, 0.8%) took longer than the budget the merge left in the table: `check/corpus`
on EPYC 7763 (1 run) and on the Xeon (1), `check/runtime` on EPYC 7763 (1), the
`asan` conformance row on EPYC 7763 (1) and `compiler/test-corpus` on all four
classes (5, 1, 1 and 4 runs). The replay above gave 3 jobs of 850 (0.4%) for a
table recomputed daily; this table was two days old and the share is of the same
order, so the rule is not at fault; the table was recomputed once and not
again. After the recompute below, each of the 3,899 was compared with its new
budget and none exceeds it. That was checked one by one with a throwaway script
on the samples, not deduced from the runs lying in the window: a class with more
than 50 runs here, such as EPYC 7763 with 78 `compiler/test-corpus` runs, has
older runs outside the 50-run window that the maximum does not cover. It does
not show that the table will stay current.

**New budgets.** The tool's output on the combined samples, rows kept as before
(`--keep` for the three unit-group rows, which no run exceeds); 34 of the 80
cells it judges change, 14 up and 20 down. On the Xeon, the cells with 13 runs
(`asan` programs) and 8 runs (`tsan` programs) take the row's largest recomputed
class value (420 s and 405 s); every other changed cell has 20 or more runs of
its class.

| stage | class | runs | median s | max s | old | new |
|---|---|---:|---:|---:|---:|---:|
| `check/static` | epyc-7763 | 50 | 66.6 | 76.9 | 95 | 85 |
| `check/static` | xeon-8573c | 25 | 61.8 | 74.0 | 95 | 85 |
| `compiler/lint` | epyc-7763 | 50 | 35.9 | 46.3 | 65 | 55 |
| `compiler/lint` | epyc-9v74 | 50 | 32.6 | 41.5 | 45 | 50 |
| `compiler/lint` | xeon-8573c | 25 | 34.5 | 46.4 | 65 | 55 |
| `check/corpus` | epyc-7763 | 50 | 362.7 | 407.9 | 400 | 450 |
| `check/corpus` | epyc-9v74 | 50 | 275.2 | 363.0 | 385 | 400 |
| `check/corpus` | epyc-9v45 | 50 | 221.7 | 255.6 | 265 | 285 |
| `check/corpus` | xeon-8573c | 50 | 311.4 | 365.9 | 360 | 405 |
| `compiler/test-build-corpus` | epyc-7763 | 50 | 118.1 | 137.8 | 150 | 155 |
| `compiler/test-build-corpus` | epyc-9v74 | 50 | 93.8 | 121.8 | 140 | 135 |
| `compiler/test-build-corpus` | xeon-8573c | 50 | 114.6 | 129.6 | 140 | 145 |
| `compiler/test-corpus` | epyc-7763 | 50 | 243.8 | 270.0 | 255 | 300 |
| `compiler/test-corpus` | epyc-9v74 | 50 | 185.6 | 246.7 | 245 | 275 |
| `compiler/test-corpus` | epyc-9v45 | 50 | 142.7 | 167.6 | 165 | 185 |
| `compiler/test-corpus` | xeon-8573c | 50 | 196.2 | 236.3 | 225 | 260 |
| `check/runtime` | epyc-7763 | 50 | 24.2 | 31.1 | 30 | 35 |
| `check/runtime` | epyc-9v74 | 50 | 19.4 | 27.9 | 30 | 35 |
| `compiler/corpus-asan-conformance` | epyc-7763 | 50 | 270.4 | 372.8 | 320 | 415 |
| `compiler/corpus-asan-conformance` | epyc-9v74 | 50 | 219.8 | 291.4 | 415 | 325 |
| `compiler/corpus-asan-conformance` | epyc-9v45 | 50 | 183.7 | 209.4 | 415 | 235 |
| `compiler/corpus-asan-conformance` | xeon-8573c | 30 | 237.8 | 260.7 | 320 | 290 |
| `compiler/corpus-asan-programs` | epyc-7763 | 50 | 338.4 | 378.2 | 475 | 420 |
| `compiler/corpus-asan-programs` | epyc-9v74 | 45 | 269.8 | 342.8 | 475 | 380 |
| `compiler/corpus-asan-programs` | epyc-9v45 | 28 | 213.7 | 233.5 | 475 | 260 |
| `compiler/corpus-asan-programs` | xeon-8573c | 13 | 315.9 | 341.9 | 475 | 420 |
| `compiler/corpus-tsan-conformance` | epyc-7763 | 50 | 271.3 | 288.8 | 335 | 320 |
| `compiler/corpus-tsan-conformance` | epyc-9v74 | 50 | 236.5 | 297.8 | 415 | 330 |
| `compiler/corpus-tsan-conformance` | epyc-9v45 | 50 | 191.4 | 243.2 | 415 | 270 |
| `compiler/corpus-tsan-conformance` | xeon-8573c | 35 | 250.4 | 285.2 | 335 | 315 |
| `compiler/corpus-tsan-programs` | epyc-7763 | 50 | 343.5 | 366.9 | 475 | 405 |
| `compiler/corpus-tsan-programs` | epyc-9v74 | 24 | 265.7 | 341.5 | 475 | 380 |
| `compiler/corpus-tsan-programs` | epyc-9v45 | 36 | 214.4 | 252.8 | 475 | 280 |
| `compiler/corpus-tsan-programs` | xeon-8573c | 8 | 294.3 | 331.6 | 475 | 405 |

To recompute again, the commands under "Recomputing the Linux budgets" apply,
with one change: the samples of this recompute and the earlier one are scratch
files and are not kept, so `--since` must reach back far enough for every class
to have its 50 newest runs again. The classes with the fewest runs here are the
Xeon's and the `programs` sanitizer rows; `collect` prints the oldest run it
keeps, and the listing holds at most 1,000 runs per query, so collect in parts
with `--until`. With a shorter window, a class with fewer than 20 runs keeps its
value, and the Xeon column takes the row's largest class value.

### The margin of the budget rule

**Question.** From 2026-10-20 the gate's first attempt on `main` turned red
in 22 jobs of 20 runs, every test passing, on overruns of the time budget
(item #284). The Linux budget of a stage and CPU class was 1.1 times the
maximum of its recent runs. The question is which budget rule keeps those
runs green and still turns a stage red that has really slowed. The owner set
the two criteria beforehand: the 20 runs that were red from budget alone must
not be red under the new rule, and a stage made 30% slower than its budget
must fail the gate and pass again once the delay is gone. The comparison of
rules below was made after a first look at the data, so it is exploratory:
which rule to prefer was not fixed in advance.

**Sources.** The `== END`, `== BUDGET` and `== OVER BUDGET` lines of the group
jobs (`unit`, `corpus`, `runtime`, `static`) of `gate.yml`, read with `gh api`
and `.github/recompute-time-budgets.py`: the 84 runs on `main` since 2026-10-20
with all their attempts, and the runs of every branch before them, newest first,
back to 2026-10-21T03:11Z (batches of 450, 300, 250 and 40 runs, each older
than the one before); then, for the groups `unit`, `corpus` and `runtime`
only, the 192 runs created from 2026-10-19T01:12Z to 2026-10-21T03:11Z and the
9 newest runs of 2026-10-14 (the listing has no run between them and
2026-10-19). Together 2,764 jobs of 537 runs and 8,162 stage times, 7,419 of
them of mapped classes in rows of the table that exited 0. The limit of the API
(5,000 requests an hour, shared) stopped the first collection before
2026-10-21T03:11Z and the second after the 9 runs of 10-14, each run costing 14
to 44 requests; the samples are scratch and are not kept. The data are mostly
of 2026-10-19 to 10-29, and November has few gate runs. The rows of the
`static` group have no run before 2026-10-21T03:11Z.

**The 22 red jobs.** On `main`, 20 runs were red at their first attempt from
budget alone and 1 from a failing test (run 40028259133). The 22 jobs ran on
mapped CPU classes (5 on the Xeon Platinum 8573C) and none on an unmapped model.
Of the 43 stages over a budget in the 26 attempts red from budget alone, the
median overrun is 1.02 times the budget, the largest of a first attempt 1.108
times (`compiler/test-corpus` 155.1 s against 140 s on EPYC 9V45) and the
largest of all 1.157 (a re-run, `compiler/test-build-unit` 202.5 s against 175 s).
Of the 18 re-runs of those runs, 6 were red from budget alone again.

**Judging them by the new rule.** Command (each stage judged against the 50
earlier runs of its class, the table recomputed just before the stage; the Xeon
column, when it has fewer than 20 earlier runs, by the owner column's rule):

    python3 .github/recompute-time-budgets.py replay --samples <files> \
        --from 2026-10-20 --every 0 --branch main --attempt 1 --list

Result: of the 22 jobs, 20 are cleared by the rule (every stage within its rule
budget, the red ones within it too), none is still red, and 2 cannot be judged
because their class has fewer than 20 earlier runs in the samples:

| job | run | class | stage | time | logged budget | earlier runs of its class |
|---|---|---|---|---:|---:|---:|
| 118589198409 | 39411199402 | EPYC 7763 | `check/runtime` | 25.1 s | 25 s | 14 |
| 118874096168 | 39493942006 | EPYC 9V45 | `compiler/test-corpus`, `check/corpus` | 140.1 s, 224.2 s | 140 s, 220 s | 15 |

Their classes lack 6 and 5 earlier runs among the samples. The samples reach
back to 2026-10-19T01:12Z in full and, for 2026-10-14, only to its newest 9
runs (created from 09:10Z); the listing shows no gate run between the two days,
and 21 runs of 10-14 created from 08:27Z to 09:10Z were left uncollected when
the reserve of the hour's requests was reached. They should hold the runs the
two jobs lack (inferred: they were not read). Collecting them takes `collect
--since 2026-10-14 --until 2026-10-14T09:10:00Z --job runtime --job unit --job
corpus`, about 900 requests at the 44 a run those days cost. Until then the
claim that the 20 runs stay green rests on 20 judged jobs of 22; the two times
are within the budgets the table now holds (25.1 s against 35 s on EPYC 7763;
140.1 s and 224.2 s against 215 s and 315 s on EPYC 9V45), which says nothing
about the table of that day.

**Judging them by the new table.** The replay asks what a table made by the
rule from the runs before each stage would have said. The gate's question is
simpler: would the table now in `.github/time-budgets.txt` have turned these
jobs red? `against` holds each job that went red as it ran to the budget the
table gives its CPU model (the largest Linux cell of the row for a model with no
column, as `run-check.pl` does) and needs no earlier runs. On 2026-11-25, over
the 101 runs of `main` created since 2026-10-20 (882 jobs, 733 of them first
attempts; collected that day, the samples are scratch):

    python3 .github/recompute-time-budgets.py against --samples <file> \
        --from 2026-10-20 --branch main --attempt 1

Result: 23 jobs went red as they ran, the 22 above and one of 2026-11-25 (run
45604849371, `compiler/test-unit` 161.4 s against 160 s on the Xeon), and all
23 are within the table: none is over a budget and none cannot be judged. The
largest share of a budget a red stage takes is 84% on EPYC 7763
(`compiler/test-build-unit` 193.7 s of 230 s, run 39521731772), 78% on EPYC 9V45
(`check/unit` 230.5 s of 295 s), 74% on EPYC 9V74 (`compiler/test-build-unit`
178.8 s of 240 s) and 79% on the Xeon (`compiler/test-unit` 161.4 s of 205 s).
This covers the two jobs the replay could not judge (72% of 35 s, and 65% and
71% of 215 s and 315 s). The new table was made from each class's newest 50 runs
of 2026-11-25, not from the runs before these jobs, so this does not say that a
table recomputed by the rule on those days would have held them; the replay
does, for the 20 jobs it judged. With the same 101 runs the replay (`replay
--from 2026-10-20 --every 0 --branch main --attempt 1 --list`) judges only 5 of
the 23 jobs, all cleared and the same five `against` shows within, the other 18
having fewer than 20 earlier runs of their class among the runs of `main`.

**The rules compared.** Replay from 2026-10-22 on (`--every 0`, window 50),
756 judged jobs (62 for a table 7 days old, `--age 7`); a slowdown multiplies
the times of every stage of a job. Jobs red:

| rule | no slowdown | +20% | +30% | no slowdown, table 7 days old (62 jobs) | +30%, table 7 days old |
|---|---:|---:|---:|---:|---:|
| `max+10` (the former rule) | 5 | 349 | 608 | 0 | 51 |
| `max+25` | 1 | 12 | 118 | 0 | 21 |
| `max+30` | 1 | 6 | 42 | 0 | 9 |
| `spread` (the new rule) | 1 | 146 | 362 | 0 | 38 |

The one job red with no slowdown under `max+25`, `max+30` and `spread` (checked
with the tool's `Judgment`) is a `compiler/lint` run of 47.96 s on EPYC 9V45,
run 40855230774 on a branch, against a budget of 45 s and a median of 27.1 s of
the runs before it: a run that a rule meant to catch slowdown may reasonably
turn red. Tables 14 and 21 days old judge 25 jobs each, none red under any rule;
a slowdown of 30% reddens 20, 8, 4 and 16 of the 25 under `max+10`, `max+25`,
`max+30` and `spread`, too few jobs to tell the rules apart on false reds. A
scratch script, replaced by this tool, first gave other counts (437, 729 and 544
judged jobs by its filters); those are withdrawn.

**Headroom.** The budget over the median of a stage's recent runs, less one:
how much slower a typical run can be before its stage trips (`headroom`
command, newest 50 runs of each class; the Xeon has 32 runs of `check/unit`).

| stage | class | median s | max s | `max+10` | `max+25` | `max+30` | `spread` |
|---|---|---:|---:|---:|---:|---:|---:|
| `check/unit` | epyc-7763 | 350.6 | 375.0 | 415 (+18%) | 470 (+34%) | 490 (+40%) | 440 (+26%) |
| `check/unit` | epyc-9v74 | 272.3 | 354.6 | 395 (+45%) | 445 (+63%) | 465 (+71%) | 475 (+74%) |
| `check/unit` | epyc-9v45 | 226.0 | 246.6 | 275 (+22%) | 310 (+37%) | 325 (+44%) | 295 (+31%) |
| `check/unit` | xeon-8573c | 306.0 | 351.7 | 390 (+27%) | 440 (+44%) | 460 (+50%) | 435 (+42%) |
| `check/corpus` | epyc-7763 | 374.0 | 396.2 | 440 (+18%) | 500 (+34%) | 520 (+39%) | 460 (+23%) |
| `check/corpus` | epyc-9v74 | 296.7 | 386.5 | 430 (+45%) | 485 (+63%) | 505 (+70%) | 515 (+74%) |
| `compiler/lint` | epyc-9v45 | 27.2 | 48.0 | 55 (+102%) | 60 (+121%) | 65 (+139%) | 75 (+176%) |

The design tree refused "one and a half times the slowest recorded run" because
a typical unit run could grow by 57% before the stage tripped (a sample of seven
runs). In the newest 50 runs the spread rule keeps three of the four classes of
the unit group below that (+26% to +42%) and exceeds it on EPYC 9V74 alone,
whose own runs vary by 30% of the median and which the former rule left at +45%.
No check sees a slowdown smaller than a stage's headroom: the paired performance
comparison times compiled workloads and the compiler's build rows, and the
recompute prints medians without judging them.

**The new table.** `table --write` on the same samples, the gate.yml rows only
(the rows of the other workflows have no samples and keep their values: the
hour's requests left too few to read their logs); a `*`
marks a changed cell. Of the 7,419 stage times of mapped classes, none exceeds
its new budget or the budget of the table before this change (which carries the
owner's raise of the same day).

| stage | class | runs | median s | max s | old | new |
|---|---|---:|---:|---:|---:|---:|
| `check/static` | epyc-7763 | 50 | 70.6 | 88.4 | 95 | 120 * |
| `check/static` | epyc-9v74 | 50 | 61.8 | 85.8 | 90 | 120 * |
| `check/static` | epyc-9v45 | 50 | 53.1 | 74.5 | 90 | 105 * |
| `check/static` | xeon-8573c | 30 | 66.3 | 85.6 | 95 | 115 * |
| `repository-invariants` | epyc-7763 | 50 | 25.1 | 25.4 | 35 | 30 * |
| `repository-invariants` | epyc-9v74 | 50 | 23.3 | 24.9 | 35 | 30 * |
| `repository-invariants` | epyc-9v45 | 50 | 21.6 | 22.1 | 30 | 25 * |
| `repository-invariants` | xeon-8573c | 30 | 23.1 | 24.0 | 35 | 30 * |
| `compiler/lint` | epyc-7763 | 50 | 39.0 | 56.5 | 65 | 80 * |
| `compiler/lint` | epyc-9v74 | 50 | 33.0 | 53.9 | 60 | 85 * |
| `compiler/lint` | epyc-9v45 | 50 | 27.2 | 48.0 | 65 | 75 * |
| `compiler/lint` | xeon-8573c | 30 | 37.9 | 55.7 | 65 | 80 * |
| `check/unit` | epyc-7763 | 50 | 350.6 | 375.0 | 450 | 440 * |
| `check/unit` | epyc-9v74 | 50 | 272.3 | 354.6 | 410 | 475 * |
| `check/unit` | epyc-9v45 | 50 | 226.0 | 246.6 | 300 | 295 * |
| `check/unit` | xeon-8573c | 32 | 306.0 | 351.7 | 395 | 435 * |
| `compiler/test-build-unit` | epyc-7763 | 50 | 175.7 | 190.9 | 250 | 230 * |
| `compiler/test-build-unit` | epyc-9v74 | 50 | 145.2 | 181.1 | 225 | 240 * |
| `compiler/test-build-unit` | epyc-9v45 | 50 | 122.9 | 139.2 | 180 | 170 * |
| `compiler/test-build-unit` | xeon-8573c | 33 | 168.6 | 197.8 | 230 | 250 * |
| `compiler/test-unit` | epyc-7763 | 50 | 175.8 | 186.7 | 215 | 220 * |
| `compiler/test-unit` | epyc-9v74 | 50 | 130.5 | 173.3 | 195 | 235 * |
| `compiler/test-unit` | epyc-9v45 | 50 | 102.8 | 114.0 | 135 | 140 * |
| `compiler/test-unit` | xeon-8573c | 32 | 136.1 | 162.1 | 180 | 205 * |
| `check/corpus` | epyc-7763 | 50 | 374.0 | 396.2 | 500 | 460 * |
| `check/corpus` | epyc-9v74 | 50 | 296.7 | 386.5 | 445 | 515 * |
| `check/corpus` | epyc-9v45 | 50 | 236.3 | 261.8 | 315 | 315 |
| `check/corpus` | xeon-8573c | 42 | 321.0 | 379.5 | 450 | 480 * |
| `compiler/test-build-corpus` | epyc-7763 | 50 | 119.5 | 140.4 | 175 | 180 * |
| `compiler/test-build-corpus` | epyc-9v74 | 50 | 99.1 | 124.1 | 150 | 165 * |
| `compiler/test-build-corpus` | epyc-9v45 | 50 | 84.5 | 103.2 | 120 | 135 * |
| `compiler/test-build-corpus` | xeon-8573c | 44 | 116.0 | 141.4 | 160 | 185 * |
| `compiler/test-corpus` | epyc-7763 | 50 | 253.0 | 268.1 | 330 | 315 * |
| `compiler/test-corpus` | epyc-9v74 | 50 | 197.6 | 263.2 | 305 | 360 * |
| `compiler/test-corpus` | epyc-9v45 | 50 | 152.1 | 173.1 | 205 | 215 * |
| `compiler/test-corpus` | xeon-8573c | 42 | 203.9 | 241.2 | 290 | 305 * |
| `check/runtime` | epyc-7763 | 50 | 24.0 | 26.4 | 40 | 35 * |
| `check/runtime` | epyc-9v74 | 50 | 19.4 | 27.9 | 40 | 40 |
| `check/runtime` | epyc-9v45 | 50 | 16.3 | 21.0 | 30 | 30 |
| `check/runtime` | xeon-8573c | 45 | 24.2 | 27.6 | 35 | 35 |

**Reproduction.** `collect` takes `--branch` and `--job` prefixes (for example
`--workflow gate.yml --since 2026-10-19 --until 2026-10-21T03:11:00Z --job unit
--job corpus --job runtime`) and `--reserve` (default 1,000): it fetches ten
runs at a time and stops, printing the `--until` to go on from, before the
hour's requests fall to the reserve. The 5,000 an hour are shared with the
engine's own calls and with every other agent on the account: the first
collection of this section spent them all and failed the next test run with
HTTP 403, and with 1,038 left after the last batch the quota was gone within
minutes, so a reserve protects the engine only while nobody else spends it.
`replay` takes `--rule` (`spread`, `max+10`, `max+25`, `max+30`), `--every 0`,
`--age`, `--branch`, `--attempt` and `--list`; `headroom` prints the headroom
table; `against` takes `--from`, `--branch` and `--attempt`; `table`, `replay`
and `against` take every samples file at once. The runs of the
comparison are those named under Sources; the samples are scratch.

**Limits.** The data are those of one month, mostly of one week, so the
replay's count of jobs red with no slowdown (1 of 756) cannot tell the
rules apart there. Wall time only: CPU time was not examined. A rule
cannot make a stale table current: the table of 2026-10-23 was not recomputed
before 2026-11-25, and a wider margin only gives it more room. Nothing was
recomputed for the other workflows' rows (io-hosts, proof, sanitizers, the
concurrent map's sanitizers and compute-regression), which keep the values of
the former rule or their provisional ones, each raised by a tenth in the
owner's raise of 2026-11-25; the sanitizer rows have the most
jobs and, unlike the gate's, a merge needs them green too. Their runs were
collected once, on 2026-11-26, with the same tool (`collect --reserve`, the
newest 80 to 100 finished runs of each workflow since 2026-10-20 or 10-24;
the collection of `compute-regression.yml` stopped after 50 of its 100 runs
at a network time-out, and 71 of those 100 were skipped runs).
`sanitizers.yml`: 116 jobs from the newest 80 runs, all created within 22
minutes of one another; 32 jobs record a CPU model, and no mapped class has
more than 3 samples of any stage (EPYC 7763 3, EPYC 9V74 1, EPYC 9V45 1, Xeon
8573C 2; the unmapped Xeon 6975P-C has up to 9).
`io-hosts.yml` (112 jobs, 4 samples per stage), `proof.yml` (116 jobs, 78 to
86 per stage), `map-sanitizers.yml` (212 jobs, 184 and 182 samples of its two
stages) and `compute-regression.yml` (up to 34 per stage) have more samples,
but their logs record no CPU model, so `table` has no class to give them and
no cell can follow the rule. Of the 792 stage times these files hold of
stages that have a row, 5 exceed the largest Linux value the table gives the
row: `proof-build` took 97.5 s on 10-24 (table 95 s), `map-tsan` took 51.3 s
and 50.6 s on 10-22 and 10-24 (table 50 s), and `performance-baseline-compiler`
took 160.5 s and 163.3 s on main on 11-25 and 10-29 (table 130 s, 150 s on
Xeon 8573C); one `map-tsan` run on main took 49.6 s of the 50 s. The table
keeps those rows as they are. A row gets per-class values only when its
workflow records the CPU model and holds 20 runs of a class. Two of the 22 jobs
are not judged by the replay (above); `against` holds them to the table, as it
does the others. A stage made 30% slower than its budget is shown to
fail by a run of the verdict, not by this replay: see the next paragraph.

**A stage that has slowed.** The owner's second criterion is that a stage 30%
over its budget fails the gate and passes once the delay is gone. What decides
it is not the rule but the verdict `run-check.pl --budget-verdict`, which the
last step of each gate group runs on the record its stages appended to; this
change touches neither. `.github/test-run-check.sh` (in `make static`) checks
that verdict against a table of its own: a stage over its Linux budget is
recorded as enforced and fails the verdict, one within it does not. The check
with the real table on a hosted runner is a temporary workflow that is not part
of the branch: a stage labelled `check/runtime` that sleeps 52 s, 1.3 times the
row's largest Linux budget (40 s), must print `OVER BUDGET: enforced` and fail
the verdict, and one that sleeps 1 s must pass it. It had not run when this was
written, the hour's API requests being gone.

### Gate at ready, not at each draft push

Read from the Actions API on 2026-10-19: the 200 newest `gate.yml` runs, created
between 2026-10-13 21:31Z and 2026-10-19 03:49Z, 158 of them not cancelled.
A run that ended after the deciding job took 16 to 20 s from creation to its
last update; 129 runs took longer than 100 s, so they ran checks, and 122 of
those were for 40 branches other than `main`: 93 push runs, 26 pull request
runs and 3 manual runs, up to 10 on one branch. The run record does not say
whether a pull request was a draft at the time of a push, so the share of
draft pushes is not measured; the saving is expected from the rule, not
counted. Four runs on pull request branches on 2026-10-19 took 362, 382, 393
and 422 s from creation to last update, and one created at 01:12:43Z, whose
first job started at 01:31:20Z, took 1394 s.

From this, a push to a draft pull request's branch ends after the deciding job
like a push to a branch with no pull request, and the full check runs once,
started by hand after the review, and for a pull request marked ready that has
no such run ([decision](../../../design/decisions/development/verification.md)). Only a
manual run counts as the earlier run, because the conclusion of a push, an
opening or a ready run does not tell a run that checked from one that skipped,
and a manual run never skips (`.github/gate-scope.sh`). The status board's
runner, read from its source on 2026-10-19 and not observed against this
repository, takes a head as checked when the newest run of each workflow on
it has finished with `success`, `skipped` or `neutral`, and after marking a
pull request ready waits for a new, finished run of each workflow that lists
`ready_for_review`; a ready run that skipped counts, so the rule cannot stall
the merge. `compute-regression.yml` builds a baseline compiler and times both
for up to 20 minutes; it follows the pull request's draft state as
`design-readiness.yml` already does. `map-sanitizers.yml` keeps running on
every push to a pull request that changes the map's runtime, as the owner
chose on 2026-10-09 (above): it is path-filtered and rare, and a path-filtered
workflow that listed `ready_for_review` would be waited for after a ready mark
even when no path matched.

### The slowest gate groups run in parts (2026-11-25)

Question: can the hosted Linux gate give every job's result within six
minutes of the push when no job waits for a runner, with the tested cases and
verdicts unchanged? Comparison: the gate with each group run whole against the
gate with the unit and corpus groups run as parts that each build for
themselves. The change is rejected if any of five consecutive hand-started runs
of one head, each started after the previous run's jobs ended and with every
job started within 60 s of its creation, takes more than 360 s from the run's
creation to its last job's end.

Before the change, the one gate run on the main line that the engine recorded
for commit 1bbc3b378 (2026-11-25, Linux) took, per job: corpus 438 s, unit
402 s, static 129 s, runtime 68 s, the job that selects the groups 12 s, the
check for a temporary workflow 5 s and the final job 18 s. The slowest group
bounded the run; the job that selects groups, the check for a temporary
workflow and the final job are serial with it and took 35 s together. The owner's figures for 25 pushes since 2026-10-23,
shortest 381 s and median 454 s with none under six minutes, give the same
shape.

The parts. The unit group's library tests run in four parts, positions p of the
bytewise-sorted names with `p mod 4 == i-1`, by exact name. The corpus group
runs the conformance walk in three parts over every third manifest case
(`WHITEFOOT_CONFORMANCE_SHARD`, the variable the sanitizer workflow already
uses), the proof-receipt test alone over every case in one process, and every
other test of the CLI and integration targets in one part (`--exact --skip` of
the two). The earlier trial on `claude/gate-shards`, which ran the receipt test
over each walk subset in every corpus part and again whole, put the walk and the
receipt test in one part when divided by name (196 s of test execution in that
part against 26 s and 36 s in the other two), which is why the walk is divided by case and the
receipt test runs once, whole: the whole run checks every case against one
cache, which three subsets do not.

Caching the Cargo dependencies, the build directory and LLVM was tried before
(a pull request of the project, number 433, reported in the item that asked for
this change, whose record this repository does not hold): a cold run took
228 s and a warm one 225 s, so the gate does not cache them.

Each part's time budget is its own row. Its initial value in every CPU column is
the whole group's current row, which a part's share of the work cannot exceed;
the existing rule recomputes it once a CPU class has 20 runs of the part.

#### First run of the parts (commit e5516c68b, three unit parts)

A push to a `wf-try` branch ran the gate's selection job and its matrix jobs
from a temporary copy of the workflow (the final job and the scope check were
left out), with the unit group in three parts. Every job was green. The run was
created at 19:18:10 and its first job started 2 min 13 s later, which is
queueing and counts for nothing here; the matrix jobs started 27 to 41 s after
the selection job's 17 s ended. Per job, with its CPU model, the compile (the
`compiler/test-build-*` stage) and the test run (the `compiler/test-*` stage),
all in seconds, the rest of a job being its setup (checkout, toolchain, Rust
components: 46 s to 69 s):

| Job | CPU model | Job | Compile | Tests |
|---|---|---|---|---|
| unit 1 of 3 | Xeon 6975P-C | 256 | 153 | 47 |
| unit 2 of 3 | Xeon 8573C | 302 | 194 | 59 |
| unit 3 of 3 | EPYC 9V74 | 260 | 160 | 47 |
| corpus walk 1 of 3 | Xeon 6975P-C | 202 | 102 | 44 |
| corpus walk 2 of 3 | Xeon 6975P-C | 224 | 105 | 44 |
| corpus walk 3 of 3 | Xeon 6975P-C | 204 | 101 | 47 |
| corpus receipts | Xeon 6975P-C | 324 | 101 | 145 |
| corpus rest | Xeon 6975P-C | 223 | 106 | 55 |
| static | | 143 | | |
| runtime | | 65 | | |

The last job ended 6 min 5 s after the selection job ended. Two jobs set it:
the receipt test, which runs over one cache in one process and took 145 s after
a 101 s compile, and the unit part with the slowest compile. Each compile is
the same for every part of a group (153 s to 194 s for the library's tests,
101 s to 106 s for the integration targets), so more parts shorten only the
test run. The setup of 46 s to 69 s is 15 s to 20 s of checkout (the whole
history, and the design-tree submodule) and 25 s to 50 s of the toolchain step,
which installs LLVM and then the Rust components (about 12 s), one after the
other. The compile uses neither clang nor lld (neither `compiler/build.rs` nor
`compiler/Cargo.toml` names them); the tests that run programs do.

#### Changes after the first run, and two more runs

Three changes followed from the table. Only the static group checks out the
history and the design-tree submodule, since no other group's recipe or test
runs git. The unit group runs in four parts instead of three, since its compile
is the same for every part and more parts shorten only the 47 s to 59 s of test
run. The LLVM install starts in the background at the start of the job
(`.github/host-toolchain.sh`) and the stage waits for it where its tests begin,
so it overlaps the compile; a group that does not compile first waits before
its stage starts, so that the wait is not part of the stage's time.

The second run (commit a9113839, the wait inside every group's stage) had every
job green but one: the runtime job's stage took 57.2 s against its budget of
40 s, because the 25 s to 35 s wait for the install was inside it with nothing
to overlap. The third run (commit 4cb0d5565, the wait before the stage of the
groups that do not compile first) was green in every job, the runtime stage
taking 26.0 s. Both runs, again from the temporary workflow without the final
job, were created and began at once (the selection job started 3 s to 4 s after
the creation, the matrix jobs 3 s after it ended), and both ended 293 s after
their creation:

| Job (third run) | CPU model | Job | Compile | Tests |
|---|---|---|---|---|
| unit 1 of 4 | Xeon 6975P-C | 207 | 145.5 | 40.1 |
| unit 2 of 4 | Xeon 6975P-C | 206 | 152.1 | 35.2 |
| unit 3 of 4 | Xeon 6975P-C | 215 | 158.9 | 30.0 |
| unit 4 of 4 | Xeon 6975P-C | 212 | 154.1 | 32.3 |
| corpus walk 1 of 3 | Xeon 6975P-C | 171 | 103.2 | 42.9 |
| corpus walk 2 of 3 | Xeon 6975P-C | 164 | 98.0 | 41.4 |
| corpus walk 3 of 3 | EPYC 7763 | 230 | 137.1 | 68.1 |
| corpus receipts | Xeon 6975P-C | 268 | 99.8 | 145.9 |
| corpus rest | Xeon 6975P-C | 177 | 102.4 | 54.3 |
| static | EPYC 9V45 | 96 | | |
| runtime | Xeon 6975P-C | 77 | | |

The receipt job, 324 s in the first run on the same CPU model, took 272 s in the
second and 268 s in the third: a job's setup before its stage fell from 69 s to
22 s, and the receipt test (145.9 s here) is now most of what is left of it. The
temporary copy of the workflow has the selection job but not the final job,
which took 18 s in the recorded run before the change, so the time from a run's
creation to the end of its final job is not measured by these runs.

The tests run are the same as before. The unit parts reported 768, 769, 769 and
768 results, 3074 in all, as the three parts of the first run did (1025, 1025
and 1024). The `rest` part reported 41 results of the CLI's own tests and 199
(one ignored) of the integration target, and the walk and the receipt test were
reported once in each of their parts: together the 41 and 202 results that the
whole group reports on main (`41 passed` and `201 passed; 1 ignored`). Each of
the three walk parts reported `Pass=1052`, 3156 cases together, which is the
number of manifest lines that carry an `id` (the other 13 lines are coverage
annotations the loader leaves out); the receipt test reported 6312 checks,
twice 3156.

#### The workflow itself, on the head

Two hand-started runs of the changed `gate.yml` followed on the head
(commit 52a0ac19b), with the temporary workflow removed.

The first, Linux only (run 45734952693), was green in every job, the final job
included, and ended 399 s after its creation. Its selection job ran 19 s, the
check for a temporary workflow 4 s, and the matrix jobs started 34 s to 35 s
after the creation; the final job took 23 s. The receipt job took 336 s: it ran
on an AMD EPYC 7763, where the compile took 121.2 s and the receipt test
202.8 s. The other jobs took 81 s to 239 s (the unit parts 205 s to 239 s, the
slowest of them on the same CPU model).

The second, with the `macos` input (run 45736574792), was green in every job and
the final job passed, with macOS running each group whole under the group's
name (`static (macos-15)`, `unit (macos-15)`, `corpus (macos-15)`,
`runtime (macos-15)`, the names `compiler-release.yml` looks for). It ended
495 s after its creation, set by the macOS corpus job (429 s). Its Linux jobs
began 34 s after the creation; the receipt job took 353 s, again on an
AMD EPYC 7763 (compile 134.0 s, receipt test 203.7 s).

The receipt test over the same 3156 cases took 144.7 s to 146.8 s on the Xeon
6975P-C in three runs and 202.8 s to 203.7 s on the EPYC 7763 in two; it runs on
one thread, so only the CPU's speed shortens it. On the faster CPU the receipt
job took 268 s to 272 s and the run's last matrix job ended 293 s after the
creation, with the final job to follow (the temporary runs had no final job).
On the EPYC 7763 the run ended 399 s after its creation. Whether a run is within
360 s therefore depends on the CPU model the receipt job is given, unless the
receipt test, whose verdicts must stay, takes less time or its job a faster host.

A third hand-started run, Linux only, on the head after main's change to the
merge base choice (run 45750511818, commit ab5a8648a), was green in every job,
the final job included, and ended 334 s after its creation. Its matrix jobs
started 35 s after the creation and the final job took 23 s. The receipt job
took 272 s on a Xeon 6975P-C (compile 102.8 s, receipt test 145.2 s); the unit
parts took 199 s to 215 s, the corpus parts 146 s to 174 s, `static` 129 s and
`runtime` 71 s (on an EPYC 7763), so no part other than the receipt job went
over 4 min 30 s, and the receipt job went 2 s over it. Of the three runs of the
changed workflow, the two that gave the receipt job the EPYC 7763 ended after
399 s and 495 s (the second with macOS), the one that gave it the Xeon 6975P-C
after 334 s.

A fourth run on the final head, Linux only (run 45752662211, commit 75412ab8c),
was green in every job and ended 328 s after its creation: the matrix jobs
started 36 s after it, the receipt job took 267 s, the unit parts 210 s to 242 s,
the final job 23 s.

#### Two runs on the head after the test review (commit 5f276229c)

No ref held this head: the engine removes the `wf-try` ref of a call once the
call has run, and a push of one by hand was not allowed. So `gate.yml` was
dispatched on the ref `wf-try/work-283-26e0fade/call/57`, which holds 75412ab8c
and a `gate.yml` with the same bytes as the head's (`git diff` between the two
commits is empty for that file), with the workflow's `commit` input naming the
head: every job checked out and ran the head's files. The final job reads the
runs of the ref's own commit (75412ab8c), not of the head, so its pass says
only that the head's `gate-both-platforms.sh` found the head's expected job
names green there; the verdicts on the head are read below from the jobs of
the two runs themselves.

The Linux-only run (45761258632, created 05:23:18) was green in every job and
ended 337 s after its creation; the matrix jobs started 32 s to 33 s after it,
and the final job ran from 313 s to 337 s:

| Job | CPU model | Job | Compile | Tests |
|---|---|---|---|---|
| unit 1 of 4 | Xeon 6975P-C | 219 | 151.9 | 39.0 |
| unit 2 of 4 | EPYC 9V45 | 173 | 128.9 | 31.4 |
| unit 3 of 4 | Xeon 6975P-C | 202 | 151.6 | 29.1 |
| unit 4 of 4 | EPYC 9V45 | 165 | 122.9 | 30.1 |
| corpus walk 1 of 3 | Xeon 8573C | 209 | 137.1 | 55.5 |
| corpus walk 2 of 3 | Xeon 8573C | 174 | 112.0 | 48.7 |
| corpus walk 3 of 3 | Xeon 6975P-C | 167 | 97.0 | 45.2 |
| corpus receipts | Xeon 6975P-C | 276 | 104.9 | 145.9 |
| corpus rest | EPYC 9V45 | 151 | 88.8 | 50.4 |
| static | Xeon 6975P-C | 111 | | |
| runtime | Xeon 6975P-C | 81 | | |

The run with the `macos` input (45761335261, created 05:24:01) was green in
every job, the final job included, and ended 473 s after its creation. Its jobs
started 31 s to 33 s after it. The Linux parts took 160 s to 264 s (the receipt
job 264 s on a Xeon 6975P-C, its test 144.6 s; the slowest other part, unit 2
of 4, 242 s on an EPYC 7763), `runtime` 57 s and `static` 119 s. The four macOS
jobs ran each group whole under the group's name and took `static (macos-15)`
194 s, `unit (macos-15)` 366 s, `corpus (macos-15)` 421 s and `runtime
(macos-15)` 46 s. On macOS `static` fetched the whole history and `main`, and
`unit` took one commit and started the toolchain script, which installs
nothing there. The whole macOS groups reported 3069 unit tests and 41 and 170
corpus tests, as in the earlier macOS run (45736574792).

The tests run are the same as the whole groups of main at the same sources
(the branch changes no Rust source or test; its only change under `compiler/`
is the 13 lines of `compiler/Makefile` that take the part). Main's gate run on
1caef2cd5 (45757076977), whole groups: the unit job `3074 passed; 0 failed; 0
ignored`, the corpus job `41 passed` and `201 passed; 1 ignored`. In the
Linux-only run each unit part listed 3074 tests and ran its share, 769, 769,
768 and 768, 3074 together. The corpus parts reported `rest` 41 passed and
199 passed, 1 ignored (241 selected, which is the 243 listed minus the two
manifest-wide tests), each of the three walk parts and the receipt test 1 passed:
41 passed and 201 passed, 1 ignored together. Each walk part printed
`Pass=1052`, 3156 cases, which is the number of lines of
`tests/conformance/manifest.jsonl` that carry an `"id"` (`grep -c '"id"'`).

Not yet measured: the five runs of the question above on pushes to main after the merge. They are appended here,
each with its job times and the CPU model of its jobs, when they have run.

### The final job read a job listing that lagged, and two runs ended red without a failing group

Read with `gh api` on 2026-11-25 from the runs' records; the listing's lag
itself was not seen again, only its effect in the final job's log.

Run 39607651901 (a manual run on a work branch, head `291b948e`), second
attempt, which re-ran only `corpus (ubuntu-24.04)`. The group job ended at
13:40:45 with `success` and `Gate on both platforms` started at 13:40:48. Its
log shows four listings, at 13:41:00, 13:41:33, 13:42:05 and 13:42:38, each
with `MISSING corpus (ubuntu-24.04): no gate job` and every other group `ok`,
and the step failed. The script keeps only jobs that have a `completed_at`
(`.github/gate-both-platforms.sh`, `list`), and the revision's job listing
had no completed entry for the re-run job for at least those 98 s; the owner
saw it show the job complete at 13:46:42. Attempt 3, started 13:47, passed.
The listing was the only source the final job read for this run's own groups.
`needs.gate.result` of the same run, which the engine's mode of the same step
already reads, is `success` as soon as every group job has ended.

Run 40115097375 (main, head `a4f69f2e`), first attempt. The three jobs
`corpus`, `static` and `unit` (Linux) ended `cancelled` at 17:33:21, 17:33:21
and 17:30:34 with the annotation "The job has exceeded the maximum execution
time of 15m0s", while their own durations were not that long: `corpus` and
`static` list no step at all (the runner never reported one), and `unit` lists
every step as succeeded, the last ending at 17:19:42. The final job ran (it
runs on `!cancelled()`, so the run itself was not cancelled) and its log shows
`list jobs of run 40115097375` failing five times with HTTP 502 from 17:33:45
to 17:35:42. The fourth group job of that attempt shows the same delay without
losing its result: `runtime (ubuntu-24.04)` has every step ended by 17:14:20,
a minute after it began, and was recorded complete, with `success`, only at
17:24:40. So GitHub recorded job completions about ten minutes late in that
run (the `unit` job's last step ended 17:19:42 and the job was cancelled at
17:30:34, `corpus` and `static` at 17:33:21, twenty minutes after they began
and so past the 15 minutes their `timeout-minutes` allows), and a job whose
completion had not been recorded by the time limit was stopped by it. The
jobs did not run too long. The cause is on GitHub's side (the runner's step
results and the job's completion reached the service late or never), and the
jobs ended with no conclusion that says the group passed, so nothing in the
run can show them green; attempt 2 of the same run, started 2026-10-29, passed
every group. Only a re-run settles such a run.

### Candidate-compiler build budget per processor (2026-11-25)

The `performance-candidate-compiler` stage was 145 s for every Linux class (set
by the owner on 2026-10-13, then 160 s). On 2026-11-25 the owner set it per
class: 165 s on the EPYC 7763, 150 s on the 9V74 and 135 s on the 9V45, and the
Xeon 8573C column takes the larger of the row's largest class and its own runs
by the rule above (decision `owner-added-columns-take-the-larger-value`).

Replay. `recompute-time-budgets.py collect --workflow compute-regression.yml
--since 2026-10-13 --limit 150` kept the stage rows of the 150 newest runs
(runs 39684790607 to 45675708663), 83 rows of this stage. This workflow's job
logs carry no processor model, so each row takes the `Model name` of the
`identity.txt` in the retained artifact of its run (188 runs have one). Six runs
(39734174464, 39736066162, 39904624788, 39922530381, 39925043523, 40051650516)
were attempted twice and each attempt left its own artifact, created as that
attempt ended; the twelve rows of those runs take the processor of the artifact
of their own attempt, not of the run's retained one.

| processor | rows | min s | median s | max s | over 145 s | new budget | over the new budget |
|---|---:|---:|---:|---:|---:|---:|---:|
| EPYC 7763 | 40 | 126.8 | 136.2 | 152.0 | 5 | 165 | 0 |
| EPYC 9V74 | 16 | 101.2 | 124.1 | 144.8 | 0 | 150 | 0 |
| EPYC 9V45 | 21 | 94.1 | 102.6 | 125.4 | 0 | 135 | 0 |
| Xeon 8573C | 3 | 112.3 | 138.2 | 139.9 | 0 | 165 | 0 |
| Xeon 6975P-C (no column) | 3 | 113.8 | 115.7 | 122.2 | 0 | 165 | 0 |

No row is over its class's new budget. All five builds over 145 s were on the 7763.
The budget rule of the table (1.1 times the maximum plus the maximum's distance above
the median, rounded up to 5 s; "The margin of the budget rule" above), applied with
`budget_for` of `recompute-time-budgets.py` to these rows, gives the 7763 185 s from its
20 newest rows, the 9V74 185 s from its 16 rows and the 9V45 165 s from its 20 newest
rows; the owner's numbers are the stated ones, which are 20, 35 and 30 s below those.
The Xeon 8573C's three builds are 139.9 s at most with a median of 138.2 s, 160 s by the
rule, so its column is the row's largest class, 165 s.

### The first compiler build's extra time (2026-11-25)

`compute-regression.yml` times the candidate compiler's cold build
(`performance-candidate-compiler`) as the first heavy step of its job, and
since the merge-base compiler is cached ("Xeon Platinum 8573C column" above)
it is usually the only compiler the job builds. The first cold build of a job
is the slower one whichever compiler it builds ("`performance-candidate-compiler`
raised to 130 s" above), so the stage's budget covers time that is not the
candidate's. This section asks where that time goes.

**What the logs already show.** `run-check.pl` runs each stage under
`/usr/bin/time -p`, so the job logs carry its user and system time. In the two
dispatched runs that swapped the build order, read again on 2026-11-25:

| run | first build | real s | user s | sys s | second build | real s | user s | sys s |
|---|---|---:|---:|---:|---|---:|---:|---:|
| 37395372973 | candidate | 101.55 | 164.15 | 1.54 | baseline | 93.17 | 162.36 | 1.37 |
| 37395370468 | baseline | 107.10 | 163.19 | 1.56 | candidate | 93.20 | 162.37 | 1.42 |

The first build used about 1% more user time and took 9% and 15% more wall
time: its extra time is spent waiting, not computing. The host step of a
2026-11-25 pull request run (45604514931, an Intel Xeon 6975P-C) shows the
same kind of wait on a smaller scale: `/usr/bin/clang --version`, which reads
clang's binary and libraries for the first time in the job, took 5.0 s.

**Question and comparison, fixed before measuring.** A temporary workflow
(`tmp-first-build.yml`, run on the work branch, not kept) builds the
compiler's current source twice in each of 18 hosted `ubuntu-24.04` jobs, with
the job's two Cargo jobs, each build into its own empty target directory
after `cargo fetch`, so the two builds do the same work. Before the first
build each job applies one of three preparations, six jobs each: none;
reading every file of the active Rust toolchain (`rustc --print sysroot`) into
the page cache; or a 60 s wait that reads nothing. Each build records its wall,
user and system time, major page faults and file-system inputs (GNU `time`),
and the host's I/O and CPU pressure (`/proc/pressure`), page-ins and
`/proc/stat` counters around it and around the preparation.

- The cold page cache of the Rust toolchain (rustc, LLVM, the standard
  library, the linker) is the cause if, with no preparation, the first build
  takes at least 5% longer than the second in most jobs with user time within
  3% and far more file-system inputs and I/O stall, while after reading the
  toolchain the first build is within 3% of the second in at least five of six
  jobs and its inputs fall to the second's.
- It is not the cause if reading the toolchain removes less than half of the
  first build's median excess, or if the 60 s wait removes it as well (median
  ratio within 3%), which would point to something that passes with time at
  the start of a job, such as other activity on the host.
- A preparation is sufficient for the stage if the first build is within 5% of
  the second in every job of its arm.

**What the experiment leaves out.** Its jobs restore no Cargo cache. The order
effect it explains was measured in runs whose cache step missed (both runs in
the table above log `Cache not found` for the `formal-compute` key), so neither
the writeback of a restored `compiler/target` nor a restored build state can
account for it. A run whose cache step hits restores the target directory of
an earlier run of the same pull request, and Cargo's fingerprints then leave
the locked dependencies built and recompile only the `whitefoot` crate (read
from Cargo's rules, not observed in a run): a smaller build than a miss, which
therefore does not set the stage's slowest time. Whether that restore's
writeback slows the smaller build is not measured.

**Result (2026-11-25).** The experiment ran twice, in runs 45631141666
(commit `e81a64b67`) and 45632270254 (commit `99850e82c`), each with the 18
jobs above; the criteria are applied to each run and to the 36 jobs together.
The jobs landed on whatever hosts the pool gave them, so the arms' CPU models
differ (below). Ratio is the first build's wall time over the second's; inputs
are GNU `time`'s file-system inputs (blocks) of the build; the stall is the
build's `/proc/pressure/io` "full" time. The numbers of each job are in
[first-build-jobs-2026-11-25.tsv](first-build-jobs-2026-11-25.tsv), from which
every figure below can be recomputed.

| arm (jobs) | median ratio | range | first build 5% or more longer | median excess s | inputs, first / second (median) | I/O stall s, first / second (median) |
|---|---:|---|---:|---:|---|---|
| none (12) | 1.068 | 0.985 to 1.104 | 9 | 7.3 | 366,044 / 12 | 5.27 / 0.00 |
| toolchain read (12) | 0.999 | 0.979 to 1.015 | 0 | -0.1 | 5,952 / 0 | 0.34 / 0.01 |
| 60 s wait (12) | 1.050 | 0.988 to 1.085 | 6 | 5.5 | 366,004 / 16 | 3.68 / 0.01 |

Per run, the none arm's median ratio is 1.060 (45632270254) and 1.073
(45631141666), the toolchain arm's 0.994 and 1.008, the wait arm's 1.035 and
1.053. Against the criteria fixed above:

- The cold page cache is the cause. With no preparation the first build took
  5% or more longer in 9 of 12 jobs, and in 8 of those its user time was
  within 3% of the second's; its inputs were about 366,000 against 12 and its
  I/O stall 5.3 s against none. After reading the toolchain the first build was
  within 3% of the second in 12 of 12 jobs, and its inputs fell by 98% (to
  5,944 to 5,952 in every job, which the second build reads none of; what
  they are was not traced).
- The two conditions that reject the cause do not hold. Reading the toolchain
  removed all of the median excess (7.3 s to -0.1 s), more than half, and the
  60 s wait did not remove it: its median ratio, 1.050, is outside 3%, and its
  builds read as many blocks as the none arm's, since a wait reads nothing.
- The preparation is sufficient: the first build was within 5% of the second in
  every job of the toolchain arm, the largest ratio being 1.015.
- The preparation itself took 11.3 to 36.3 s, median 16.7 s, on the 12 hosts,
  more than the "several to a dozen-odd seconds" the choice between
  preparations was given. It is outside every labeled stage.

The excess is not the same on every host. In the none arm the Xeon 6975P-C
(five jobs; it is not a column of the table) took 6.9 to 10.4% longer, the
EPYC 7763 and 9V74 5.3 to 7.6% (two jobs each), and the two Xeon Platinum 8573C
jobs 0.985 and 0.999, although their first builds read as many blocks (about
366,000) and stalled 1.8 and 2.4 s on I/O. The 8573C jobs ran 138 to 140 s for
both builds, so what the first build lost there did not show as a longer first
build. The excess therefore depends on the host's disk as well as on the
cache being cold, and the arms' models were not balanced (the wait arm has
six Xeon 6975P-C jobs of twelve, the toolchain arm five).

**Two measurements after the preparation is chosen, fixed before they run.**
Both use temporary workflows on the work branch (`tmp-candidate-samples.yml`,
`tmp-build-order.yml`, not kept) that do what a `compute-regression.yml` run
does up to its compiler builds on hosted `ubuntu-24.04` machines: the same
host check, the merge-base worktree, the same untimed preparation step and the
same labeled stages and build commands, with no cache restored or saved, so
every build is into an empty target directory.

- The order check runs one job with the candidate built first and one with the
  merge-base compiler first, each building both. A job passes if its first
  build is within 5% of its second. A failing job means the preparation does
  not remove the order effect, and the preparation is chosen again.
- The samples budget `performance-candidate-compiler` by the table's rule. A
  batch is 40 jobs, 20 at a time, and a machine whose CPU model is not a column
  of the table builds nothing; batches repeat until each of the three EPYC
  columns and the Xeon 6975P-C column has 20 counted runs, and stop after ten
  batches (400 jobs, the first included). The stop depends on the counts, never
  on the times. The Xeon 6975P-C took 16 of the 36 jobs of the first
  experiment and 50 of the 80 of the second and third batches, which built
  nothing on it because the table had no column for it; it was given one before
  the fourth batch and is sampled from then on. A batch after the third names in
  its commit message the classes that already have 20 counted runs, whose jobs
  build nothing. A job's log counts only if it shows no cache action and as
  many `Compiling` lines as a build into an empty target directory (9 at
  `e7974f0c5`). The rule's value is taken whatever it is: where it is not below
  the present 160 s (every Linux class, when this was written) the stage's
  budget does not fall, which is a result, not a failure of the sampling. A class with fewer than 20 counted runs keeps its
  value, and a Xeon column follows the owner-column rule of
  `.github/recompute-time-budgets.py`. Only runs after the preparation count;
  the earlier runs, which include the first build's extra time, are left out.
  From the second batch each job publishes its sample as a branch of the
  repository, readable with git when the API's rate limit holds back the logs;
  the first batch and the order check are read from their logs.

The temporary workflows are removed from the branch before it merges; their
text is in commits `99850e82c` (the first-build experiment) and `e9afbfb98`
(the sampling and the order check).

**Result of the order check (2026-11-25).** Run 45682988713 (commit
`0acced3b9`) ran the two jobs after the preparation, each building both
compilers cold:

| first build | host | first s | second s | first over second |
|---|---|---:|---:|---:|
| merge-base compiler | EPYC 9V45 | 104.54 | 102.94 | +1.6% |
| candidate | Xeon 6975P-C | 105.92 | 104.11 | +1.7% |

Both jobs are within 5%, so the preparation removes the order effect that the
two October runs showed (9% and 15% over the second build, table above). Each
job's two builds show 9 `Compiling` lines. One job ran on each host, so the
check shows the effect gone on two models, not a comparison between models.

**Result of the sampling (2026-11-25 and 2026-11-26).** Eight batches of 40
jobs ran, 320 jobs in all, started from commits `0acced3b9` (run 45682988613),
`55f3b140e` (45684558422), `e45d9cfce` (45684558937), `cae1e3331`
(45687427581), `fce58e882` (45687428489), `d0a6832d0` (45731415552),
`95e71b441` (45731415194) and `738e4eaec` (45731415522). The Xeon 6975P-C had
no column until the fourth batch, so its jobs built nothing in the first three
and in the fifth and later batches (the fifth names it after `skip:`, the sixth
to eighth also the two EPYC classes that had 20). The 6975P-C's 23 runs are
all from the fourth batch. The sixth to eighth batches were started together
once the first five left the 9V45 at 14 runs, so the stop condition (20 counted
runs in each of the three EPYC classes and the 6975P-C) held by the seventh and
the eighth batch's jobs were counted as well. Eight batches are under the cap
of ten. Every one of the 111 builds exited 0 and shows 9 `Compiling` lines; the
first batch's were read from its job logs, the others from the published
branch subjects. No log shows a cache action (the workflow restores and saves
none). Seven jobs ran on a Xeon Platinum 8370C and one on a Xeon 6973P-C; they are
not columns of the table and built nothing. The 111 counted builds are listed in
[candidate-build-samples-2026-11.tsv](candidate-build-samples-2026-11.tsv), from
which each count, median and maximum below can be recomputed.

Main changed under the work while it was open: the rule gained the distance of
the maximum above the median ("The margin of the budget rule" above) and the
owner set the stage per class (section above), so the recompute was run again
on the merged table, with `.github/recompute-time-budgets.py table --write`
(window of 50, all runs counted). The column "1.1 x max" is the fixed 10% rule
the sampling was planned under, which the earlier version of this record gave;
"rule" is the table's rule now:

| class | counted runs | min s | median s | max s | 1.1 x max | rule | cell on main | new cell |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| epyc-7763 | 24 | 127.15 | 131.5 | 137.00 | 155 | 160 | 165 | 160 |
| epyc-9v74 | 29 | 104.83 | 109.2 | 139.59 | 155 | 185 | 150 | 185 |
| epyc-9v45 | 23 | 89.00 | 94.9 | 110.26 | 125 | 140 | 135 | 140 |
| xeon-6975p | 23 | 103.31 | 107.6 | 109.43 | 125 | 125 | no column (165) | 125 |
| xeon-8573c | 12 | 115.73 | 138.3 | 146.80 | 165 | 170 | 165 | 185 |

The 8573C cell has 12 runs, so it follows the owner-column rule: the larger of
the row's largest recomputed class value (185, the 9V74's) and its own 12 runs
by the rule (170). It therefore rises by 20 s, and so does the value an
unmapped model takes, since that is the largest Linux cell of the row.
Three cells rise over the owner's values on main (the 9V74 by 35 s, the 9V45 by
5 s and the 8573C by 20 s), which is the owner's to accept: the cells the owner
set are below the rule's on this row, as the section above records for the
runs it was set from.

What the numbers show:

- The 7763's cold build took 127.15 to 137.00 s with the preparation (116.2 to
  146.2 s in its nine runs of October without it), so the 93 s of the October
  pair is not what it takes now, and its cell falls only from 165 to 160 s.
- The 9V74's cell rises from 150 to 185 s. Four of its 29 builds (132.37,
  137.28, 138.99 and 139.59 s) took 132 to 140 s against 104.83 to 115.75 s for
  the other 25, and the rule adds the maximum's distance above the median
  (30.4 s) to 1.1 times the maximum. Without the four, 25 builds with a median
  of 108.9 s would give 135 s; with them it is 185 s. They were taken as they
  are, and no run was repeated. The owner's 150 s is 7.5% over the slowest of
  the 29.
- The 9V45's cell rises from 135 to 140 s, which is 27% over its slowest build
  (110.26 s); the owner's 135 s is 22% over it. The 6975P-C's cell, which had
  none, is 125 s, 14% over its slowest build (109.43 s), 40 s under the 165 s an
  unmapped model takes. The 6975P-C took 180 of the 320 jobs (56%), so most of
  a pull request run's candidate builds are judged by this cell.
- The 8573C ran 115.73 to 146.80 s in 12 runs and is the slowest class, but its
  own runs give 170 s, under the row's largest class, so its cell is the
  9V74's 185 s.

What this leaves out: the builds ran into an empty target directory, so a run
whose cache step hits builds less and is judged by the same cell; whether the
cache's writeback slows that smaller build was not measured; the pool's mix of
CPU models is not controlled (of the 320 jobs, the 6975P-C took 180, the 7763
50, the 9V74 47, the 9V45 23, the 8573C 12, the 8370C 7 and the 6973P-C 1), so
these shares are of one day and may change.

### Windows I/O host stages and the compiler build stage (2026-11-25)

**Question.** Can `run-check.pl` hold each step of `io-hosts.yml`'s
`completion-windows` job, whose steps ran outside it with no budget, and what
does each step take; and what does the `compiler/build` stage take on hosted
Linux runners, a labeled stage with no row whose runs on CI are rare.

**Earlier Windows runs.** Read from the Actions API on 2026-11-25: the
`completion-windows` job of 79 `io-hosts.yml` runs, the newest 40 runs on
`main` and the newest 40 manual runs (one is both), every one successful,
2026-10-23 04:09Z to 2026-11-25 12:15Z, with step times at the API's
one-second resolution. The job took 258 to
493 s (median 380). Its Rust step, which builds the compiler with the corpus
harness and runs the Windows cases, took 200 to 404 s (median 298); 3 of the 79
took more than 360 s. In run 45611988088 its build took 268 s ("Finished ...
in 4m 28s") and its cases 44.11 s. Every other step took at most 27 s (`Record
the host`; median 8), the llvm-mingw download at most 15 s and the driver links
at most 27 s.

**Probe on windows-latest.** Temporary workflow run 45622841522, commit
a49185fdc, job `windows-probe` (139235247506), read from its log. Every step
that might fail was marked to continue, and the job carries four failure
annotations, exit statuses 2, 17, 1 and 1.

- *The host.* `shell: bash` is `C:\Program Files\Git\bin\bash.EXE --noprofile
  --norc -e -o pipefail {0}`. Its `perl` is `/usr/bin/perl` (Perl 5.42.3), with
  Strawberry Perl third on the path, and `$^O` is `cygwin`. `/usr/bin` has
  `env`, `kill`, `ps` and `timeout` and no `time`; the one `time.exe` on the
  image is MSYS2's, at `/c/msys64/usr/bin`. `$RUNNER_TEMP` is `D:\a\_temp`,
  `/d/a/_temp` in the form the wrapper reads, and the step's script `{0}` is
  a Windows path, `D:\a\_temp\<guid>.sh`.
- *The shipped wrapper.* Its `exec '/usr/bin/time', '-p', @ARGV` fails with
  "Can't exec /usr/bin/time" and exit status 2: that is the step whose custom
  shell started the wrapper inline (`shell: bash -c 'exec perl
  .github/run-check.pl probe-inline bash --noprofile --norc -eo pipefail "$0"'
  {0}`), which shows that the single quotes and `"$0"` reach the wrapper
  intact, and the shipped test script `.github/test-run-check.sh`, which fails
  at its first check (status 2 where it expects 17). The same test script
  against a copy whose child runs the command itself (`exec { $ARGV[0] }
  @ARGV`) passed to its last line, "check runner: status, nesting, exclusion,
  limits, timeout, cancellation, orphan cleanup and time budgets pass", in 21 s.
  So the wrapper's fork, process group, lock under `/tmp` and absolute
  `/d/a/_temp/...` record work under this perl.
- *The helper form.* A step run as `shell: bash <helper> LABEL {0}`, whose
  helper `exec`s the wrapper around `bash --noprofile --norc -eo pipefail
  "$2"`, ran the step's script with `errexit` and `pipefail` on, kept its exit
  status (1 for `false`, 17 for `exit 17`) and printed the `== END` line.
- *Native processes under the wrapper.* A deadline of 3 s over `cmd //c "ping
  -n 40 ..."` (a native child and its native child) and over `ping` alone
  stopped both: `== STOP ...: deadline exceeded ==`, exit 124 after 5.15 s,
  and `tasklist` listed no `ping` or `cmd` 3 s later. A native exit status
  passes through (`cmd //c "exit 5"` gave 5). A native process left running
  after the command exits is not seen: `cmd //c "start /b ping -n 20 ..."`
  ended with exit 0 after 0.11 s and `ping.exe` stayed in `tasklist`; an msys
  process left running (`sh -c 'sleep 20 & echo started'`) is seen, `== ...
  left child processes after command exit ==`, exit 1.
- *CPU times.* After a CPU-bound native child (`powershell` summing three
  million integers) Perl's `times` gave children's user and system time 0 and
  0; after a CPU-bound msys child (`sh` counting to 100,000) it gave 0.687 and
  0.061. Under this perl the wrapper's `user` and `sys` lines would count msys
  processes only: a native child such as `cargo`, `clang` or a test image would
  show 0. The wrapper therefore prints no `real`, `user` or `sys` line on a
  Windows host, and the `== END` line gives the wall time there. A job-object
  count of the native children would give real CPU times; it needs a native
  helper, and the budgets read wall time only.

**Seven wrapped samples.** The same run's seven `windows-wrapped` jobs
(139235248500, 139235248315, 139235248002, 139235248029, 139235248120,
139235247910, 139235247922, in this order below) ran a copy of
`completion-windows` with every run step under that helper and the direct-exec
wrapper, the Rust step split into its build (`--no-run`) and its cases. All
seven passed every step. Each time is the wrapper's `== END` line in seconds,
and the budget is the Windows rule (1.25 times the slowest, rounded up to 5 s,
at least 10 s):

| Stage | Seven samples | Max | Budget |
|---|---|---:|---:|
| `windows-llvm-mingw` | 10.42 10.31 7.93 10.42 8.25 16.27 12.37 | 16.27 | 25 |
| `windows-clang-identity` | 0.43 0.86 0.74 0.97 0.85 0.34 0.55 | 0.97 | 10 |
| `windows-host` | 14.09 12.66 10.63 13.18 12.01 13.23 30.11 | 30.11 | 40 |
| `windows-test-images` | 10.64 9.82 6.53 10.31 6.92 8.22 10.81 | 10.81 | 15 |
| `windows-image-imports` | 1.39 1.38 0.84 1.40 0.86 1.08 1.40 | 1.40 | 10 |
| `windows-sched-deque` | 0.11 0.21 0.11 0.21 0.11 0.11 0.11 | 0.21 | 10 |
| `windows-sched-cpu-policy` | 1.49 1.38 0.95 1.44 0.95 1.08 1.38 | 1.49 | 10 |
| `windows-sched-startup` | 0.31 0.33 0.31 0.32 0.32 0.22 0.44 | 0.44 | 10 |
| `windows-default-route` | 0.34 0.34 0.32 0.34 0.32 0.33 0.33 | 0.34 | 10 |
| `windows-adapter-probe` | 0.11 0.11 0.11 0.11 0.11 0.11 0.11 | 0.11 | 10 |
| `windows-bounded-send` | 2.85 2.81 2.80 2.78 2.79 2.82 2.85 | 2.85 | 10 |
| `windows-ordinary-values` | 0.33 0.33 0.22 0.34 0.22 0.21 0.33 | 0.34 | 10 |
| `windows-bridge-init` | 0.22 0.21 0.12 0.21 0.11 0.11 0.22 | 0.22 | 10 |
| `windows-corpus-build` | 266.31 255.13 179.01 266.58 188.11 212.70 317.18 | 317.18 | 400 |
| `windows-corpus` | 50.53 42.17 31.39 42.58 33.46 36.75 45.06 | 50.53 | 65 |
| `windows-driver-links` | 24.67 18.54 12.83 19.36 13.07 15.89 21.08 | 24.67 | 35 |

The processors the host step printed were AMD EPYC 7763 (jobs 1 and 7), Intel
Xeon Platinum 8573C (jobs 2 and 4), AMD EPYC 9V45 (jobs 3 and 5) and 9V74
(job 6); the slowest build, 317.18 s, ran on a 7763, and the Windows column
is one column for all of them. Against the 79 earlier
runs, the build and case budgets together (465 s) lie above the slowest earlier
Rust step (404 s).

**Cold `compiler/build` on hosted Linux.** The same run's twenty `linux-build`
jobs on `ubuntu-24.04` (four processors), each a fresh checkout, `cargo fetch
--locked`, then `make -C compiler build`. The wrapper's `== END compiler/build`
time of each job, by the processor in its log, in seconds:

| Processor (`model name`) | Class column | Runs | Times | Max | Budget rule, rounded up to 5 s |
|---|---|---:|---|---:|---:|
| AMD EPYC 7763 64-Core Processor | `epyc-7763` | 4 | 113.68 114.29 107.98 114.10 | 114.29 | 126.12 → 130 |
| AMD EPYC 9V45 96-Core Processor | `epyc-9v45` | 2 | 81.04 87.44 | 87.44 | 99.38 → 100 |
| AMD EPYC 9V74 80-Core Processor | `epyc-9v74` | 0 | | | |
| INTEL(R) XEON(R) PLATINUM 8573C | `xeon-8573c` | 0 | | | |
| Intel(R) Xeon(R) 6975P-C | `xeon-6975p` (added by main after the sampling) | 13 | 90.74 94.56 94.95 94.05 92.03 93.95 98.06 92.75 89.42 92.15 88.62 91.73 92.63 | 98.06 | 113.30 → 115 |
| Intel(R) Xeon(R) Platinum 8370C CPU @ 2.80GHz | none | 1 | 115.47 | 115.47 | |

No class has the 20 runs the rule asks for; the 20 jobs are all the hosted
runs of the stage there are. Sampling the four mapped classes to 20 runs each
would take at least 74 more builds (four times 20, less the six runs they have),
about 2 to 3 minutes of runner time each, so about 3 hours: an estimate from
these 20 jobs, not a measurement, and a low one, since the job does not choose
its processor and 14 of the 20 landed on the two models that had no column when
the samples were read (the 6975P-C has one since the merge of main at 196152d23).
The row's cells, by the rule of the
budget-row decision for a row new to the table (each class with runs, the
budget rule on the runs it has, which is 1.1 times the maximum plus the
maximum's distance above the median, rounded up to 5 s with the 10 s floor; a
class with no run, the row's largest value; a model without a column, the
stage's largest Linux class value and a note): 130 for `epyc-7763`, 130 for
`epyc-9v74`, 100 for `epyc-9v45` and 130 for `xeon-8573c`, and, after the
merge of main at 196152d23 added the `xeon-6975p` column, 130 for it: the
column is an owner column with 13 runs of this stage, which the rule gives 115
(1.1 times 98.06 s plus 98.06 s less the median 92.63 s is 113.30 s; checked
with `budget_for` of `.github/recompute-time-budgets.py`), and an owner column
of a model with fewer than 20 runs takes the larger of that and the row's
largest (decision owner-added-columns-take-the-larger-value). The cells were
first computed on 2026-11-25 as the maximum plus 10%, the rule then in force;
after the rule of "The margin of the budget rule" reached the branch on
2026-11-26 they were recomputed with `RULES["spread"]` of
`.github/recompute-time-budgets.py` on the same times (113.68, 114.29, 107.98
and 114.10 s give 126.12 s; 81.04 and 87.44 s give 99.38 s) and are the same
five-second steps under both rules. The 6975P-C's 13 runs and the one on a Xeon
Platinum 8370C, which has no column, ran within these cells (98.06 and 115.47 s
against 130 s). Earlier CI runs of the stage, from the logs of the `io-bench.yml`
jobs read the same day (26 jobs that ran it, one build per compared revision):
20.95 to 33.64 s on the self-hosted runner `whitefoot-14900k` or `14900k`
(2026-10-04 to 2026-10-24), 107.42 and 60.40 s on `14900k-2` (2026-11-25), and
109.68 s on one hosted runner (2026-10-24). The `compute-bench.yml` logs were
not read. No workflow that runs the stage names a budget record, so an overrun
there is printed in the log and fails no job.

**The table in use (2026-11-25).** A temporary workflow built the stage three
times on one hosted runner, an AMD EPYC 9V45 (class column 100 s), each build
cold and with a budget record, which the workflows that run the stage do not
set (run 45679642459 on commit a1109614a, whose logs were read; the same
workflow on the head commit 23a294d48, run 45681749970, passed its three steps
and its logs were not read):

| Table | Build time | Wrapper's line | Verdict exit |
|---|---:|---|---:|
| the branch's | 77.53 s | `== BUDGET compiler/build: 77.5 s of 100 s (linux) ==` | 0 |
| a copy giving the stage 1 s | 79.12 s | `== OVER BUDGET: enforced: compiler/build took 79.1 s, over its 1 s linux budget ==` | 1 |
| `main`'s, with no row | 79.64 s | `== OVER BUDGET: enforced: compiler/build has no linux budget in ... ==` | 1 |

A manual run of `io-hosts.yml` on commit 23a294d48 (run 45682294237) passed all
19 steps of `completion-windows`, including the final verdict step. GitHub's
step records give whole seconds: the program-case build took 259 s of its 400 s
budget, the cases 46 s of 65 s, the driver links 23 s of 35 s and the test
images 11 s of 15 s. The run's logs were not read, because the account's API
quota was spent, so its `== START` and `== END` lines are not recorded here. The
verdict then passed when its record file was never written, so that run alone
did not show that the steps ran under the wrapper. From commit a57eb3342 the
verdict step fails when the record does not exist, which the wrapper creates
before it runs any stage, and the wrapper test requires the record to exist,
and be empty, after a stage within its budget.

**The wrapper test against its probes (2026-11-25).** A temporary workflow ran
`.github/test-run-check.sh` of the head on `ubuntu-24.04` (run 45686947823, probe
commit 7b919be69 on top of a57eb3342) against the wrapper of each probe and
required the test to fail at the line the probe is meant to reach, reading the
last commands of the shell's trace. All five steps passed: the head's wrapper
passes the test; the wrapper without the Windows host guard (2fa583063) fails at
the `grep -qE '^(real|user|sys) '` line; the wrapper that reads its own CPU
times (270f1e7a4) fails at the awk that requires `real`, `user` of at least 0.3 s
and `sys` before `== END cpu:`; the wrapper without the `cygwin` host name
(1dd59da81) fails at the grep for the Windows budget; and the wrapper without
the up-front creation of the record fails at the new `test -e` on the record.

The same workflow ran again with the test as commit af527d5ca extended it: 153
lines that read `io-hosts.yml`, the table and `compiler/Makefile`, run the job's
default shell and run its last step (run 45690894835 on commit b7d4fee92, which
adds the workflow to af527d5ca). All 14 steps passed. The runner's `awk` was GNU
Awk 5.2.1 (`/usr/bin/gawk`) and its `sh` was dash; the test passes there as it
does under the awk and `sh` of macOS. Nine probes made the test fail at the line
each is meant to reach, read from the shell's trace: the four above; a step of
the job without an id (`grep -qx noid`); a default shell that does not run the
wrapper (the `grep` for `run-check.pl "$GITHUB_ACTION"`); a step with no row in
the table (the `cmp` of the step ids and the rows); a verdict step whose message
is not the guard's (the `grep` on `verdict-unset.log`); and no `compiler/build`
row (the awk that ends `exit (!found || bad)`).

**The Windows job under four probes (2026-11-25).** The REST quota of the
account was spent, so no manual run was possible; four temporary workflows,
each started by the push of its commit at 19:37 UTC, ran a copy of the
`completion-windows` job on `windows-latest`. The copy is the text of
`io-hosts.yml` from `completion-windows:` to the job's last step except the two
lines that tie it to the scope job (`needs` and `if`), with one more last step
that asserts what the record of the timing script holds. The commits are
children of a57eb3342 and are not on the branch. Job and step results were read
through GraphQL, where each job's annotations hold the asserting step's notice:

| Probe | Commit, run | Steps that failed | The record, as the asserting step read it |
|---|---|---|---|
| none | c10caa455, 45686947337 | none | exists, no `ENFORCED` entry |
| `windows-test-images` at 1 s | 6aadab2d6, 45686948134 | the verdict step | exactly one entry: `ENFORCED: windows-test-images took 6.7 s, over its 1 s windows budget` |
| every `windows-*` row at 0 s | ce6359c6b, 45687066065 | the verdict step | 16 entries, whose labels are the 16 table rows |
| the job's default shell is plain `bash` | 268af7a77, 45686948835 | the verdict step | the file does not exist |

The labels of the 0 s run are `windows-adapter-probe`, `windows-bounded-send`,
`windows-bridge-init`, `windows-clang-identity`, `windows-corpus`,
`windows-corpus-build`, `windows-default-route`, `windows-driver-links`,
`windows-host`, `windows-image-imports`, `windows-llvm-mingw`,
`windows-ordinary-values`, `windows-sched-cpu-policy`, `windows-sched-deque`,
`windows-sched-startup` and `windows-test-images`: every timed step reached the
wrapper under its own id, hyphens included, and its budget row was found. The
plain-shell run shows that the new check in the verdict step, and not the timing
script, ends a job whose steps were not timed. In the run without a probe,
GitHub's step records give, in whole seconds: building the program cases 179 s
(budget 400 s), running them 31 s (65 s), the driver links 12 s (35 s) and the
test images 7 s (15 s); the 0 s run took 253, 42, 20 and 10 s. The logs of these
runs, whose `== START` and `== END` lines name each label, were not read.

**A step that main added, found by the form test on the self-hosted runner
(2026-11-26).** The `static` check of the fast workflow, which runs
`.github/test-run-check.sh` as part of `repository-invariants` on the
self-hosted 14900K runner, failed with no message about 19.6 s into the test, on
commit 213247340 (run 45787129711) and again on 435144ab2 (run 45795788323), at
the same recipe line and after the same time, which a timing flake would not
repeat. A temporary
workflow on the same runner class (run 45795787453, commit 435144ab2) ran the
test as `sh -x` under the wrapper, as that job does. The host was Ubuntu 26.04.1
LTS with `sh` dash, `awk` mawk 1.3.4 20260129, bash 5.3.9 and perl 5.40.1; the
trace has 301 lines and ends at `grep -qx noid .../windows-steps` and `exit 1`:
the awk that lists the Windows job's steps printed a step without an id. The
step is "Bound Windows connects to a listener that never answers", which main
added in commit fdeb8cd41 (2026-11-25) and which reached this branch when main's
2050ce844 was merged (954c1811e), after the evidence above was read; it had no
`id`, and so no budget row. That is the case the test is written for, not a
difference of awk: the two earlier runs of the test on Linux (`ubuntu-24.04`,
gawk 5.2.1) read a tree that did not have the step. The test stops at its first
failing line, so the checks after it had not run on mawk. With the step's id
and a row added (commit ca4e9df9d), `static` passed on the self-hosted runner
(run 45797758879, 64 s), which runs every awk script of the test under mawk.
Before that run the comment pattern `/^[ \t]*(#|$)/` of the test's two table
scripts, an anchor inside an alternation, was rewritten as
`/^[ \t]*#/ || /^[ \t]*$/`; no run shows that mawk reads the first form
differently, and only the second form has been run on mawk.

**The new step in eight runs (2026-11-26).** A temporary workflow ran the
`completion-windows` job of `io-hosts.yml` as a matrix of eight (run
45797757284, commit ca4e9df9d): the job's text unchanged but for its `needs` and
`if` lines, with the new step's row provisionally at 600 s. All eight jobs
passed, the final verdict step included. The wrapper's `== END <label>` lines
were read from each job's log. The matrix entries ran on four processors, by
entry: 1 EPYC 7763, 2 EPYC 9V74, 3 Xeon Platinum 8370C, 4 EPYC 7763, 5 EPYC
7763, 6 Xeon Platinum 8370C, 7 EPYC 9V74, 8 Xeon Platinum 8573C. The wall times
of the new step were 45.47, 44.84, 48.64, 45.35, 45.36, 47.70, 45.01 and 49.55 s
in that order: 44.84 to 49.55 s on every processor, 11 to 13% of the job's
timed stages (355 to 424 s in sum), with a slowest-to-fastest ratio of 1.10
where the program-case build's is 1.22. The budget rule of the Windows column,
1.25 times the slowest run, is 61.94 s, which rounds up to 65 s: the row
`windows-bounded-connect` is 65. The fastest and slowest `END` time of each
stage in the eight runs against its row:

| Stage | Fastest | Slowest | Budget |
|---|---:|---:|---:|
| `windows-llvm-mingw` | 8.82 | 11.19 | 25 |
| `windows-clang-identity` | 0.42 | 1.30 | 10 |
| `windows-host` | 8.88 | 15.85 | 40 |
| `windows-test-images` | 8.94 | 11.95 | 15 |
| `windows-image-imports` | 1.06 | 1.59 | 10 |
| `windows-sched-deque` | 0.11 | 0.22 | 10 |
| `windows-sched-cpu-policy` | 1.07 | 1.39 | 10 |
| `windows-sched-startup` | 0.32 | 0.34 | 10 |
| `windows-default-route` | 0.21 | 0.41 | 10 |
| `windows-adapter-probe` | 0.11 | 0.21 | 10 |
| `windows-bounded-send` | 2.81 | 2.91 | 10 |
| `windows-bounded-connect` | 44.84 | 49.55 | 65 |
| `windows-ordinary-values` | 0.31 | 0.33 | 10 |
| `windows-bridge-init` | 0.21 | 0.22 | 10 |
| `windows-corpus-build` | 216.63 | 264.11 | 400 |
| `windows-corpus` | 36.39 | 52.31 | 65 |
| `windows-driver-links` | 15.57 | 21.28 | 35 |

No stage of any run was over its budget, so none of the 16 rows set on 25
November needed a raise; `windows-corpus` at 52.31 s would round to 70 s if the
rule were applied to these eight runs alone, and keeps the 65 s of the seven
runs it was set on, as a Windows value is raised only by the owner. The new
image the Makefile builds for the step did not push `windows-test-images` past
its row: 8.94 to 11.95 s against 15 s.

**The branch's own workflow (2026-11-26).** The engine's full check starts
`io-hosts.yml` by hand on main's copy of the file with the branch's commit, so
its Windows job is main's job, which has no wrapper, no step ids and no verdict
step, and it cannot show the new wiring. The copies of the job above are not
the workflow itself either. Three manual runs, `gh workflow run io-hosts.yml
--ref <branch>` on branches that `run_tests` published, so that GitHub ran each
commit's own copy of the workflow, were read once they had ended. Their
`event` is `workflow_dispatch` and their `headSha` the commit named, as
`gh run view` gives them; the Windows logs were read with
`gh run view <run> --log --job <job>`.

| Run | Commit | Differs from the head a75b4997f by | Conclusion | Failed steps |
|---|---|---|---|---|
| 45809134331 | a75b4997f | nothing (the head) | success | none |
| 45809139326 | b2313b365 | `windows-test-images` at 1 s in the Windows column | failure | `completion-windows`: "Hold every stage to its time budget" |
| 45809143681 | db31cc2f3 | the job's default shell plain `bash` | failure | `completion-windows`: "Hold every stage to its time budget" |

- **The head.** Every job that ran passed (`completion-linux` and
  `completion-windows`; "Test results" is skipped in a manual run without the
  engine's request). On an AMD EPYC 7763, the Windows log has one `START` line
  and one `END` line, `== END <label>: <s> s, exit 0 ==`, for each of 17
  labels, and the 17 labels sorted equal the 17 `windows-*` rows of the table
  (`cmp`). The `END` times in seconds, in step order of the table: 11.98, 0.44,
  12.65, 11.65, 1.49, 0.11, 1.41, 0.32, 0.43, 0.11, 2.88, 45.40 for the
  bounded connect, 0.32, 0.22, 303.17 for the program-case build, 43.86 for the
  program cases and 20.47, each within its row. The log has no `real`, `user` or
  `sys` line and no `OVER BUDGET` line, and the verdict step printed
  `time budgets: every recorded stage finished within its budget`.
- **The 1 s row.** On an AMD EPYC 9V74 the only failed step of the run was the
  verdict step. The log has the 17 `START` and 17 `END` lines with the labels of
  the table, and one `== OVER BUDGET: enforced: windows-test-images took 9.6 s,
  over its 1 s windows budget ==` line after that stage's `END` line (9.59 s,
  exit 0). The verdict step's output is `== TIME BUDGETS EXCEEDED ==` with a
  single entry, `ENFORCED: windows-test-images took 9.6 s, over its 1 s windows
  budget`, and exit code 1; the stage itself kept its status 0, as the decision
  that overruns fail only the final verdict says.
- **The plain shell.** On an AMD EPYC 9V74 the only failed step of the run was
  the verdict step, which printed `no stage ran under run-check.pl: the time
  budget record '/d/a/_temp/time-budget-overruns.txt' does not exist` and exited
  1. The log has no `== START` and no `== END` line, and every other step
  passed: a job whose default shell does not reach the wrapper does not stay
  green.

These runs hold for a head whose `.github/run-check.pl`,
`.github/workflows/io-hosts.yml` and Windows rows are those of a75b4997f
(`git diff 1b58e6b97 a75b4997f` is empty for the first two, which the merge of
main did not touch, and the rows are the same); a later change to any of them
needs the three runs again on a new head, each probe made as a child of it.
The probe commits are not on the branch.

**After the merge of main at 196152d23.** That merge changed two of the three:
`.github/run-check.pl` gained the `WHITEFOOT_CHECK_KILL_AFTER` setting, and the
corpus step's filter in `.github/workflows/io-hosts.yml` gained
`programs::open_read_paths::` (`git diff a75b4997f 6d5b0da5c --
.github/run-check.pl .github/workflows/io-hosts.yml` is those two changes and a
comment). The Windows values are the same and the table gained a seventh
column, `xeon-6975p`. The three runs above therefore hold for a75b4997f only,
and the three were made again on the merged head 6d5b0da5c and on one child of
it for each probe, at 15:40 UTC, as before (`gh workflow run io-hosts.yml --ref
<branch>` on the branches `run_tests` published; `workflow_dispatch` events
whose `headSha` is the commit named).

| Run | Commit | Differs from the head 6d5b0da5c by | Conclusion | Failed steps |
|---|---|---|---|---|
| 45851373148 | 6d5b0da5c | nothing (the head) | success | none |
| 45851378104 | 487a5556b | `windows-test-images` at 1 s in the Windows column | failure | `completion-windows`: "Hold every stage to its time budget" |
| 45851383306 | fa9879a58 | the job's default shell plain `bash` | failure | `completion-windows`: "Hold every stage to its time budget" |

- **The head.** Every job that ran passed (`completion-linux` and
  `completion-windows`; "Test results" is skipped in a manual run without the
  engine's request). On an AMD EPYC 7763, the Windows log has one `START` line
  and one `END` line for each of 17 labels, and the 17 labels sorted equal the
  17 `windows-*` rows of the table (`cmp`). The `END` times in seconds, in step
  order of the table: 10.71, 0.44, 11.25, 12.28, 1.49, 0.11, 1.41, 0.42, 0.34,
  0.11, 2.82, 45.72 for the bounded connect, 0.33, 0.22, 272.97 for the
  program-case build, 45.21 for the program cases, which now also run
  `programs::open_read_paths::`, and 21.03 s, each within its row (the cases at
  45.21 s of 65 s). The log has no `real`, `user` or `sys` line and no `OVER
  BUDGET` line, and the verdict step printed `time budgets: every recorded
  stage finished within its budget`.
- **The 1 s row.** On an AMD EPYC 9V45 the only failed step of the run was the
  verdict step. The log has the 17 `START` and 17 `END` lines with the labels
  of the table (sorted, they equal the 17 `windows-*` rows), and one `== OVER
  BUDGET: enforced: windows-test-images took 7.0 s, over its 1 s windows budget
  ==` line after that stage's `END` line (6.97 s, exit 0). The verdict step's
  output is `== TIME BUDGETS EXCEEDED ==` with a single entry (`grep -c
  'ENFORCED:'` over the whole log gives 1), `ENFORCED: windows-test-images took
  7.0 s, over its 1 s windows budget`, and exit code 1. The other 16 stages
  ended within their rows: 6.80, 0.74, 10.94, 0.94, 0.10, 0.96, 0.31, 0.22,
  0.11, 2.80, 50.11 for the bounded connect, 0.22, 0.21, 170.05 for the
  program-case build, 31.49 for the program cases and 12.14 s.
- **The plain shell.** On an AMD EPYC 9V74 the only failed step of the run was
  the verdict step, which printed `no stage ran under run-check.pl: the time
  budget record '/d/a/_temp/time-budget-overruns.txt' does not exist` and exited
  1. The log has no `== START` and no `== END` line.

These three runs hold for a head whose `.github/run-check.pl`,
`.github/workflows/io-hosts.yml` and Windows rows are those of 6d5b0da5c; a
later change to any of them needs the three again. The probe commits are not on the
branch.

**After the merge of main at 460f31abb.** That merge (main's change to when
`io-hosts.yml` checks a revision) changed `.github/workflows/io-hosts.yml`
outside the Windows job's steps: the nightly `schedule` trigger, the `scope`
job, the new `reason` job, `needs.scope.outputs.needed == 'true'` in the `if:`
of `completion-linux` and `completion-windows`, `reason` in the `needs` of
`results`, and header comments. `.github/run-check.pl` and the 17 `windows-*`
rows are the same as at 6d5b0da5c (`git diff 6d5b0da5c 094cf1617 --
.github/run-check.pl` is empty and the rows compare equal), so the runs on
6d5b0da5c hold for the unchanged steps only; the three were made again on the
merged head 094cf1617 and on one child of it for each probe, dispatched at
04:24 UTC on 2026-11-27 (`gh workflow run io-hosts.yml --ref <branch>` on the
branches `run_tests` published; `workflow_dispatch` events whose `headSha` is
the commit named). In each run the `scope` job decided to check ("io-hosts.yml
checks the change from 460f31abb3b6: it touches .github/run-check.pl and 2
more paths its jobs read").

| Run | Commit | Differs from the head 094cf1617 by | Conclusion | Failed steps |
|---|---|---|---|---|
| 45939776880 | 094cf1617 | nothing (the head) | success | none |
| 45939779676 | 92b5e14ec | `windows-test-images` at 1 s in the Windows column | failure | `completion-windows`: "Hold every stage to its time budget" |
| 45939782821 | 86d4c41d3 | the job's default shell plain `bash` | failure | `completion-windows`: "Hold every stage to its time budget" |

- **The head.** Every job that ran passed (`completion-linux`,
  `completion-windows`; "Test results" is skipped in a manual run without the
  engine's request). On an AMD EPYC 7763, the Windows log has one `START` line
  and one `END` line for each of 17 labels, and the 17 labels sorted equal the
  17 `windows-*` rows of the table (`cmp`). The `END` times in seconds, in step
  order of the table: 13.33, 0.44, 9.25, 11.94 for the test images, 1.47,
  0.11, 1.35, 0.33, 0.43, 0.11, 2.87, 45.33 for the bounded connect, 0.32,
  0.21, 254.07 for the program-case build, 46.45 for the program cases and
  21.60, each within its row (the test images at 11.94 s of 15 s, the cases at
  46.45 s of 65 s). The log has no `real`, `user` or `sys` line and no `OVER
  BUDGET` line, and the verdict step printed `time budgets: every recorded
  stage finished within its budget`.
- **The 1 s row.** On an AMD EPYC 9V74 the only failed step of the run was the
  verdict step. The log has the 17 `START` and 17 `END` lines with the labels
  of the table (sorted, they equal the 17 `windows-*` rows), and one `== OVER
  BUDGET: enforced: windows-test-images took 9.7 s, over its 1 s windows budget
  ==` line after that stage's `END` line (9.66 s, exit 0). The verdict step's
  output is `== TIME BUDGETS EXCEEDED ==` with a single entry (`grep -c
  'ENFORCED:'` over the whole log gives 1), `ENFORCED: windows-test-images took
  9.7 s, over its 1 s windows budget`, and exit code 1. The other 16 stages
  ended within their rows: 9.37, 0.97, 9.57, 1.20, 0.11, 1.08, 0.33, 0.34,
  0.11, 2.80, 50.11 for the bounded connect, 0.32, 0.22, 204.96 for the
  program-case build, 38.27 for the program cases and 15.91 s.
- **The plain shell.** On an AMD EPYC 9V74 the only failed step of the run was
  the verdict step, which printed `no stage ran under run-check.pl: the time
  budget record '/d/a/_temp/time-budget-overruns.txt' does not exist` and exited
  1. The log has no `== START` and no `== END` line, and every other step
  passed.

On the same two probe commits, `static` through `run_tests` read the checks of
the wrapper's test: on the plain-shell commit it failed in the group
`windows_shell` at `grep -q run-check.pl "\$GITHUB_ACTION"` (run 45940179125),
and on the 1 s commit it failed in the group `windows_form`, whose table awk
requires a Windows value of at least the 10 s floor (run 45940286107). So the
1 s probe cannot reach the branch through `static` as it is; it exists only for
the run above. The head's `static` passed (run 45939646815), and so did the
conformance adapter test on it (run 45940284980, 160 s).

These three runs hold for a head whose `.github/run-check.pl`,
`.github/workflows/io-hosts.yml` and Windows rows are those of 094cf1617; a
later change to any of them needs the three again. The probe commits are not on
the branch.

**After the merge of main at 31212ee4a.** That merge (main's change that lets
any context end the execution with a status) added `programs::process_exit::`
to the corpus filter of the step "Run the shared Windows program cases", the
only line of `.github/workflows/io-hosts.yml` that differs from 094cf1617
(`git diff 094cf1617 8781c1fe6 -- .github/workflows/io-hosts.yml`);
`.github/run-check.pl` and the 17 `windows-*` rows are the same (main added
rows for the gate's parts only). The runs on 094cf1617 therefore hold for the
steps only, and the three were made again on the merged head 8781c1fe6 and on
one child of it for each probe, dispatched at 05:12 UTC on 2026-11-27 as before
(`gh workflow run io-hosts.yml --ref <branch>` on the branches `run_tests`
published; `workflow_dispatch` events whose `headSha` is the commit named).

| Run | Commit | Differs from the head 8781c1fe6 by | Windows job | Linux job |
|---|---|---|---|---|
| 45944406913 | 8781c1fe6 | nothing (the head) | success | failed at its budget verdict (attempt 1), success after one re-run (attempt 2) |
| 45944409355 | b707bdb79 | `windows-test-images` at 1 s in the Windows column | failure: "Hold every stage to its time budget" | the same as the head's |
| 45944412138 | 5c98a9ce3 | the job's default shell plain `bash` | failure: "Hold every stage to its time budget" | success |

- **The head.** On an AMD EPYC 7763 the Windows log has one `START` line and
  one `END` line for each of 17 labels, and the sorted labels equal the 17
  `windows-*` rows of the table (`cmp`). The `END` times in seconds, in step
  order of the table: 10.68, 0.53, 14.12, 11.83, 1.51, 0.11, 1.48, 0.33, 0.44,
  0.11, 2.91, 45.53 for the bounded connect, 0.33, 0.21, 256.85 for the
  program-case build, 48.14 for the program cases, which now also run
  `programs::process_exit::`, and 20.95 s, each within its row (the cases at
  48.14 s of 65 s, so no raise goes to the owner). The log has no `real`,
  `user` or `sys` line and no `OVER BUDGET` line, and the verdict step printed
  `time budgets: every recorded stage finished within its budget`.
- **The 1 s row.** On an AMD EPYC 9V74 the only failed step of the Windows job
  was the verdict step. The log has the 17 `START` and 17 `END` lines with the
  labels of the table, and one `== OVER BUDGET: enforced: windows-test-images
  took 8.9 s, over its 1 s windows budget ==` line after that stage's `END`
  line (8.88 s, exit 0). The verdict step's output is `== TIME BUDGETS EXCEEDED
  ==` with a single entry (`grep -c 'ENFORCED:'` over the log gives 1),
  `ENFORCED: windows-test-images took 8.9 s, over its 1 s windows budget`, and
  exit code 1. The other 16 stages ended within their rows: 10.43, 0.87,
  12.50, 1.14, 0.12, 1.06, 0.31, 0.23, 0.11, 2.81, 44.31 for the bounded
  connect, 0.22, 0.21, 205.91 for the program-case build, 40.58 for the program
  cases and 15.68 s.
- **The plain shell.** On an AMD EPYC 9V74 the only failed step of the Windows
  job was the verdict step, which printed `no stage ran under run-check.pl: the
  time budget record '/d/a/_temp/time-budget-overruns.txt' does not exist` and
  exited 1. The log has no `== START` and no `== END` line, and every other
  step passed.
- **The Linux job.** In the first attempt of the head's run and of the 1 s
  run, the job `completion-linux`, which this work does not change, failed at
  its own budget verdict: `linux-runtime-tsan` took 10.52 s and 10.41 s
  against its row of 10 s, the floor on every class. The job's other stages
  were slow in the same two runs (`linux-default-tsan` 5.31 s and 5.51 s
  against 4.10 to 4.41 s in every other run of the job in this section and the
  last), and the same stage took 7.81, 8.81 and 8.71 s in the three runs on
  094cf1617 and 8.71 s in the plain-shell run of this section, so the overrun
  is a slow runner and not the change: the stage's command and the wrapper's
  measured interval are the same. As the rule for an overrun the change cannot explain,
  the failed Linux job of each of the two runs was re-run once (`gh run rerun
  <run> --job <job>`; the Windows jobs of attempt 1 were not re-run and their
  results stand): `linux-runtime-tsan` took 8.71 s in the head's run and 8.51 s
  in the 1 s run, and both verdicts printed `time budgets: every recorded stage
  finished within its budget`. The head's run then concluded `success`, and in
  the 1 s run the only failed job was `completion-windows`. The stage's row is
  not raised; it sits at the floor with 7.81 to 10.52 s over eight runs.

On the same probe commits `static` through `run_tests` read the checks of the
wrapper's test again: on the plain-shell commit it failed in the group
`windows_shell` at `grep -q run-check.pl "\$GITHUB_ACTION"` (run 45944435742),
and on the 1 s commit in the group `windows_form`, whose table awk requires a
Windows value of at least the 10 s floor (run 45945450647). `static` passed on
the head seven times (runs 45944289637, 45944812340, 45945071142, 45945072839,
45945074187, 45945292379 and 45945551227, on the 14900K with the 20 groups side
by side), `runtime` passed (45944812340, 45945292379) and so did the
conformance adapter test (45944433771, 180 s).

These three runs hold for a head whose `.github/run-check.pl`,
`.github/workflows/io-hosts.yml` and Windows rows are those of 8781c1fe6; a
later change to any of them needs the three again. The probe commits are not on
the branch.

**The `repository-invariants` stage with the wrapper test grown (2026-11-26).**
The full check of the merge of main at 3e59fcdde (the gate, run 45883143138, on
bec09021f) had one failure: in `static`, on an AMD EPYC 9V45, `repository-
invariants` took 28.13 s against its 25 s. The stage runs
`.github/test-run-check.sh`, to which this work added the CPU case (a child that
computes for one second), the two cygwin host cases, the case of a command that
cannot be executed and the form checks of the Windows job. Two measurements of
that addition, on the same script with and without it: 24.86 s against 27.06 s
on one host (`/usr/bin/time -p sh .github/test-run-check.sh`, main's
`.github/` taken with `git archive 3e59fcdde`), which is 2.2 s (user time 1.25 s
against 2.50 s, so about one second of it is the CPU case), and 25.73 s on main's
own push run 45862894314 against this branch's 28.13 s on the same class, 2.4 s.
The rest is the seven other wrapper starts of the added cases, about 0.15 s each.

The stage was already at its budgets in main's runs, which the full check does
not show: three of them went over the table before this work (25.7 s of 25 s on
the 9V45, 30.7 s and 30.3 s of 30 s on the 7763; runs 45862894314, 45863013206
and 45876571777). The stage times of 2026-11-26 after `test-fast-state` left
it, from the logs of the `static` jobs of the gate runs of that day, of main's
pushes and of the full checks of works whose commits do not touch the files
the stage reads (the compare of each commit with the main it was merged with
lists none of them; two more runs, 45854669251 and 45866495281, whose commits
change `.github/test-gate-both-platforms.sh` or
`.github/test-completion-scratch.sh` and `Makefile`, are left out):

| Class | Runs | Seconds | Rule on them | Rule with +2.4 s | Table before |
|---|---:|---|---:|---:|---:|
| `epyc-7763` | 4 | 29.73 29.84 30.34 30.74 | 35 | 40 | 30 |
| `epyc-9v74` | 3 | 27.63 28.64 29.84 | 35 | 40 | 30 |
| `epyc-9v45` | 1 | 25.73 | 30 | 35 | 25 |
| `xeon-6975p` | 5 | 25.23 25.33 25.43 25.43 25.53 | 30 | 35 | 30 |

The rule values are `budget_for` of `.github/recompute-time-budgets.py`; they
were a proposal for the owner and are not in the table. The owner did not raise
the row: Whitefoot #599, merged as 10c976ebb, made `.github/test-run-check.sh`
run its cases in 14 groups side by side, each with a lock of its own, so that
the test takes about as long as its slowest group and the stage takes 8 to 14 s
on every class against the 25 to 30 s above (the owner's figure; it was not
re-measured here). The cases this work added are in groups of their own in that
structure: `cpu` (the one-second computing child), `cygwin` (the two Windows
host cases), `missing_command`, and three for the Windows job's form,
`windows_form` (the steps against the table rows and the `compiler/build` row),
`windows_shell` (the default shell, run as the runner runs it) and
`windows_verdict` (the job's last step). The `repository-invariants` row is main's
(30 30 25 30 30 30), and the question `repository-invariants-budget` was
withdrawn.

### linux-runtime-tsan raised to 15 s

`linux-runtime-tsan`, the TSan stage of `completion-linux` in `io-hosts.yml`,
failed its 10 s budget on identical source: on Whitefoot #605 two manual runs
of one branch, whose commits differ only in a workflow variable, a comment and
documents, took 8.81 s (passed) and 10.71 s (over), and a re-run took 8.70 s;
earlier, two runs of another work took 10.52 s and 10.41 s and passed on re-run
(8.71 s and 8.51 s). Every test passed in all of them.

**What the stage is.** `completion-tsan` builds the harness with
`-fsanitize=thread -O1` (its object directory is not shared with the two TSan
stages before it, so the whole runtime is compiled and linked, two jobs at a
time) and then runs the harness three times on real threads. It is compile and
thread-scheduled run, all processor time on a four-processor runner.

**The times.** From the logs of the runs above, ten stage times, in seconds:
7.81, 8.51, 8.70, 8.71, 8.71, 8.71, 8.81, 10.41, 10.52, 10.71 (median 8.71,
maximum 10.71; the 8.81 s of #605 and the 8.81 s of the earlier work are
counted once, which the rule's result does not depend on). From GitHub's public job listing, the step
`Thread sanitizer over the bridge and the ring` of the 16 `completion-linux`
jobs that ran it in io-hosts runs from 2026-11-27 to 2026-12-03 lasted 7 to 10 s
(median 9, maximum 10; one-second resolution, with the step's own start and
end included). The step's job logs need a login and were not read, so the
figures of the step are not the wrapper's `== END` times.

**Why it varies.** The two slow runs recorded earlier were slow in the whole
job: `linux-default-tsan` took 5.31 s and 5.51 s against 4.10 to 4.41 s in
every other run (about 25% longer, as this stage's 10.5 s against 8.7 s). The
code and the commands were the same, so the runner was slower. That the extra
time lies in the compile and not in the thread run, and which CPU model the
slow runners had, are not shown: the io-hosts logs name no CPU model, and no
probe splitting the stage was run.

**The rule.** `.github/recompute-time-budgets.py`'s `budget_for` over the
ten times (hundredths of a second) gives 15: 1.1 \* 10.71 s = 11.78 s, plus
the maximum's distance above the median, 10.71 s - 8.71 s = 2.0 s, is 13.78 s,
rounded up to 5 s. The 10 s in the table was the floor, the value the row had
before the rule's margin existed; it left a typical run 15% of headroom, against
the 26% to 74% the other stages have, so a runner 25% slower than usual turned
the job red. All five Linux cells go to 15 s with the owner's decision, since
the rule cannot class the runs. With 15 s the largest run seen has 40% of
headroom and a stage 70% slower than its median is still caught. Re-running an
overrun once, as `overruns-are-judged-from-the-change` says, stays the answer
to a slower runner beyond that.

**Limits.** Ten runs, most of them in one week; the 15 s is set from the
rule's inputs, not from 20 runs of a class. A class column for these rows needs
the CPU model in the log and 20 runs of it, and `io-hosts.yml` checks few
revisions (16 runs that ran the job in a week).

### Unit part budgets recomputed on 2026-12-07

Item 784. Five checks on 2026-12-07 went red with every test passing, each on a
stage a few seconds over its budget. The sanitizers' programs part, which two of
them were over, also ran tests that only check source (the verdict ledger, the
shared proof-receipt cache, the canonical re-rendering, the checker-work
instrument and the receipt coverage: nine tests of the corpus target) and so
grew with the ledger while a sanitizer has nothing to report on them; the
gate's corpus parts run them, and `sanitizers.yml` now skips them in its
programs part for both sanitizers. No stage seconds were measured for what that
saves: `timed_tests` reported no time for the nine tests, and the first
sanitizers run after the change is the engine's own run before the merge, whose
job times (`timed_jobs`) are compared with the 53 passed asan programs jobs
(mean 382 s, maximum 496 s) and 50 passed tsan programs jobs (mean 388 s,
maximum 480 s) of 2026-12-04 to 2026-12-07 recorded before it.

**The runs.** The architect ran `.github/recompute-time-budgets.py collect
--since 2026-11-26 --job "unit " --job tsan --job asan` on 2026-12-07 with a
logged-in `gh`: the newest 400 runs of `gate.yml` and 400 of `sanitizers.yml`
(the samples file is scratch and was not kept; the table below is the whole
evidence), then `table` and `against --from 2026-12-06`. Stage times are the
`== END` lines of the jobs' logs, as everywhere in this file.

**The cells recomputed** (seconds; a class with 20 or more runs follows the rule,
and the Xeon 8573C, an owner column with 14 runs, takes the larger of the
row's largest recomputed class value and its own value by the rule; the
EPYC 9V45 class has 19 runs, one short, and its three cells are set by the
rule on those 19 runs by the owner's ruling, below):

| stage | class | runs | median | max | old | new |
|---|---|---:|---:|---:|---:|---:|
| `compiler/test-build-unit` | epyc-7763 | 21 | 209.1 | 240.0 | 230 | 295 |
| `compiler/test-build-unit` | epyc-9v74 | 26 | 173.2 | 227.1 | 240 | 305 |
| `compiler/test-build-unit` | xeon-6975p | 50 | 169.6 | 184.6 | 250 | 220 |
| `compiler/test-build-unit` | epyc-9v45 | 19 | 146.5 | 162.1 | 170 | 195 (19 runs, see below) |
| `compiler/test-build-unit` | xeon-8573c | 14 | 214.2 | 221.8 | 250 | 305 |
| `check/unit-shard` | epyc-7763 | 21 | 316.9 | 372.3 | 440 | 470 |
| `check/unit-shard` | epyc-9v74 | 26 | 276.4 | 398.4 | 475 | 565 |
| `check/unit-shard` | xeon-6975p | 50 | 256.6 | 305.0 | 475 | 385 |
| `check/unit-shard` | epyc-9v45 | 19 | 216.6 | 308.3 | 295 | 435 (19 runs, see below) |
| `check/unit-shard` | xeon-8573c | 14 | 328.0 | 406.1 | 435 | 565 |
| `compiler/test-unit-shard` | epyc-7763 | 21 | 107.2 | 166.7 | 220 | 245 |
| `compiler/test-unit-shard` | epyc-9v74 | 26 | 95.5 | 170.8 | 235 | 265 |
| `compiler/test-unit-shard` | xeon-6975p | 50 | 88.6 | 136.6 | 235 | 200 |
| `compiler/test-unit-shard` | epyc-9v45 | 19 | 71.8 | 145.9 | 140 | 235 (19 runs, see below) |
| `compiler/test-unit-shard` | xeon-8573c | 14 | 118.2 | 190.7 | 205 | 285 |

The new values were checked by hand against the rule (1.1 times the maximum
plus its distance above the median, rounded up to 5 s): for example
`compiler/test-build-unit` on the EPYC 7763 gives 2.1 \* 240.0 - 209.1 =
294.9, so 295, and `compiler/test-unit-shard` on the Xeon 6975P gives 198.26, so
200. Only the Linux cells of these three rows changed; the whole group's rows
`check/unit`, `compiler/test-build-unit` for macOS and `compiler/test-unit` keep
their values, and the shard rows no longer equal the whole group's.

**The red jobs.** `against` lists ten jobs of 2026-12-06 and 2026-12-07 that
went red as they ran, every one on a CPU model the table knows except one, and
every one still over the table of before the change (the table had not changed
when it ran):

| stage | seconds, budget | CPU model | run |
|---|---|---|---|
| `compiler/test-unit-shard` | 143.5, 140 | EPYC 9V45 | 47819871061 |
| `compiler/test-unit-shard`, `check/unit-shard` | 145.9, 140; 308.3, 295 | EPYC 9V45 | 47827750566 |
| `compiler/corpus-tsan-programs` | 455.8, 450 | Xeon Platinum 8370C | 47831012105 |
| `compiler/corpus-tsan-programs` | 440.4, 420 | EPYC 9V74 | 47841450205 |
| `compiler/corpus-tsan-programs` | 457.7, 450 | EPYC 7763 | 47845270231 |
| `compiler/test-build-unit` | 240.0, 230 | EPYC 7763 | 47848532167 |
| `compiler/corpus-tsan-programs` | 466.3, 450 | EPYC 7763 | 47903969584 |
| `compiler/corpus-tsan-programs` | 471.8, 450 | EPYC 7763 | 47904008461 |
| `compiler/corpus-asan-programs` | 445.4, 420 | EPYC 9V74 | 47904008461 |
| `compiler/corpus-asan-programs` | 448.6, 420 | EPYC 9V74 | 47904880522 |

*The CPU class.* Nine of the ten jobs ran on a model with a column, so the
budget that tripped was that class's own, and the cells were tight, not
mis-mapped. The one that was not is the Xeon Platinum 8370C of run
47831012105, which has no column: an unmapped model takes the stage's largest
Linux cell, here 450 s, and 455.8 s passed none of them. That model's runs are
too few to give it a column; adding one is the owner's decision.

*What this change fixes.* The EPYC 7763 and 9V74 cells of
`compiler/test-build-unit` and `compiler/test-unit-shard` go green under the
table above (the 240.0 s build was on the 7763). The three EPYC 9V45 jobs
(143.5 s and 145.9 s over 140 s; 308.3 s over 295 s) fall on a class with 19
runs, one short of the 20 the rule asks for, where a cell keeps its value
(decision `stage-budgets-follow-each-cpu-model`). The owner ruled on
2026-12-07 that the rule is applied to those 19 runs now: 235, 435 and 195
(2.1 \* 145.9 - 71.8 = 234.6; 2.1 \* 308.3 - 216.6 = 430.8; 2.1 \* 162.1 -
146.5 = 193.9) for `compiler/test-unit-shard`, `check/unit-shard` and
`compiler/test-build-unit`, which turns those jobs green and takes this class's
unit-shard limit from 140 s to 235 s, wider than the other classes' margins
(about 60% over the 145.9 s maximum). The ruling applies to these three cells
only; the rule of the 20 runs is unchanged, and each cell is recomputed from
its newest runs once the class has 20.

*The programs rows.* `compiler/corpus-tsan-programs` and
`compiler/corpus-asan-programs` were not recomputed: item 483 raised them to
550 s and 525 s, and no run after the skip exists yet for any class. They are
recomputed from runs that include the skip, once a class has 20 of them.
The table also gave new cells for the sanitizers' conformance rows (for
example `compiler/corpus-asan-conformance` on the Xeon 6975P 460 to 265 and on
the EPYC 9V74 360 to 380, `compiler/corpus-tsan-conformance` on the EPYC 7763
355 to 375); none of the red jobs was over those stages, and they were left as
they are.

### An overrun no longer fails the check before a merge (item 848)

**The problem.** The final verdict failed a job on any Linux or Windows
overrun of a stage's budget. Item 789's conclusion block recorded, over 82
full checks that came to a result on 2026-12-06 and 2026-12-07, 9 that went red
only from a stage 1.6% to 25% over its budget: the sanitizers' programs stage 5
times (for example 455.3 s against 420 s), the unit group 2 times, the Lean
build once and a Windows stage once; the 2026-12-08 run of work 513 failed
twice on `repository-invariants` at 30.6 s and 30.7 s against 30 s. This is the
owner's reading of the engine's records at that time and was not re-measured
here. Item 784's recompute of 2026-12-07 had already moved the cells that
tripped; the same kind of overrun came back within a day.

**What the engine's records show now.** `timed_jobs` for runs from
2026-12-04 20:32 UTC to 2026-12-08 05:39 UTC has 7 jobs that failed at the step
`Hold every stage to its time budget`: 5 `static` jobs of `gate.yml` and 2
`Lean model and proofs` jobs of `proof.yml`. The engine keeps no seconds for
those stages (`timed_steps` holds only the `rust`, `page`, `lint` and nightly
steps), and every GitHub-hosted job has the machine `github`, so the engine
has no history per hosted machine to judge a slowdown by.

**The change.** `run-check.pl --budget-verdict` fails on a stage's overrun
only on main: when `GITHUB_EVENT_NAME` is `push` and `GITHUB_REF` is
`refs/heads/main`, and in the nightly run of `nightly.yml` (item 849), whose
called workflows read the caller's name, `nightly`, in `GITHUB_WORKFLOW`, when
`GITHUB_REF` is `refs/heads/main` (a scheduled run, or one started by hand
there). In the check before a merge (the engine's manual run, a pull request, a
push to another branch, a run of `nightly.yml` by hand on a branch) the
overruns are listed and the verdict passes. A missing
budget row or an unreadable table is recorded as `TABLE:` and fails the
verdict everywhere; an entry of a kind the script does not write still fails
it. The verdict prints a first line naming the mode it judged by, so a log
shows how a run was judged with or without an overrun. No workflow file
changed.

**What it does not cover.**

- `map-sanitizers.yml` runs on `pull_request` (by path) and `workflow_dispatch`
  only, never on a push to main, and `nightly.yml` does not call it, so its
  stages' overruns are no longer judged anywhere. `proof.yml` runs on a push to
  main only where the change touches the paths it lists, and judges its
  overruns only then.
- The engine reads the runs of `nightly.yml` on main (`[ci.nightly]` of
  `wf-agents.toml`, item 849), so a night whose stage overran is a red main to
  it. The mode line of the verdict names the workflow it read, so the first
  nightly run's log shows whether the called workflows really read `nightly`
  there; that is inferred from `nightly.yml`'s header, not read from a run. What
  the engine does with a red main, and so whether one night's overrun can hold
  other works, is not established here. A push to main that is not an engine
  merge fails in its own run, which the engine does not read: the owner chose
  on 2026-12-08 not to declare `gate.yml`, `sanitizers.yml` and `io-hosts.yml`
  to the engine, since a red main could not be shown not to hold other works.
- Re-running an overrun stage once, with the verdict failing only on two
  overruns, was the other choice. The owner chose the first because a re-run on
  the same slow machine often overruns again (of 18 re-runs of jobs red from a
  budget alone, 6 were red from it again; see "The margin of the budget rule"),
  and it costs another whole stage.

### The `repository-invariants` stage on 2026-12-10

**The problem.** The nightly run on main at `b6312c727` took 39.5 s and 39.8 s
in this stage against its 35 s budget (run 48356039797). The hosted measurements
below are from GitHub's `ubuntu-24.04` runners, one job per machine. The runs
are from the temporary workflows `tmp-time-invariants.yml` (48523567787,
48524393492, 48525057799, 48526297292 and 48526731307) and
`tmp-cold-invariants.yml` (48529039702 and 48529678685).

**Where the time went.** One job a commit timed each command of the stage's
recipe twice in a row, then the whole stage under `run-check.pl` (the stage
column), on a machine whose class is in the third column. The sum of the
commands is the better of the two passes. These warm measurements compare
scripts and commits. The gate times the stage on the first pass through its
recipe on a fresh runner. Runner speeds also differ. For example,
`check-research-inputs.py` took 6.8 s on a 7763 and 4.1 s on a 6975P. Compare
rows of the same class in run 48523567787.

| Commit | Date | Class | Stage s | Sum of the commands s | check-research-inputs.py | test-measure-build-cache.sh | measure-firn.py --self-test | test-run-check.sh | host-toolchain.sh --self-test | test-proof-check.sh |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `9e4cffd7a` | 11-26 21:51 | 6975P | 11.71 | 11.5 | 3.55 | - | - | 1.28 | 2.67 | - |
| `55ee87bc1` | 12-03 21:46 | 6975P | 11.82 | 11.7 | 3.61 | - | - | 1.37 | 2.67 | - |
| `ef1082f3b` | 12-06 15:09 | 9V74 | 16.92 | 16.8 | 4.35 | 2.70 | - | 1.38 | 2.68 | - |
| `fed5c2d55` | 12-07 03:47 | 6975P | 15.73 | 15.8 | 3.85 | 2.13 | 1.29 | 1.35 | 2.67 | - |
| `9cf791ea7` | 12-07 13:09 | 9V74 | 22.93 | 23.5 | 4.53 | 4.46 | 2.19 | 1.39 | 2.71 | 1.21 |
| `b94ee3afd` | 12-07 16:39 | 6975P | 21.03 | 20.5 | 3.87 | 2.21 | 1.32 | 1.32 | 5.95 | 1.17 |
| `d402e788f` | 12-07 21:10 | 6975P | 23.03 | 23.4 | 4.01 | 2.24 | 1.33 | 1.36 | 6.36 | 3.45 |
| `818e18ac9` | 12-07 21:34 | 6975P | 22.02 | 22.6 | 3.99 | 2.05 | 1.30 | 1.33 | 5.94 | 3.41 |
| `c6053e0fd` | 12-08 00:10 | 6975P | 23.03 | 23.2 | 4.02 | 2.28 | 1.33 | 1.36 | 6.16 | 3.45 |
| `4bc7a12f2` | 12-08 10:13 | 6975P | 22.93 | 22.5 | 3.96 | 2.35 | 1.12 | 1.35 | 5.55 | 3.46 |
| `2d7f06671` | 12-08 19:30 | 7763 | 31.24 | 30.8 | 6.69 | 3.58 | 1.62 | 1.60 | 5.82 | 3.68 |
| `b6312c727` | 12-08 19:39 | 6975P | 39.75 | 39.1 | 4.12 | 2.33 | 1.12 | 1.28 | 5.96 | 19.31 |
| `8c0dd6a9e` | 12-10 02:18 | 7763 | 31.10 | 30.6 | 6.82 | 3.69 | 1.62 | 1.41 | 5.62 | 3.67 |


The warm stage was 11.7 s on 2026-11-26 and 2026-12-03, after Whitefoot #599
ran `test-run-check.sh` in groups side by side. The growth steps, by class and
script:

- 12-03 to 12-06 (+5.1 s, the class changed to a 9V74): `test-measure-build-cache.sh`
  (2.7 s) and `check-measure-declaration.py` (0.1 s), added by `d8c571d1e` on
  12-05; the rest, about 2 s, is not attributed to a script (guess: the class,
  as `check-research-inputs.py` takes 3.6 s on a 6975P and 4.35 s here).
- to 12-07 03:47 (6975P): `measure-firn.py --self-test` 1.3 s, added by
  `40f4f5ed8` on 12-06.
- to 12-07 13:09 (9V74): `test-proof-check.sh` 1.2 s and `proof-summary.pl` 0.3 s,
  added by `2906128f2`, the rest the class.
- to 12-07 16:39 (6975P): `host-toolchain.sh --self-test` 2.7 s to 5.95 s, from
  the interval of the commits `b2a79f283` to `1747f1ad4` of 12-07, which
  changed the script (the install table and the clock case with a four-second
  install); the self-test stays at that time.
- to 12-07 21:10: `test-proof-check.sh` 1.2 s to 3.45 s, from the kept Lean
  build directory (`f44ae6a75`, `a1c96b095`, merged with #685).
- to `b6312c727` (6975P): `test-proof-check.sh` 3.5 s to 19.3 s (+15.9 s), from
  `b03e55a73` (#738: nine cases, each with a baseline build and a run). Every
  other command is within 0.1 s of its time at `4bc7a12f2`; the stage went from
  22.9 s to 39.75 s.

Before #738 the stage grew by one script at a time, from 11.8 s to 22.9 s warm
on a 6975P. This table does not say what the cells of the budget table were
above or below the gate's own first runs: those runs are the 30.6 s and 30.7 s
of 12-07 that raised the cells to 35 s, whose class is not known.

**The cause of the 19.3 s.** `test-proof-check.sh` runs `proof-check.sh` 27
times (162 calls of `run-check.pl`, counted in the scratch copy of the script on
the workstation: 162 `== START` lines, mean 0.214 s a call, 34.7 s of 42.4 s
wall, 8 s of user and system time). After an unsuccessful check for child
exit, the wrapper slept 0.1 s before trying again, so a command that ended
just after that check incurred nearly 0.1 s of waiting. On the workstation,
ten calls of `run-check.pl x true` took
2.48 s and, with a 0.01 s sleep, 0.95 s. The 27 runs were 5 at `fc0f52a48^`;
#738 added 22, 10 of them baseline builds that all build the same model.

**The edits that were measured.** The cause above was removed on a branch tree
by two edits: `run-check.pl` polled from 5 ms and doubled up to the 0.1 s it
had, and `test-proof-check.sh` built the baseline once and copied it for the
other cases. On one machine, three alternations of the tree before the edits
(`b06ceac6a`) and the tree after them, on six machines in four CPU classes
(run 48524393492, jobs `ab`). Both scripts returned `rc=0` before and after
in all 18 pairs and both were faster after the edits in every pair. The table
is evidence of the cause (the 0.1 s wait and the repeated baseline builds), of
that tree and not of the merged one.

| Machine | `test-proof-check.sh` before | after | `test-run-check.sh` before | after |
|---|---|---|---|---|
| 6975P (3 machines) | 19.4 to 20.2 | 2.57 to 2.68 | 1.24 to 1.44 | 1.16 to 1.22 |
| 9V74 | 20.03 to 20.35 | 3.05 to 3.11 | 1.44 to 1.53 | 1.23 to 1.28 |
| 7763 | 20.87 to 21.03 | 3.75 to 3.80 | 1.60 to 1.61 | 1.38 to 1.42 |
| 9V45 | 19.13 to 19.29 | 2.57 to 2.62 | 1.35 to 1.38 | 1.18 to 1.22 |

**What main has since done, and what this work keeps.** Main now does both
things itself. Its PR806 (`ccedc8135`) lets the exit of the child interrupt the
wrapper's sleep on Linux and macOS, so the 0.1 s wait is gone on the only host
this stage runs on. Its `3d029d792` and the commits after it make the
proof-check test restore the source record from the existing cold case and add
rebuild-time classification cases; the measured test above used a separate
baseline copy instead. This work therefore withdrew its 5 ms poll, which no
measurement shows adding anything to the interrupt, and never changed the Lean
test as merged. The poll's effect on the Windows host, where the wrapper
installs no such handler, was not measured (guess: it shortens the wait there).
What this work keeps is the stand-in for the host's Clang in the measurement
cache's test, below. No measurement of the stage on the merged tree was made
before the gate; the gate on the revision to merge is that measurement.

The whole stage, twelve machines a side, the tree before and after, in the same
run (the machines were not the same, and 24 jobs started together): before 44.96
to 55.37 (median 49.8), after 29.09 to 35.69 (median 32.9; run 48524393492).
With the gate's steps before the stage (the toolchain install that runs in the
background, run 48526297292): before 42.65 to 49.06 (median 47.0), after 25.69
to 33.20 (median 28.9). The nightly run's 39.5 s and 39.8 s were below the
lowest time in the before group of the timing workflow.

**The first run of `test-measure-build-cache.sh`.** In the gate the stage is the
first command of a job, and this test's first run took 8.7 to 13.3 s on a 6975P
against 2.2 s for the next ones (run 48525057799: four jobs as the test was,
8.66 to 13.28 s, and two with `core.fsync=none` in git's environment, 9.90 s and
10.38 s, so disabling git's fsync did not remove the delay). Run 48529039702
used the gate's setup and timed the first `/usr/bin/clang --version` probe
before tracing the self-test. The probe took 3.78 s, 6.74 s
and 2.54 s on three 6975P machines, 0.27 s on an 8370C; the reads of `rustc -vV`
and of git in those jobs took 0.00 to 0.05 s. Across eleven 6975P jobs the
first Clang probe took 2.54 to 6.74 s. After the probes the traced passes took
0.42 to 0.90 s across all machines. The measurements identify Clang as a
contributor to the cold delay. The rest of the first-pass cost in run
48525057799 remains unattributed.

`measure-build-cache.sh` reads the Clang named by `MEASURE_CLANG`, defaulting
to `/usr/bin/clang`. The self-test supplies a stand-in, checks that another
version gives another key and requires that removing Clang from the key
triggers that assertion. In run 48962335610, the intended fault triggered
the assertion and the self-test rejected an unrelated early exit as evidence
of that fault. Jobs that need the real Clang still pay for their own first
read. The same run (commit `7bc61b549`) also ran two faults against the
proof-check test as it was then (`3 * rebuilt` changed to `4 * rebuilt`, and
the removal of `rm -f proof/.lake/whitefoot-sources`), and the job passed. Main
has since rewritten `proof-check.sh` and its test, `3 * rebuilt` no longer
exists, and this work changes neither file, so those controls were not
repeated.

**The stage after the edits.** The same job as above, thirty machines (run
48529678685, commit `2088c4882`, the gate's steps before the stage). The tree
had the 5 ms poll and the Clang stand-in, and neither main's interrupt nor
main's later proof-check test:

| Class | Runs | Seconds | Existing budget (s) |
|---|---:|---|---:|
| `xeon-6975p` | 16 | 22.08 to 23.90 | 35 |
| `epyc-9v45` | 3 | 23.19, 25.19, 25.89 | 30 |
| `epyc-9v74` | 5 | 27.10 to 31.40 | 35 |
| `xeon-8573c` | 2 | 26.90, 29.39 | 35 |
| `epyc-7763` | 3 | 31.90 to 33.10 | 35 |
| 8370C (no column) | 1 | 27.50 | 35 (largest Linux budget) |

Before the clang change the same harness gave 25.39 to 31.20 s on 20 runs of a
6975P and 25.69 to 35.7 s over the other classes (runs 48526297292 and
48526731307), and before the two edits of `run-check.pl` and of the proof-check
test 42.65 to 49.06 s (run 48526297292, the tree `b06ceac6a`). The stage is
still 22 to 33 s because the commands added since 12-03 are real coverage and
the table above shows them; `host-toolchain.sh --self-test` waits out a
four-second install by design (5.6 to 6.4 s), which is a quarter of the stage
on a fast class and is left as it is.

**The budget row.** All 30 post-fix timing jobs completed the stage within the
existing budgets. The closest sample was the EPYC 7763 at 33.10 s against
35 s, with three runs on that model. The owner kept the existing budgets so
they continue to catch the measured regression. Recompute by the existing
rule once each modeled CPU class has at least 20 post-fix runs, using the
post-fix measurements.

### Windows host inventory overrun (2026-12-11)

Two nightly runs checked the same main revision, `edd13ac61f22`. The
Windows logs give these stage times, in seconds.

| Windows I/O job | Runner image version | Host inventory (40 s budget) | Test images (15 s budget) | Budget verdict |
|---|---|---:|---:|---|
| [2026-12-10](https://github.com/Ming-Research/Whitefoot/actions/runs/48617643876/job/149407036358) | `20261129.326.1` | 10.06 | 11.79 | Pass |
| [2026-12-11](https://github.com/Ming-Research/Whitefoot/actions/runs/48862451472/job/150256930058) | `20261207.335.1` | 44.52 | 9.65 | Fail |

On December 11 the host inventory exited successfully, and the nightly
budget verdict listed it as the only Windows overrun. The log shows about
14 seconds between the Clang and Rust version outputs, about 8 seconds from
the Rust version output to the filtered `systeminfo` output, and about 22
seconds from that output to the processor name printed by PowerShell.
These are gaps between logged outputs, including process startup and
output handling. The two runs show a slowdown without a source change.
They do not establish how much the runner image, load, or individual
commands contributed. The earlier [Windows failure on December 8](https://github.com/Ming-Research/Whitefoot/actions/runs/47961061854/job/147123385452)
was a separate overrun in test image construction, at 15.94 seconds.

The [December 11 static job](https://github.com/Ming-Research/Whitefoot/actions/runs/48862451472/job/150257077896)
reports `repository-invariants` as its only overrun, at 48.0 seconds against
35 seconds on the EPYC 7763. That is the stage tracked by item #960.

The proposed change keeps the CPU model by reading its registry value
directly, keeps the Rust version and uses the runner and Clang identity
already recorded earlier in the job. It removes the general host inventory
and the PowerShell CIM query from the timed diagnostic step. Compare the
original and reduced commands in fresh hosted Windows jobs with the same
runner image version. Record the CPU models and stage times and repeat the
comparison to check the spread. Reject the proposal if the reduced step
omits the processor model or Rust version, takes more than 40 seconds, or
changes which Windows tests run. If the comparison shows no speedup,
revert the change and continue investigating. If the results are too
variable to distinguish, gather more comparable runs before treating the
overrun as resolved.

Use 40 seconds for the initial comparison. If the step becomes much
faster, lower its budget using 1.25 times the largest recorded candidate
time, rounded up to 5 seconds with a 10-second floor, and verify the
resulting limit in a normal Windows I/O job. Record the reason if the
40-second budget stays. The nightly run on main verifies the enforced
verdict.

The [December 12 comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48963183442)
ran the two workflow commands on fresh machines with runner image
`20261207.335.1`. Both commands used the same pinned Clang and reported
Rust 1.100.1.

| Diagnostic | CPU model from the log | Stage time (s) |
|---|---|---:|
| [Original 1](https://github.com/Ming-Research/Whitefoot/actions/runs/48963183442/job/150596890483) | EPYC 9V45 | 10.61 |
| [Original 2](https://github.com/Ming-Research/Whitefoot/actions/runs/48963183442/job/150596890574) | EPYC 9V45 | 11.76 |
| [Reduced 1](https://github.com/Ming-Research/Whitefoot/actions/runs/48963183442/job/150596890239) | EPYC 7763 | 3.63 |
| [Reduced 2](https://github.com/Ming-Research/Whitefoot/actions/runs/48963183442/job/150596890543) | EPYC 9V74 | 4.05 |

Both reduced runs printed the CPU model and the Rust version. Their
slowest time was 6.56 seconds below the fastest original run. The CPU
models differ between arms, so the stage totals do not isolate the CPU
effect. In both original runs the interval from the end of the Rust
version output to the stage exit was over seven seconds. The reduced jobs
finished that part in about half a second. The reduced maximum of 4.05
seconds gives 5.0625 seconds at 1.25 times the maximum. Rounding up to
5-second steps and applying the floor gives a budget of 10 seconds.

The [full Windows I/O job](https://github.com/Ming-Research/Whitefoot/actions/runs/48964031140/job/150599591434)
used the same runner image and EPYC 9V45 as the original samples. The
reduced diagnostic printed the CPU model and Rust version in 3.38 seconds
under the 10-second budget. All native checks passed, including 33 corpus
tests, and every stage finished within its budget. The temporary workflow
used the Windows job's existing steps and asserted the diagnostic's new
limit separately because branch budget verdicts are report-only.
### Shared receipt checks and the Linux corpus assignment (2026-12-12)

Item 1074 asks whether the same source verdicts can be checked faster while
the case order still exercises cross-case proof receipt reuse. A separate
test checks receipt keys under changed display paths.

The [December 12 hosted comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/48965219851/job/150603351552)
at `8a436345b` ran the reverse walk serially in both arms. In the second arm,
the forward walk processed each contiguous stretch of single-source cases on
four workers and checked module programs at their original positions. On
Xeon 8370C, the two walks took 206.07 s in the serial arm and 156.69 s in the
parallel arm. Adding the shared 151.93 s build gives 358.00 s and 308.62 s.
Both arms agreed on 6,474 verdicts and on the reuse, publication and miss
counts. Neither published a receipt in a forward single-source stretch. Each
arm started with an empty cache. The parallel arm ran second and may have
benefited from a warmer filesystem. These are build and test times, so the
comparison did not reach a 300 s job including setup.

The [December 8 corpus rest job](https://github.com/Ming-Research/Whitefoot/actions/runs/48019563025/job/147317233822)
took 294.32 s in its group stage, and the changed-path test took 64.227 s within
that stage. Its [companion walk 2 of 3 job](https://github.com/Ming-Research/Whitefoot/actions/runs/48019563025/job/147317233787)
took 157.32 s in its group stage. A [later walk 2 of 3 job](https://github.com/Ming-Research/Whitefoot/actions/runs/48529715889/job/149093926817)
took 170.46 s. The jobs ran on different CPU models, and the changed-path test
overlapped others in `rest`, so subtracting its duration from `rest` would
overstate the known gain. These records select `walk 2 of 3` for the trial.

**Comparison before implementation.** Run a serial control and the candidate
on the same hosted CPU with the `gate` profile and a fresh receipt cache per
arm. Compare the ordered source verdicts with the manifest, including rules,
diagnostics and spans, and compare case counts and receipt reuse, publications
and misses between arms. Exercise a stretch that would publish a receipt
and check that it takes the ordered writable path. Reject the speedup if the
two walks together take as long as the control. Separately compare clean
builds and test runs for `receipts`, `rest` and `walk 2 of 3` before and after
on comparable hosted CPUs, reversing arm order in a repeat. Compare the
selected test names and outcomes across the corpus parts, accounting for the
ordinary conformance and ledger partitions. Reject the reassignment if the
slower of `rest` and `walk 2 of 3` fails to get faster. Record group time and
whole-job time with setup separately, and state whether the longest affected
job fits within 300 s.

**Hosted comparison of the implementation.** The December 12 comparison
used `6d30eb809` as the serial control and `ecf4e1ae7` as the candidate.
Each pair ran on one host with a fresh Cargo target and receipt cache for
each arm. The order was reversed on a second host. All times are seconds.

| Job and CPU | Arm order | Reverse pass, control → candidate | Forward pass, control → candidate | Cold build, control → candidate | Test stage, control → candidate | Group stage, control → candidate |
|---|---|---:|---:|---:|---:|---:|
| [Receipts, EPYC 9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042577) | Control first | 87.44 → 88.44 | 82.26 → 32.09 | 117.68 → 115.78 | 170.48 → 121.36 | 288.56 → 237.22 |
| [Receipts, Xeon 6973P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042599) | Candidate first | 84.80 → 84.92 | 80.02 → 30.95 | 125.80 → 127.10 | 166.39 → 117.35 | 292.28 → 244.56 |

The combined passes saved 49.18 and 48.95 s. Each comparison matched the
ordered verdict and diagnostic traces, including spans and the cumulative
receipt counts, byte for byte. At 3,237 checks both arms had reused
173,731 analyses, published 4,195 and reported 4,876 misses. At 6,474 checks
they had reused 344,680, published 4,195 and reported 5,557 misses. Every
analysis that ran afresh had a key. The focused fallback test also detected
[publication during the trial](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042625)
and [a retry that hides its first write](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042443).

The [follow-up comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/49004990970/job/150730354098)
used serial control `10120efcc` and candidate `ee949b443` on the same Xeon
6975P-C host. Both used manifest SHA-256
`5314c0741f91bc5eebc68276cccc8a17f1c017d496556130ccdc63e3de826777`,
which contains 44 cases citing FORM-7. Their traces matched byte for byte,
and the manifest independently confirmed all 3,240 eligible case IDs in
reverse order and again in forward order. At the first pass boundary, both
arms had reused 173,887 analyses, published 4,198 and missed 4,879. At the
second boundary, they had reused 344,995, published 4,198 and missed 5,560.
Every analysis that ran afresh had a key in both passes.

| Job and CPU | Arm order | Cold build, control → candidate | Test stage, control → candidate | Group stage, control → candidate |
|---|---|---:|---:|---:|
| [Rest, Xeon 6975P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042488) | Control first | 124.19 → 113.68 | 89.99 → 52.01 | 214.61 → 165.81 |
| [Walk 2, EPYC 7763](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042630) | Control first | 144.24 → 145.01 | 64.17 → 123.47 | 208.79 → 268.61 |
| [Rest, EPYC 9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042557) | Candidate first | 113.28 → 120.22 | 105.03 → 58.55 | 218.40 → 179.06 |
| [Walk 2, EPYC 9V45](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042459) | Candidate first | 95.15 → 107.07 | 41.44 → 79.62 | 136.69 → 187.00 |

The changed-path test accounted for the entire difference between each
group's before and after test lists and outcomes. Both rest arms ran all 51
CLI unit tests. The observed maximum rose from 214.61 to 268.61 s with
control first and fell from 218.40 to 187.00 s with candidate first. Each
such maximum combines groups run on different CPU models. Run both groups
for each revision on the same host with independent builds to check the
reassignment criterion.

The same candidate also ran both Cargo selections, with a fresh target
directory for each. Each arm reported 6,474 checks, 344,680 reuses and
4,195 publications. Listing and running took at most 0.01 s of Cargo
rebuild time per command.

| Target pair and CPU | Arm order | Cold build, full → narrow | Test with listing, full → narrow | Build plus test, full → narrow |
|---|---|---:|---:|---:|
| [EPYC 9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042514) | Full first | 115.28 → 112.09 | 118.64 → 116.34 | 233.92 → 228.43 |
| [Xeon 8573C](https://github.com/Ming-Research/Whitefoot/actions/runs/48969568497/job/150617042237) | Narrow first | 145.43 → 151.73 | 138.48 → 139.28 | 283.91 → 291.01 |

The narrower selection saved 5.49 s in one pair and cost 7.10 s in the
other. The trial did not establish a repeatable saving, so the receipts
job keeps the full Cargo targets.

**Same-host group comparison.** The repeat used `cbc166b1b` as the control
and `4a647cd39` as the candidate. Each job ran both groups at both revisions
on one host, with four independent Cargo targets.

| Host and order | Group | Cold build, control → candidate | Test stage, control → candidate | Group stage, control → candidate |
|---|---|---:|---:|---:|
| [EPYC 9V74, control first](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914007) | Rest | 132.89 → 113.96 | 121.26 → 61.65 | 254.29 → 175.72 |
| Same job | Walk 2 | 113.27 → 113.37 | 50.55 → 111.46 | 163.93 → 224.95 |
| [Xeon 6975P-C, candidate first](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914281) | Rest | 107.95 → 115.05 | 86.25 → 49.31 | 194.32 → 164.76 |
| Same job | Walk 2 | 106.72 → 108.54 | 41.74 → 80.20 | 148.56 → 188.84 |

The maximum fell from 254.29 to 224.95 s on EPYC 9V74 and from 194.32 to
188.84 s on Xeon 6975P-C. Both jobs compared the combined test names and
outcomes of rest and walk 2, with the changed-path test once in control
rest and once in candidate walk 2. The standalone
[walk 1](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914532)
and [walk 3](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914403)
jobs each passed the ordinary and ledger walks. The standalone
[receipts job](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914220)
on Xeon 6975P-C took 116.85 s to build and 105.52 s to test. The group took
222.67 s and the runner log spans about 241 s including setup and cleanup.
It passed all 6,480 checks of that revision's manifest coverage.

Comparing the five split candidate logs with the
[whole corpus log](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914270)
gave the same 271 test names and outcomes, including 51 passing CLI unit
tests and one existing ignored integration test. The ordinary conformance
walk and the ledger walk each reported three times in the split logs,
once per partition. Every other name reported once.

**Standalone jobs.** These use separate machines and give the time with
setup and cleanup, measured from the runner log timestamps. They complement
the same-host comparisons above.

| Job | CPU | Cold build | Test stage | Group stage | Runner log span |
|---|---|---:|---:|---:|---:|
| [Serial receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/49001197448/job/150718103004) | EPYC 9V74 | 130.00 | 174.99 | 305.28 | 314.66 |
| [Batched receipts](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914220) | Xeon 6975P-C | 116.85 | 105.52 | 222.67 | 241.43 |
| [Candidate rest](https://github.com/Ming-Research/Whitefoot/actions/runs/49001197448/job/150718103085) | EPYC 7763 | 140.51 | 75.97 | 216.67 | 225.82 |
| [Candidate walk 2](https://github.com/Ming-Research/Whitefoot/actions/runs/49001197448/job/150718102957) | EPYC 7763 | 143.11 | 121.27 | 264.58 | 273.87 |

The standalone receipts runners both reported 6,480 checks, 344,995
reused analyses and 4,198 publications. The affected candidate jobs were
within the 300 s goal in these runs. Of the engine's 50 latest successful
full checks of the previous receipts job, 22 were within 300 s. Their
whole jobs ranged from 242 to 393 s, with a mean of 321.54 s.

**Linux stage budgets.** The [budget calculation](https://github.com/Ming-Research/Whitefoot/actions/runs/49001510454/job/150719124316)
read the retained logs from 528 completed main-branch gate runs since the
corpus split on November 26, including engine checks run from main. It used
the successful stage records for each exact CPU model, added the separately
labeled candidate measurements from the first two comparisons, and applied
`.github/recompute-time-budgets.py` to the newest 50 samples per stage and
model, or all samples when fewer than 50 exist. The many serial records
still contribute to these limits, so the new budgets protect the historical
timing spread while tightening the values inherited from the whole corpus.

| Linux CPU column | Receipts samples per stage | Receipts group | Receipts test | Rest samples per stage | Rest group | Rest test |
|---|---:|---:|---:|---:|---:|---:|
| epyc-7763 | 50 | 460 → 440 | 315 → 265 | 50 | 460 → 385 | 315 → 220 |
| epyc-9v74 | 50 | 515 → 505 | 360 → 305 | 50 | 515 → 405 | 360 → 220 |
| epyc-9v45 | 47 | 315 | 215 → 190 | 39 | 315 → 285 | 215 → 150 |
| xeon-8573c | 23 | 480 → 430 | 305 → 230 | 22 | 480 → 345 | 305 → 185 |
| xeon-6975p | 50 | 515 → 325 | 360 → 180 | 50 | 515 → 255 | 360 → 105 |

The EPYC 9V45 receipts group rule would give 340 s from a median of 230.3 s
and a maximum of 271.3 s. The measured maximum fits the existing 315 s
budget, so the cell stays at 315 s. Both owner-added columns reach the
20-sample threshold on every recomputed stage and use their own samples.
The Xeon 6973P-C readings use the largest Linux budget in the row and do
not enter another CPU model's window.

The [follow-up calculation](https://github.com/Ming-Research/Whitefoot/actions/runs/49003943865/job/150726960804)
adds the standalone EPYC 7763 rest job's 216.67 s group and 75.97 s test
readings to their respective latest 50 samples. The group median moves
from 284.80 to 284.15 s with a 317.51 s maximum. The test median moves from
137.13 to 136.81 s with a 168.43 s maximum. The rounded budgets still come
to 385 s for the group and 220 s for the test stage.

The 50-sample windows for the shared build stage draw from all five Linux
parts, and for the shared walk rows from all three walk parts. The builds
showed noise in both directions and the receiving walk part became slower.
Their budgets stay at the existing values. The whole corpus's Linux rows
had no recent hosted gate samples because Linux uses the five parts.

**Whole corpus.** The [standalone candidate on EPYC 7763](https://github.com/Ming-Research/Whitefoot/actions/runs/48999297261/job/150711914270)
passed every requested test, with the existing ignored integration test.
Its test stage took 336.48 s against 315 s and its group took 477.55 s
against 460 s. The [paired rerun on Xeon 6975P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/49001197448/job/150718102798)
ran the candidate first with a fresh build for each arm and matched all
271 test names and outcomes.

| Whole corpus stage or case | Serial control | Batched candidate |
|---|---:|---:|
| Cold build | 113.08 | 121.48 |
| Test stage | 235.74 | 231.61 |
| Group | 348.93 | 353.48 |
| Shared receipts test | 230.78 | 199.68 |
| Ordinary conformance walk | 204.70 | 221.71 |
| Changed-path test | 58.89 | 68.39 |

The whole test stage became 4.13 s shorter in the paired run, with some
other tests taking longer while they overlapped the receipts test. The
group took 4.55 s longer because the candidate built more slowly in this
pair. Both arms were within the Xeon 6975P-C budgets. The rerun used a
different CPU model from the standalone overrun, so it does not isolate
that earlier reading. Retain the whole-group budgets.

### The `repository-invariants` stage on 2026-12-15 (item 1300)

**The problem.** The stage overran its budget in the nightly runs of 12-09 to
12-12 (12-09 39.5 s and 39.8 s, above), passed in the nightly runs of 12-13
and 12-14 on main at `fc02e246d` (after PR806's child-exit interrupt and its
two parallel halves of the recipe), and took 37.8 s against 35 s in the
overseer's manual gate run on main at `011fd6937` on 12-15 (run 49660513363;
the seconds are the overseer's, as the job log needs a login, and the class is
not known). The `static` step of those gate runs took 116 s (12-12, red), 80 s
and 79 s (12-13, 12-14) and 91 s (12-15, red), read from the jobs API. Between
`fc02e246d` and `011fd6937` the stage's inputs changed in PR825 (the Clang
stand-in of the measurement cache's test), PR827 (the shard script and the
gate matrix test) and PR830 (`81369b741`: each stage of `proof-check.sh` runs
in a memory cgroup of its own, and `test-proof-check.sh` has a memory
section).

**The measurement.** The temporary workflow `tmp-time-invariants.yml`, run
49668024652 at `afd97c996`, whose Makefile and `.github` scripts are those of
`011fd6937`: 16 jobs on `ubuntu-24.04`, each after the gate's own setup (the
checkout with history and submodules, the toolchain install and its wait,
`cargo fetch`, the core pattern). Each job ran the stage under `run-check.pl`
twice with a shell for make that recorded each recipe line's start and end,
then timed 50 `sudo -n true` and 30 cycles of a stage's cgroup (`mkdir`, two
`tee` of its limits, the move of a shell into it, `rmdir`), then ran
`test-proof-check.sh` four ways: as it is; with a `sudo` that records each
call; with no memory cgroup anywhere (a `sudo` that fails, and
`RUNNER_ENVIRONMENT` unset so the memory section is skipped); and with the
failing `sudo` in `PATH` for every case before the memory section only. The
results are the jobs' annotations, which the check-runs API gives without a
login. Every run of the stage and of the test exited 0.

| Class | Jobs | Stage, first pass s | its tools half | its files half | Stage, second pass s | Budget s |
|---|---:|---|---|---|---|---:|
| `xeon-6975p` | 7 | 29.43 to 30.62 | 29.43 to 30.62 | 14.82 to 15.54 | 29.83 to 30.87 | 35 |
| `epyc-9v74` | 6 | 33.94 to 35.73 | 33.94 to 35.73 | 22.80 to 26.68 | 33.57 to 35.19 | 35 |
| `xeon-8573c` | 1 | 34.94 | 34.93 | 25.13 | 34.69 | 35 |
| `epyc-9v45` | 1 | 31.91 | 31.90 | 18.04 | 30.85 | 30 |
| `epyc-7763` | 1 | 39.04 | 39.04 | 25.95 | 38.43 | 35 |

The tools half (`test-run-check.sh`, `host-toolchain.sh --self-test`,
`test-proof-check.sh`, in that order) is the stage's length in all 16 jobs.
The first pass, seconds of each command:

| Class | `test-proof-check.sh` | `test-run-check.sh` | `host-toolchain.sh --self-test` | `check-research-inputs.py` | `test-measure-build-cache.sh` | `measure-firn.py --self-test` | the other 23 lines |
|---|---|---|---|---|---|---|---|
| `xeon-6975p` | 17.08 to 18.16 | 6.79 to 6.95 | 5.35 to 6.36 | 4.52 to 4.74 | 2.90 to 3.34 | 1.18 to 1.25 | 5.97 to 6.23 |
| `epyc-9v74` | 20.78 to 22.61 | 7.11 to 7.29 | 5.62 to 6.21 | 5.56 to 5.75 | 4.25 to 5.89 | 1.44 to 3.42 | 10.05 to 14.03 |
| `xeon-8573c` | 21.84 | 7.48 | 5.61 | 6.08 | 4.26 | 1.47 | 13.29 |
| `epyc-9v45` | 18.95 | 6.94 | 6.02 | 4.50 | 3.66 | 1.27 | 8.57 |
| `epyc-7763` | 24.84 | 7.72 | 6.48 | 7.80 | 4.97 | 1.72 | 11.40 |

`test-proof-check.sh` was 2.57 to 3.80 s in the measured tree of 12-10 and
`test-run-check.sh` 1.16 to 1.42 s (the table of 12-10 above). The growth of
`test-run-check.sh` to 6.8 to 7.7 s came with the Windows stage groups that
PR793 (`bc18acd9f`) added to it, or with PR806's change of it (guess: no run
here times its groups apart).

**Where the proof-check test's time goes.** Each run of `proof-check.sh` on
a hosted runner puts each of its six stages in a cgroup of its own, with five
`sudo` calls a stage (`mkdir`, `tee` of `memory.max`, `tee` of
`memory.swap.max`, `tee` of `cgroup.procs` from the stage's shell, `rmdir`)
and one `sudo -n true` a run. The test runs the script about 39 times, and
only its memory section is about the limit.

| Class | Test as it is s | No cgroup s | Cgroup only in the memory section s | As it is less the last s | `sudo` calls' sum s (1210 calls) | One `sudo -n true` ms | One cgroup cycle ms |
|---|---|---|---|---|---|---|---|
| `xeon-6975p` | 16.99 to 18.09 | 6.92 to 7.38 | 8.66 to 9.23 | 8.20 to 8.86 | 7.61 to 8.25 | 4.4 to 4.8 | 32.3 to 34.5 |
| `epyc-9v74` | 20.11 to 21.81 | 8.58 to 9.21 | 10.53 to 10.92 | 9.33 to 10.89 | 8.53 to 9.59 | 5.6 to 6.5 | 35.5 to 42.7 |
| `xeon-8573c` | 20.48 | 9.41 | 11.29 | 9.19 | 8.45 | 5.2 | 35.0 |
| `epyc-9v45` | 17.62 | 7.44 | 9.22 | 8.40 | 7.47 | 5.2 | 32.7 |
| `epyc-7763` | 24.02 | 10.48 | 12.55 | 11.47 | 9.78 | 6.9 | 43.3 |

Every job made 1210 `sudo` calls in the test: 40 `sudo -n true`, 234
`mkdir`, 702 `tee` and 234 `rmdir` (39 runs of six stages). Running the
cases before the memory section with a `sudo` that asks for a password, as a
host without the limit runs all of them, took 8.2 to 11.5 s off the test in
every job, and the test passed.

**What the change does, and what it predicted.** `test-proof-check.sh` now
runs every case before its memory section with a `sudo` that asks for a
password, so no stage of those cases makes a cgroup, and restores the real
`sudo` for the memory section, which has a new case: a restored directory with
no record of its sources, the build held to the row of a build from nothing,
`exe theorems` failing, under a 128 MiB limit. It keeps under the limit the
two checks that the earlier cases made there, the budget row and the status of
a stage that is not the build. The tools half less the 8.2 to 11.5 s above,
per job, was predicted against its files half: `xeon-6975p` 21.10 to 22.06 s
(files 14.82 to 15.54), `epyc-9v74` 24.48 to 25.53 s (files 22.80 to 26.68),
`xeon-8573c` 25.74 s (files 25.13), `epyc-9v45` 23.50 s (files 18.04) and
`epyc-7763` 27.57 s (files 25.95).

**The stage after the change.** The same temporary workflow, run 49670894288
at `f0e418d9c` (16 jobs on `ubuntu-24.04`, the same setup; the merge of main
that followed, `ab2c8625f`, changes nothing under `Makefile` or `.github`).
Every run of the stage and of the test exited 0.

| Class | Jobs | Stage, first pass s | its tools half | its files half | Stage, second pass s | `test-proof-check.sh` s | Budget s |
|---|---:|---|---|---|---|---|---:|
| `xeon-6975p` | 9 | 21.88 to 23.04 | 21.88 to 23.03 | 14.97 to 15.85 | 21.59 to 22.87 | 9.09 to 9.64 | 35 |
| `epyc-9v74` | 1 | 27.62 | 25.62 | 27.61 | 25.01 | 11.19 | 35 |
| `xeon-8573c` | 1 | 26.83 | 26.83 | 24.55 | 25.77 | 11.36 | 35 |
| `epyc-9v45` | 3 | 22.50 to 26.00 | 22.50 to 26.00 | 15.65 to 16.97 | 22.13 to 23.71 | 9.39 to 10.24 | 30 |
| `epyc-7763` | 1 | 28.18 | 28.18 | 25.22 | 28.26 | 13.18 | 35 |
| a Xeon 6973P-C (no column) | 1 | 24.55 | 24.55 | 18.23 | 23.20 | 10.36 | 35 (largest) |

The stage is 5.9 to 10.9 s shorter in each class (a class's fastest run
before less its slowest now), and the
longest, 28.18 s on the 7763 (27.57 s predicted), is 6.8 s under its cell; the
closest to a cell is the 9V45 at 26.00 s of 30 s, one job of three, the other
two at 22.50 and 23.39 s. `test-proof-check.sh` is 9.09 to 13.18 s, against
16.99 to 24.84 s. With one job on the 9V74 and 7763, the 8573C and the 6973P-C,
and three on the 9V45, the table does not show those classes' spread; the
budget rule asks for 20 runs of a class before a recompute, and the cells stay
as they are until then.

**The test catches the faults it was changed for.** The job `mutants` of that
run ran the changed test six ways, each on a copy of `.github`: as it is
(passed); with `proof-check.sh` dropping the `--row` option of a stage under
the limit (failed, "the build under the memory limit was not held to the row of
proof-build"); with it dropping the exit status of a stage that is not the
build under the limit (failed, "a failed theorem table under the memory limit
exited 0, not 1"); each of the two with the new case deleted from the test
(passed, so the case is what catches them); and the case deleted from the
unmodified script (passed).

**What was not taken.** Fewer `sudo` calls a stage in `proof-check.sh`
(one call that makes, limits and enters the cgroup, one that removes it)
would remove about three fifths of the calls' 7.5 to 9.8 s, less than the
8.2 to 11.5 s above, and changes the script `proof.yml` runs. A third half
for the host toolchain's self-test, or a faster `check-research-inputs.py`
(6.0 s on a workstation, mostly per-line regular expressions and repeated
path resolution), would shorten fast classes but not the slow ones, whose
files half is as long as the shortened tools half.

### Two overruns of repository-invariants after the proof test changed (item 1546)

**What the Gate logs show.** The two parallel recipes in the Makefile
finish at different times. The table gives seconds since the start of the
stage up to selected output lines, then the stage's own elapsed time.
The last tools line is `test-proof-check: ok`. The last files marker is
the manual size report, followed by the two Git path checks. All five
commands ended with exit 0. All five jobs used image 20261129.29.1.

| CPU and static job | Commit | Input scan done | Cache tests done | Lock tests done | Gate matrix done | Gate scope done | Tools done | Files marker | Stage |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [7763](https://github.com/Ming-Research/Whitefoot/actions/runs/50559922958/job/156008037152) | `49849d045` | 8.61 | 14.49 | — | 17.53 | 25.30 | 24.76 | 31.27 | 31.50 |
| [7763](https://github.com/Ming-Research/Whitefoot/actions/runs/50564350104/job/156021972782) | `ee7db565a` | 8.85 | 14.49 | 21.65 | 24.54 | 31.51 | 24.83 | 37.35 | 37.58 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/49840914990/job/153574486420) | `19ca0ae44` | 7.91 | 13.42 | — | 16.38 | 24.09 | 29.20 | 30.39 | 30.59 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50287212728/job/155108297133) | `59404adc8` | 7.33 | 16.75 | — | 21.14 | 31.28 | 33.81 | 40.11 | 40.38 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50563082661/job/156017969457) | `186054913` | 6.32 | 10.95 | 17.36 | 22.36 | 27.76 | 21.28 | 32.60 | 32.76 |

On the 7763 the new test of measurement reservations reported 6.766 s,
against a stage difference of 6.08 s. The change that added it
(`b3d4e3dd7`) also changed the cache test. On the 9V74 the earlier two
trees have identical Makefile, .github and ci contents. The interval from
the declaration check to the end of the cache test grew from 5.33 to
9.10 s, the matrix-to-scope interval from 7.71 to 10.14 s and the JUnit
self-test's own time from 2.835 to 4.392 s. In the later 9V74 job even
the additional 6.124 s of reservation tests fit. Each over-budget merge
itself changed only Lean proofs, the theorem list or research notes.
These comparisons across jobs leave the host and the tree confounded.

**Comparison and rejection criteria.** Start with two hosted Ubuntu jobs
in opposite order. On each, time the stage and each recipe line with
the shell method of item 1300. Compare the two early 9V74 trees and
compare `ee7db565a` with the same tree with only the lock test invocation
removed in a disposable timing control. Reject a repeatable tree effect
if the direction reverses or the implicated commands do not account for
the difference. To explain crossing 35 s by a change alone, its paired
cost must also cover the original excess. A failure to reproduce leaves
the historical host's contribution uncertain.

On `077619f20` compare the full stage with the same commands running the
cache and lock tests in a separate parallel recipe. Reject the scheduling
change if any check is lost, a failure is hidden, or the stage does not
get shorter in both orders. Check the time of the tools path against
the total. Separately time the groups of `test-run-check.sh` and remove
the Windows join group only in a control. Attribute the present delay
to that group only if it finishes last and removing it shortens the
script. No control counts as correctness evidence or a budget sample.

**First pairs.** Both jobs of [run 50566452893](https://github.com/Ming-Research/Whitefoot/actions/runs/50566452893)
at `fc7e11cf6` got four processors on Xeon 6975P-C. All commands exited
0. Times in seconds come from the stage wrapper and the last command
of each parallel recipe. The second job ran the rows in reverse order.

| Tree or control | [Forward](https://github.com/Ming-Research/Whitefoot/actions/runs/50566452893/job/156028368588) stage / files / tools / cache | [Reverse](https://github.com/Ming-Research/Whitefoot/actions/runs/50566452893/job/156028368383) stage / files / tools / cache |
|---|---|---|
| `19ca0ae44` | 23.41 / 19.31 / 23.40 / — | 23.28 / 18.77 / 23.27 / — |
| `59404adc8` | 23.18 / 18.63 / 23.18 / — | 23.34 / 18.89 / 23.33 / — |
| `ee7db565a` without lock test | 21.58 / 21.57 / 17.86 / — | 19.28 / 19.27 / 17.69 / — |
| `ee7db565a` | 23.57 / 23.57 / 17.74 / — | 23.94 / 23.94 / 17.92 / — |
| `077619f20` | 23.28 / 23.27 / 17.67 / — | 23.98 / 23.97 / 18.17 / — |
| Same with cache and lock tests parallel to files and tools | 18.02 / 16.34 / 18.02 / 8.68 | 19.60 / 19.21 / 19.54 / 12.29 |

The two early trees changed order. On both, tools finished last. Their
host toolchain test took 6.43–6.64 s, compared with 0.19–0.90 s on
the later trees (see the [isolated comparison](../host-toolchain-self-test/README.md)
for the change in `4fa035863`). The lock command took 4.43 and 4.48 s.
Its net cost was 1.99 and 4.66 s. In the forward pair the cache test
itself took 5.83 s in the control and 3.36 s in the full run. The lock
test's cost alone on this model does not consistently cover the 7763's
excess. The input scan took 4.92–5.38 s across the twelve passes.

Running the cache and lock tests alongside the other two recipes saved
5.26 and 4.38 s even though the cache test itself grew from 3.24 to
4.14 and 3.42 to 6.98 s. Tools finished last in both trials. The
standalone wrapper test took 7.01 and 7.04 s. In each job `windows_join`
finished last, at 7.00 and 7.03 s. Without it the same test took 1.15
and 1.17 s. This explains the present cost of the wrapper test on
this model. Neither historical overrun waited for tools.

**Next comparison.** Repeat each historical pair on its original CPU
model where available. For the current stage compare the original
schedule, the third recipe above and starting that recipe with the
wrapper test moved from tools. This would overlap the Windows waits
with the proof test and defer cache work until after the wrapper's
initial burst of processes. Require the same successful command list in
each schedule. Prefer the extra move only if it also saves elapsed time
over the third recipe alone across the sampled models. Use hosted jobs
only for these comparisons, with one unfiltered job and the others
doing the work only on the two affected models.

**EPYC 9V74.** [Run 50567004939](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939)
at `236f65284` drew four of these runners and no 7763. The unfiltered
job ran on a Xeon 6973P-C. All timed commands exited 0. Each job
compared sorted shell traces (exit code and first 75 characters of
each command, including nested `uname` calls). They matched between
the three schedules on `077619f20`. All values below are seconds.

| CPU and job | Order | `19ca0ae44` | `59404adc8` | Current | Third recipe | Third recipe starting with wrapper |
|---|---|---:|---:|---:|---:|---:|
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939/job/156030066373) | forward | 27.63 | 26.76 | 31.49 | 23.20 | 23.99 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939/job/156030066391) | reverse | 25.71 | 25.77 | 29.73 | 21.18 | 25.55 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939/job/156030066411) | reverse | 26.78 | 26.52 | 31.52 | 23.52 | 25.90 |
| [9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939/job/156030066493) | reverse | 25.88 | 25.91 | 31.67 | 21.50 | 26.11 |
| [6973P-C](https://github.com/Ming-Research/Whitefoot/actions/runs/50567004939/job/156030066466) | forward | — | — | 32.56 | 20.19 | 20.83 |

The 9V74 tree difference ranged from −0.87 to +0.06 s. The original
40.38 s did not recur. On `59404adc8` files finished in 23.66–25.90 s
and tools in 25.69–26.75 s. The cache test took 4.10–4.35 s, the scope
test 3.13–3.79 s and the JUnit command 2.48–2.92 s. Both paths were
slower in the original job. Variation among runs fits those observations.
There is no measurement of that runner's load that identifies a cause.

On the current tree the 9V74 files path took 29.73–31.67 s against
20.23–21.24 s for tools. With the third recipe the last files command
finished in 21.17–23.52 s, tools in 21.12–22.58 s and the new recipe in
11.11–12.19 s. Moving the wrapper as well lost time on every host.
The unchanged input scan took 6.07–6.30 s in the current schedule and
5.73–6.32 s with the third recipe. Changing its path recognition would
add a separate correctness burden and does not explain either overrun.

The outstanding comparison is the 7763 pair and the two retained
schedules. Target only that model for the timings. Check failure
propagation on one host by breaking the cache key and the refusal
status separately in temporary copies. Require a nonzero stage exit
at the corresponding assertion in each case.

**EPYC 7763.** [Run 50567489905](https://github.com/Ming-Research/Whitefoot/actions/runs/50567489905)
at `3cee1b6ff` measured three 7763 hosts. Times are seconds. The
first pair isolates the invocation in the original over-budget tree.
The second pair uses all checks on the later tree. All twelve runs
exited 0. The two full schedules gave matching command traces as above.

| Job | Order | `ee7db565a` without lock test | With it | Difference | `077619f20` | With third recipe | Saved |
|---|---|---:|---:|---:|---:|---:|---:|
| [2](https://github.com/Ming-Research/Whitefoot/actions/runs/50567489905/job/156031554504) | forward | 29.75 | 35.46 | 5.71 | 35.06 | 26.54 | 8.52 |
| [1](https://github.com/Ming-Research/Whitefoot/actions/runs/50567489905/job/156031554477) | reverse | 30.88 | 36.83 | 5.95 | 36.64 | 28.20 | 8.44 |
| [4](https://github.com/Ming-Research/Whitefoot/actions/runs/50567489905/job/156031554466) | reverse | 30.42 | 36.47 | 6.05 | 35.86 | 27.65 | 8.21 |

Each control crossed back below 35 s. The extra work added to the
files recipe by `b3d4e3dd7` suffices to explain crossing the line on
this model. It was already in the parent of the proof change. A
[subsequent full Gate](https://github.com/Ming-Research/Whitefoot/actions/runs/50565109783/job/156024349953)
on `077619f20` took 36.55 s, including 6.439 s reported by the lock test.

On that tree in the paired jobs, files took 35.06–36.63 s with tools
done in 23.35–24.18 s. With the third recipe, files took 26.53–28.19 s,
tools 24.84–25.70 s and cache plus lock 13.79–16.41 s. Overlap has a
cost. The cache test ran for 9.70–10.32 s against 5.35–5.50 s. The
gain comes from finishing independent checks sooner together. All
three 7763 pairs, all four 9V74 pairs and both 6975P-C pairs favor
moving the two commands. The comparison predates the extra unit
profile cases in `test-gate-matrix.sh` at `2506fe9d1`.

**Failure controls.** On a [9V74 in the same run](https://github.com/Ming-Research/Whitefoot/actions/runs/50567489905/job/156031554263)
the third recipe on `077619f20` failed with status 1 and the stage with
status 2 for each of two separate changes. Dropping the overlay from
the compiler cache key made a build with an overlay share the plain
entry. After restoring that key, returning 76 for a lock with no
measurement marker failed the required status of 75 in both
`test_ambiguous_reservations_and_missing_scope` and
`test_lost_publication_preserves_legacy_lock`. The checks and their
expected results are unchanged in the proposed schedule.

**Budget sample.** The [stage records](repository-invariants-gate-2026-12.tsv)
come from the logs of the Linux static jobs of full engine Gate checks
after [item 1300](https://github.com/Ming-Research/Whitefoot/actions/runs/49677803457)
through [the check of 1ae7267a7](https://github.com/Ming-Research/Whitefoot/actions/runs/50565797718).
For each distinct run take the job for the checked commit, the exact
model name and the time and exit status on the stage's `== END` line.
The 127 readings give 123 distinct runs, each with one finish and exit
0. Through `ee7db565a` there were 121, of which 52 precede the engine's
stage records and 11 more lacked a model there. The logs recover both
sets. Only the two original jobs overran through that point. The next
two checks add the 7763 overrun above and a 32.95 s 9V74. The fast
static job does not log the CPU model in its setup. The probes have
separate labels and contribute no Gate samples.

The table shows what applying the Linux rule to the full historical
window would give. The calculation uses hundredths as in
`.github/recompute-time-budgets.py`, at most 50 successful stage runs
per exact model, and 20 to qualify. The owner column for 8573C would
take the larger of 40 s from its own data and the largest recomputed
value of 50 s. The two unmapped CPUs use the row's largest Linux value.

| CPU | Runs | Short of 20 | Median s | Max s | Historical calculation s | Existing s |
|---|---:|---:|---:|---:|---:|---:|
| EPYC 7763 | 23 | 0 | 29.79 | 37.58 | 50 | 35 |
| EPYC 9V74 | 17 | 3 | 28.88 | 40.38 | keep | 35 |
| EPYC 9V45 | 14 | 6 | 24.10 | 27.70 | keep | 30 |
| Xeon 8573C | 13 | 7 | 28.54 | 32.31 | 50 | 35 |
| Xeon 6975P-C | 49 | 0 | 22.62 | 23.83 | 30 | 35 |
| Xeon 6973P-C | 5 | 15 | 25.36 | 26.45 | largest | 35 |
| Xeon 8370C | 2 | 18 | 27.46 | 28.55 | largest | 35 |

The window combines different workloads. All 49 runs on the 6975P-C
predate the toolchain test change at `4fa035863` and the reservation
test. Of the five Gate runs with that test, two were on the 7763,
two on the 9V74 and one on the 8573C. They are short by 18, 18 and
19 respectively, and the other models by 20. There are no Gate runs
of the third recipe here. As for this stage in the December 10
comparison (decision `new-budget-rows-are-set-from-the-runs-they-have`),
retain the cells pending 20 runs of the changed workload per class.
Raising the 7763 and 8573C cells to 50 s would hide the reproduced
overrun. The 6975P-C evidence supports checking for a tighter budget
when ordinary checks supply the sample.

### Budget overruns of 2026-12-21 (item 1665)

**The overruns.** Three stage overruns were reported on 2026-12-21: the step
`repository-invariants` of the static job took 31.3 s against 30 s on an EPYC
9V45 (commit `655941bd1`, run 50795131867) and 38.5 s against 35 s on an EPYC
7763 (commit `ccccada12`, run 50797114799), in two merges that changed only
Lean proofs; the step `compiler/test-build-sanitized-corpus` took 118.7 s
against 110 s in the job `tsan conformance 1 of 3` on an EPYC 9V45 (commit
`351681223`, run 50801962997), in a merge that added four conformance cases.
The times below are the stage seconds the engine recorded (`timed_steps`),
which `run-check.pl` writes to a record with three decimals and to its
`== END` line with two; the readings of failed jobs are 9 of the 174 readings of
`repository-invariants` and none of the 328 of the sanitized build.

**`repository-invariants` is CPU-bound and grew by added self-tests.** It runs
about 25 self-tests and file checks of the repository's tooling. One run per
command on two hosted runners of 4 vCPUs (run 50809673526, commit `341b7a5fd`,
bash `time`; seconds, wall then user plus system):

| command | EPYC 9V74 | Xeon 8573C |
|---|---:|---:|
| `test-proof-check.sh` | 15.5 / 13.7 | 15.4 / 13.6 |
| `test-measure-build-cache.sh` | 13.1 / 12.4 | 13.7 / 13.8 |
| `junit.py --self-test` | 9.2 / 9.3 | 9.2 / 9.4 |
| `test-run-check.sh` | 7.6 / 6.5 | 7.7 / 6.8 |
| `test-measure-lock.py` | 14.9 / 6.0 | 15.0 / 6.2 |
| `check-research-inputs.py` | 5.3 / 5.3 | 5.5 / 5.5 |
| `test-gate-scope.sh` | 5.1 / 4.4 | 4.2 / 4.2 |
| the other 19 commands together | 12.3 / 11.1 | 12.1 / 10.1 |

Their user plus system time is about 69 s on both hosts. On 4 vCPUs that is a
floor of about 17 s, and the stage's own time was 23 to 33 s. The scan of all
tracked files for personal paths and the English check take under 1 s together
(run 50806463740), so the Lean files are not the cause. Across 2026-12-20 and
2026-12-21 the stage went from 18 to 25 s to 23 to 42 s by CPU model, as the
gate's selection tests (#852) and the Lean budget tests (#1610, #1622) joined
it.

**Running the self-tests side by side did not help.** The three parallel
recipes of the Makefile were replaced by one make target for each self-test,
run on all processors, longest first (commit `556cc6a52`; not merged). Six
runs of the stage under `run-check.pl` (run 50809350243, commit `94cbc4866`):

| CPU | stage s | user plus system s | median of the old layout's last 50 readings, s |
|---|---:|---:|---:|
| EPYC 9V45, three jobs | 23.73, 23.44, 22.77 | 68.0, 66.9, 63.9 | 22.8 |
| Xeon 6973P-C | 23.84 | 69.0 | none |
| EPYC 9V74 | 27.92 | 82.7 | 28.9 |
| EPYC 7763 | 32.81 | 107.7 | 30.9 |

The differences from the old medians are -3% on the 9V74, +3% on the 9V45
and +6% on the 7763: the stage already keeps the 4 vCPUs busy, so there is no
waiting to overlap. The acceptance criterion written for it (each run below
0.85 times its class median) was not met on any run, and the Makefile is as it
was.

**The budget of `repository-invariants`.** The last 50 readings of a class mix
runs before and after the growth. Runs since commit `c23d9e7cd` (the first
checked after #852), every one in a job that passed:

| class | runs | median s | max s | cell |
|---|---:|---:|---:|---:|
| epyc-7763 | 12 | 33.0 | 42.3 | 35 |
| epyc-9v74 | 4 | 30.0 | 31.1 | 35 |
| epyc-9v45 | 3 | 26.1 | 31.3 | 30 |
| xeon-8573c | 7 | 30.6 | 31.7 | 35 |
| xeon-6975p | 10 | 22.8 | 25.0 | 35 |

None has 20 runs. The rule applied to the whole window of recorded runs would
give about 60 s for the 7763 (38 runs) and the 9V74 (27), 45 s for the 8573C
(22) and 30 s for the 6975P (42), with the growth counted in the margin above
the median; the 9V45 has 16 runs and would keep its cell. The cells stay until
a class has 20 runs after the growth and are recomputed then, as the rule has
it for a class with fewer than 20 runs (the architect answered the question
`invariants-budget-window`, and the earlier `invariants-budget-cells`, so for
the owner). Until then the 7763 and the
9V45 cells will report overruns that are the growth, not a runner fault.

**`compiler/test-build-sanitized-corpus` did not slow down.** The step is
`cargo test --no-run` of the corpus test executable. The four cases of #1234
are read when the tests run, not compiled in. Two jobs of commit `351681223` on
the same CPU class took 118.7 s (`tsan conformance 1 of 3`) and 95.0 s
(`tsan conformance 3 of 3`), and the 83 distinct readings of the Xeon 6975P stay
between 104.9 and 118.3 s. The cells 155, 165, 110, 165 and 165 s
were set from 24 builds of three paired runs, and every class now has 20 or
more runs (33 to 50). `recompute-time-budgets.py collect` listed the newest
1000 runs of `sanitizers.yml`, of which the newest 150 gave 24 jobs (run
50808454839), too few to reach 20 on a class, so the samples file for
`table` was made from the engine's 328 readings of the stage (all in jobs that
passed, exactly one job for each reading), the newest 50 distinct runs of each
class, in hundredths as the log's `== END` line has them:

| class | runs | median s | max s | old | new |
|---|---:|---:|---:|---:|---:|
| epyc-7763 | 50 | 144.0 | 156.4 | 155 | 185 |
| epyc-9v74 | 50 | 116.0 | 143.9 | 165 | 190 |
| epyc-9v45 | 43 | 98.3 | 148.9 | 110 | 215 |
| xeon-8573c | 33 | 145.0 | 153.0 | 165 | 180 |
| xeon-6975p | 50 | 113.5 | 118.3 | 165 | 140 |

The 9V45 cell rests on one run of 148.9 s (commit `23f1b973b`) against a
median of 98.3 s, as the rule has it. The 6975P value is the rule's
about 135.01 rounded up to 140, within a hundredth of 135.

**Not done here.** Cutting the CPU of the large self-tests (the research-input
scan reads every tracked source file line by line; the JUnit, proof-check and
build-cache tests are the others) is the only way to shorten the stage, and
each needs its own test and review. Running the tooling self-tests only when
the tooling changes would spare the Lean-only merges, but it adds a mechanism
and narrows what each gate run checks, which is the owner's choice. Splitting
the stage into stages of their own would show each one's growth and shorten
nothing.

### Self-test CPU cut and stage timing of the fast checks (item 1668)

**Where the CPU of `repository-invariants` went.** Per command, user plus
system seconds, from a temporary workflow that ran each command under `time`
and counted the processes it started with `strace -f -e trace=execve` (run
50833362522, commit `4bbcfe1ba`, EPYC 9V45; the processes are the commands'
own children):

| command | CPU s | processes | what most of them were |
|---|---:|---:|---|
| `junit.py --self-test` | 11.8 | 1,630 | 426 `python3`, 328 fake `gh` (a Python script; 133 serving a ZIP) |
| `test-proof-check.sh` | 11.5 | 2,937 | 525 `perl` (six `run-check.pl` stages in each of about 50 runs), 302 `mkdir`, 289 `grep`, 247 `dirname` |
| `test-measure-build-cache.sh` | 11.2 | 1,769 | 514 `git`, 164 `rustc -vV` (a rustup shim), 74 clang stand-ins |
| `test-run-check.sh` | 5.3 | 1,169 | 200 `perl` |
| `test-measure-lock.py` | 4.8 | 532 | 51 `systemd-run`; 14 s of wall clock waiting |
| `test-gate-scope.sh` | 3.5 | 1,654 | 692 `jq` |

`check-research-inputs.py` was 5.3 s in #1665's table; `cProfile` on one
core attributed 2.4 of 8.5 profiled seconds to 25,410 `within_forbidden`
calls (50,821 `Path.resolve`) and 1.7 s to the two token expressions on 536,000
lines.

**What changed, and what each change leaves in place.**

- `check-research-inputs.py` shares one resolution of each candidate path and
  of `research/` for the whole scan, and skips a line that has no `/`, no quote
  and no manual Make target name in the file, since neither token expression
  can match it. Two cases the shortcut must not skip (a manual target named on
  a line with no `/`, and a quoted `fixture.wf` that a symbolic link sends into
  `research/`) fail when the skip is made on `/` alone, and a comparison of a
  shared resolution with a fresh one covers the cache. 5.07 s to 1.84 s of user
  time on one core of the author's machine.
- `test-measure-build-cache.sh` reads shell functions as the host's clang and
  `rustc`, exported so that the child bash of the host-lock case reads the same
  ones. It had run the real `rustc -vV` through rustup in every key, 164 times.
  The key now has a check that it follows the Rust toolchain (`rustc-out-of-key`
  among eight mutants; it had no check of that input).
- The fake `gh` of `junit.py`'s self-test is a shell script that prints files
  written beforehand and counts its calls, where it was a Python program that
  loaded the whole state for each call; the 335 calls of the self-test spent
  most of the 11.8 s on interpreter starts.
- `test-proof-check.sh` writes its model modules with expansions instead of
  `dirname`, `basename` and `mkdir` processes (a local variable named `name`
  in a helper overwrote the caller's local one in the first version, and the
  case that read it failed).

**Result, same runner, same run.** The stage on the base commit `877d39b00` and
on the candidate, two rounds, `make repository-invariants` under `run-check.pl`
(run 50838067589, Xeon 6975P-C, candidate commit `5a088acf8`):

| side | wall s | user s | sys s | user plus sys s |
|---|---:|---:|---:|---:|
| base, round 1 | 31.45 | 50.05 | 15.86 | 65.9 |
| candidate, round 1 | 21.04 | 33.20 | 12.27 | 45.5 |
| base, round 2 | 29.00 | 42.45 | 14.06 | 56.5 |
| candidate, round 2 | 20.83 | 32.70 | 11.88 | 44.6 |

The wall clock fell by 31% and user plus system by 26% (the base's two rounds
are 9 s apart in CPU; the candidate's differ by 1). The commands on the
candidate, user plus system (the same run): `test-proof-check.sh` 10.0,
`test-run-check.sh` 5.1, `test-measure-lock.py` 5.0, `junit.py` tests 4.7,
`test-gate-scope.sh` 3.4, `test-measure-build-cache.sh` 2.2. Those of the
base are the first table's, from a different CPU model. `test-proof-check.sh`
still starts 50 times the six stages' `run-check.pl` (a `perl` that loads
`POSIX`), and its timing cases need each of them.

**Running them only when the tools change was not done.** The owner was asked
whether the self-tests should become a gate group chosen by the changed paths
(a merge that changes only Lean proofs would then skip them, 45 to 69 CPU
seconds, and the group would run in a job of its own beside static when
selected, at the cost of the job's set-up, a row of budgets for it, and a
narrower range of self-tests between weekly runs) and answered that they stay in
every static group, so the cut above is made in the tests.

**The budgets are unchanged.** The row keeps its cells until each class has 20
readings of the faster stage (decision `new-budget-rows-are-set-from-the-runs-they-have`).

**Why the fast check never reported stage seconds for static.** The `static`
and `runtime` jobs of `fast.yml` set no `WHITEFOOT_TIME_BUDGET_RECORD`, so
`run-check.pl` wrote no `.stages` file, and ran no `junit.py stages`, so no
`<job>/<name>.seconds.csv` reached the engine; only the `proof` job did. The
fault is in the workflow, not in the engine's reading. Both jobs now take the
record from the workflow's `junit.py` (`stages --when-supported`), as the
`proof` job did with a copy of the same shell. The `tests` job still reports
none: its stage labels (`fast/test-build`, `fast/tests`) have no row in the
table, and a recorded stage without a row fails the job.

**Why `collect` could not gather 20 readings of a sanitizer job.** It listed the
newest 1,000 runs of a workflow (GitHub's limit for one query) and kept the
newest `--limit` of them, while most `sanitizers.yml` runs hold only skipped
jobs: the newest 150 gave 24 jobs. `--jobs N` goes on until N jobs whose names
start with a `--job` prefix are kept, and asks for the runs created no later
than the last one a full listing held.

## Daily loop

One edit, measured in the local container with the new defaults: an unused
function appended to `semantic/entailment/flow/prover.rs`, then reverted.

| Step | Seconds |
|---|---|
| `make -C compiler build` (incremental) | 6.2 |
| `make -C compiler test-build-unit` (incremental) | 12.4 |
| `make -C compiler lint` | 16.4 |
| the 160 `semantic::tests::entailment` cases, built | 5.6 |
| the static group, clippy warm | about 21 |

An appended unused function is a light edit; the
[compiler-architecture measurements](../compiler-architecture/DESIGN.md#f9-changing-the-compiler-costs-minutes-per-edit)
found 9–25 s per incremental rebuild for edits inside existing functions.
Either way an edit reaches a focused result in well under a minute, and the
full local gate, warm, in about three.

## Historical limits and deferred work

- Budgets are measured on hosted runners; local hosts are not gated.
- The gate measures cold builds only. A change that slows incremental
  rebuilds, the cost of each edit in daily work, passes it.
- Runner speed varies; a budget at 1.25 times the observed maximum trips
  on an unusually slow runner, most often in the clippy stage. The judgment
  above separates the runner from the change. Budgets per kind of runner
  machine would allow a tighter margin if the processor model shows that the
  faster ubuntu runs had faster machines; recorded in `docs/todo.md`.
- The corpus stage cannot drop below its longest case, one conformance walk
  (78 s on the local container); splitting that walk across threads is
  recorded in `docs/todo.md`.
- The unit job's two builds of one 243,000-line crate remain the largest
  cost and grow with the compiler; the budget makes that growth visible and
  forces the decision when it arrives.

## The fast check's test build, and readings of 2026-12-22

### The fast check's test build

The job `tests` of `fast.yml` runs four stages under `run-check.pl`: the build of the test programs that hold the named tests, a listing of the named tests, and one run each for the named tests and the named conformance cases. It reported no stage seconds and no `fast/` row existed. [fast-tests-stages-2026-12-22.tsv](fast-tests-stages-2026-12-22.tsv) holds the stage lines of 323 `tests` jobs that ended from 2026-12-16 13:36 to 2026-12-22 10:40 UTC, read from their logs (run 51040733481).

The rule over the builds that ended with exit 0, the latest 50 of each class, gives the row `fast/test-build`: 305 s on EPYC 7763 (61 builds in the sample), 365 s on EPYC 9V74 (68), 225 s on EPYC 9V45 (45), 315 s on Xeon 8573C (31) and 250 s on Xeon 6975P (98).

The other three stages have no row and report no seconds. What they take follows the names a request gives: with exit 0 the named tests took from 0.04 to 19.35 s (median 1.15) and the cases at most 18.99 s, and a run with another status took up to 610 s. The engine compares the seconds of one step and unit between runs, and its store asks for steps whose seconds do not depend on the tests named; it also judges each test by its own time and limits the time of all of them. Holding all four to rows would check each stage's total, and would report a request that names many tests as over budget.

The build follows the change's size and the programs built. Where the job then ran only cases, the builds with exit 0 had a median of 8.0 s (65 builds, at most 74.4 s); only tests, 94.3 s (180, at most 162.1 s); both, 116.9 s (72, at most 209.8 s). The unit of the reported seconds is therefore the programs built (for example `--lib --test=corpus`), so that builds of different programs are not compared, and the one row is loose for a build of the corpus program alone.

### repository-invariants after the self-test CPU cut

The rule asks for 20 readings of a class since the stage changed (`b590d9c47`). The engine's `timed_steps` on 2026-12-22, counting once each run whose `static` job passed and whose commit holds `b590d9c47`, has: EPYC 7763 10 readings (33.2 to 38.0 s), EPYC 9V74 8 (27.8 to 36.1), EPYC 9V45 5 (24.3 to 28.5), Xeon 8573C 4 (30.7 to 41.6), Xeon 6975P 10 (21.0 to 22.2), and, with no column, Xeon 6973P 2 and Xeon 8370C 1. No column has 20, so the cells stay; the row is to be recomputed when each column has 20. The stage is not clearly faster on every class: EPYC 7763 still exceeds its 35 s cell in some runs.

### The proof stages of about 31 s

In run 50843827823 `lake build` failed, and the log shows `lake exe theorems` elaborating the same modules (`ExitWholeNames`, `Fixtures/OwnershipCounterexamples`) again and failing again; run 51036353971 shows four later stages of about 141 s each after a failed build. Lake keeps no record of a failed module. In `timed_steps` over the readings after 22862, `proof-theorems` took at most 4.229 s in the 612 jobs that passed, and all 85 readings over 10 s were in jobs that failed. So the rows are not changed. `proof-check.sh` now runs the stages after a build that exits 1 as `lake --no-build exe`, which in a small project on Lean 4.35.0 with `precompileModules` (run 51043849146) exits 3 at once when a module it needs failed and runs an executable that is up to date, with the same pass or fail as `lake exe`. After a build with another status, or one that never ran, the later stages build as before.

### test-proof-check.sh

It was not shortened: without removing cases, the remaining way was to replace the POSIX calls of `run-check.pl`, which every CI stage runs, Windows ones included, for a gain that the stage's own times, which vary by up to a third between runs of one class, would not show.

## History moved from the budget table's comments, 2026-12-23

The table's comments keep its rules; what follows is what they said of past
recomputes and raises, as it stood before item 1673 moved it here.

```text
# Wall-time budgets in seconds, one row per labeled verification stage.
# Linux columns name CPU classes mapped below to exact /proc/cpuinfo model
# names. For each stage and CPU model, count only runs that ended with exit 0.
# With at least 20 eligible runs, use the latest 50 or all available if fewer.
# The budget is 1.1 times the maximum plus its distance above the median,
# rounded up to 5 s with a 10 s floor. A class whose runs vary little keeps a
# margin near 10%. The margin grows with the spread above the median so the
# gate can tolerate slow hosts and still catch a stage that has slowed. The floor
# is older than the 2026-10-13 ruling and can affect only stages whose measured
# maximum is below about 9 s. .github/recompute-time-budgets.py applies the rule
# to the stage times in CI logs; the gate.yml rows were last recomputed on
# 2026-11-25 over the newest 50 runs of each stage and class (a class that
# follows the rule had 20 to 50 of them; research/investigations/test-economy/
# time-budgets.md, "The margin of the budget rule"), except the Linux cells of
# compiler/test-build-unit, compiler/test-unit-shard and check/unit-shard,
# recomputed on 2026-12-07 over the runs of gate.yml from 2026-11-26 (same
# file, "Unit part budgets recomputed on 2026-12-07"; the epyc-9v45 cells of
# those three rows follow the rule on 19 runs, one short of the 20 it asks for,
# by the owner's ruling of that day). The row compiler/test-build-sanitized-corpus
# of sanitizers.yml was recomputed on 2026-12-21 over the newest 50 runs of each
# class (33 to 50 of them, listed below at the row). The rows of the other
# workflows (io-hosts, proof, map-sanitizers) and the other rows of
# sanitizers.yml were not recomputed: the newest runs collected of them on
# 2026-11-26 give no class 20 samples of a stage, and the logs of all but
# sanitizers name no CPU model, so a run cannot be given a class. Each of those
# holds the value it had under the former rule, a fixed 10% over the maximum, or the provisional value noted
# at it, raised by a tenth, rounded up to 5 s, in the owner's raise of
# 2026-11-25 (cells at the 10 s floor were not raised). A cell with fewer than
# 20 eligible runs of its class keeps its value, except in a column the owner
# added (see xeon-8573c and xeon-6975p below). A new row sets each cell once
# by the rule above from the eligible runs it has, using the row's largest
# for a class with no eligible runs. Each new cell keeps its value until
# its class has 20 eligible runs.
# A model with fewer than 20 eligible runs has no column unless the owner adds
# one. An unmapped model uses the stage's largest Linux class budget and is
# reported by name. Unsampled rows
# retain the former Linux values until per-CPU runs are recorded in
# research/investigations/test-economy/time-budgets.md.
#
# xeon-8573c was added by the owner on 2026-10-13 with fewer than the 20 runs a
# class needs. A row with 20 or more runs on this CPU follows the rule like any
# class, recomputed with .github/recompute-time-budgets.py. With fewer, the
# value is the larger of the row's largest recomputed class value and, where a
# run on this CPU was found, that run's budget by the rule above (13 and 8 runs
# for the two sanitizer programs rows, none for the others). Evidence:
# research/investigations/test-economy/time-budgets.md.
# xeon-6975p was added on 2026-11-25 (item 289): the hosted pool had moved to
# this model, 16 of the 36 jobs of one experiment and 50 of the 80 of two
# sampling batches, and without a column it took each row's largest class value.
# It follows the rule of xeon-8573c above. Until a row has 20 runs on this CPU,
# its value is the larger of the row's largest recomputed class value and, where
# a run on this CPU was found, that run's budget by the rule above. Every row
# started at the largest of its Linux cells before the column existed, which is
# the value an unmapped model had.
# repository-invariants: the owner raised its Linux cells of 30 s to 35 s on
# 2026-12-07, after the stage took 30.6 s and 30.7 s on GitHub's runners in two
# full checks of one change that left the stage's inputs as they were; the
# report-only macos cell keeps its value. The owner raised the epyc-9v45 cell
# from 25 s to 30 s on 2026-12-07, after the stage took 25.8 s on that class in
# the full check of a change that touched none of its inputs, and 25.7 s in a
# run of main on 2026-11-26.
# Item 1665 (2026-12-21): the stage grew when the gate's selection tests
# (#852) and the Lean budget tests (#1610, #1622) joined it on 2026-12-20,
# from 18 to 25 s to 23 to 42 s by CPU model. Its self-tests need about 70 CPU
# seconds on a runner of 4 vCPUs, and running them side by side (one make
# target each) gave no gain: 22.8 to 32.8 s in six runs on four CPU models,
# against the old layout's medians of 22.8 to 30.9 s on three of them, so the
# recipe is as it was. The recorded window mixes runs before and after the
# growth, so the rule is not applied to it. Runs since commit c23d9e7cd, the
# first checked after #852, all in jobs that passed: epyc-7763 12 (median
# 33.0 s, maximum 42.3 s), xeon-6975p 10 (22.8, 25.0), xeon-8573c 7 (30.6,
# 31.7), epyc-9v74 4 (30.0, 31.1), epyc-9v45 3 (26.1, 31.3). None has the 20 runs the rule asks for, so
# the cells above stay and are recomputed when a class has 20 (the architect
# answered question invariants-budget-window so for the owner). The rule over
# the whole window would give about 60 s (epyc-7763, epyc-9v74), 45 s
# (xeon-8573c) and 30 s (xeon-6975p), with the growth counted in the margin;
# epyc-9v45 has 16 runs there
# (research/investigations/test-economy/time-budgets.md, "Budget overruns of
# 2026-12-21").
# The row was first set from the three paired candidate runs in
# research/investigations/test-economy/merge-rounds.md (24 successful builds)
# and recomputed on 2026-12-21 (item 1665) by the rule above, now that every
# class has 20 or more runs, from the stage seconds the engine recorded
# (research/investigations/test-economy/time-budgets.md, "Budget overruns of
# 2026-12-21"): epyc-7763 50 runs (median 144.0, maximum 156.4), epyc-9v74 50
# (116.0, 143.9), epyc-9v45 43 (98.3, 148.9), xeon-8573c 33 (145.0, 153.0),
# xeon-6975p 50 (113.5, 118.3), both xeons now by the rule on their own runs.
```

## Recompute from the engine's readings, 2026-12-23

Item 1673. The rows `repository-invariants` and
`compiler/test-build-sanitized-corpus` were recomputed by
`recompute-time-budgets.py table` from stage seconds the engine recorded, whose
job passed, on GitHub's x86-64 Linux runners. This query selected them, with
`STEP` each of the two labels:

```sql
SELECT substr(m.name,1,instr(m.name,' (X64')-1) AS cpu, s.reading, s.millis, t.commit_id
FROM timed_steps s JOIN timed t ON t.reading = s.reading
JOIN machines m ON m.machine = s.machine
JOIN timed_jobs j ON j.work = t.work AND j.at = t.at AND j.name = s.job
WHERE s.step = 'STEP' AND j.passed = 1 AND m.name LIKE '% (X64,%ubuntu%'
ORDER BY s.reading DESC
```

The latest 50 of each CPU model that has a column were used. For
`repository-invariants` only readings whose commit holds `1a5b0b6cd` (PR1176)
were eligible, which all of the latest 50 did: readings 29475 to 30591 among
them. For the sanitized build the readings lay between 24103 and 30584. A
throwaway converter wrote them as the samples file, one job a reading with the
model, the label, the seconds and exit 0. What the script printed:

| stage | class | runs | median s | max s | old | new |
|---|---|---:|---:|---:|---:|---:|
| `repository-invariants` | epyc-7763 | 50 | 36.5 | 38.9 | 35 | 50 |
| `repository-invariants` | epyc-9v74 | 50 | 33.3 | 40.7 | 35 | 55 |
| `repository-invariants` | epyc-9v45 | 50 | 27.2 | 31.3 | 30 | 40 |
| `repository-invariants` | xeon-8573c | 50 | 34.2 | 43.6 | 35 | 60 |
| `repository-invariants` | xeon-6975p | 50 | 24.2 | 26.9 | 35 | 35 |
| `compiler/test-build-sanitized-corpus` | epyc-7763 | 50 | 160.1 | 171.6 | 185 | 205 |
| `compiler/test-build-sanitized-corpus` | epyc-9v74 | 50 | 128.3 | 165.8 | 190 | 225 |
| `compiler/test-build-sanitized-corpus` | epyc-9v45 | 50 | 107.6 | 130.3 | 215 | 170 |
| `compiler/test-build-sanitized-corpus` | xeon-8573c | 50 | 151.8 | 183.9 | 180 | 235 |
| `compiler/test-build-sanitized-corpus` | xeon-6975p | 50 | 125.5 | 132.5 | 140 | 155 |

The sanitized build's readings rose 5 to 10% from about reading 28000; the
guess, not measured, is the growth of the compiler crate. No reading was cut by
date.

`windows-rust` went from 15 to 25 s by the Windows raise of 10 s (readings of
9.1 to 15.5 s, four over 15 s on 2026-12-22 and 2026-12-23), and the macOS cell
of `map-tsan` from 45 to 55 s (45.5 to 52.2 s on unrelated works).

## Stages that need no new row or record, 2026-12-23

A stage CI runs with no budget row fails its job's verdict already, so no row
was missing to add. The engine records each reading's CPU model, so the logs of
`completion-linux` and `proof.yml` need not print it for a recompute.

## The completion-linux corpus stages, 2026-12-23

The job ran `driver_count` and the busy-ring receive under the whole corpus's
two labels, so their budgets (135 s and more for the build, 205 s and more for
the run) could not show this job slowing. Each now has its own label. The rows
are set by the rule for a new row from the job's readings on the engine's
records that passed, under the old labels: the build's 14, 11, 13, 3 and 13
runs on EPYC 7763, 9V74, 9V45, Xeon 8573C and 6975P-C give 190, 155, 180, 190 and
155 s. A run stage read 2.6 to 4.5 s on every model, so both runs take the 10 s
floor.

## Recompute for item 1977, 2026-12-24

Item 1977. `compiler/test-build-corpus` overran 14 times on 2026-12-23 and
12-24 and `check/runtime` three times. `proof-runs` read up to 42.3 s on Xeon
8573C against a cell of 40, and 41.9 s against 45 in one reported run.

### Readings

The query of [Recompute from the engine's readings](#recompute-from-the-engines-readings-2026-12-23),
for readings of jobs that passed, restricted to `command='gate'` for
`compiler/test-build-corpus` and `check/runtime` (the I/O host job once ran
under the build's label) and to `command='proof'` for `proof-runs`, latest 50
of each CPU model. `budget_for` of `.github/recompute-time-budgets.py` gives:

| stage | class | runs | median s | max s | old | rule |
|---|---|---:|---:|---:|---:|---:|
| `check/runtime` | epyc-7763 | 21 | 33.8 | 35.1 | 35 | 40 |
| `check/runtime` | epyc-9v74 | 39 | 28.0 | 32.8 | 40 | 45 |
| `check/runtime` | epyc-9v45 | 26 | 23.8 | 26.5 | 30 | 35 |
| `check/runtime` | xeon-8573c | 14 | 33.9 | 35.2 | 35 | 45 |
| `check/runtime` | xeon-6975p | 34 | 26.8 | 28.2 | 40 | 35 |
| `proof-runs` | epyc-7763 | 50 | 41.8 | 42.6 | 45 | 50 |
| `proof-runs` | epyc-9v74 | 50 | 31.3 | 40.7 | 45 | 55 |
| `proof-runs` | epyc-9v45 | 50 | 22.5 | 24.9 | 45 | 30 |
| `proof-runs` | xeon-8573c | 50 | 36.0 | 42.3 | 40 | 55 |
| `proof-runs` | xeon-6975p | 50 | 27.4 | 27.8 | 30 | 35 |
| `compiler/test-build-corpus` | epyc-7763 | 50 | 170.4 | 185.1 | 180 | not set |
| `compiler/test-build-corpus` | epyc-9v74 | 50 | 138.4 | 167.8 | 165 | not set |
| `compiler/test-build-corpus` | epyc-9v45 | 50 | 117.9 | 154.0 | 135 | not set |
| `compiler/test-build-corpus` | xeon-8573c | 50 | 164.7 | 187.3 | 185 | not set |
| `compiler/test-build-corpus` | xeon-6975p | 50 | 135.0 | 145.2 | 185 | not set |

`xeon-8573c` of `check/runtime` has fewer than 20 runs and takes, as an owner
column, the row's largest recomputed cell (45, over 40 from its own runs).

The EPYC 9V74 window of `proof-runs` holds one slow reading, 40.7 s (reading
32084, commit `7e89c87cf`, item 1917), recorded while this change was under
review; the next largest is 33.3 s, and without it the rule gave 40 s. Why that
run was slow was not examined.

The build row keeps its cells. Its readings are of the build with local
ThinLTO, which the corpus parts
[no longer make](unit-and-receipt-job-costs.md#result-adopted), so they do
not describe the step, as with other rows whose content a change altered. The
largest reading of each class times the highest build ratio of the trial
(0.759) is 140.5, 127.4, 116.9, 142.2 and 110.2 s, within the cells. These
are estimates; the class is recomputed once it has 20 runs of the new build.

### What got slower

- **The corpus test build.** The row's cells were last set on 2026-11-25 and
  26, not by item 1673. Against the medians of that recompute (119.5, 99.1,
  84.5 and 116.0 s on EPYC 7763, 9V74, 9V45 and Xeon 8573C) the medians above
  are about 40% longer. Lines of `compiler/src` outside paths naming tests went
  from 309,926 (`3f87c911e`, 11-26) to 370,113 (`2708877f4`, 12-21) and
  413,536 (`434aab346`, 12-24). The daily means rose from 151 to 176 s on
  EPYC 7763 and 120 to 136 s on 6975P-C between 12-22 and 12-24, over many
  merges with no single step. The gate profile, `Cargo.toml`, `Cargo.lock`,
  `build.rs` and the LLVM pin did not change from `2708877f4` to `434aab346`.
  That source growth is the cause is inferred from the two rising together; it
  was not tested by building both states on one host.
- **`proof-runs`.** Daily means on EPYC 7763 from 12-21 to 12-24 were 36.0,
  35.3, 37.2 and 41.6 s, while the files under `proof/Fixtures` went from 135
  (`2708877f4`) to 230 (`434aab346`). The added cases are the inferred cause.
- **`check/runtime`** stepped between 11-25 and 11-27 and has been level
  since. [Run 51564627489](https://github.com/Ming-Research/Whitefoot/actions/runs/51564627489)
  read the logs of past gate runs, up to five a day: on EPYC 7763 the stage
  took 25.4 s on 11-25 (`a0a20243e`, one job) and 33.5 s on 11-27 (two jobs),
  and 32 to 33.6 s on every later day with a reading; 6975P-C medians stayed
  between 25.9 and 27.7 s, though one 11-25 job before the step read 19.3 s.
  From the 11-25 EPYC 7763 job to the 11-27 one, the log's gaps of at least
  0.4 s grew from 10.1 to 13.4 s after compile commands and from 4.6 to 8.4 s
  after test runs' lines. New at the
  step are the build of the concurrent map test's
  `-DWF_CMAP_REFUSAL_CONTINUES` variant (3.5 s) and its runs that must fail,
  from `4db5e6c1f` (#566, 11-25). The cause is the added tests; how much of the
  step other test changes of those two days hold, such as `217696517` to the
  same test, was not separated.

## The runtime model's stages, 2026-12-24

The waits of a map statement now suspend it, so the map's clients have more
executions and three new cases, and there are more planted faults. The rows of
the five stages that changed are set again by the rule for a new row, from the
runs in which every row of the stage passed with the clients as they now are
(workflow runs 51519712147, 51562385767 and 51581017271, and 51595691402 for
`model-map-imm-move`, whose client reaches 70,140 blocked executions where it
reached 19,019):

| stage | runs, s | old | new |
|---|---|---:|---:|
| `model-self-test` | 8.7, 7.4 | 10 | 15 |
| `model-faults` | 9.5, 25.5 | 10 | 40 |
| `model-map-rc11` | 359.4, 591.2, 934.4 | 405 | 1375 |
| `model-map-imm` | 609.7, 893.5 | 460 | 1125 |
| `model-map-imm-move` | 1730.5 | 1365 | 1905 |

The logs name no CPU model, and the spread is that of the hosted machines: the
counts of executions are the same in every run.

## Slower static and runtime stages, 2026-12-25 (item 2075)

The engine reported `repository-invariants` and `check/runtime` slower on
Linux, and `check/static` and `compiler/lint` over their macOS budgets. The
times are stage or recipe wall seconds.

### `repository-invariants` on Linux: added self-test cases

[Run 51866733135](https://github.com/Ming-Research/Whitefoot/actions/runs/51866733135)
alternated `f7ebb7c35` and `4361da7d2` for two rounds on one Xeon 6975P-C: the
recipe went from 26.6 to 36.5 s and only `test-proof-check.sh` moved, from 17.6
to 27.5 s. [Run 51868148449](https://github.com/Ming-Research/Whitefoot/actions/runs/51868148449)
on EPYC 7763 read that test at 25.4 s at `f7ebb7c35`, 32.3 s after PR1370,
34.2 s after PR1378 and 38.3 s after PR1381. Traced in
[run 51871721207](https://github.com/Ming-Research/Whitefoot/actions/runs/51871721207),
the new parts are the build stopped at its limit, 5.2 s (PR1370), the joining
of divided parts, 2.7 s (PR1381), and the superseding of kept builds, 0.7 s
(PR1378); the older parts were nearly level (independent cases 6.2 to 6.5 s,
memory limit 6.0 to 6.1 s).

The change removes two idle waits that no assertion reads, the fake build's
1 s sleep after it holds its memory and 2 s of the hung build's limit, and
moves `test-run-check.sh` out of the longest of the three lanes. No check is
dropped. The changed test passed 70 of 70 runs on Linux under two busy loops a
processor (run 51871721207) and 24 of 24 on macOS
([run 51876368875](https://github.com/Ming-Research/Whitefoot/actions/runs/51876368875)).
The independent cases still run one after another: neither an idle wait nor
repeated preparation was shown in them.

PR1393 and PR1396 then added cases to the same test, so the recipe was read
again on the merged base:
[run 51877762088](https://github.com/Ming-Research/Whitefoot/actions/runs/51877762088)
alternated the recipe of `4dbb1bb6f` and of the change (`761606a87`), three
rounds a job.

| CPU | before, s | after, s | budget, s |
|---|---:|---:|---:|
| EPYC 7763 | 54.1–54.9 | 45.3–46.6 | 50 |
| EPYC 9V74 | 46.0–47.4 | 37.1–37.6 | 55 |
| EPYC 9V45 (2 jobs) | 39.9–43.5 | 30.7–32.9 | 40 |
| Xeon 8573C | 47.6–49.9 | 40.0–40.3 | 60 |
| Xeon 6975P-C (2 jobs) | 36.8–39.7 | 27.3–28.9 | 35 |
| Xeon 8370C (no column: the row's largest) | 46.0–47.3 | 37.6–37.9 | 60 |

The Linux cells are unchanged. EPYC 7763 has the least room, 3.4 s.

### `check/runtime` on Linux: the machines

EPYC 9V74 gate runs read 34.66 and 34.55 s on 2026-12-24 (`0929ce751`,
`6b8e1547b`), before `700caefa6`, the commit the report dates the step from,
and 28.2 s on `4361da7d2` after it. Normalized by each machine's median, the
stage's readings from 12-24 are 5.4% above earlier ones in the gate and 3% in
the fast check, as are `test-change-scope` (5.8%) and `test-fast-state` (4.2%),
whose content did not change. The stage is within its cells; nothing changes.

### `compiler/lint`: more compiler source

[Run 51866733135](https://github.com/Ming-Research/Whitefoot/actions/runs/51866733135)
built the stage from an empty target directory on one Xeon 6975P-C, two rounds
in the order below:

| source | lines of Rust in the compiler | round 1, s | round 2, s |
|---|---:|---:|---:|
| `d94da2aff` (12-10) | 489,187 | 38.7 | 30.2 |
| `6e17281e4` (12-21) | 503,823 | 27.5 | 28.2 |
| `4361da7d2` | 618,470 | 35.3 | 35.5 |

The 38.7 s is above both readings of `4361da7d2` and does not fit the growth.
It was the first build of the job; that this made it slow is a guess that no
run has tested. The comparison therefore rests on `6e17281e4` against
`4361da7d2`, 7 to 8 s apart in both rounds, on the second round of
`d94da2aff`, and on macOS (run 51868148449), where `d94da2aff` took 62 to 75 s
and `4361da7d2` 95 to 110 s. The growth is attributed to the source, with the
same runner and toolchain; removing it would mean checking less. Linux stays
within its cells.

### The five macOS budgets

The macOS cells follow 1.25 times the slowest reading, rounded up to 5 s; the
Linux margin rule is not written for macOS, whose overruns are only reported.

| stage | readings, s | old | new |
|---|---|---:|---:|
| `check/static` | 250.7, 372.1, 285.1, 252.3, 241.5, 246.8 | 125 | 470 |
| `compiler/lint` | 110.8, 189.8, 139.1, 100.3, 93.3, 104.2 | 75 | 240 |
| `repository-invariants` | 97.3, 118.8, 94.3, 98.1; recipe alone with the moved line 94.2, 99.0, 100.2, 102.3, 105.3, 103.5, 92.3, 94.9, 85.0, 129.7, 98.8, 97.9 | 30 | 165 |
| `test-change-scope` | 18.9, 23.9, 21.4, 20.4 | 10 | 30 |
| `spec-archives` | 10.4, 15.2, 12.2, 15.6 | 10 | 20 |

The first four readings of each row are run 51868148449 on `macos-15`; the
fifth and sixth of the first two rows are runs 51865353998 and 51869353625, and
the recipe readings are
[run 51869673910](https://github.com/Ming-Research/Whitefoot/actions/runs/51869673910).
Runs 51868148449 and 51869673910 skipped the self-test's GNU tar case, which
then failed on macOS, and held the two waits, so their invariants readings are
a few seconds high. On the merged base with the change (run 51877762088) the
whole static group passed on macOS: `check/static` 262.9 s, `compiler/lint`
108.4 s, `repository-invariants` 105.9 s, `test-change-scope` 20.2 s and
`spec-archives` 11.3 s. The same machine label varies by about two times, so
these cells report only large slowdowns.
