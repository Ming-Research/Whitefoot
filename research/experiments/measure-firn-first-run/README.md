# firn-build and firn-bytes: the first NUC run and the declared values

Item 767. The two measurements `firn-build` and `firn-bytes` were declared with
provisional values: `resolution` 0.02 (wall, `firn-build`; `firn-bytes` declares
`resolution = {}`, which judges no piece) and `too_long` 1 hour for both. The item sets those values from
the first run of each on the NUC at its default arguments. This record holds the
rule that turns the readings into values, written before the first run, and,
after the run, the readings and the values they gave.

## Question

What values do the NUC readings of `firn-build` (default arguments: program
`firn-test`, one CPU, six pieces) and `firn-bytes` (default arguments: program
`firn-test`, seven scenarios) give for the resolution of the timed metric and
for the `too_long` cap of each measurement?

## Rule (written before the first NUC run)

Terms. A piece has an **interval** when it completed at least one round on the
base and on the twin, so that its twin ratio can be read. A **cut** is a slice
the engine cancels at `too_long`.

- **Resolution of `firn-build`** (`wall`). For each piece with an interval, take
  the twin's wall ratio to the base as an interval `[lo, hi]` over its rounds, and
  let `d = max(|lo - 1|, |hi - 1|)`. The value is the largest `d` over the pieces,
  rounded up to the next 0.005, and never below 0.005. The 0.005 floor is a bound,
  not a reading: a piece that stopped within 0.005 shows only that its noise is
  about 0.005 or less. The record gives each piece's endpoints and its stop reason
  when the run reports one, and "not reported" otherwise.
- **Cut pieces of `firn-build`.** Each cut piece is one of three kinds, and the
  record names the kind and the reading that decided it.
  - **A, unsettled (noise).** The piece has an interval, and its twin interval had
    not fallen within 0.005 when it was cut. It is kept. Its endpoints at the cut
    give `d` as a **lower bound** on the noise, and the record says so. Its
    completed rounds give its round time for `too_long`.
  - **B, slow.** The piece has no interval: no round on the base and the twin
    completed within `too_long`. If at least one piece has an interval, the
    scenarios of all kind-B pieces are removed together, and `firn-build` is
    repeated once with `arguments` of `scenarios=` the remaining scenarios, and
    resolution still 0.005. The record names the removed scenarios and the
    repeat's arguments, which differ from the default.
  - **C, shared.** No piece has an interval, and a slice was cut. The cut is in a
    preparation every piece shares, or every piece is slow. No scenario is
    removed and no repeat is made; the record says so.
  - The 0.01 rerun of earlier versions of this rule is withdrawn.
- **`firn-bytes` sets no resolution.** Its declaration has `resolution = {}`, an
  empty table that judges no piece; the engine requires the key. The record lists
  each quantity's base, twin and candidate values. For each piece whose base value
  is nonzero it also gives `d = |twin / base - 1|` (one value; the bytes do not vary
  by round), as a report only. Pieces whose base value is 0 (`:llvm_differs`,
  `:program_differs`) are listed and left out of `d`. No value is set from `d`. The
  declaration keeps saying that this measurement reports, not tells apart.
- **`too_long`.** The rule written here for it, `T = 1.5 x max over sides s of (C_s + R_s)` with `R_s` one round,
  was withdrawn by item 785 (section "Item 785" below): a slice is the preparation of every side plus six rounds of every
  piece, so `C_s + R_s` is far below the time a first slice takes, and a `T` from it would cancel every first slice of
  `firn-build`. No value was set from it.
- **Override.** The first `firn-build` run sets its resolution wall to 0.005 for
  that run only. No argument changes. The engine stops a piece once its interval
  is within the resolution, so with the declared 0.02 the stop point would cap
  what the twin reading can show; the override lets the twin's own spread show.
- **Order.** One request, `firn-bytes` first, then `firn-build`. `firn-bytes`
  times nothing, so its result shows first whether the NUC has the sandbox tool
  its builds need. Both requests run on the commit that carries the code of this
  rule.

## Rejection conditions

- A value that disagrees with the rule computed from the recorded readings is
  not used.
- A piece that the run does not report, and that is neither a kind-A nor a kind-B
  piece, is not given a value; the record says so.
- If the seconds of a first slice cannot be read, the `too_long` of both
  declarations stays 1 hour and the record names the missing reading. Item 785
  reads them from GitHub's public step times of the slice's job.
- A computed `T` above 1 hour is set to 1 hour, and the record says the value was
  capped.

## Amendments made before the first run

- The build-length line was added to the build helper, with its test. This is
  the owner's choice on the build-timing question.
- The apps/firn program was removed from both measurements, as the owner chose.
  The design tree's decision already says that build seconds and bytes are
  measured on Firn's `firn-test` and Halo's program only.
- The cut kinds A, B and C, the 0.01 rerun withdrawal and the `too_long` rule for
  cuts are as written above. The owner chose to drop the slowest scenario on a
  slice that passed one hour; kind A is the case where the slice was cut for noise
  and is kept.
- `firn-bytes` keeps `resolution = {}`. An earlier version of this rule dropped
  the key when every twin value equalled its base; the owner corrected that, since
  the engine reads the key as required. origin/main (f97fd9ef4, PR652) already
  carries the empty table at `wf-agents.toml` line 308, and the branch keeps it.

## Runs

Both requests ran on commit f0107e1a6, which holds the code and the record
commits from 61bc79e36 on. Its static group passed (fast run 47826584168). The
engine accepted both measurement names, so it reads the declarations.

1. `firn-bytes`, default arguments, one CPU (run 47826580930). The engine's hold
   record gives `over_limit` after 3625 s: the engine cancelled the slice at its
   `too_long` of 1 hour. No round finished and no reading was uploaded. Every
   quantity is computed in the preparation, and no piece has an interval, so the
   cut is kind C. `too_long` stays 1 hour, and no value is set.
2. `firn-build`, `resolution` wall 0.005 for this run only, default arguments,
   holding 4 cores as declared (`cores = 4` in `wf-agents.toml`; the default
   request runs on one CPU) (run 47838468929). The hold record gives `cancelled`,
   not `over_limit`, after 3631 s, with 255 s of waiting before it began. The run
   tool reports it as cancelled by someone else. No artifact was uploaded, and
   the engine's `cancelled` table has no row for this work, so the records do
   not say who cancelled it. The measure job's `timeout-minutes` is 60
   (`.github/workflows/measure.yml`, line 88), which fits the 3631 s. Item 785
   read the job's public step times: the preparation took 353 s and the time
   step was cancelled after 54 minutes, so this was no cut in the preparation.
   No measurement file exists, so no piece is kind A or kind B and no piece is
   reported. The rule gives no value: `too_long` stays 1 hour and `resolution`
   stays 0.02.

The engine's records hold no timing rows for the measure jobs (`timed_jobs` has
only the fast workflow's checks of this work), so they do not give the seconds of
a measure job's steps. GitHub's public jobs API does (item 785, below).

The question firn-build-cancelled, whether to run firn-build again, was not
answered, so its recommended option 2 applies: no retry, and the declared values
stay.

## Values set

None from these two runs. Neither measurement gave the readings the rule needs, so the
rule gave no value, and the declared values stood: `firn-build` had `resolution = {
wall = 0.02 }` and `too_long = "1h"`; `firn-bytes` had `resolution = {}` and `too_long
= "1h"`. Item 785's readings set `firn-build`'s `resolution` and `too_long` and confirm
`firn-bytes`' (section "The `ten-builds` reading and the value of `firn-bytes`", last
table below).

## Limits

- Each measurement is run once, with the rounds the engine gives in its first
  slice; the twin's interval rests on those rounds only.
- A kind-A lower bound may understate the noise of its piece, so a resolution
  that rests on one rests on a lower bound, and the record says so.
- The NUC is shared with other measurements, and the engine empties it for each
  run; the readings are one sample of its noise.
- `too_long` is the time of all the slices of a request together, and each slice's job also ends at the
  workflow's 60 minutes (item 785, V3 and V10).
- A slice cancelled before it uploads its artifact leaves no reading. The rule
  gives no value for it, and the record does not infer what it measured.
- Three facts were not known when the runs were made: (a) each side's cold
  preparation time in seconds; (b) why firn-build run 47838468929 was cancelled;
  (c) whether preparation seconds can be reported for a measure job. Item 785
  reads (a) for firn-build, and the time of the cancelled step that (b) needs,
  from GitHub's public step times, which are also (c)'s source (section "Item
  785").

## Item 785: why the first runs were cut, and the values

Item 785 asks why the preparation of the two measurements is thought to have
passed the hour, how a request can end inside it, and what `resolution` and
`too_long` the NUC's readings give. The values set above stay as declared until
the section "Values set by item 785" below gives others.

### Facts

- **V1, the two runs' steps** (GitHub's public jobs API,
  `GET /repos/Ming-Research/Whitefoot/actions/runs/<id>/jobs`, read without
  authentication on 2026-12-07; the job logs answer 403 without admin rights).

  | run | step | start | end | conclusion |
  | --- | --- | --- | --- | --- |
  | 47826580930 (`firn-bytes`) | Prepare the measurement | 13:04:41 | 14:04:43 | cancelled |
  | 47826580930 | Time the measurement | 14:04:43 | 14:04:43 | skipped |
  | 47838468929 (`firn-build`) | Prepare the measurement | 14:09:24 | 14:15:17 | success (353 s) |
  | 47838468929 | Time the measurement | 14:15:17 | 15:09:29 | cancelled |

  The `firn-build` job ran 14:09:16 to 15:09:32, 60 min 16 s; the `firn-bytes`
  job 13:04:32 to 14:04:48. So `firn-build`'s preparation was not what passed the
  hour: its time step ran 54 minutes and ended with the job. `firn-bytes` spent
  the whole hour in its preparation.
- **V2, who cancelled** (engine table `machine_holds`, work 767, call/55).
  `firn-bytes` ended `over_limit` after 3625 s, so the engine cancelled it at its
  `too_long`. `firn-build` ended `cancelled`, not `over_limit`, after 3631 s,
  which fits the job's `timeout-minutes: 60` and V1's job length; the job's log,
  which would say it, cannot be read.
- **V3, the slice** (the engine's `crates/carry_base/src/comparing.rs`,
  `FIRST: u32 = 6`). The first slice of a request runs six rounds of every piece
  on three sides, the base, the twin and the candidate; each later slice runs as
  many rounds as all before it, and starts only when the engine's estimate of it
  fits the time left. So the first slice of the default `firn-build` request is
  6 x 6 x 3 = 108 runs of the compiler on firn-test in one job, one CPU each.
- **V4, what an agent sees** (the engine's `crates/carry/src/host/github/fast.rs`
  and `log.rs`). A failed measurement job gives the agent the last 4000 bytes of
  the failed step's log. A cancelled job gives nothing. `ci/measure.py` prints a
  measurement's output only when the measurement fails, and drops the seconds
  that `prepare` takes. A request too large for the hour is therefore cancelled
  with no reading and no reason; the seconds of each step reach only the step
  summary of the run page, for someone who is logged in, and GitHub's public step
  times.
- **V10, the limit** (the engine's `fast.rs`: the limit of a later slice is
  `too_long` less the time the earlier slices used). `too_long` is the time of all
  slices together. The workflow's `timeout-minutes: 60` is the longest one slice's
  job may take.
- **Cause.** The default `firn-build` first slice is 108 compiler runs on one CPU
  of the NUC and cannot end in an hour; a firn-test rebuild after a one-line edit
  took about 76 processor seconds on one core of another machine
  (`research/experiments/cache-slots/README.md`), and the NUC is probably slower
  per core (a guess, not measured). `firn-bytes` runs about 17 compiler runs per
  side in its preparation (one build from nothing, one `--emit-llvm`, five
  rebuilds, ten builds of the growth series), 51 in all, before any round.
- **The rule above for `too_long` is defective.** `1.5 x max (C_s + R_s)`, with
  `R_s` one round of one piece, is the time of one preparation and one run, but a
  slice is the preparation of three sides and 108 runs (V3).

### Rules (written before any NUC run of item 785)

**The values.** `S` is the seconds of the slice-0 job's two steps, `Prepare the
measurement` plus `Time the measurement`, from GitHub's public step times
(V1), in a run where the candidate's compiler was built cold, that is, the
first request on its commit.

- `too_long` of each measurement is set by the rule of the section "Amendment after
  the final runs", which replaced `min(60 min, ceil5(1.5 x S))` after the final
  runs. The record says whether the engine ran a second slice and how many
  comparisons ended unresolved at the first look.
- `resolution` of `firn-build` is the rule above (the largest twin `d` over the
  pieces, rounded up to the next 0.005, at least 0.005, with the cut kinds A, B
  and C), from the run with `resolution` wall 0.005.
- `firn-bytes` keeps `resolution = {}`.
- If a final run is cancelled or `S` passes 40 minutes, scenarios are dropped from
  the end of the order below and the run is repeated; the hour is not raised.

**The default's size.** A default request must end its first slice inside 40
minutes: one look (6 rounds), with the rest of the hour left to the harness's own
steps, the compiler's cold build and noise. A request that names fewer scenarios
may get a second slice, which the engine starts only when its estimate fits the
time left (V3).

**Probes.** Each probe is one `firn-build` request of one scenario, with
`resolution` wall 0.5 for the probe only: the comparison then ends at the first
look unless the twin's interval holds no 1. All probes run on one fixed commit,
which holds the timing code, so that only the first request builds the candidate's
compiler and the kept builds from nothing; the timing code is not changed until
the last probe. Readings come only from the request's slice-0 job (V1):

- `P(s)` is its prepare step in seconds;
- `t_c(s)` is its time step divided by 18 (6 rounds x 3 sides of one piece), the
  seconds of one call at `cpus=c`, copies and clean-up included. The few lines the
  harness runs besides are inside the 18.

The record gives for each probe its run ids, the number of slices it ran (a later
slice adds nothing to the readings; its NUC time is recorded), `P`, the time step
and `t_c`.

**The order and the estimate.** The order is `cold-check`, `edit-function-body`,
`none`, `edit-line`, `edit-doc-body`, `edit-doc-interface`.

- `P_cold` is `P` of the first probe, which builds the compilers cold, plus `P` of
  the first probe of a rebuild scenario, which builds the kept builds from nothing
  cold. This counts the trial checks twice, so the estimate errs large.
- `E(set, c) = P_cold + 18 x sum of t_c(s) over the set.`
- The `firn-build` default is the longest prefix of the order with `E <= 40 min`,
  at the `cpus` value that gives the longer prefix and at 1 on a tie.
- Four CPUs: probe the scenarios in the order at `cpus=4`, and stop at the first
  one whose prefix has `E(prefix, 4) > 40 min`, since the later ones cannot enter
  the default.
- One CPU: one request, `scenarios=cold-check cpus=1`, gives `t_1(cold-check)`.
  The compiler's wall at one CPU is never below its wall at four for the same
  call, up to noise, so `t_4` of a rebuild scenario bounds its `t_1` from below. If
  `P_cold + 18 x (t_1(cold-check) + t_4(edit-function-body)) > 40 min`, one CPU
  cannot hold two scenarios, no other one-CPU probe runs, and the one-CPU prefix is
  at most `cold-check`. Otherwise `edit-function-body` is requested at `cpus=1`,
  and the one-CPU prefix goes on the same way while it can still tie. A request
  cancelled at the hour still gives a lower bound of `t_1`: its time step.
- `firn-bytes`: the default is all scenarios but `ten-builds`, less those the
  estimate drops. Per side the preparation makes one build from nothing, one
  `--emit-llvm` and five rebuilds, unpinned, so
  `E_bytes = P_compilers + 3 x (cold + llvm + 5 x rebuild) + 0.5 s x (6 rounds x
  pieces x 3 sides)`. `P_compilers` is `P` of the first probe; `cold` is half the
  part of `P_cold` that built the kept builds from nothing (that part is `P` of the
  first rebuild probe less `P` of a later rebuild probe whose builds were kept);
  `llvm` is `t_4(cold-check)`, a proxy for the front end; `rebuild` is the mean
  `t_4` of the probed rebuild scenarios. If `E_bytes > 40 min`, scenarios are
  dropped from the end of `edit-doc-interface`, `edit-doc-body`, `edit-line`,
  `none`, `edit-function-body`. `ten-builds` is added only if `E_bytes` plus ten
  rebuilds stays within 40 minutes.
- If neither `cpus` value holds `cold-check` and one rebuild scenario, nothing is
  changed and the owner is asked whether to raise the hour, which is set by the
  engine's measure workflow.

**What the rules reject.** A default whose final first slice passes 40 minutes; a
value that disagrees with these rules computed from the recorded readings.

### Readings and values

**Probes** (all on commit 4b2d23030, which holds the timing code; `resolution` wall
0.5 for each; step times from GitHub's public jobs API, read on 2026-12-07).

- **Requests that gave no run.** The engine's first request of the probes,
  `scenarios=cold-check cpus=4`, and its third, `scenarios=cold-check cpus=1`,
  ended with "could not be run": the engine's call that lists the workflow's runs
  failed with an unexpected EOF. The public run list of the workflow holds no run
  of either, so nothing ran for them and they are asked again.
- **Probe 1: `edit-function-body`, `cpus=4`** (run 47918748874, one slice, the
  engine held the NUC 2077 s). It was the first request to reach the NUC on the
  commit, so it built the candidate's compiler and the kept builds from nothing,
  both cold.

  | step | start | end | seconds |
  | --- | --- | --- | --- |
  | Prepare the measurement | 21:05:07 | 21:14:06 | 539 |
  | Time the measurement | 21:14:06 | 21:39:10 | 1504 |

  `t_4(edit-function-body)` is 1504 / 18 = 83.6 s; the compiler wall
  medians over the six rounds were 82.93 s (base), 82.88 s (twin) and 82.95 s
  (candidate), of which `front_end` 28.9 s and `clang` 53.7 s; the twin's wall
  interval was -0.45 to +0.16 in a hundred. The comparison ended at its first look.
- **`P_cold`.** Probe 1 came first on the commit and was a rebuild scenario, so
  its `P` holds the cold compilers, the cold kept builds and one trial check:
  `P_cold` = 539 s, read from this one step and not the sum of two `P` the rule
  names for the order `cold-check` first (that sum counts the trial check twice).
- **What this leaves.** `E({edit-function-body}, 4)` = 539 + 1504 = 2043 s, 34.1
  minutes. The order puts `cold-check` before it, so the prefix `cold-check`,
  `edit-function-body` stays within 40 minutes only if `t_4(cold-check)` is at most
  (2400 - 2043) / 18 = 19.8 s. Probe 2 (`cold-check`, `cpus=4`) reads it.
- **Probe 2: `cold-check`, `cpus=4`** (run 47929086666, one slice, the engine held
  the NUC 942 s; the compilers and kept builds were already there).

  | step | start | end | seconds |
  | --- | --- | --- | --- |
  | Prepare the measurement | 21:59:51 | 22:01:59 | 128 |
  | Time the measurement | 22:01:59 | 22:14:47 | 768 |

  `t_4(cold-check)` is 768 / 18 = 42.7 s; the wall medians were 42.45 s (base),
  42.49 s (twin) and 42.51 s (candidate); the twin's wall interval was -2.05 to
  +1.82 in a hundred, and the comparison ended at its first look. `cold-check`
  reports no `front_end`, `split`, `clang` or `link` (its readings are 0, as the
  declaration says of a request that builds nothing).
- **The stop.** `E({cold-check}, 4)` = 539 + 768 = 1307 s, 21.8 minutes.
  `E({cold-check, edit-function-body}, 4)` = 539 + 768 + 1504 = 2811 s, 46.9
  minutes, above 40. The compiler's wall at one CPU is never below its wall at four
  for the same call (V6), so `t_1(cold-check)` >= 42.7 s and `t_1(edit-function-body)`
  >= 83.6 s, and the one-CPU estimate of the same two scenarios is at least 46.9
  minutes as well; the one-CPU probes the rule names are not run, as the rule's
  condition on them already holds. Neither `cpus` value holds `cold-check` and one
  rebuild scenario within 40 minutes, so by the rule nothing is changed and the
  owner is asked whether to raise the hour. The scenarios after
  `edit-function-body` were not probed, as the rule stops at the first prefix over
  40 minutes.

**The owner's answer to the stop** (question `raise-the-hour`, option 1). The hour
and the 40-minute line stay, and the workflow is not changed. The default of
`firn-build` is `cold-check` on four CPUs, 21.8 minutes by the estimate above; every
other scenario is asked for by name, one to a request. The answer names four CPUs, so
the one-CPU request of `cold-check` the rule leaves open for a tie is not run.

**The rule for the default of `firn-bytes`** (written before its probe). The
estimate of the order above cannot be evaluated: it needed a first probe that built
the compilers and a later one that built the kept builds, but probe 1 built both in
one preparation of 539 s, so `P_compilers` and `cold` are not apart. One probe of
`firn-bytes` itself takes their place, on the probe commit: `scenarios=cold-build,
edit-function-body`, which makes in each side one build from nothing, one
`--emit-llvm` and one rebuild. `S_probe` is its slice-0 job's prepare step plus time
step, as for the probes of `firn-build`, with the compilers kept.

- `E_bytes(k) = S_probe + C + 3 x (k - 1) x 83.6 s`, with `k` the number of rebuild
  scenarios in the default, `83.6 s` the `t_4(edit-function-body)` of probe 1 taken
  for each rebuild of `firn-bytes`, and `C` = 539 - 128 = 411 s, what probe 1 took
  beyond a preparation with everything kept. `C` stands for the build of a new
  commit's compiler, and it holds a cold build of `firn-test` as well, which
  `S_probe` already holds, so `E_bytes` errs large.
- The default is `cold-build` and the rebuild scenarios, with the largest `k` whose
  `E_bytes(k)` is at most 40 minutes; scenarios are kept in the order
  `edit-function-body`, `none`, `edit-line`, `edit-doc-body`, `edit-doc-interface`.
  `ten-builds` is not in the default. If `E_bytes(1)` is above 40 minutes, the
  default is `cold-build` alone.
- The final run of the default checks it: a slice-0 job above 40 minutes, or a run
  cancelled, drops the last kept scenario and repeats, as for `firn-build`.

**Probe 3: `firn-bytes`, `scenarios=cold-build,edit-function-body`** (run
47933047872 on commit 4b2d23030, one slice; the compilers and kept builds were
already there, and `firn-bytes` unpinned in its preparation).

| step | start | end | seconds |
| --- | --- | --- | --- |
| Prepare the measurement | 22:20:58 | 22:33:38 | 760 |
| Time the measurement | 22:33:38 | 22:33:56 | 18 |

`S_probe` = 760 + 18 = 778 s. The twin's bytes equal the base's in every piece
(`cold-build:llvm_bytes` 32 744 627, `:program_bytes` 4 157 720, `:fragment_text`
32 593 160, `:cache_written` 207 937 438; a rebuild after the function-body edit
writes 44 036 864 bytes to the cache), and the candidate's too, as the commit's
compiler is the base's.

The rule's estimate: `E_bytes(k)` = 778 + 411 + 3 x (k - 1) x 83.6 s, which is 1189 s
for `k` = 1 and 2192 s, 36.5 minutes, for `k` = 5, all five rebuild scenarios. All
five fit within 40 minutes, so the default of `firn-bytes` is `cold-build` and the
five rebuild scenarios, and `ten-builds` is asked for by name. The estimate is a
guess for the unprobed scenarios (it takes `edit-function-body`'s 83.6 s for each)
and the final run checks it.

### Final runs

Each is the first request on its commit, so the candidate's compiler was built
cold. The two commits differ only in `wf-agents.toml`, which no script of the
measurements reads. Step times are from GitHub's public jobs API.

**`firn-build`, default arguments** (`cold-check`, `cpus=4`), `resolution` wall
0.005 for this run only, on commit 466d481da. Two slices, 12 rounds; the engine
held the NUC 2016 s after 1264 s of waiting for its turn.

| job | run | Prepare | Time | job |
| --- | --- | --- | --- | --- |
| slice 1, rounds 1 to 6 | 47936541530 | 309 s | 761 s | 1083 s |
| slice 2, rounds 7 to 12 | 47943277841 | 125 s | 761 s | 900 s |

- `S` = 309 + 761 = 1070 s, 17.8 minutes (the slice-0 job). The compiler wall
  medians over 12 rounds were 42.15 s (base), 42.19 s (twin) and 42.05 s
  (candidate), `t_4(cold-check)` = 42.3 s by the time step over 18 (761 / 18).
- The engine started the second slice because its estimate fitted the hour left. At
  12 rounds the twin's wall interval is -0.69 to +0.53 in a hundred (it holds 1),
  and the candidate's -1.03 to +0.59; the one comparison that decides ended "for
  time" (about 90 rounds more were needed), higher or lower in 0 of 1. No slice was
  cut, so no piece is of kind A, B or C.
- **Resolution.** `d` = max(|-0.69|, |+0.53|) = 0.69 in a hundred, 0.0069; rounded up
  to the next 0.005 it is **0.01**.

**`firn-bytes`, default arguments** (`cold-build` and the five rebuild scenarios),
on commit 36f7ce3c5. One slice, 6 rounds, 378 rows; run 47939693964.

| job | run | Prepare | Time | job |
| --- | --- | --- | --- | --- |
| slice 1, rounds 1 to 6 | 47939693964 | 1117 s | 41 s | 1172 s |

- `S` = 1117 + 41 = 1158 s, 19.3 minutes, against the estimate of 36.5 minutes
  (`E_bytes(5)`): the rebuilds of `firn-bytes` take at most about 32 s each, from
  (1158 - 778) / (3 sides x 4 more rebuilds), the final run having built the
  candidate's compiler as well, which the probe did not; the estimate took 83.6 s
  from `firn-build`.
- Every twin value equals the base's in every piece with a nonzero base value, so
  `d` = 0 for each; the pieces whose base value is 0 are `cold-build:llvm_differs`,
  `cold-build:program_differs`, `none:fragment_text`, `none:cache_written`,
  `edit-doc-interface:fragment_text` and `edit-doc-body:fragment_text`, and they are
  left out of `d`. The candidate's values equal the base's too, the commit's
  compiler being the base's tree plus the measurement's own files. No value is set
  from `d`; `firn-bytes` keeps `resolution = {}`.

### Amendment after the final runs

Written after the final runs and before the request of `ten-builds` below; no
reading is retaken or dropped for it.

**Why.** The rule above sized `too_long` from the default alone, which gives
`min(60 min, ceil5(1.5 x 1070 s))` = 30 minutes for `firn-build` and 30 minutes for
`firn-bytes`. The owner's answer to `raise-the-hour` (option 1) has an agent name every
other scenario one to a request, and the first slice of such a request is longer than
the default's: probe 1, `edit-function-body`, was a job of 2057 s, 34.3 minutes. The
engine's `too_long` is the total of all slices of a request, and a slice's seconds are
its job's seconds from start to end (V10), so 30 minutes would cancel that request
and leave no reading. The rule is amended to size `too_long` from the longest request
the declaration's text tells an agent to make.

**The amended rule.** `S_max` is the longest recorded slice-0 job, in the seconds
from the job's start to its end, among the requests the declaration's text tells an
agent to make: the default and each scenario named alone, each the first request on
its commit. `too_long` is `min(60 min, ceil5(1.5 x S_max))`. The 40-minute line of a
default is on job seconds as well: 1083 s and 1172 s are within it.

**Job seconds of the recorded slices.**

| run | what | job s | compilers built cold |
| --- | --- | --- | --- |
| 47918748874 | probe 1, `firn-build` `edit-function-body`, `cpus=4` | 2057 | both (the first request on its commit and on its base) |
| 47929086666 | probe 2, `cold-check`, `cpus=4` | 911 | none |
| 47933047872 | probe 3, `firn-bytes` `cold-build,edit-function-body` | 791 | none |
| 47936541530 | final `firn-build` default, slice 0 | 1083 | both |
| 47943277841 | final `firn-build` default, slice 1 | 900 | none |
| 47939693964 | final `firn-bytes` default | 1172 | the candidate's only |

The base of probe 1, 274a69fb2, was committed at 21:01:35 UTC and the request began
at 21:04:55; the base of the final `firn-build` run, 2e83503dc, was committed at
22:32:59 UTC and its run began at 22:40:27. A compiler is kept under a key that
holds its commit (`measure_tree_key` in `.github/measure-build-cache.sh`). The
engine's records of NUC holds (`machine_holds`, read on 2026-12-07) show no hold from
19:00 UTC on before probe 1's at 21:04:47, and between the commit of 2e83503dc and
the final `firn-build` run's hold at 22:40:17 only work 479's `compute-regression`
(22:33:07 to 22:40:05), whose commit is 79fd8c2b3 by the plan's reading of the
engine's records (not read again here) and does not contain 2e83503dc
(`git merge-base --is-ancestor`), so no earlier request built either base's
compiler. The prepare seconds agree: 309 s for the final `firn-build` run against
128 s with everything kept (probe 2) leave 181 s for two compiler builds, about 90 s
each (inferred). The final `firn-bytes` run's base, 2e83503dc, was the one the final `firn-build` run had built, so it built the
candidate's compiler only. A request after main moves builds the base's compiler
too, about 90 s more (inferred), so the default of `firn-bytes` would then take
about 1262 s, 21 minutes, and the 30 minutes would still be 1.4 times that.

**`firn-build`.** `S_max` is probe 1's 2057 s, with both compilers new, which is the
worst case after main moves. 1.5 x 2057 s = 3086 s = 51.4 minutes, so `ceil5` gives
**55 minutes**. The owner was asked whether to take 60 minutes (question
`firn-build-time-limit`) and chose 55. What the two values do to the default
(`cold-check`), from V3 and the job seconds above: a later slice costs its fixed part,
about 140 s (slice 1's 900 s less 6 rounds of 127 s), plus the rounds, and the engine
starts it only when that fits the time left. A third slice, 12 rounds, costs about
1664 s.

| compilers | used after slice 1 | left at 60 min | left at 55 min |
| --- | --- | --- | --- |
| both new | 1983 s | 1617 s | 1317 s |
| only the candidate new | about 1900 s | about 1700 s | about 1400 s |
| all kept | about 1811 s | 1789 s | 1489 s |

With 55 minutes no case gets a third slice, so the default ends after 12 rounds, and
the comparisons still open end unresolved with their intervals reported. With 60
minutes an all-kept request gets one, and one with only the candidate new by about
35 s, which noise can flip. At `resolution` 0.01 the candidate's interval at 12
rounds in the final run, -1.03 to +0.59 in a hundred, was just outside. The
candidate-new row takes slice 0 as 911 s plus 90 s (inferred) and the all-kept row
takes slice 1 as the final run's 900 s.

**`firn-bytes` and `ten-builds`.** The default, 1172 s, gives 1.5 x 1172 s = 29.3
minutes, so 30 minutes. A request of `scenarios=ten-builds` is the one other request
the text tells an agent to make. Per side it makes one build from nothing and nine
rebuilds, each after an edit of one constant, in one cache (`prepare_bytes` and
`growth_edit` in `.github/measure-firn.py`); the default instead makes one build from
nothing, one `--emit-llvm` and five rebuilds, of which `none` and both doc edits do
no clang work (their `fragment_text` is 0 in run 47939693964). Its first slice is
about 20 to 45 minutes (guess), which straddles 30 minutes, so it is timed once: one
request `scenarios=ten-builds`, the first request on its commit. `S_ten` is its
slice-0 job seconds, and `too_long` of `firn-bytes` is
`min(60 min, ceil5(1.5 x max(1172 s, S_ten)))`. If that request is cancelled at the
hour, `too_long` stays 30 minutes, the texts say `ten-builds` does not end within the
hour, and an observation records it.

### The `ten-builds` reading and the value of `firn-bytes`

**`firn-bytes`, `scenarios=ten-builds`** (run 47958571932 on commit 0a07188d5, the
commit that holds the amended rule, one slice, 6 rounds, 36 rows; the engine held the
NUC 2796 s after 488 s of waiting for its turn; every job passed). Step times are from
GitHub's public jobs API:

| step | start | end | seconds |
| --- | --- | --- | --- |
| Prepare the measurement | 00:59:00 | 01:45:03 | 2763 |
| Time the measurement | 01:45:03 | 01:45:07 | 4 |
| the job | 00:58:52 | 01:45:13 | 2781 |

`S_ten` is the job's 2781 s, 46.4 minutes. The cache of every side is 208 776 661 bytes
after ten builds in every round, and `ten-builds:thinlto_bytes` is 0, as the request
has no `fragments=`; the twin and the candidate equal the base's in every piece, so
`d` = 0 and `firn-bytes` keeps `resolution = {}`.

Which compilers it built cold: the candidate's, since 0a07188d5 is a new commit and
only the first slice that needs a commit builds it. Whether the base's, 19dacd706
(committed at 23:44:59 UTC), had been built by an earlier request on the NUC is not
determined here: the engine's records hold compute-regression requests of other works
on the NUC between that commit and this request's hold (23:45 to 00:58 UTC), whose
bases were not read. It does not change the value: a base compiler built too would add
about 90 s (inferred, as above), 2871 s in all, and 1.5 x 2781 s is already above the
hour.

**The value.** `too_long` of `firn-bytes` is `min(60 min, ceil5(1.5 x max(1172 s,
2781 s)))`. 1.5 x 2781 s = 4172 s = 69.5 minutes, whose `ceil5` is 70, so the hour
decides: **1 hour**, the value the declaration had. The hour is the cap of the rule and
of the workflow's job limit, not a reading: the longest request takes 77 per cent of
it, and 80 per cent with the base's compiler built as well. The request was not
cancelled, so the 30 minutes the rule names for that case is not used, and
`ten-builds` ends within the hour. `ten-builds` is not a default, so the 40-minute line
does not apply to it.

**Values after item 785.**

| measurement | `resolution` | `too_long` | from |
| --- | --- | --- | --- |
| `firn-build` | `wall` 0.01 | 55 minutes | the final default run's twin interval (0.69 in a hundred, rounded up to the next 0.005); probe 1's 2057 s, 1.5 x 2057 s = 51.4 minutes (the owner chose 55 over 60) |
| `firn-bytes` | none (`{}`) | 1 hour | every twin value equals the base's; `ten-builds`' 2781 s, 1.5 x 2781 s above the hour |

## Slices (item 1808)

The engine runs at most `slice_rounds` rounds in a slice, each slice a job that
makes the whole preparation again, and judges only once a whole look has run,
the first being six rounds. `too_long` is the seconds of all slices' jobs
together; a job ends at the workflow's 60 minutes. No measurement was run for
this section.

`firn-bytes` is not sliced: its work is its preparation (19 minutes for the
default, 46 for `ten-builds`, above), so slices would repeat it. Its `too_long`
stays 1 hour.

Readings of `firn-build`, `firn-test` on four CPUs:

| what | reading | from |
| --- | --- | --- |
| a later slice outside its rounds | 143 s (128 s preparation, 15 s of the job) | run 47929086666 |
| a first slice outside its rounds, compilers and kept builds cold | up to 553 s | run 47918748874 |
| a round of `cold-check` | 128 s | run 47929086666 |
| a round of `edit-function-body` | 251 s | run 47918748874; run 48016114906, a job of 1651 s for six |
| a round of `cold-build` | about 345 s | runs 48021429948 (job 2195 s) and 48558910410 (2209 s) |

That run 48016114906 found its compilers and kept build present is inferred
from the about 150 s its job took outside six rounds. `none`, `edit-line`,
`edit-doc-interface` and `edit-doc-body` have not been timed; each is
**estimated** at no more than 251 s a round.

With `S` the sum of the named scenarios' rounds and 2 rounds a slice, the first
slice needs `553 + 2 S <= 3600`, so `S <= 1523`. Every scenario but `cold-build`
is at most `128 + 251 + 4 x 251 = 1383` (estimate): a first slice of 3319 s, and
six rounds in three slices of `553 + 2 x 143 + 6 x 1383 = 9137` s. All seven are
at most 1728 and do not fit (a first slice of 4009 s, estimate). The largest
`S` the slices carry takes `553 + 2 x 143 + 6 x 1523 = 9977` s for six rounds,
so `too_long` is 3 hours, 10800 s. With 1 round a slice all seven would need
`553 + 5 x 143 + 6 x 1728 = 11636` s, over 3 hours; with 3 rounds a slice,
`S <= 1015`.
