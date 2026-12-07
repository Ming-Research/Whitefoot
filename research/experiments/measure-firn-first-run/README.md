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
- **`too_long`, the same value for both declarations.**
  `T = 1.5 x max over sides s of (C_s + R_s)`, rounded up to 5 minutes and capped
  at 1 hour.
  - `C_s` is the prepare-phase time of side `s` in the run in which that side's
    compiler was built cold, including that build and the program's cold build
    that the same phase makes when a piece needs a warm cache. Each side builds
    the compiler of its own commit; the base and the twin share one cache entry,
    so the twin builds nothing of its own. The build's own length is written on
    the log as `measure-build-cache: built KEY in N s` and is recorded beside
    `C_s` as the compiler's part; it does not replace `C_s`.
  - `R_s` is one time-phase round of side `s`, the longest piece's completed round.
    `firn-bytes` has no time-phase round, so its `R_s` is 0 and its `T` is 1.5
    times the largest `C_s`, subject to the same rounding, cap and cut rules.
  - A side whose compiler was cached in every run has no `C_s`. It takes the
    largest `C` of another side as a proxy, and the record says it is a proxy.
  - If no side has a `C`, `T` stays 1 hour, and the record names the missing
    reading.
  - If any cut of kind B or C occurred, `T` is 1 hour: a kind-B piece has no
    measured round, and a kind-C cut lies in a preparation whose time is not
    separated. A kind-A cut does not set `T` to 1 hour.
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
- If a side's preparation time cannot be read from the engine's records, the
  `too_long` of both declarations stays 1 hour and the record names the missing
  reading. The build-length line gives the compiler's part of the build only; it
  does not replace the preparation time.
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
   (`.github/workflows/measure.yml`, line 88), which fits the 3631 s; this is a
   guess, not checked, because `gh` is not authenticated on this machine. No
   measurement file exists, so no piece is kind A or kind B and no piece is
   reported. The rule gives no value: `too_long` stays 1 hour and `resolution`
   stays 0.02.

The engine's records hold no timing rows for the measure jobs (`timed_jobs` has
only the fast workflow's checks of this work). So the preparation time `C_s` of
each side, and each side's cold or warm state, cannot be read from them. The
`too_long` rule names that missing reading, and `too_long` stays 1 hour.

The question firn-build-cancelled, whether to run firn-build again, was not
answered, so its recommended option 2 applies: no retry, and the declared values
stay.

## Values set

None. Neither measurement gave the readings the rule needs, so the rule gives no
value. The declared values stand: `firn-build` has `resolution = { wall = 0.02 }`
and `too_long = "1h"`; `firn-bytes` has `resolution = {}` and `too_long = "1h"`.
Each value, once a run gives readings, is written with the rule step that gives
it and the run it came from.

## Limits

- Each measurement is run once, with the rounds the engine gives in its first
  slice; the twin's interval rests on those rounds only.
- A kind-A lower bound may understate the noise of its piece, so a resolution
  that rests on one rests on a lower bound, and the record says so.
- The NUC is shared with other measurements, and the engine empties it for each
  run; the readings are one sample of its noise.
- The too-long cap applies to a slice, not to the whole run.
- A slice cancelled before it uploads its artifact leaves no reading. The rule
  gives no value for it, and the record does not infer what it measured.
- Three facts are not known, and this record does not verify them: (a) each
  side's cold preparation time in seconds; (b) why firn-build run 47838468929 was
  cancelled, where the job's 60-minute timeout is a guess; (c) whether the engine
  can report preparation seconds for a measure job.
