# firn-build and firn-bytes: the first NUC run and the declared values

Item 767. The two measurements `firn-build` and `firn-bytes` were declared with
provisional values: `resolution` 0.02 (wall, `firn-build` only; `firn-bytes`
declares none) and `too_long` 1 hour for both. The item sets those values from
the first run of each on the NUC at its default arguments. This record holds the
rule that turns the readings into values, written before the first run, and,
after the run, the readings and the values they gave.

## Question

What values do the NUC readings of `firn-build` (default arguments: program
`firn-test`, one CPU, six pieces) and `firn-bytes` (default arguments: program
`firn-test`, seven scenarios) give for the resolution of the timed metric and
for the `too_long` cap of each measurement?

## Rule (written before the first NUC run)

- **Resolution of `firn-build`** (`wall`). For each piece, take the twin's wall
  ratio to the base over its rounds as an interval `[lo, hi]`, and let
  `d = max(|lo - 1|, |hi - 1|)`. The value is the largest `d` over the pieces,
  rounded up to the next 0.005, and never below 0.005. The 0.005 floor is a
  bound, not a reading: a piece that stopped within 0.005 shows only that its
  noise is about 0.005 or less. For each piece the record gives its endpoints and
  its stop reason when the run reports one, and "not reported" otherwise.
- **Resolution of `firn-bytes`** (`bytes`). For each piece whose base value is
  nonzero, `d = |twin / base - 1|` (one value; the bytes do not vary by round).
  Pieces whose base value is 0 (`:llvm_differs`, `:program_differs`) are listed
  and left out of `d`. The value is the largest `d`, rounded up to 0.005. If every
  twin value equals its base value, the declaration gets no `resolution` key.
- **`too_long`, the same value for both declarations.**
  `T = 1.5 x max over sides s of (C_s + R_s)`, rounded up to 5 minutes and capped
  at 1 hour.
  - `C_s` is the prepare-phase time of side `s` in the run in which that side's
    compiler was built cold, including that build. Each side builds the compiler
    of its own commit; the base and the twin share one cache entry, so the twin
    builds nothing of its own.
  - `R_s` is one time-phase round of side `s`, the longest piece's.
  - A side whose compiler was cached in every run has no `C_s`. It takes the
    largest `C` of another side as a proxy, and the record says it is a proxy.
  - If no side has a `C`, `T` stays 1 hour, and the record names the missing
    reading.
- **Override.** The first `firn-build` run sets its resolution wall to 0.005 for
  that run only. No argument changes. The engine stops a piece once its interval
  is within the resolution, so with the declared 0.02 the stop point would cap
  what the twin reading can show; the override lets the twin's own spread show.
  If a `firn-build` slice is cut at `too_long` with an incomplete twin interval,
  the run is repeated once at 0.01. Both runs are recorded, and the value comes
  from the run whose interval is complete.
- **Order.** One request, `firn-bytes` first, then `firn-build`. `firn-bytes`
  times nothing, so its result shows first whether the NUC has the sandbox tool
  its builds need.

## Rejection conditions

- A value that disagrees with the rule computed from the recorded readings is
  not used.
- A piece that the run does not report is not given a value; the record says so.
- If a side's preparation time cannot be read from the engine's records, the
  `too_long` of both declarations stays 1 hour and the record names the missing
  reading. No measurement tool is changed in this work to supply it.
- A computed `T` above 1 hour is set to 1 hour, and the record says the value was
  capped.

## Runs

Not yet run. Filled from the run results and the engine's records.

## Values set

Not yet set. Each value is written with the rule step that gives it and the run
it came from.

## Limits

- Each measurement is run once, with the rounds the engine gives in its first
  slice; the twin's interval rests on those rounds only.
- The NUC is shared with other measurements, and the engine empties it for each
  run; the readings are one sample of its noise.
- The too-long cap applies to a slice, not to the whole run.
