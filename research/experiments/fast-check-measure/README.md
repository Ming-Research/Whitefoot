# fast-check: a measurement of one request to the fast check

The measurement `fast-check` (`wf-agents.toml`, `[ci.measure.fast-check]`, the file
`measure/fast-check`) times what one request to the fast check costs: the build of the
test programs the request names after one fixed edit of the source, and the run of
those tests. No measurement before it timed a cargo build or a Rust test, so the
effect of a change of the fast check's build on a request could not be named to the
engine. This record holds what the measurement is, what would reject it, and what
the first runs found; it sets no conclusion about any change of the fast check, which
is the item that names the measurement after this one merges.

## What is measured

- The fast builds' cargo settings are one file, `.github/fast-cargo.toml`, which
  `.github/fast-state.sh cargo-args` gives to cargo. The fast workflow, on the 14900K
  and on GitHub's machines, and the measurement read the settings only from it. Each
  side of the measurement runs the `fast-state.sh` and the settings file of its own
  commit, so a candidate that changes the file is the change measured.
- A piece is a class of request: `few` (three library tests), `case` (one
  conformance case, which builds the corpus program) and `many` (twenty-four library
  tests and one test of the corpus program). The whole-corpus classes the fast check
  now refuses are not pieces. Every piece makes the same edit, one function appended
  to `compiler/src/lib.rs`.
- The warm state of a request is a clone of the commit with every test program built,
  as `fast-state.sh refresh` leaves main's directory. It is kept on the NUC under
  `$HOME/.cache/whitefoot-measure/fast-check` by the commit, the toolchain, the LLVM
  major and clang, the digests of the side's script and settings file, and the box's
  path, and each timed run starts from a copy of it in memory, at the path the fast
  builds always see (rustc's incremental cache is good only at the path it was made
  at). The base and the twin share one entry.
- Metrics: `wall` (build plus tests, the metric that decides), `build`, `tests` and
  `cpu` (user and system seconds), the build and the tests held to one CPU unless the
  request says `cpus=4`.

## The rule, written before the first run

- Question: does the measurement tell a change of the fast builds' cargo settings
  from the base's noise?
- Comparison: the known-slowdown control (`control=slow`) has the candidate's
  settings file turn the crate's own ThinLTO on. Without ThinLTO a one-line change
  regenerates a few units; with it rustc regenerated 169 of 256
  (`research/investigations/test-economy/fast-check.md`).
- The measurement is rejected, and the item that uses it has no measurement to use,
  if any one of these holds in the first runs:
  1. the control's `wall` or `build` on `few` is under 1.2 times the twin's;
  2. the twin's ratio to the base is outside 0.98 to 1.02 on `wall` of a piece;
  3. the tests that pass are not the tests named, in any side;
  4. a side that lacks the settings file or `cargo-args` does not fail in the prepare
     phase, naming the side.

## Limits

- The NUC is not the 14900K where requests run: a time here is not a request's time
  there, and the measurement is a paired comparison of two settings, not an estimate
  of a request.
- The fixed edit adds one function and does not move lines; the case where a moved
  line regenerates generic copies (36 to 69 s in `fast-check.md`) is not measured.
- The workflow `fast.yml` of the commit measured is not run: the engine runs main's
  file, so a change to its own steps is confirmed by the first requests after it
  merges.
- `resolution`, `too_long` and `cores` of the declaration are the provisional values
  the other declarations carry, until a run on the NUC sets them.

## Runs

None yet.
