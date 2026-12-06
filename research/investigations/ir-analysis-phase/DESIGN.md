# The IR's analysis phase: validation and checking cost

## Question

Item #468 (C1a of #451) builds the IR's analysis phase from each checked
function before its fresh proof analysis, and checks it with the validator
`compiler/src/ir/validate.rs` in every build with debug assertions. The gate
profile is also the released compiler, so every check of a downstream program
pays for building and validating the form. This record asks two questions:

1. Does the validator pass on every function the conformance cases,
   `tests/programs` and the three downstream programs (apps/firn, Halo-wf,
   Snowghost-wf) analyze?
2. How much time do building and validating the form add to a downstream
   program's check?

## Validation on the corpus, and that the validator can fail there

The validator runs inside every fresh analysis of the gate-profile compiler,
and a validator stop is an internal error (`AnalysisForm`), never a verdict.
So every conformance case and every `tests/programs` test that reaches its
expected result is a function-by-function pass of the validator.

That pass is evidence only if a fault in the form makes those tests fail.
Throwaway commit `4e21bb996b415f839bfeba36f8e699d65555f4d2` (never on the
branch) builds the form without the origin of each defined constant. The
fast workflow run 47580542373 (2026-12-05) ran three conformance cases on it:
`type11-pos-formal-written-length-publication`,
`ent3-neg-affine-requirement-disjunct` and `own1-pos-consume-once`. All three
stopped with `AnalysisForm { …, violation: IrViolation { invariant: Origins,
block: Some(0), value: None } }` in place of their declared accept, reject
and run results.

## Downstream programs: comparison and criterion, fixed before any timed run

**Comparison.** The measurements declared in `wf-agents.toml` and run by
`measure.yml` on the engine-only NUC. Each has three sides, each building the
gate-profile compiler of its own commit:

- `base`: the commit the change began from, the branch's merge base with main;
- `twin`: a second checkout of `base`, whose ratio to `base` is the run's noise;
- `candidate`: the branch head.

The engine runs a measurement in slices of rounds until each piece is told
apart from `base` or found within its resolution. A side whose compiler stops
on an internal error, such as a validator stop, fails the measurement in its
prepare phase, and no ratio is read from it.

**Workloads.** Each check is uncached, so every analysis runs fresh.

- apps/firn, by `firn-check-time` (`measure/firn-check-time`): one check
  `--check --graph apps/firn/modules.wfg --entry firn` of the candidate's
  source, pinned to one core, whose whole output must be `firn: accepted`.
  Its piece `check` is the cost this record judges, at the declared
  resolution of 0.02 on `wall`.
- Halo-wf, by `compiler-compare` (`measure/compiler-compare`): its prepare
  phase builds Halo-wf `555dac4f918ae1234ca0e6e3b17e175123933683` with
  `--entry bench --full-lto` by each side's compiler. That build is
  uncached, so the candidate's validator runs on every function the `bench`
  entry reaches. The pieces time the produced code, which this change does
  not alter. They are no part of the criterion, so the request sets their
  resolution to 0.25 and `sizes=1000`, which bounds the run's length.
- Snowghost-wf: no declared measurement reaches it, and none of the 12
  latest first-parent commits of its `main` is accepted by today's compiler
  (below). How to go on is the owner's question
  `snowghost-has-no-accepted-commit`.

The produced code's time is `compute-regression`'s, which the project asks of
every change to `compiler` before its merge. It is no part of this record's
criterion.

**Criterion.** This is the one place it is stated. Let `r(v)` be the ratio of
side `v` to `base` that the engine reports for `firn-check-time`'s piece
`check`, metric `wall`.

1. If the engine leaves the piece unsettled, or `|r(twin) − 1| > 0.02`, the
   run is inconclusive and is repeated. It does not count as a pass.
2. Otherwise, if `r(candidate) > 1.02`, the cost goes to the owner, with two
   more pieces of evidence: the same measurement on a `bare` commit, the
   candidate with the validator call removed, which splits building the form
   from validating it; and a profile of the candidate's check.
3. Otherwise Firn passes.

The prepare phases decide the validation question for apps/firn and Halo-wf:
the candidate's compiler accepting Firn and building Halo-wf is the
validator's pass on the functions those checks analyze.

## Results

### The pilot of the first comparison

The first comparison ran a helper of the 14900K runner from a temporary
workflow. Main then replaced that helper and the timing workflows with the
declared measurements above, and the temporary workflow was taken back, so
none of its checks was timed. Its run 47581721633 (2026-12-05, candidate
`2f911380c`) stopped in its pilot, which looked for the newest of the 12
latest first-parent commits of each repository's `main` that the base
compiler accepts. The figures below were read from the run's `programs` and
`acquisition-status.txt` notices on its public run page. The commit ids are
truncated as the page shows them.

- Halo-wf: the base compiler rejected the three newest commits of `main` and
  accepted `555dac4f918a…`, the commit `compiler-compare` pins.
- Snowghost-wf: the base compiler rejected all 12 newest commits of `main`
  (tip `042308c55fe6…`), with `OP-5` at
  `renderer/text/line_break/lookup.wf:26:6`.
