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

## Cost: comparison and criterion, fixed before any timed run

**Comparison.** The run uses `.github/firn-check-time.py` on the dedicated
i9-14900K runner, from the temporary workflow `tmp-ir-analysis-cost.yml`.
The helper's roles here are:

- `base`: the compiler of the branch's merge base with main;
- `rule`: the compiler of the branch head (the candidate);
- `twin`: a byte copy of `base`, the run's noise control.

All three are built with the gate profile, and each check is pinned to one
core by `taskset`. After one sample and one warmup of each variant, the
helper runs seven measured rounds, rotating the order of the variants in each
round. Every timed check must print the base compiler's complete verdict.

**Workloads.** Three programs, each checked without a cache, so that every
analysis runs fresh:

- apps/firn at the branch head: `--check --graph apps/firn/modules.wfg
  --entry firn`, the helper's default;
- Halo-wf: `--graph tests/halo-e2e/modules.wfg --check-modules`;
- Snowghost-wf: `--graph renderer/modules.wfg --check-modules`.

`--check-modules` checks every module and entry of the program, so every
function of these programs passes through the candidate's builder and
validator. The Halo-wf and Snowghost-wf commits are the newest of the 12
latest first-parent commits of each repository's `main` that the base
compiler accepts, found by the helper's pilot before any timed check. If a
repository has no such commit, the run stops, and the owner is asked.

**Criterion.** This is the one place it is stated. For each program, let
`m(v)` be the median of variant `v` over the seven measured rounds.

1. If `|m(twin) / m(base) − 1| > 0.02` for any program, the run is
   inconclusive and is repeated. It does not count as a pass.
2. Otherwise, if `m(rule) / m(base) > 1.02` for a program, the cost goes to
   the owner, with two more pieces of evidence: a second run that adds the
   `bare` role, and a `perf` profile of the candidate's check. The `bare`
   role is the candidate with the validator call removed, built with the
   same flags. The `bare` run splits building the form from validating it.
3. Otherwise the program passes.

A rejection of the base compiler's verdict by the candidate, a timeout or a
missing round makes the acquisition invalid, and no ratio is read from it.

## Results

Run 47581721633 (2026-12-05, candidate `2f911380c`) stopped in the pilot,
before any timed check. The figures below were read from the run's
`programs` and `acquisition-status.txt` notices on its public run page. The
commit ids are truncated as the page shows them.

- Halo-wf: the base compiler rejected the three newest commits of `main` and
  accepted `555dac4f918a…`.
- Snowghost-wf: the base compiler rejected all 12 newest commits of `main`
  (tip `042308c55fe6…`), with `OP-5` at
  `renderer/text/line_break/lookup.wf:26:6`. The criterion above asks for an
  accepted commit, so the run is not conclusive, and the owner is asked how
  to go on.
