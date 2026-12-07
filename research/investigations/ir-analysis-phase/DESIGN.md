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

## Downstream programs: comparison and criterion, fixed before timing each program

**Comparison.** The measurement `firn-check-time` (`measure/firn-check-time`),
declared in `wf-agents.toml` and run by `measure.yml` on the engine-only NUC.
It has three sides, and each builds the gate-profile compiler of its own
commit:

- `base`: the commit the change began from, the branch's merge base with main;
- `twin`: a second checkout of `base`, whose ratio to `base` is the run's noise;
- `candidate`: the branch head.

The engine runs a measurement in slices of rounds until each piece is told
apart from `base` or found within its resolution, 0.02 on `wall`, or until
the measurement's hour is used. Each program is its own request, so each has
the whole hour.

**Workloads.** Each check runs pinned to one core, and every analysis in it
is made afresh.

- `check`: the candidate's apps/firn,
  `--check --graph apps/firn/modules.wfg --entry firn`, with no cache.
- `halo`: Halo-wf `555dac4f918ae1234ca0e6e3b17e175123933683`, the commit the
  pilot below found and `compiler-compare` pins, checked by
  `--graph tests/halo-e2e/modules.wfg --check-modules` with a new empty cache
  directory.
- `snowghost`: Snowghost-wf `7b48e44e64ef2a35a86693e5b1c3e2edeb420ef9`, the
  tip of its `main` on 2026-12-06, checked by
  `--graph renderer/modules.wfg --check-modules` with a new empty cache
  directory. It changes only four CI files from `042308c55fe6…`, whose source
  the base compiler rejected in the pilot below.

The empty cache makes each analysis once: an entry reuses the receipts its
modules' verdicts recorded moments before, as a cold build of the downstream
does. With no cache each entry analyzes its modules' bodies again, which
about doubled the checks of Snowghost's two largest entries
([compile-speed](../compile-speed/DESIGN.md), "Baseline").

**Verdicts.** Every check of a program, on every side and in every round,
must give the exit status and standard output that the base's compiler gave
in its trial check in the prepare phase. For Firn that output must also be
`firn: accepted`. A check that gives anything else fails the measurement,
and no ratio is read from it. A validator stop is an internal error, so a
measurement that completes is also the validator's pass on every function
the candidate's checks analyze.

**Change after the owner's answer, before any timed run of Halo-wf or
Snowghost-wf.** The criterion of
`e91c525f2` required each downstream program at a commit the base compiler
accepts. Snowghost-wf has none among the 12 latest commits of its `main`
(pilot below). The owner chose option 1 of `snowghost-has-no-accepted-commit`:
check Snowghost-wf's newest commit, and require that the candidate give the
base compiler's verdict, the same OP-5 rejection, in place of acceptance.
This record and `measure/firn-check-time` changed together in commit
`3a7bf26af` (20:44:41Z on 2026-12-06). That was before any timed run of
Halo-wf or Snowghost-wf. It was not before every timed run of Firn: run
47698709451 on `321f3f00c` timed Firn from 20:40:51Z. That run's criterion
for Firn, committed in `321f3f00c`, is the rule below, unchanged. A rejected
module may leave the entries that depend on
it with less to analyze, so the Snowghost check may do less work than an
accepted check would.

**Criterion.** This is the one place it is stated. For each piece `check`,
`halo` and `snowghost`, let `r(v)` be the ratio of side `v` to `base` that
the engine reports, metric `wall`.

1. If the engine leaves the piece unsettled, or `|r(twin) − 1| > 0.02`, the
   run is inconclusive and is repeated. It does not count as a pass. If a
   program's check cannot be timed within the measurement's hour, the owner
   gets its time.
2. Otherwise, if `r(candidate) > 1.02`, the cost goes to the owner, with two
   more pieces of evidence: the same measurement on a `bare` commit, the
   candidate with the validator call removed, which splits building the form
   from validating it; and a profile of the candidate's check.
3. Otherwise the program passes.

The time of the produced code is measured by `compute-regression`, which the
project asks of every change to `compiler` before its merge. It is not part
of this record's criterion.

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

### The measured comparison

The three requests ran `firn-check-time` on candidate
`3a7bf26afa65e2e1159f9c46aaa58897002c70e5` against base
`b41404ac1dc88ff4210b5fca2cec945e77e6901c` on 2026-12-06, on the NUC, one
core (`MEASURE_CORE` 2). The criterion above was committed in the same
commit as the measurement it uses, before these runs. Main's later merges
into the branch changed nothing under `compiler`, `lib`, `tests`, `measure`,
`ci` or `.github`, so the merged revision's compilers are the ones
measured.

Medians of the rounds' wall seconds, and the engine's interval at 95 in a
hundred of the median ratio, as parts in a hundred off 1:

| Piece | Run | Rounds | base | twin | candidate | r(twin) | r(candidate) | candidate's interval | Engine |
|---|---|---:|---:|---:|---:|---:|---:|---|---|
| `check` (Firn) | 47705078503, 47705884814 | 12 | 12.571 s | 12.559 s | 12.629 s | 0.9990 | 1.0046 | +0.23 to +0.68 | higher |
| `halo` | 47699577069 | 6 | 88.763 s | 88.796 s | 89.176 s | 1.0004 | 1.0047 | −0.58 to +0.74 | within 0.02 |
| `snowghost` | 47703673487 | 6 | 30.396 s | 30.386 s | 30.607 s | 0.9997 | 1.0069 | −0.05 to +1.42 | within 0.02 |

Each twin's interval holds 1. An earlier request on the candidate
`321f3f00c`, whose compiler sources are the same, read Firn's `check` at
12.624 s over 12.570 s, interval +0.05 to +0.73.

By the criterion, all three programs pass: every piece settled, every
`|r(twin) − 1|` is at most 0.001, and every `r(candidate)` is at most
1.0069. Firn's check is told apart from the base, at about half a percent
more.

All three measurements completed, so every check, on every side and in
every round, gave the verdict the base's compiler gave. The candidate's
validator therefore passed on every function those checks analyzed afresh:
Firn's entry and all of Halo-wf `555dac4f…`'s modules and entries. For
Snowghost-wf `7b48e44e…`, it passed on everything the check analyzed. The
measurement does not print a verdict it accepts, so this record does not
show which rejection the two compilers shared.

### That the comparison refuses a candidate whose validator stops

The verdict comparison is new machinery, so it must be seen to fail.
Throwaway commit `ef97239c309908175e49210b6d64614911bfbeb3` is the measured
candidate with the fault of `4e21bb996` again: the builder drops the origin
of every defined constant. It was never on the branch. Its request named
`halo=555dac4f918ae1234ca0e6e3b17e175123933683`. Run 47703042218 failed in
the candidate's prepare phase, but not at the comparison. Right after
building the candidate's compiler, the script could not write
`compiler-tree` into its own scratch directory: "No such file or
directory".

The base and twin had prepared in the same run, and the NUC's measure jobs
before and after ran at other times: 47699577069 ended at 21:18:11Z,
47703042218 ran from 21:18:24Z to 21:23:15Z, and 47703633620 started at
21:23:50Z. So no other measure job removed the directory. What did is not
known. The demonstration is repeated below.

The repeated request, run 47706644791, failed where it should. Base and
twin each prepared Halo-wf, and their verdict was `exit 0` followed by 22
lines, `pkg::test: accepted` to `switch_roots: accepted`: every module and
entry was accepted. The candidate's check exited 1 with no standard output,
after `whitefootc: compiler failure in Semantics: AnalysisForm` and
`AnalysisForm { function: 458, violation: IrViolation { invariant: Origins,
block: Some(0), value: None } }`. The script refused it with "does not give
the verdict the base's compiler gave", showing where the two outputs part.
No round was timed.

### The head after the testing fixes

Commits `202046c38` and `253ae8096` changed the builder: a counted loop's
`continue` now meets the body's fallthrough at the binder's update, and a
write, release or array access through a reference variable reaches the roots
of the path it holds at that point. The three requests ran `firn-check-time`
again on candidate `253ae8096546a4a06703d0cc968f3f5fdc497879` against base
`1834f51b7a2dbf9f990374360dc32e709d7e5b10` (main on 2026-12-06), on the NUC,
at the same commits of Halo-wf and Snowghost-wf as above.

| Piece | Run | Rounds | base | twin | candidate | r(twin) | r(candidate) | candidate's interval | Engine |
|---|---|---:|---:|---:|---:|---:|---:|---|---|
| `check` (Firn) | 47720298096 | 6 | 12.414 s | 12.403 s | 12.717 s | 0.9991 | 1.0244 | +2.13 to +2.74 | higher |
| `halo` | 47717133117 | 6 | 90.003 s | 90.068 s | 90.017 s | 1.0007 | 1.0002 | −0.19 to +0.27 | within 0.02 |
| `snowghost` | 47715731446 | 6 | 30.517 s | 30.516 s | 30.357 s | 1.0000 | 0.9948 | −0.83 to +0.78 | within 0.02 |

Every piece settled and every twin's interval holds 1. Halo-wf and
Snowghost-wf pass. Firn's `r(candidate)` is above 1.02, so by rule 2 of the
criterion its cost goes to the owner, with the `bare` split and a profile.
All three measurements completed, so the validator passed on every function
their checks analyzed afresh.

### Splitting Firn's cost on the head, fixed before its runs

Firn's excess on `3a7bf26af` was 0.46 in a hundred; on `253ae8096` it is 2.44.
Two things changed between them: the builder (the testing fixes) and the
base (main's merges, which both sides carry). The question is which part of
the excess is the work of building the form, which part validating it, and
whether the testing fixes added it.

**Comparison.** `firn-check-time` with no request text (Firn's `check`)
against the same base, with the resolution on `wall` set to 0.005 so that the
intervals can be compared. Each variant is a throwaway commit, never on the
branch, that is the head with one change:

- `bare`: the form is built and dropped, not validated (rule 2's split).
- `off`: no form is built or validated: `check_form` returns at once, and the
  builder and validator are left out of the binary as unreachable code.
- `unfixed`: the builder as it was before the testing fixes, the
  `analysis_form` sources of `116d67a45`.

**Reading,** with each variant's 95-in-a-hundred interval of `r` set beside
the candidate's of run 47720298096 (+2.13 to +2.74); the twin rule 1 of the
criterion holds for each run:

1. If `off`'s interval lies wholly below +1.0, the form's work accounts for
   more than half of the excess. If it overlaps the candidate's, the excess is
   not the form's work but the rest of the binary, its other changed code or
   its code placement, and a profile of the builder cannot find it.
2. Building against validating: `bare`'s interval, read between `off`'s and
   the candidate's.
3. If `unfixed`'s interval lies wholly below the candidate's, the testing
   fixes added the difference, and their code is where to look first.

### The split and the profile

The three variants were built on `da65c2cdd`, the head with this record's
reading committed, and measured on 2026-12-06 against the same base:

| Variant | Commit | Runs | Rounds | base | twin | variant | r(twin), interval | r(variant), interval | Engine |
|---|---|---|---:|---:|---:|---:|---|---|---|
| `bare` | `3ffd0ede5` | 47721514601, 47723622466 | 12 | 12.412 s | 12.430 s | 12.516 s | 1.0014, +0.01 to +0.41 | 1.0084, +0.56 to +1.15 | no conclusion |
| `off` | `0535db990` | 47722220403, 47724170323 | 12 | 12.442 s | 12.421 s | 12.262 s | 0.9983, −0.39 to −0.11 | 0.9855, −1.70 to −1.32 | no conclusion |
| `unfixed` | `c36a27fd9` | 47722926472 | 6 | 12.399 s | 12.417 s | 12.701 s | 1.0015, −0.27 to +0.33 | 1.0244, +2.24 to +2.68 | higher |

At the resolution of 0.005 the twins of `bare` and `off` read 0.14 and 0.17
in a hundred off their base and their intervals held no 1, so the engine
drew no conclusion for those two. By rule 1 of the criterion they are not
settled results; their medians are readings.

The reading as fixed above:

1. `off`'s interval lies wholly below +1.0, so rule 1 of the reading is met in
   its letter. But `off` does exactly the base's work: its compiler builds no
   form, and it reads 1.45 in a hundred faster than the base. Its binary
   differs from the base's by more than 1 in a hundred with no difference in
   the work done, so this comparison cannot tell the form's work from the
   rest of the binary. Code placement is the likely cause; this is a guess,
   not measured.
2. `bare` reads 1.6 in a hundred below the candidate, four times the
   validator's own time measured below (0.28 in a hundred). The same binary
   effect is in this gap.
3. `unfixed`'s interval overlaps the candidate's: the testing fixes did not
   add the difference.

**Profile.** The NUC has no `perf`. Throwaway commit `10f58b002` is
`da65c2cdd` with each form's building, its removal of parameters of one
definition and each validator stage timed in the process, per function, into
a file named by an environment variable. Its measurement script, in the
candidate's untimed prepare phase, ran one more check of Firn's entry with
that file set, pinned to the measuring core, and wrote the totals as notices,
which job 146321999595 of run 47725271847 keeps as annotations. The timed
rounds of the same run read `r(candidate)` 1.0242, interval +1.51 to +2.66,
twin 1.0000, so the instrument left the comparison as it was.

| What | Seconds | Share of 12.42 s |
|---|---:|---:|
| Building 1381 forms (19,457 blocks, 98,338 values, 94,058 instructions) | 0.1044 | 0.84 |
| of which removing parameters of one definition | 0.0085 | 0.07 |
| Validating them | 0.0345 | 0.28 |
| of which: phase 0.0045, origins 0.0006, definitions 0.0034, immediate dominators 0.0044, dominance 0.0057, contents 0.0094, new contents 0.0048, trivial parameters 0.0017 | | |
| Building and validating | 0.1389 | 1.12 |

Time follows size with no outlier. The 15 most costly functions hold 0.116
of the building time and 0.091 of the validating time; the largest,
Firn's `execute` (749 blocks, 2,860 instructions), builds in 2.7 ms and
validates in 0.67 ms, about 1 µs per instruction. The 1141 functions under
100 instructions take 0.051 s to build and 0.019 s to validate.

So the form's own work is 1.1 in a hundred of Firn's check, and
validating it 0.28. The measured `r(candidate)` of 1.024 is above the 2 in a
hundred of rule 2 of the criterion. The part above 1.1 comes from how the
binaries differ besides that work, which `off` shows can move this check by
1.45 in a hundred with no difference in work. By rule 2 the cost goes to the
owner with these numbers.

### The owner's answer

The owner accepted the cost as it stands (option 1 of `firn-check-cost`,
2026-12-06), on these three points:

- building the analysis form is 1.1 in a hundred of Firn's check, and
  validating it 0.28 of that;
- the rest of the measured 2.4 comes from how the two compiler binaries
  differ besides that work;
- this run above the 2 in a hundred of rule 2 is let through by the owner.

So all three programs are settled under the criterion: Halo-wf and
Snowghost-wf by rule 3, Firn by the owner's answer under rule 2.
