# Headroom in the hosted Lean check

## Where the current limits bind (2026-12-16)

The reference tree is `92f4c7f6d`. Its [driver](../../../.github/proof-check.sh)
limits each stage to physical memory less 2 GiB with no swap. Headroom here
means space **inside** that limit. The [memory study](proof-memory.md)
already tested the reserve and swap. Leave them in place. The
[build study](proof-build-cache.md) already compared classifiers and
distinguished an edit that relinks the shared library from a theorem edit.
The [budget table](../../../.github/time-budgets.txt) charges a wide
restore to the cold row. Its time estimate is a ratio for classification,
not a prediction calibrated in seconds on the receiving CPU.

| Build | CPU | Predicted modules | Wall / budget (s) | Peak / cap (MiB) | Build exit |
| --- | --- | ---: | ---: | ---: | ---: |
| [Cold probe, 1777c2b27](https://github.com/Ming-Research/Whitefoot/actions/runs/49531800804/job/152497766635) | EPYC 9V45 | from scratch | 400 / 270 | 11,392 / see memory study | 0 |
| [Wide, 38e0427cc](https://github.com/Ming-Research/Whitefoot/actions/runs/49684094213/job/153040798632) | Xeon 6975P-C | 399/474 | 446.15 / 290 | 11,672 / 13,653 | 0 |
| [Wide, 92f4c7f6d](https://github.com/Ming-Research/Whitefoot/actions/runs/49751812965/job/153264806003) | Xeon 6975P-C | 472/556 | 544.60 / 290 | 12,706 / 13,653 | 0 |
| [Narrow, f65cfac14](https://github.com/Ming-Research/Whitefoot/actions/runs/49708588448/job/153123225639) | EPYC 7763 | 128/512 | 332.85 / 125 | 3,126 / 13,935 | 0 |

The cold interval is the sampler's 2 to 402 s. Its script replaced the
driver, so 270 s is the table entry at that commit, with no budget verdict.
The wide run on main left 947 MiB. All six commands passed and the final
budget verdict failed. In the narrow run the theorem command exited 1
on the missing `Kernel.moduleReportSources`. That commit added the table
requirement on top of `24767b6f2`. The two overrunning commands exited 0.

### How far could scheduling alone go?

Take the four processors in each estimate and hold the measured CPU work
fixed. Even perfect use of those processors would need the following time.
This bound concerns those runs only.

| Run | user + sys (s) | CPU seconds / 4 | Wall less that bound (s) | CPU work that must go to fit |
| --- | ---: | ---: | ---: | ---: |
| 49751812965 | 1,900.75 + 100.71 | 500.37 | 44.24 | 42.0% |
| 49708588448 | 1,093.32 + 59.44 | 288.19 | 44.66 | 56.6% |

These are lower bounds on the savings needed at unchanged throughput,
before leaving any margin. In particular, just routing the narrow edit to
the 235 s cold row of the 7763 would still miss.

Sum the rounded durations in Lake's `Built NAME (TIME)` lines, converting
ms to seconds. Count a name without a colon as a module and all other
targets separately. These are overlapping job intervals, **not** CPU
seconds or time removable from the stage.

| Run | Module jobs | Modules (s) | Of which Fixtures including its root (s) | Other targets (s) |
| --- | ---: | ---: | ---: | ---: |
| 49751812965 | 473 | 1,989.34 | 723.1 | 32.54 |
| 49708588448 | 141 | 1,143.06 | 1,040.0 | 17.01 |

In the narrow job, the driver's 186.339 / 609.780 s is already above
125 s in absolute terms and below a third in relative terms. Reconstruct
the 13 changed Lean files against `9c7816a1a` and follow reverse imports.
This gives 128 modules, all built. The other 13, including `Syntax` and
`Fixtures.IntVectors`, total 61.3 job seconds. The log has a new
`Whitefoot:shared` before them, consistent with the earlier relink study.
The historical cache timestamps and per-module CPU costs are unknown.
Even removing all 61.3 seconds from wall time would leave the build
over budget. The expensive ownership checks are already in the predicted
set. In particular `Fixtures.Lowering` imports the entire model, as do
`Fixtures.Provisional` and `Fixtures.IntervalTheory` on another path to
`Fixtures.OwnershipStrands`. Narrowing just one of those edges cannot
isolate the atomic walk.

### Which walk?

* [The first case's safety and progress](../places-and-progress/FIRST-CASE.md#the-walk-of-every-interleaving)
  shared one kernel reduction in the reference `Whitefoot.FirstCaseWalk`.
  It carried a phase along each path, through at most 40 steps. This is the 11,403 MiB
  process RSS sample in the memory study. RSS and the stage's cgroup
  peak account for shared pages differently. The second large process
  there was `Whitefoot.SyntaxProof.Select` at 8,959 MiB. Each job took
  90 s in 49751812965.
* [Part L4](../spec-redesign/LEAN-L4.md) already splits a **different**
  walk of the hand transcription into 102 subtrees at depth 16, with
  18 steps left and no carried phase. Its seven `OwnershipAtomicRealizesWalk*`
  modules total 217.1 job seconds in 49708588448. Keep their checks.
  (#1942 has since retired these modules: the first case's own walk now
  checks the realization of the code the construct table gives.)
* [The monitored run](../spec-redesign/LEAN-L8.md) has a single chosen
  schedule. In 49708588448 it took 59.55 s of 45 s and peaked at 177 MiB.
  The acceptance case `inv1-pos-break-free-inner-continue-outer` took
  54.662 s of that, ending out of steps. The stage took 40.51 s and
  182 MiB in 49751812965, including 36.443 s for this case. The
  [runner](../../../proof/Runs.lean) already reuses STATE-1 decisions on
  unchanged roots and witnesses. The earlier monitor comparisons do not
  time construction of a row on every visit to its source point.

## First comparisons and rejection criteria

Use one hosted job first. Run the ordinary stages cold on the reference
source with the pinned toolchain, logging memory events and processor work.
Keep the cold products for focused comparisons. Record the actual jobs
and the processor model. An unsuccessful command, missing measurement,
or changed check result cannot establish a saving.

1. Can the kernel evaluate the phase-carrying walk in smaller pieces at
   acceptable cost? Compare the original reduction and the same checks
   partitioned at an intermediate depth on the same built imports, one
   process at a time. Carry the phase into each remaining walk, require
   every earlier node and terminal test, and subtract the prefix from 40.
   Reject a partition if peak memory does not fall by at least a third
   or wall time grows by over 20%. This first test measures reductions.
   A candidate also needs a kernel proof composing them into the unchanged
   theorem and a lower whole-build peak with ordinary parallelism.
2. Does preparing the entry activation's construct rows once per program
   buy time with every monitor enabled? Compare full case stages on the
   same host with and without this change. Preserve the exact source
   point and activation, evaluate each row against the current store,
   and use the original constructor for every miss. Reject on any change
   to case outcomes, checks, diagnostics or monitor totals, a stage
   saving below 10%, or more than 64 MiB extra peak. The 10% threshold
   screens a first pair. Report the gap to 45 s separately.
3. For a successful build candidate compare cold and restored stages on
   the same source edits, seeding each variant from its corresponding
   unchanged build. Keep build configuration and cache provenance visible.
   Check a proof edit and a compiled edit separately where a relink could
   mask an import improvement. A smaller predicted set alone earns no
   credit. Compare actual built names, time and peak against the control.
   Reject a change that just moves the same work to another stage.

The initial screening targets at least 2 GiB free inside each cgroup
with no limit hits and at least 10% of the applicable time budget free.
These targets are proposed for this study. They change no CI verdict.
Only a representative full stage can demonstrate them. Report any
remaining shortfall by CPU and label for the owner's budget decision.

## First hosted sample (2026-12-16)

[Job 153328113863](https://github.com/Ming-Research/Whitefoot/actions/runs/49770608718/job/153328113863)
at `e8c65fff9` ran the temporary workflow of that commit on a four-processor
Xeon 6975P-C with Lean 4.35.0 and a 13,653 MiB cap. Its proof tree was
`5baae69db`, the reference tree's. The job failed at the comparison
described below. The cold check and separate kernel probe succeeded.

| Cold command | Exit | Wall (s) | Peak (MiB) |
| --- | ---: | ---: | ---: |
| Coverage | 0 | 2.96 | 220 |
| Build | 0 | 664.59 | 12,428 |
| Theorems | 0 | 2.07 | 284 |
| Conformance | 0 | 3.75 | 139 |
| Runs | 0 | 39.48 | 180 |
| Syntax | 0 | 3.28 | 163 |

The build left 1,225 MiB and exceeded 290 s. It recorded zero
`memory.events` max, oom and oom_kill, 333,091 µs of full memory
pressure and zero throttled CPU time. Its user and system times total
2,475.34 s, or 618.835 s divided by four. Fitting 290 s on that CPU
requires removing at least 53.1% of the work at the same throughput.
The 469 C object jobs total 333.26 job seconds, dynamic libraries 28.62,
the shared library and executables 5.25, the 422 draft modules 1,297.09,
the 103 fixture modules 722.10 and the 23 active-model modules 90.79.
The largest module jobs were `Select` (89 s), `FirstCaseWalk` (86 s) and
`OverlapCaseProof.Judged` (61 s). Neither those three nor native
compilation alone account for the excess CPU work.

**Walk.** The two isolated commands exited 0. Both imported the same
compiled module with the tests and used serial elaboration. At depth 13,
carry each pair of phase and machine forward, an unmet prefix test as a
failure, and an early success as no further obligation. Check the list
by index modulo four in four separate kernel proofs with 27 steps left.
Peak fell from 10,743 to 3,747 MiB (65.1%) and elapsed time grew from
56.48 to 60.00 s (6.2%). Maximum RSS fell from 12,386,672 to 5,136,228 KiB.
The isolated reduction meets the screening criteria. The measurement
does not include a composition lemma or concurrent tasks.

**Cases.** Both instrumented build commands and both case commands exited
0. Reconstructing the rows took 39.49 s with a 175 MiB peak, preparing
them took 22.50 s with a 176 MiB peak. The long case took 35.629 and
18.620 s. Both logged 10,000,001 arrivals for it, 9,999,992 reused decisions
and 3,333,333 invariant evaluations. The comparison itself exited 1.
The original's line for `inv1-pos-sequential-guarded-steps` contains the
30 s progress text of `run-check.pl` after the case name. Its remaining
fields follow on the next line and match the candidate. Filtering lines
by their prefix lost those fields. Repeat the comparison with a separate
output file before relying on the saving.

## Second comparisons and rejection criteria

* Compare the complete per-case reports in files separate from progress
  output. Include the exit, stop, evaluated relations, instances, arrival
  counts, root and fact counts and monitor failures. Require every case,
  a successful comparison and the earlier time and peak criteria. Check
  that one missing record fails comparison.
* Test what a narrower import can save before choosing how to maintain
  it. On the same machine append a theorem to a late module of the type
  proof, then a compiled definition there. Repeat that sequence with the
  non-type fixtures importing a model view without the direct imports of
  type proofs. Preserve the root that checks the entire library, all
  fixtures, and the same native build settings. The temporary view bounds
  what removing those edges might save. Reject it as a solution for
  either edit if it does not remove the unrelated ownership walk from
  the actual rebuild and save at least 10% for that edit. A proof-only
  gain does not justify claiming a saving on a relink.
* Check the integrated memory effect with the original theorem proved
  from the four groups. Use the full cold build and an edit in the
  widely imported module view. Compare each against the same source and
  same CPU class where available. A cross-host comparison can establish
  the remaining margins on those runs, not a causal speed ratio. Retain
  the earlier screening targets and report costs above the existing
  budgets. Check the unchanged statement, ordinary parallel build,
  coverage, axioms, theorem table and cases.

## What the restored builds and the complete proof showed (2026-12-16)

[Run 49774870377](https://github.com/Ming-Research/Whitefoot/actions/runs/49774870377)
used the temporary workflow at `7c8791833` on the same proof tree as the
first sample. The engine cancelled the workflow at 25 minutes. The memory
job passed. In the restore job the case comparison and all four build
commands below completed before cancellation during a final confirmation.
There is no six-stage pass for the temporary import list in this run.

### Row preparation

The [restore job](https://github.com/Ming-Research/Whitefoot/actions/runs/49774870377/job/153342723265)
on EPYC 7763 restored the exact main key ending in `4c072f9d`, with no
module to rebuild. Each changed runner built in 12.20 s. Both builds and
both runs exited 0. The case stage went from 65.09 to 35.49 s (45.5% saved,
9.51 s spare), the long case from 59.648 to 30.109 s, and peak from 177 to
186 MiB. The files of 91 records matched byte for byte and deleting the last
record made the comparison exit 1. The long case kept all ten million
steps and 3,333,333 invariant evaluations. Both runs kept all 10,000,493
arrivals including 9,999,992 repeated decisions, and reported no problems
on either schedule of the first concurrent case.

This meets the screening criteria. The experiment prepares only the pure
row of the initial activation at each source point of an outgoing symbolic
edge. The point includes the caller. The table is private to the case.
A different activation or missing key still constructs its row normally.
The controller, store, choice of step and monitors still run on every
visit. A table of machine outcomes would require a different key and
would give no such evidence.

### Imports and shared code

In the same job append an identity theorem to `Whitefoot.TypeProof.ModuleVerdicts`,
build, then append a function adding one and build again. For the second
sequence reset that module and rebuild a seed with 18 fixture imports of
`Whitefoot` redirected to `Fixtures.ModelImports`. That temporary file
imports the same modules as the root except for its direct
`Whitefoot.TypeProof.*` imports. Count actual Lean modules from the
colon-free `Built` lines and include the fixture root in the fixture count.

| Imports, edit | Predicted / actual | Fixtures | Shared link | Estimate / full (s) | Wall / budget (s) | Peak (MiB) |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| Original, theorem | 88 / 88 | 83 | no | 168.075 / 568.183 | 293.95 / 125 | 2,704 |
| Original, function | 88 / 109 | 103 | yes | 265.908 / 666.015 | 331.76 / 235 | 3,087 |
| Reduced, theorem | 11 / 11 | 6 | no | 19.543 / 682.203 | 20.81 / 125 | 880 |
| Reduced, function | 11 / 110 | 104 | yes | 17.670 / 680.958 | 330.99 / 125 | 3,084 |

The theorem change cost 92.9% less with the narrower imports and rebuilt
none of the seven atomic walk modules. The compiled edit still rebuilt
all seven, saving only 0.23%. Each build recorded zero max and OOM events
under a 13,935 MiB limit. Reject import narrowing alone for compiled edits.

Two effects are distinct. First, the original graph had the same 88
predicted jobs twice. The first estimate used timings from the restored
directory. The second used timings refreshed by the first rebuild, so the
same predicted set went from narrow to wide without a change of host.
The [estimator](../../../.github/proof-check.sh) reads previous setup and
trace timestamps. Its narrow label does not bound wall time. Second, the
classifier sees source imports, whereas the compiled edit replaced
`Whitefoot:shared`, adding work outside that graph. The link itself took
0.246 and 0.242 s. Charging more time for linking alone misses the cost
of rechecking its consumers. A wider label would still miss 235 s.

### Phase-carrying walk under ordinary parallelism

The [memory job](https://github.com/Ming-Research/Whitefoot/actions/runs/49774870377/job/153342723905)
on EPYC 9V74 proved the same `firstCase_walk` statement. Induction on depth
recombines the prefix with its remaining walks. Induction on the indexed
list gives all remaining obligations from the four residues. The kernel
checked each, with asynchronous elaboration off in that file alone.
The builds retained the other files' parallelism.

| Build | Actual Lean jobs | Wall / budget (s) | CPU seconds / 4 | Peak / cap (MiB) | Spare (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cold, coverage built first | 554 plus 2 in coverage | 752.16 / 205 | 702.35 | 9,527 / 13,935 | 4,408 |
| Theorem added to `Whitefoot.Modules.View` | 472 | 586.78 / 205 | 539.37 | 10,151 / 13,935 | 3,784 |

All six stages exited 0 in both runs, including the three-axiom and
theorem checks. Neither build reached the limit. The broad restore matched
the predicted 472 modules and rebuilt no objects or libraries. Its work
alone rules out native compilation and scheduling as sufficient remedies.
Both peaks meet the memory target on this sample. The earlier cold control
ran on a different CPU. The paired isolated measurements establish the
reduction's effect, not the size of a whole-build saving. These runs had
the original case runner (46.88 and 46.50 s of 45 s, 177 and 182 MiB).

### Where the longest import chain ran

Use the imports at `92f4c7f6d`. For each built Lean module add its
rounded job time to the largest total of its built direct imports, zero
if none. Take the largest total in the build. The result excludes native
targets, idle time, scheduler edges and work from an earlier stage. It
describes the observed dependency chain, not a saving to expect.

| Sample | Modules | Longest chain (s) | Three large jobs on the chain (s) |
| --- | ---: | ---: | --- |
| Xeon cold control | 554 | 235.01 | Select 89, OwnershipCounterexamples 34, OwnershipTargets 37 |
| EPYC grouped cold | 554 | 261.18 | Select 91, OwnershipCounterexamples 40, OwnershipTargets 46 |
| EPYC grouped wide | 472 | 243.30 | Select 82, OwnershipCounterexamples 39, OwnershipTargets 42 |
| EPYC original theorem edit | 88 | 177.65 | OwnershipCounterexamples 56, OwnershipTesting 25, OwnershipTargets 71 |

The first three run from `Modules.View` through `SyntaxProof.Select`,
`SyntaxProof.Compose` and `FirstCaseProof.Division` to the model root.
The fourth reaches that root from `TypeProof.ModuleVerdicts`. All four
continue through `Fixtures.Lowering`, `OwnershipCases`,
`OwnershipCounterexamples`, `OwnershipTesting`, `OwnershipTargets`
and the fixture root. The original theorem edit spends more than 125 s
on that chain alone. The phase-carrying walk is off these chains.
Reducing its peak solves a different problem from cutting unnecessary
dependencies or reducing total CPU work across hundreds of modules.

## A single library for native modules and fixtures

In the pinned Lake source,
[`Module.fetchImportLibs`](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Module.lean#L125-L149)
loads per-module native code for precompiled imports in the same library
and the whole shared library across that boundary. Turning precompilation
off would give up the [earlier fixture speedup](../spec-redesign/LEAN-L2.md#density).
Can one library keep it while isolating a compiled edit? This also means
building native objects for more fixtures. A duplicate hand-maintained
import list would grow stale. Use the temporary list once more to measure
the possible effect, not as a proposed permanent list.

The reference now includes the [first case's facts closures](../places-and-progress/FIRST-CASE-PROOF.md#results-of-measurement-6)
at `3a83e5c75`. Their earlier fast build left as little as 949 MiB
with both closures. Run the combined candidate with a cold directory to
check the memory target with these added proofs, then the same two late
edits on that seed. Require the full six commands, both fixture and
library inventories, and the same theorem and monitor checks. Reject the
library change if either small edit rebuilds the unrelated ownership
walk, misses the 10% time margin for the narrow row or reaches the
memory target's last 2 GiB. Report the cold time and additional native
jobs. With different machines or sources do not quote a speed ratio
against the earlier job. No budget is changed by the probe.

### Native closure of the library

[Job 153360603969](https://github.com/Ming-Research/Whitefoot/actions/runs/49780035697/job/153360603969)
at `6faf894c0` rejects grouping just the draft model with the fixtures.
Coverage and conformance passed. The build and three other commands
failed loading the new library with an unresolved
`Whitefoot_instDecidableEqTy_decEq___boxed`. The failed build took
906.88 s and 10,403 of 13,934 MiB. Neither number qualifies the candidate.
There were no edit results. In particular, 906.88 s is beyond the
900 s command deadline of the fast check, even though this trial used
the driver's 1,800 s default. Increasing a time budget cannot fix that.

`WhitefootProof/Syntax.lean` derives this equality for `Whitefoot.Ty`.
The draft's type is in `Kernel`. Both `Fixtures.CallFragment` and
`Fixtures.FragmentRelations` import active-model modules. Test one
correction on the same proof tree. Put all three module roots in the
native library, keeping both model roots, the complete fixture glob and
the separate axiom check. This includes the active model's objects in
the shared image. It also ties consumers of the active model to changes
of that image. Count this additional work, including conformance, and
reject a build that cannot load every target. Keep the earlier criteria
and run all six commands after **each** edit. Keep the ordinary fast
deadline as a separate comparison. Capture the case selection and
module counts even on a failed build.

The merge of `79b57a05c` leaves the proof tree and budget cells intact.
It restricts the Linux sample to exit-0 stages and delegates warranted
raises to the architect. Item #1226 reserves increases for the owner.
Do not derive a replacement budget from a failed build or from the
focused commands under temporary labels.

### Three roots on the same proof tree (2026-12-16)

[Job 153374007331](https://github.com/Ming-Research/Whitefoot/actions/runs/49783937562/job/153374007331)
at `d1f86a12f` used Lean 4.35.0 on four EPYC 7763 processors. Its
starting proof tree was `2b8f2d1c6`, the same as at `79b57a05c`.
The temporary workflow applied the combined library, the reduced imports,
the four kernel checks and row preparation in the checkout. It built
from scratch, then appended the theorem and then the compiled definition
to the same module as in the earlier comparison.

| Build | Predicted / built Lean modules | Build wall / budget (s) | Build peak (MiB) | Runs wall / budget (s) | Runs peak (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cold | all / 566 | 1,084.38 / 235 | 9,010 | 35.81 / 45 | 181 |
| Theorem | 11 / 11 | 32.47 / 125 | 938 | 36.42 / 45 | 180 |
| Definition | 11 / 13 | 35.28 / 125 | 1,198 | 36.42 / 45 | 178 |

The counts include coverage. All six commands exited 0 each time,
with zero max, OOM and OOM-kill events and at least 4,925 MiB free
inside 13,935 MiB. The cold build checked 7,316 and 67,434 declarations
of the two models against the standard axioms. The draft count grew by
one at each edit. All three checks reported 233 proved and 224 open,
3,366 syntax judgments with no difference, 47 run and 44 acceptance
cases, 10,000,493 arrivals and 9,999,992 repeated decisions.

The small edits each rebuilt six fixtures and none of the atomic walk.
The compiled edit relinked the shared library and rebuilt `Conformance`
and `Syntax` in addition to the predicted modules. This addresses
the small compiled edit in the sample. It costs native compilation of
fixtures even where only their guards and proofs are needed. The cold
job logged 104 fixture objects totaling 190.16 job seconds, compared
with 19 totaling 36.10 in the earlier grouped cold build on a different
CPU and source. The totals describe the work in each build. They do
not measure the added time of the library change.

The cold build used 3,791.88 user and 247.03 system seconds. Divided by
four this is 1,009.73 s, already beyond the fast command's 900 s.
Even with perfect scheduling at this throughput, leaving 10% of that
deadline would take at least 19.8% less CPU work. The workflow passed
using the longer trial deadline. This is **not** a passing fast check.
The [fast job](../../../.github/workflows/fast.yml) has 20 minutes
including setup and the other stages, and the [engine](../../../wf-agents.toml)
allows 25 minutes for the workflow. The [formal job](../../../.github/workflows/proof.yml)
has 30 minutes. A budget comparison at the end cannot extend any of
these deadlines. Keep the cold result separate from runs eligible to
recompute main's budgets.

### A restore on the next main revision

[Main job 153386511254](https://github.com/Ming-Research/Whitefoot/actions/runs/49787576633/job/153386511254)
at `68b460a62` used the existing libraries on Xeon 6975P-C. It
predicted 126 of 567 modules after six source changes. Three times
211.774 s is 635.322 s, just above the full estimate of 635.168 s.
The result was wide by time. Lake logged 145 module builds, the
shared link and all seven atomic walk modules. The build took 235.76
of 290 s and 3,202 of 13,653 MiB. It would have missed the narrow
100 s budget. Runs took 39.93 of 45 s and 177 MiB, with 35.969 s
for the long case. All six commands exited 0. This is a real use of
the time estimate on a change below a third by count, even though
neither classification guarantees a time bound.

## Does a long fast job mean the build was stopped?

Take the 250 newest distinct proof jobs by run number with recorded
durations and pass or fail results through 49787782565 in the engine's
Whitefoot work records on December 16. Join `timed` to `timed_jobs` by
work and position, deriving the project from the work's item. This
includes 241 jobs named `proof` in fast.yml and nine named `Lean model
and proofs` in proof.yml. Of the former, 33 ran for at least 900 s
and 19 of those failed. The formal job over 900 s passed. These are job
lengths, including setup and execution of other commands.

Read the command exits in the ten newest such long jobs' four failures.

| Fast run | Build (s) | Exit | What the log records |
| --- | ---: | ---: | --- |
| [49785952191](https://github.com/Ming-Research/Whitefoot/actions/runs/49785952191/job/153380937764) | 798.24 | 1 | Errors in `Fixtures.SecondCase` |
| [49785406650](https://github.com/Ming-Research/Whitefoot/actions/runs/49785406650/job/153379042539) | 902.12 | 124 | `STOP proof-build-cached-wide: deadline exceeded` |
| [49784090683](https://github.com/Ming-Research/Whitefoot/actions/runs/49784090683/job/153374544665) | 826.73 | 1 | Error in `Fixtures.TypeInterface`, syntax also failed |
| [49783432195](https://github.com/Ming-Research/Whitefoot/actions/runs/49783432195/job/153372294277) | 836.14 | 1 | Errors in `Fixtures.ConstSources` |

The stopped build was on EPYC 7763. Its work cache had 310 changed
sources and a predicted 520 of 568 modules to rebuild. The log records
12,810 of 13,935 MiB. The stop is real on the existing layout. There
is no completed duration for that build. In contrast, the
[fast success on 9V74](https://github.com/Ming-Research/Whitefoot/actions/runs/49784820156/job/153377043224)
took 886.35 s out of 900 at the build, with 424 MiB left in the cgroup.
The job took 1,013 s. Neither example estimates the frequency of a stop.

The [formal check of 68b460a62](https://github.com/Ming-Research/Whitefoot/actions/runs/49784300866/job/153376005249)
restored the main key ending in `c0cdfc` on EPYC 7763 and predicted
505 of 567 modules. The build took 872.96 s against 235 s, with
13,657 of 13,935 MiB used and 278 MiB left. Its processor time divided
by four was (3,026.06 + 193.03) / 4 = 804.77 s. Runs took 64.50 s
against 45 s, with 58.803 s in the long case and 189 MiB peak for
the stage. All six commands passed. The push above checked that same
revision with a newer cache and a different CPU. Cache contents and
CPU both matter when interpreting a class label.

### A wide build that ran out of memory (2026-12-16)

Two fast checks restored the same work cache key (442,304,723 bytes),
`fast-proof-v1-Linux-01e3f23741217a5447da694625317901ceeb856ae089fe9823062f9ab416dede-w1377-`,
and predicted 517 of 567 modules to rebuild after 79 source changes.
Both commits have the same `proof/` tree,
`18214a21e51bfeca5778e5ff68468babbdb7c172` (`git rev-parse <commit>:proof`).

| Fast check | CPU | Stage cap (MiB) | FirstCaseWalk | Wide build |
| --- | --- | ---: | --- | --- |
| [eca15620c](https://github.com/Ming-Research/Whitefoot/actions/runs/49788009521/job/153388045936) | Xeon 6975P-C | 13,653 | Lean exited 137 | One cgroup OOM kill, exit 1 after 388.10 s |
| [c06f6c35c](https://github.com/Ming-Research/Whitefoot/actions/runs/49789971669/job/153394745362) | EPYC 9V45 | 13,935 | Built in 91 s | Peak 13,538 MiB, exit 0 after 631.99 s |

In the failed job Lake built the same module again during the theorem
stage, which peaked at 11,535 MiB and exited 0. The build failure stood.
The limit applies to all processes in a stage together. The successful
wide build left only 397 MiB. The two jobs establish the risk under
ordinary parallelism. Different CPUs and caps preclude attributing the
difference to a change in the proof. The isolated comparison above
measures the effect of grouping the walk.

## Does concurrent elaboration inside each file cost the build?

The grouped kernel proof already runs its checks in sequence. Before
adopting that setting for more files, test whether it saves processor
time on other expensive jobs while Lake can still build modules in
parallel. Use one exact main cache of `68b460a62` on one hosted runner.
Select six independent fixtures and six independent draft modules from
the work seen in 49784300866. The latter include the two longest
draft jobs apart from the phase-carrying walk. Use just the named targets
in the temporary workflow. Rebuild each set twice, changing a comment
to force the ordinary elaboration and setting `Elab.async false` in
the other arm. Reverse the order for the second set. Log the actual
Lake targets, command exits, user and system seconds, elapsed seconds,
peak and memory events. Reject an incomplete or unequal set of builds.

Advance a setting for a set only if it saves at least 10% of processor
time, grows elapsed time by at most 5% and leaves at least 2 GiB with
no limit hits. A saving in one set alone would justify only a scoped
change. A full build would still have to show the effect. This is a
screen for a cheap reduction in build work, with no change to any time
budget or to the number of processors available to Lake.

### The two sets on Xeon 6975P-C (2026-12-16)

[Job 153395878184](https://github.com/Ming-Research/Whitefoot/actions/runs/49790308280/job/153395878184)
at `53fc678f4` restored the exact main key ending in `a56385`
for proof tree `3adda1a52`. Four processors were available. The
workflow checked the six built names against the six requested in
each arm. Each command exited 0 and each cgroup reported zero max,
OOM and OOM-kill events. The log line about nothing restored comes
from using the driver only to run the named targets under the limit.
The workflow restored the cache before invoking the driver and
did not invoke its restore classifier.

| Set in run order | User + system (s) | Wall (s) | Peak / cap (MiB) |
| --- | ---: | ---: | ---: |
| Fixtures, ordinary | 98.93 + 2.20 | 36.77 | 1,547 / 13,653 |
| Fixtures, serial | 100.27 + 1.96 | 35.92 | 1,528 / 13,653 |
| Draft, serial | 171.21 + 4.72 | 64.37 | 8,343 / 13,653 |
| Draft, ordinary | 176.13 + 5.01 | 65.17 | 9,297 / 13,653 |

Processor time increased by 1.1% for the fixtures and fell by 2.9%
for the draft. Neither reaches 10%. The draft's serial peak was
954 MiB lower in this pair. This is a peak of the selected jobs
together. It does not establish the effect on a complete build.
Keep ordinary elaboration outside the file grouping the four kernel
reductions. That file needs the groups to run one at a time to bound
how many reductions can hold their machines at once.

## What can be decided from these samples

* The four reductions and the prepared rows have independent controls.
  Verify them together on the current model with the existing library
  layout. No language judgment, execution limit, list of cases or
  recorded monitor total needs to change.
* The narrow rebuild problem has two inputs, source imports and the
  native dependency of a fixture. Compare the existing and three-root
  layouts with those two changes above held fixed. Use actual imports
  of the model modules each fixture needs, avoiding a second list of
  the root's hundreds of imports. Retain the complete model and fixture
  inventories. Include a change in the active model when checking
  the cost of tying its consumers to the same shared library.
* Distinguish the stage budget, the command deadline and the whole
  job limit. The failed budget verdict on main above predates
  `57baf79aa`. Under the [current rule](../../../.github/time-budgets.txt)
  CI reports overruns and the engine lists them before merge. An
  overrun alone leaves the job's status unchanged. A stopped command
  gives no upper bound on how long it needed. Even the measured CPU
  work divided by four exceeds the cold budget on the full builds
  above. Recheck cold and wide costs
  with the selected layout before setting any provisional values.
  The [earlier budget study](proof-build-cache.md#build-budgets-after-the-classifier-change-2026-12-12)
  distinguishes provisional readings from the regular windows. The
  [recomputation tool](../../../.github/recompute-time-budgets.py)
  keeps the wide label separate even when it uses the cold budget.

For the fast check alone, a possible stop after 21 minutes for the build
would leave 13.9% of 1,260 s on the longest completed cold trial
(1,084.38 s). A 24-minute job would leave 180 s beyond a command
running to that stop for setup, other stages and reporting. The
1,013 s job above used 126.65 s outside its 886.35 s build. The
25-minute workflow limit includes waiting for a runner, so a job
starting more than a minute late could still be cut short. All six
commands share the fast setting today. Extending it for all six would
also let the other five run longer before a stop. A separate build
setting would keep those five at 15 minutes. Neither change gives
back any processor time or changes a stage budget.

## Checking both changes with the existing libraries

The [grouped cold and wide builds](#phase-carrying-walk-under-ordinary-parallelism)
kept the old runner. The [three-root trial](#three-roots-on-the-same-proof-tree-2026-12-16)
changed the library layout and imports too. At `8f4420300`,
`proof/Whitefoot/FirstCaseWalk.lean` and `proof/Runs.lean` still match
`7c8791833`, but dependencies including
`Whitefoot.FirstCase` and `Whitefoot.Rows` have changed. Can the complete
proof and the prepared rows meet the earlier criteria together?

* Use the existing Lake targets and imports. In the temporary workflow
  `.github/workflows/tmp-lean-headroom.yml` at `7c8791833`, the memory
  job gives the composition and the restore job gives the case report
  format. The isolated reduction control is in the same path at
  `e8c65fff9`. Compare the original and
  grouped proofs on identical built imports, counting the composition
  in the candidate. Require both to exit 0, at least a third less peak
  and at most 20% more elapsed time.
* Hold the proof fixed while comparing the two runners on one host.
  Build each before timing its case stage. Require the same complete
  records, both schedules and monitor controls, at least 10% less time
  and at most 64 MiB more peak. The 10% margin on the 45 s case
  budget gives a target of at most 40.5 s.
  The [hash](../../../proof/Fixtures/SourceStates.lean) of a source point
  uses [`SPt.of`](../../../proof/Whitefoot/StateSourceCode.lean), which
  drops the saved caller. Use the full [source point](../../../proof/Whitefoot/Rows.lean)
  for equality and check two keys differing only in caller.
  The timed prototype used a plain `Std.HashMap`. Can we prove the same
  lookup result for every point and activation within these limits?
  Lean 4.35.0's [dependent map](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Data/DHashMap/Basic.lean)
  lets the value at each key carry a proof that the row equals direct
  construction for that point, code and initial activation. Check the
  equality of the actual `rowAt` result, including direct construction
  on misses and other activations. A row built for an unrelated point
  must fail to type-check with the same reflexivity proof. Apply the
  case comparison and performance criteria above to this representation
  before attributing a saving to it.
* Run all six stages cold and after the same theorem addition in
  `Whitefoot.Modules.View` as in the grouped trial, seeding the restore
  from the combined cold build. Check that both builds actually compile
  `Whitefoot.FirstCaseWalk`. Require at least 2,048 MiB spare inside the
  unchanged no-swap limit and zero max, OOM and OOM-kill events.
  Record the revision, toolchain, CPU, seed, edit, actual Lake targets,
  stage exits, elapsed and CPU times, budgets and memory readings for
  the later layout comparison. Report build overruns separately.

### First combined trial (2026-12-16)

The two jobs used commit `91931c4b1`, `proof/` tree
`5c4bbf2d266ac27236f38f5bef18842cfd89a787`, four processors and Lean 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).
[Run 49796737912](https://github.com/Ming-Research/Whitefoot/actions/runs/49796737912)

The paired job on EPYC 9V45 built common imports from main's Lake cache
whose key ends in `26b24da2040f656c829cf17d0f0ba9a56c5c7bdd1b5d5ad67c773be893a56385`.
It used `094788df3` for the original sources. Each isolated proof elaborated
the complete module with asynchronous elaboration off during the kernel
reduction. Each case binary was built before timing. The no-swap limit was
13,935 MiB. [Paired job log](https://github.com/Ming-Research/Whitefoot/actions/runs/49796737912/job/153418063170)

| Paired command | Exit | Wall (s) | User (s) | System (s) | Peak (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original walk | 0 | 56.06 | 53.76 | 2.29 | 10,743 |
| Grouped walk | 0 | 58.46 | 57.37 | 1.11 | 3,654 |
| Original cases | 0 | 32.99 | 32.61 | 0.35 | 179 |
| Prepared cases | 0 | 20.49 | 20.22 | 0.33 | 178 |

The two report files each held 91 identical records. The comparison
exited 1 when its last record was deleted. Both runs reported zero
monitor problems over the two concurrent schedules and the longest case
still used 10,000,000 steps. Lean accepted the failed-prefix control and
rejected the missing-group control on the fourth group's type. The scratch
caller-collision probe failed to elaborate because its second `insert`
was parsed as a function argument. The repeat below used two separate
insertion expressions and ran the wrong-row control.

The [cold and wide job](https://github.com/Ming-Research/Whitefoot/actions/runs/49796737912/job/153418063768)
ran on Xeon 6975P-C with a 13,653 MiB limit and no swap. The cold build used
no cache. The wide build used its products and appended
`theorem headroomViewChange (n : Nat) : n = n := rfl` to `Whitefoot.Modules.View`,
predicting 483 of 567 modules to rebuild from one edited source. Both builds
compiled `Whitefoot.FirstCaseWalk`, in 96 and 102 s.

| Build | Exit | Wall / budget (s) | User (s) | System (s) | Peak / cap (MiB) | max / oom / oom_kill |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cold | 0 | 696.07 / 290 | 2,473.30 | 129.64 | 10,456 / 13,653 | 0 / 0 / 0 |
| Wide | 1 | 333.01 / 290 | 1,181.40 | 70.15 | 13,653 / 13,653 | 766 / 11 / 1 |

All six cold stages passed with at least 3,196.67 MiB spare. During the wide
rebuild the cgroup stopped the Lean process building
`Whitefoot.SyntaxProof.Select` (exit 137). The wide build exited 1. The
subsequent theorem command rebuilt the missing module and exited 0.
The artifact includes actual Lake jobs, exits and stage counters.
[Cold and wide logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49796737912/artifacts/17000836114)

### Repeated combined trial (2026-12-16)

The repeat tested `b6a9df621950784617e4fef64ca1f69c18e8e202`, `proof/` tree
`3e78a3ef9c0b19ff537605f9938fa6e64dfc2289`. It used the first trial's
toolchain, four processors per job, the same commands and the same View
edit. The paired job reused the same main cache key and original source
commit. Its host was Xeon Platinum 8573C, with a no-swap cap of
14,611,800,064 bytes. [Paired job log](https://github.com/Ming-Research/Whitefoot/actions/runs/49801247055/job/153433680220)

| Paired command | Exit | Wall (s) | User (s) | System (s) | Peak (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original walk | 0 | 66.99 | 64.16 | 2.82 | 11,264,032,768 |
| Grouped walk | 0 | 71.16 | 68.99 | 2.22 | 3,828,887,552 |
| Original cases | 0 | 53.37 | 53.21 | 0.27 | 189,952,000 |
| Prepared cases | 0 | 31.20 | 31.02 | 0.27 | 184,131,584 |

The grouped walk used 66.0% less peak memory and 6.2% more elapsed time.
Prepared cases took 41.5% less time and used 5.55 MiB less peak memory. The 91
records matched, the long case exhausted all 10,000,000 steps and the
monitor reported zero problems on both first-case schedules. The missing
record made the comparison exit 1. The failed-prefix and missing-group
controls produced their expected results. Two points differing only in
caller hashed alike and retrieved their distinct rows. Lean rejected the
wrong-row insertion with an equality type mismatch and exit 1, and
reported only `propext`, `Classical.choice` and `Quot.sound` for
`Watched.rowAt_eq_direct`.

The cold and wide job used Xeon 6975P-C with a no-swap cap of
14,316,785,664 bytes. The cold build started without Lake products. Its
coverage command built two Lean modules, and the main build built 565
Lean modules, 479 C objects, 431 dynamic libraries, four executables and
one shared library. The wide build restored those products with the
same one-source View edit. It built all 483 predicted Lean modules and
issued no native build jobs. `FirstCaseWalk` took 95 s cold and 98 s wide.
`Whitefoot.SyntaxProof.Select` took 88 s cold and 80 s wide.
[Cold and wide job log](https://github.com/Ming-Research/Whitefoot/actions/runs/49801247055/job/153433679607)

| Start | Stage | Exit | Wall / budget (s) | User (s) | System (s) | Peak (bytes) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cold | `proof-coverage` | 0 | 2.96 / 10 | 3.12 | 0.34 | 229,670,912 |
| Cold | `proof-build` | 0 | 681.55 / 290 | 2,436.29 | 126.69 | 10,129,457,152 |
| Cold | `proof-theorems` | 0 | 2.03 / 10 | 1.79 | 0.31 | 272,416,768 |
| Cold | `proof-conformance` | 0 | 3.51 / 10 | 3.30 | 0.11 | 132,882,432 |
| Cold | `proof-runs` | 0 | 23.11 / 45 | 22.99 | 0.19 | 185,794,560 |
| Cold | `proof-syntax` | 0 | 3.28 / 10 | 3.13 | 0.19 | 173,547,520 |
| Wide | `proof-coverage` | 0 | 0.90 / 10 | 0.70 | 0.10 | 125,181,952 |
| Wide | `proof-build-cached-wide` | 0 | 557.01 / 290 | 1,927.05 | 103.21 | 14,138,540,032 |
| Wide | `proof-theorems` | 0 | 2.24 / 10 | 1.85 | 0.41 | 390,524,928 |
| Wide | `proof-conformance` | 0 | 3.84 / 10 | 3.29 | 0.17 | 207,540,224 |
| Wide | `proof-runs` | 0 | 23.36 / 45 | 22.98 | 0.22 | 257,187,840 |
| Wide | `proof-syntax` | 0 | 3.43 / 10 | 3.16 | 0.21 | 229,634,048 |

Every stage recorded zero `max`, `oom` and `oom_kill` events. The cold
build had 3,993.35 MiB spare. The wide build had 169.99 MiB spare and
failed the 2,048 MiB requirement. The first wide trial exited 1 on an
out-of-memory event. These trials establish the improvement to the
isolated walk and to case execution, and show a remaining memory risk
for wide builds of this library layout on Xeon 6975P-C. The build times
in both starts also exceeded their 290 s budget.
[Complete stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49801247055/artifacts/17002528343)

### Does unfolding the recognizer's choice account for the remaining peak?

At `66dbfd70f` the merge of `3c47f87a2` has changed `simp` arguments
in `Whitefoot.SyntaxProof.Select` since the repeat. Its `chooseArm_of`
still unfolds `chooseArm` before generalizing the list of arms. The
[earlier recognizer study](../spec-redesign/LEAN-L2.md) found that
checking this definition against its body was expensive in a different
proof. `RecognizeProof.chooseArm_eq_with` exposes the same function with
the grammar's tables as an argument. A variable in place of the tables
lets the proof inspect the list without computing the grammar.

The shortfall in the repeated wide build was 1,878.01 MiB. First measure
the complete Select module alone on one hosted machine with Lean's
declaration profiler. Keep both arms' compiled imports identical, adding
the existing recognizer lemmas to both scratch files. Change only the
proof of `chooseArm_of`, first trying direct reduction with `delta` in
place of `unfold`. If this does not suffice, apply the recognizer's
equality and prove the result for an arbitrary table. Print the costly
declarations, elapsed and CPU times, command exits and cgroup readings.
Require the unchanged statement to elaborate and screen for at least
2,048 MiB less peak with at most 20% more elapsed time. If the profile
points elsewhere, investigate that cost before changing the model.

This test isolates one possible cause. It cannot establish which other
processes overlapped in either wide build. A production change must
preserve the proof pieces' independence, and the cold and wide builds
still need their full margin under ordinary parallelism.

### Isolated Select comparison (2026-12-16)

[Job 153453400541](https://github.com/Ming-Research/Whitefoot/actions/runs/49806931203/job/153453400541)
at `3b6eeb7bc` used Lean 4.35.0 and four Xeon Platinum 8573C processors.
It restored main's key ending in `8741259a`, built the common imports
in 0.45 s and ran the three scratch proofs in order. The driver ran
individual commands without classifying the restored build. All three
commands exited 0 with a 14,611,800,064-byte cap, no swap and no max,
OOM or OOM-kill events.

| Proof of the choice | Wall (s) | User (s) | System (s) | Peak (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Original `unfold` | 55.87 | 61.30 | 2.26 | 8,401,219,584 |
| `delta` | 56.96 | 62.18 | 2.44 | 8,419,098,624 |
| Table parameter | 17.43 | 24.17 | 0.95 | 2,835,742,720 |

Only the parameterized proof passed the screen. It saved 5,307.65 MiB
and 68.8% of elapsed time. The profiler's 38.4 s type-checking interval
in both direct proofs was absent in the third. The unchanged theorem
follows by specializing the general lemma to `arms`. This comparison
uses an extra import in every arm, unsuitable for the independent
syntax proofs in the model.

### Can both proofs use the same definition with their original imports?

Factor the existing `chooseArm` body in `Whitefoot.Derive` over a table
argument, applying it to `arms` in the original function. Let Select
and Recognize each use this definition independently. Compare Select
with its original source on the same runner, without profiler options
or added imports. Build each version's own dependencies first and
check Recognize too. Require successful commands and the same isolated
peak and elapsed criteria. Preserve the exact choice algorithm and
verify the specialization by reflexivity. This trial leaves the full
cold and wide replay for the implementation revision.

[Run 49808028897](https://github.com/Ming-Research/Whitefoot/actions/runs/49808028897/job/153457329401)
at `af6450870` failed the peak check. On Xeon 6975P-C with the same
cache key as the first comparison, the original Select took 48.09 s
and 8,417,382,400 bytes, the candidate 47.66 s and 8,424,845,312 bytes.
Both commands exited 0. The candidate's dependency build took 40.61 s
and 7,971,819,520 bytes, including 33 s for Recognize. The original
dependency check reused its cache. The candidate defined `chooseArm`
by applying `chooseArmWith arms` to all three remaining arguments.
Each proof checked the equality of the two functions by reflexivity.

Does the explicit application of those three arguments matter? Try
defining the function directly as `chooseArmWith arms`, with its
argument names retained in its type. Keep the same proofs. Compare
the two Select commands against the same criteria and measure both
Recognize commands too, building their imports separately. Reject a
change that moves the missing 2,048 MiB to Recognize. The previous
result alone does not identify the costly reduction.

### The table as the only supplied argument (2026-12-16)

[Run 49808897695](https://github.com/Ming-Research/Whitefoot/actions/runs/49808897695/job/153460352635)
at `8f41a5dbf` started from proof tree `a8347a348` with Lean 4.35.0
on four EPYC 7763 processors. The temporary workflow applied the
parameterization in the checkout after checking the original sources.
This time `chooseArm` was defined as `chooseArmWith arms`, with the
remaining arguments named in the function type. Both proofs used
the same specialization by reflexivity as in the previous trial.
The two modules kept their original imports.

| Command | Wall (s) | User (s) | System (s) | Peak (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Original imports, main cache ending in `8741259a` | 0.49 | 0.23 | 0.17 | 107,839,488 |
| Original Recognize | 2.11 | 2.95 | 0.56 | 323,706,880 |
| Original Select | 57.02 | 62.40 | 2.36 | 8,392,671,232 |
| Rebuild imports after editing Derive | 10.80 | 12.87 | 2.19 | 450,371,584 |
| Parameterized Recognize | 2.09 | 2.99 | 0.56 | 323,719,168 |
| Parameterized Select | 17.43 | 23.98 | 1.02 | 2,815,045,632 |

All six commands exited 0 under the 14,612,836,352-byte cap with
swap disabled and zero max, OOM and OOM-kill events. Select saved
5,319.24 MiB and 69.4% of elapsed time. Recognize used 0.01 MiB
more. The import commands show the cost of preparing each comparison,
with the second rebuilding dependencies of the edited source.
The explicit application trial and this one ran on different hosts
and revisions. Only the comparison within each run measures a change.

Use the last definition for the combined build. Keep the original
algorithm once, prove the choice for any table and apply it to the
grammar's table. Retain the 2,048 MiB requirement inside the existing
limit for both builds. A module's isolated peak saving cannot be
subtracted from the peak of parallel jobs. The combined replay must
show that both Select and FirstCaseWalk actually built in each run.

### Combined replay with the grammar choice change (2026-12-16)

Both jobs in run 49810461195 checked `13280755eed3b94351d9a30b92cf2997086b6a6f`,
`proof/` tree `54431e5ed7196bc0c438a328c92194a1806af342`, with Lean 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and four Xeon 6975P-C
processors. The production definitions and proof terms match the tested
transformation in run 49808897695. The combined jobs used a no-swap cap of
14,316,793,856 bytes. [Workflow run](https://github.com/Ming-Research/Whitefoot/actions/runs/49810461195)

The paired job restored main's key ending in
`53d9f310815b87239b1abd08d579424fe257369a61f791abc71ac79a8fd402bb`
and compiled the common imports. It used `094788df3` for the original
walk and runner. Each runner was built before its timed case invocation.
[Paired stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49810461195/artifacts/17007482342)

| Paired command | Exit | Wall (s) | User (s) | System (s) | Peak (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original walk | 0 | 57.24 | 54.64 | 2.59 | 11,264,364,544 |
| Grouped walk | 0 | 61.05 | 59.53 | 1.57 | 3,832,971,264 |
| Original cases | 0 | 39.82 | 39.62 | 0.22 | 189,272,064 |
| Prepared cases | 0 | 22.99 | 22.87 | 0.20 | 187,326,464 |

The grouped proof used 66.0% less peak memory and took 6.7% more time.
The prepared runner took 42.3% less time and used 1.86 MiB less peak
memory. All 91 case records matched, including the 10,000,000-step case.
Both concurrent schedules reported zero monitor problems. The failed
prefix, missing group, caller collision, wrong row and missing report
record controls produced their expected results. The lookup theorem
used only Lean's standard three axioms.

The cold job started without a Lake cache. Coverage built two Lean
modules. The cold build built 565 Lean modules, 479 C objects, 431
dynamic libraries, four executables and one shared library. The wide job
used those products and the same `headroomViewChange` theorem addition in
`Whitefoot.Modules.View`. It built 483 Lean modules, as predicted, and no
native targets. Both builds compiled `FirstCaseWalk` (101 and 104 s),
`Select` (28 s each) and `Recognize` (3.0 and 3.4 s).

| Start | Stage | Exit | Wall / budget (s) | User (s) | System (s) | Peak (bytes) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cold | `proof-coverage` | 0 | 3.09 / 10 | 3.21 | 0.36 | 229,531,648 |
| Cold | `proof-build` | 0 | 689.32 / 290 | 2,439.45 | 130.75 | 10,483,965,952 |
| Cold | `proof-theorems` | 0 | 2.10 / 10 | 1.86 | 0.31 | 270,381,056 |
| Cold | `proof-conformance` | 0 | 3.52 / 10 | 3.32 | 0.11 | 137,064,448 |
| Cold | `proof-runs` | 0 | 23.19 / 45 | 23.09 | 0.18 | 188,911,616 |
| Cold | `proof-syntax` | 0 | 3.32 / 10 | 3.18 | 0.19 | 174,559,232 |
| Wide | `proof-coverage` | 0 | 0.94 / 10 | 0.72 | 0.11 | 125,173,760 |
| Wide | `proof-build-cached-wide` | 0 | 562.04 / 290 | 1,951.32 | 99.73 | 9,459,757,056 |
| Wide | `proof-theorems` | 0 | 2.10 / 10 | 1.91 | 0.29 | 281,907,200 |
| Wide | `proof-conformance` | 0 | 3.49 / 10 | 3.28 | 0.12 | 133,648,384 |
| Wide | `proof-runs` | 0 | 23.04 / 45 | 22.90 | 0.20 | 188,911,616 |
| Wide | `proof-syntax` | 0 | 3.30 / 10 | 3.14 | 0.21 | 174,555,136 |

Every stage recorded zero `max`, `oom` and `oom_kill` events. The cold
build had 3,655.27 MiB spare and the wide build 4,632.03 MiB. Both exceeded
their 290 s build budget. The same job also passed the formal proof
workflow's restored-artifact cleanup regression.
[Build stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49810461195/artifacts/17009065847)

The repeat at `a54fb46b` measured the new upstream ownership proof tree
`674ffe610c777092042bfb0b13af36c6d1535b91`. The paired job on Xeon 6975P-C
again passed all controls. The grouped proof used 66.1% less peak memory
and took 55.28 s versus 55.71 s. The runner took 22.63 s versus 39.45 s,
used 8.31 MiB less peak memory and gave the same 91 records.
[Paired stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49815335236/artifacts/17008123173)

The cold build in the same run used Xeon Platinum 8370C and left
3,443.81 MiB under its 14,611,795,968-byte cap. It took 937.98 s against
the fallback 290 s budget. Both proof modules built, all six stages
passed and no limit event was recorded. The engine cancelled the job
during the wide replay at the trial workflow's 25-minute outer deadline.
There is no completed wide reading from that run. The next replay uses
two CI requests, transferring the cold products and their source record
in one archive. Each request still uses the ordinary stage limits and
the same memory criterion.
[Cold stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49815335236/artifacts/17009074648)

The first split trial reached a name collision on the merged source.
The spawn-and-join change `66a37afba` added `Kernel.pendingAt` in `Rows.lean`.
Lean rejected the grouped walk's private helper of the same name in both
the cold build and the paired job's dependency build. No cold products
were exported. The grouped walk now names its helper `firstCasePendingAt`.
[Split trial](https://github.com/Ming-Research/Whitefoot/actions/runs/49821134045)

### Completed cold and wide trials with transferred artifacts (2026-12-16)

Both builds and the paired comparison checked
`0d90c2a41b5989b879f8aa7780486036c2864bd3`, proof tree
`481933d082296a1fba3f7353050502c43a9b959d`, with Lean 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and four processors per job.
The paired job on EPYC 7763 restored main's cache key ending in
`54073292654141bb1de278ed2aaa32bfd5b3aa4da3ec6141ec6efe6ea041355d`,
built the common imports and used `094788df3` for the original walk and
runner. [Paired stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49823301328/artifacts/17013776248)

| Paired command | Exit | Wall (s) | User (s) | System (s) | Peak (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original walk | 0 | 63.55 | 60.72 | 2.83 | 11,265,052,672 |
| Grouped walk | 0 | 66.41 | 64.85 | 1.63 | 3,833,905,152 |
| Original cases | 0 | 66.05 | 65.73 | 0.42 | 195,026,944 |
| Prepared cases | 0 | 36.96 | 36.71 | 0.42 | 188,309,504 |

The walk used 66.0% less peak memory and took 4.5% more time. The prepared
runner took 44.0% less time and used 6.41 MiB less peak memory. All 91
records matched, including the 10,000,000-step case. Both concurrent
schedules and the five controls passed. The lookup theorem used only
the standard three axioms.

The cold build on Xeon 6975P-C started without a cache and used a
14,316,781,568-byte cap. Its coverage stage built two Lean modules.
The build stage built 567 Lean modules, 480 C objects, 432 dynamic
libraries, four executables and one shared library.
[Cold stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49823301328/artifacts/17013123666)

The wide workflow at `c504c1f0b` checked out the cold job's source revision,
verified the archive digest
`6addb841a79dbd37b766f939ca2076a425f1ef380fd75e325a53a19640c35972`,
restored the cold job's products and source record, then added the same
`headroomViewChange` theorem to `Whitefoot.Modules.View`. It ran on EPYC
9V74 with a 14,612,832,256-byte cap. Lake built all 485 predicted Lean
modules and no native targets. `FirstCaseWalk` took 94 s cold and 96 s
wide. `Select` took 26 and 28 s, and `Recognize` 2.8 and 4.0 s.
[Wide stage logs](https://github.com/Ming-Research/Whitefoot/actions/runs/49826181798/artifacts/17015240930)

| Start | Stage | Exit | Wall / budget (s) | User (s) | System (s) | Peak (bytes) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cold | `proof-coverage` | 0 | 3.09 / 10 | 3.24 | 0.34 | 229,408,768 |
| Cold | `proof-build` | 0 | 683.72 / 290 | 2,424.61 | 126.26 | 9,059,696,640 |
| Cold | `proof-theorems` | 0 | 2.21 / 10 | 1.97 | 0.32 | 272,498,688 |
| Cold | `proof-conformance` | 0 | 3.56 / 10 | 3.34 | 0.12 | 134,975,488 |
| Cold | `proof-runs` | 0 | 23.88 / 45 | 23.76 | 0.20 | 183,902,208 |
| Cold | `proof-syntax` | 0 | 3.36 / 10 | 3.22 | 0.19 | 175,067,136 |
| Wide | `proof-coverage` | 0 | 1.08 / 10 | 0.81 | 0.16 | 125,186,048 |
| Wide | `proof-build-cached-wide` | 0 | 620.55 / 205 | 2,119.23 | 136.58 | 10,227,580,928 |
| Wide | `proof-theorems` | 0 | 2.41 / 10 | 2.03 | 0.54 | 286,281,728 |
| Wide | `proof-conformance` | 0 | 4.31 / 10 | 3.56 | 0.22 | 146,497,536 |
| Wide | `proof-runs` | 0 | 27.25 / 45 | 26.96 | 0.38 | 194,240,512 |
| Wide | `proof-syntax` | 0 | 4.03 / 10 | 3.59 | 0.32 | 175,861,760 |

Both builds ran without swap, and all stages recorded zero `max`, `oom`
and `oom_kill` events. Cold headroom was 5,013.55 MiB. Wide headroom was
4,182.10 MiB. Each build exceeded its applicable wall-time budget. The
machines differed, so their times and peaks do not measure the effect of
restoring a build. The wide job also passed the restored-artifact cleanup
regression. [Wide job log](https://github.com/Ming-Research/Whitefoot/actions/runs/49826181798/job/153521662168)

### Cold and wide trials on the merged proof tree (2026-12-19)

Main's later Lean changes (the second whole program, L4 row prefixes, nested
join cleanup) changed 98 files under `proof/`, so the combined trials were
repeated on the tree to merge. The monitored runner of `cd03f1099` and the
mixed-case rejection had passed their paired check in
[run 49835323004](https://github.com/Ming-Research/Whitefoot/actions/runs/49835323004/job/153554050996)
at `b42ec21f0`, whose `proof/` tree
(`b4e6ab03ae12734d378bdc2935c3fcebe4b53575`) equals that of `b461c30ac`: the
91 case records matched, the case stage took 22.63 s against 38.82 s and its
peak was 1.93 MiB lower. The only change to `proof/Runs.lean` since then
adds the second program's comparison to `main`; `watchRun` and `Watched` are
untouched, and the cold build's `proof-runs` stage ran the whole runner on
the merged tree with zero problems.

Both builds checked `bc5fba3d081ae7280cc3f9d4e7223bf7c7f533e1`, `proof/` tree
`3a9943381f5e5cd1d9ef7effc9a5ca66f6edb228`, with Lean 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and four processors per job. The
cold build ([run 50474399397](https://github.com/Ming-Research/Whitefoot/actions/runs/50474399397/job/155742434739))
ran on EPYC 7763 under a no-swap cap of 14,612,836,352 bytes with nothing
restored, and archived `.lake` with digest
`8c44b1df306dec96467a5a7c15487343d2a99afb5fb8fad79ddeb1e7e84e47e9`.
The wide build ([run 50476174494](https://github.com/Ming-Research/Whitefoot/actions/runs/50476174494/job/155747984217),
workflow commit `ca8f00cf1`, which checked out the cold source revision)
ran on Xeon Platinum 8573C under a cap of 14,611,800,064 bytes. It verified
that digest, restored the products and source record, added the same
`headroomViewChange` theorem to `Whitefoot.Modules.View`, and predicted 498
of 582 modules to rebuild (an estimate of 786.5 s of 864.75 s, wide by
module count, nothing deleted). Its job also passed the restored-artifact
cleanup regression `.github/test-proof-cache.sh`. Lake's counters give
positions, not counts of built targets, because the logs print only the
position of the modules these trials check:

| Start | `Recognize` | `Select` | `FirstCaseWalk` |
| --- | --- | --- | --- |
| Cold | 4.4 s at 532 of 1356 | 39 s at 565 of 1356 | 107 s at 1010 of 1356 |
| Wide | 3.9 s at 541 of 1528 | 34 s at 601 of 1528 | 111 s at 1085 of 1528 |

| Start | Stage | Exit | Wall / budget (s) | User (s) | System (s) | Peak (bytes) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Cold | `proof-coverage` | 0 | 4.05 / 10 | 4.18 | 0.58 | 225,656,832 |
| Cold | `proof-build` | 0 | 1,018.67 / 235 | 3,595.73 | 224.36 | 11,130,286,080 |
| Cold | `proof-theorems` | 0 | 3.14 / 10 | 2.72 | 0.59 | 275,107,840 |
| Cold | `proof-conformance` | 0 | 5.08 / 10 | 4.76 | 0.23 | 133,120,000 |
| Cold | `proof-runs` | 0 | 36.17 / 45 | 35.94 | 0.41 | 185,102,336 |
| Cold | `proof-syntax` | 0 | 4.80 / 10 | 4.64 | 0.39 | 175,886,336 |
| Wide | `proof-coverage` | 0 | 1.14 / 10 | 0.92 | 0.12 | 125,173,760 |
| Wide | `proof-build-cached-wide` | 0 | 712.84 / 235 | 2,486.59 | 130.84 | 10,154,471,424 |
| Wide | `proof-theorems` | 0 | 2.75 / 10 | 2.44 | 0.45 | 283,881,472 |
| Wide | `proof-conformance` | 0 | 4.82 / 10 | 4.33 | 0.15 | 140,455,936 |
| Wide | `proof-runs` | 0 | 30.97 / 45 | 30.78 | 0.27 | 191,971,328 |
| Wide | `proof-syntax` | 0 | 4.30 / 10 | 4.12 | 0.26 | 177,938,432 |

Every stage of both builds exited 0 and recorded zero `max`, `oom` and
`oom_kill` events. The cold build left 3,321.22 MiB and the wide build
4,250.84 MiB inside their caps, against the 2,048 MiB criterion. Both build
stages exceeded their 235 s budget; the table's other rows were met. The
cold build took longer than the 900 s command limit of the fast Lean check,
which the limit extension of the later work addresses. The fast `proof` and
`static` checks on the same commit also passed
([run 50474397665](https://github.com/Ming-Research/Whitefoot/actions/runs/50474397665));
its build stage `proof-build-cached-wide` took 681.10 s of a 205 s budget.

The previous revision of this proof tree, `c02f4c846` (`proof/` tree
`8db1d54ab33045989361e0d1156a54e798ad31ad`, before the merge above), had
a cold build on the same CPU model
([run 49840182265](https://github.com/Ming-Research/Whitefoot/actions/runs/49840182265/job/153571399827)):
1,023.64 s, a peak of 8,827,510,784 bytes and 5,517.32 MiB spare, with
`Recognize` 4.3 s, `Select` 38 s and `FirstCaseWalk` 115 s. Its wide replay
was not run because main moved before it. Between the two cold builds the
peak rose by 2,196 MiB with the added modules. The module that sets the
peak was not isolated here, so the growth is not attributed.
