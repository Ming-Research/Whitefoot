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
  share one kernel reduction in `Whitefoot.FirstCaseWalk`. It carries a
  phase along each path, through at most 40 steps. This is the 11,403 MiB
  process RSS sample in the memory study. RSS and the stage's cgroup
  peak account for shared pages differently. The second large process
  there was `Whitefoot.SyntaxProof.Select` at 8,959 MiB. Each job took
  90 s in 49751812965.
* [Part L4](../spec-redesign/LEAN-L4.md) already splits a **different**
  walk of the hand transcription into 102 subtrees at depth 16, with
  18 steps left and no carried phase. Its seven `OwnershipAtomicRealizesWalk*`
  modules total 217.1 job seconds in 49708588448. Keep their checks.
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
