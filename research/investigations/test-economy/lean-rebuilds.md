# How much of the Lean check depends on a proof edit?

Splitting the widely imported files to save rebuilds was estimated later and is
not worth it: [Would splitting the most edited Lean files shorten the
builds?](lean-split-estimate.md) Slow files on the longest chain of imports, and
one part of `OwnProofs/Interface` that few files use, were divided after that:
[lean-import-chains.md](lean-import-chains.md)

## Comparison fixed before the first trial (2026-12-19)

Use the two models after #1226 (`80de6beda`), including the changes already
on main at `206da0f98`. The common `proof/` tree of that commit and
`1fbb48807` is `2c772d561137f0b78a5b3b0c5568894657c7ad9d`. There are 165
changed Lean files since #1226 merged. Use the [previous merged-tree
trials](lean-headroom.md#cold-and-wide-trials-on-the-merged-proof-tree-2026-12-19)
as evidence about that tree, not a control for a different build.

### What a source change reaches

Read the plain `import` lines of the tracked Lean sources under `proof/`
except `lakefile.lean`. From the edited files follow each reverse edge
once, counting each reached module once including the starting files.
These are source predictions. Lake's actual jobs also depend on native
libraries. Of the 624 modules, 23 fixtures import the draft root directly.
The other direct readers, `StandardAxioms` and `Theorems`, need the full
inventory. The active and draft roots import their own modules and the
fixture glob builds all fixtures. Keep these checks.

| Edit | Source closure | Of which Fixtures (including root) |
| --- | ---: | ---: |
| Draft `Whitefoot.TypeProof.ModuleVerdicts` | 94 | 89 |
| Active `WhitefootProof.SealingSound` | 4 | 0 |
| Common draft input `Whitefoot.Modules.View` | 545 | 112 |

The proof directory names alone cannot partition the model. For example,
`Whitefoot.FirstCase` imports `Whitefoot.SyntaxProof.WorkedData`, which
defines the example tree, and `Fixtures.FirstCaseStates` imports
`Whitefoot.FirstCaseProof.FactsClosure`. The two cross-model fixtures
`CallFragment` and `FragmentRelations` import the active model's `Static`
and `Interpreter`. Preserve those dependencies. In the [pinned Lake
implementation](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Build/Module.lean#L130-L149),
a precompiled import in another library loads the library as a whole.
This explains why import counts alone cannot decide between layouts.

### Library and import trials

Can direct imports of the definitions and proofs the fixtures use avoid
unrelated rebuilds, and can we also isolate edits that change native code?
Keep the original layout as control. Compare narrowing fixture imports in
that layout with loading native code per imported module in the combined
three-root library from the [earlier trial](lean-headroom.md#three-roots-on-the-same-proof-tree-2026-12-16).
Consider precompiling a smaller, closed part of the model if it can be
identified without duplicating the module inventory. The [earlier
interpreted fixture results](../spec-redesign/LEAN-L2.md#density) rule
out simply dispensing with native grammar evaluation. Do not repeat the
two-root layout that failed to load the active model.

Use a cold directory for each layout and keep that exact seed for its
restores. Apply each edit to a fresh copy of the seed and source. Append
`theorem rebuildProbe (n : Nat) : n = n := rfl` to each module in the
table separately. Also try `def rebuildProbe (n : Nat) : Nat := n + 1`
in the draft leaf. Compare the predicted set to the Lean modules on
Lake's `Built` lines, counting native objects and links separately. Report
the seven `Fixtures.OwnershipAtomicRealizesWalk*` modules separately.
Record processor model and count, version, stage exits and times, cap,
peak and events. Compare wall times on the same host where possible, or
the same CPU model and processor count, with repetition if noise could
decide the choice. Report unmatched samples separately.

* Require the same modules, guards, axiom checks, theorem table, coverage,
  cases, monitor totals and verdicts. Allow for the extra declaration in
  the edited model. All six commands must exit 0 for a qualifying trial.
* Reject an edit optimization that reaches any unrelated atomic walk for
  the draft theorem, or adds draft fixture rebuilds for the active theorem.
  Require at least 10% less build wall time for the draft theorem. Require
  the same gain and no atomic walks on the definition to justify changing
  the native layout over direct imports alone.
* Reject a layout that adds over 10% to cold or wide build time, or fails
  the fast build limit of 1,260 s. Compare whole jobs separately to the
  24-minute fast and 30-minute formal limits. Report the existing budget
  comparisons for #1432 without changing the limits or budget rows.
* Require at least 2,048 MiB spare at the cgroup peak of each command, no
  swap and zero `max`, `oom` and `oom_kill` events. Retain failed controls
  as evidence of the failure. Sample memory during the build to identify
  the processes present near the high point, including overlap and file
  cache. A sample of a process's RSS is not a stage peak. Do not attribute
  the historical increase to a module from a sample on another tree.

Start with one cold control, instrumented for memory, and preserve the
products with their source identity. Use its time and headroom to size
the next trial. Incomplete or exploratory probes cannot qualify a layout.

### Historical wide builds

For the reported shift in wide builds around `206da0f98`, its first
parent `4ace32fcb` has the same `proof/` tree. Treat that merge as a
boundary for grouping observations. First recover the reported population,
keeping the CPU model, processor count and runner image fixed. Separate
fast and formal checks, completed and stopped commands, work and main
restores, predicted scope and the availability of a source record. Use
comparable completed builds to check for a remaining slowdown within a
group. A stopped build gives a lower bound, not a completed time. Keep
other hosts' budget overruns separate. For any suspected avoidable work
compare builds of the same inputs with and without it before assigning a
cause.

### Which cached build to start from

The [fast cache](proof-build-cache.md#a-fast-build-shared-within-one-work)
helps when a work repeats a broad edit. Can it also avoid redoing unrelated
main changes after a merge? In `119e8805b` (W1272) relative to its second
parent `6fcc83c08`, 24 Lean files changed. Their source closure in the
checked tree is 158 of 568 modules, including 93 fixtures. That estimate
assumes the parent's products are available. It does not establish which
main entry was available in run 49785406650 or how fast it would have been.

Check for surviving entries first. Compare the current priority with
preferring main and choosing between the available sources. Use a distant
work entry after a merge and a repeated local change where the work entry
is closer. Keep exact main hits, one successful broad build per work and
configuration, and the formal check's main-only scope. Count any added
lookup, transfer and selection time. Reject extra selection work unless
it reduces total restore and build time in the distant case without losing
the repeated edit's savings. Use reconstructed seeds if necessary and say
which ones they are. Never mix products from different seeds.

## Existing hosted evidence checked on 2026-12-19

The [fast job for
`119e8805b`](https://github.com/Ming-Research/Whitefoot/actions/runs/49785406650/job/153379042539)
actually restored the 393,646,127 byte `w1272-` entry. It reported 310
changed sources, 520 of 568 modules to rebuild, and exit 124 at 902.12 s
on EPYC 7763. In particular this was W1272, even though the earlier
memory study also reported it. The 158 predicted from its parent above
are a comparison of scope, not a timing.

Two formal runs on Ubuntu 24.04 image 20261129.29.1, each with four
processors, restored different main entries. Both exceeded the 290 s
build budget, passed all six stages and rebuilt all 113 fixtures,
including the seven atomic walks. Count distinct colon-free `Built` names
in the job log and match each to a Lean source in the checked commit.
The key column gives the beginning of the source hash.

| Job and checked commit | CPU | Key | Changed | Predicted | Built | Shared link (s) | Build (s) | Peak / cap (MiB) |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [50517971987](https://github.com/Ming-Research/Whitefoot/actions/runs/50517971987/job/155876834551) `027771bf5` | Xeon 6975P-C | `198a286c` | 19 | 351/624 | 368 | 0.206 | 444.103 | 6,891/13,653 |
| [50519011550](https://github.com/Ming-Research/Whitefoot/actions/runs/50519011550/job/155880085166) `c008aa642` | Xeon 8370C | `90293593` | 30 | 341/625 | 348 | 0.260 | 667.147 | 8,814/13,934 |

These are separate from the EPYC 7763 comparison. Build milliseconds
come from the engine's `timed_steps`. The first and second jobs built
`Whitefoot.FirstCaseWalk` in 103 and 111 s respectively. Neither job
isolates the cost of a particular change. The second job covers the
`proof/` tree `75953bd821c64db4741ffb06ccadc8df1ec33415` at `1c1f22bd6`.
Keep the earlier common source for the controlled comparison.

### Wide builds on EPYC 7763

The engine grouped fast builds by the newest main ancestor on the same
four-vCPU image (Ubuntu 24.04, 20261129.29.1). Its reported median changed
from 740.415 s to 1,192.752 s across `206da0f98`, above the previous
1,063.874 s line. The later group consisted of just two builds of one
work. Here are those builds and the closest earlier comparisons, including
the three preceding successful builds under the old command limit. Stage
milliseconds are from the engine's `timed_steps`, keyed by run number.
The matched key, predicted scope, limit and exit are from each job log.

| Fast run | Cache | Changed | Predicted | Limit (s) | Build (s) | Exit |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [50510983694](https://github.com/Ming-Research/Whitefoot/actions/runs/50510983694/job/155855022930) | w1141 | 37 | 326/609 | 900 | 744.400 | 0 |
| [50512751431](https://github.com/Ming-Research/Whitefoot/actions/runs/50512751431/job/155860474091) | w1130 | 16 | 352/623 | 900 | 731.057 | 0 |
| [50513383079](https://github.com/Ming-Research/Whitefoot/actions/runs/50513383079/job/155862427862) | main | 10 | 196/619 | 900 | 548.819 | 0 |
| [50514701713](https://github.com/Ming-Research/Whitefoot/actions/runs/50514701713/job/155866481578) | w1270 | 411 | 586/620 | 900 | 902.056 | 124 |
| [50514763111](https://github.com/Ming-Research/Whitefoot/actions/runs/50514763111/job/155866676505) | w1403 | 139 | 563/624 | 900 | 902.108 | 124 |
| [50516699721](https://github.com/Ming-Research/Whitefoot/actions/runs/50516699721/job/155872705750) | w766 | 366 | 603/638 | 1,260 | 1,090.208 | 0 |
| [50517410557](https://github.com/Ming-Research/Whitefoot/actions/runs/50517410557/job/155874945104) | w1127 | 125 | 563/624 | 1,260 | 1,036.487 | 0 |
| [50518995257](https://github.com/Ming-Research/Whitefoot/actions/runs/50518995257/job/155879875861) | w766 | 376 | 608/643 | 1,260 | 1,225.946 | 0 |
| [50528850619](https://github.com/Ming-Research/Whitefoot/actions/runs/50528850619/job/155910550202) | w766 | 377 | 609/644 | 1,260 | 1,159.558 | 0 |

The limit changed on main at `97070eede`, before the boundary. Two
earlier large builds stopped at the old limit and two completed beyond it
before the boundary. A median mixing stopped commands, failures and
completed builds of very different scope cannot measure a change in build
speed. The three w766 jobs restored the same 417,599,725-byte entry,
reporting 517 previous module timings. They actually built 594, 599 and
600 Lean modules, including 119 fixtures in each. Their first case walks
took 116, 137 and 126 s. The observations do not isolate a cost of the
compiler merge.

The earlier median can be reproduced to a millisecond by grouping the
71 pre-boundary fast observations on this CPU and image by main ancestor.
Use the `proof` command and unit, step `proof-build-cached-wide`, jobs
created before the report (1797709171908 ms since the epoch), and
`base_time` below 1797701229000. Of 71 jobs, 19 passed and 28 failed in
the interval 900 to 903 s for the build. Taking all 71 build times
together gives 770.283 s. Taking a median per ancestor and then its
median gives the 18th of 35 ancestors, `80de6beda`. Its two readings were
[578.717 s](https://github.com/Ming-Research/Whitefoot/actions/runs/50482708535/job/155768048845)
from main, 17 changed, 253/585 predicted, exit 1 with fixture errors,
and [902.114 s](https://github.com/Ming-Research/Whitefoot/actions/runs/50482162835/job/155766382520)
from w1282, 206 changed, 556/591 predicted, exit 124. Their midpoint
is 740.4155 s. Neither is a successful completion. The later midpoint
of the two completed w766 builds is 1,192.752 s. For #1432 use actual
exit-0 times for budgets and retain the stopped runs separately for
deadline analysis.

Restricting the same population to passing proof jobs gives a median
of 673.700 s over 17 jobs before the limit changed (range 422.906 to
824.089), 1,063.3475 s over two after the limit changed but before
`206da0f98`, and 1,192.752 s over two after the boundary. Even among
successes the old limit excludes long builds that now finish.

Compare the source hashes by path (`git ls-tree -r`, current paths only)
and propagate changes through the checked tree's reverse imports as above.
Use the main ancestor and the preceding successful w766 build in this
sample separately.
These are hypothetical starts, with no claim that those products were
available to the original jobs.

| Checked | Main ancestor | Changed / reached | Previous successful build | Changed / reached |
| --- | --- | ---: | --- | ---: |
| `1d50f3d393` | `206da0f98` | 158 / 593 | `5d49601faf` | 18 / 301 |
| `b9c20cc8a6` | `9f5d3cb7c8` | 165 / 594 | `1d50f3d393` | 30 / 351 |

The same comparison for `ad7e2d903d` from `4ace32fcb9` gives 4 / 293,
and for `a411c8612e` from `5760d17b6b` gives 29 / 189. Main can be much
closer than a stale work entry but still require most of the build in
w766. Include replacing a stale broad build in the comparison, charging
its upload and retained bytes. The earlier one-entry rule would not allow
keeping multiple generations.

### Cold control

[Run 50554184953](https://github.com/Ming-Research/Whitefoot/actions/runs/50554184953/job/155989766905)
used workflow `4fc2aaa0a` on `206da0f98`, Lean 4.35.0, four Xeon 6973P-C
processors. The six stages in driver order took 3.46, 871.15, 2.59, 3.82,
26.56 and 3.69 s, each exit 0. The build used 3,106.78 user and 175.00
system seconds, exceeding its 290 s wall budget. All 624 modules built,
with 528 C objects, 479 module libraries and one shared link. The axiom
check counted 7,316 active and 75,481 draft declarations. The theorem
table had 254 proved and 253 open. All 47 run and 44 accept cases passed,
with 10,000,493 arrivals and 9,999,992 repeated decisions. Syntax gave
zero differences on 3,445 cases.

The build peak was 10,640,367,616 of 14,611,800,064 bytes, leaving
3,787.45 MiB. All stages met the memory criterion. Sampling every half
second saw 10,611,068,928 bytes at 343.4 s. At the largest anonymous
memory sample, half a second earlier, four Lean processes were active.
`FirstCaseDivisionWalk`, `FirstCaseWalk`, `OverlapCaseWalk` and
`OverlapCaseProof.Judged` showed 2,760, 2,725, 1,813 and 1,704 MiB
anonymous respectively. The largest sampled individual RSS high water
mark was 4,985 MiB for `FirstCaseWalk`. The observed overlap matters to
headroom. This cannot identify the processes at the 12-19 historical
peak from the earlier study.

The [availability check](https://github.com/Ming-Research/Whitefoot/actions/runs/50554184953/job/155989766664)
found neither the exact main key of `6fcc83c08` nor the work key of
W1272. The [original work save](https://github.com/Ming-Research/Whitefoot/actions/runs/49684467254/job/153042075900)
was `0adbfe6619`. Taking that tree as seed reproduces the 310 / 520
source counts for `119e8805b`.

The exact main parent was too late for the original restore. On December
16 the [work lookup](https://github.com/Ming-Research/Whitefoot/actions/runs/49785406650/job/153379042539)
matched at 11:25:38 UTC. The [main job for
`6fcc83c08`](https://github.com/Ming-Research/Whitefoot/actions/runs/49783817244/job/153373596888)
saved key `200642e8…` at 11:28:35. It had restored `d7ddd763…`, the key
[saved at 11:08:30](https://github.com/Ming-Research/Whitefoot/actions/runs/49779386284/job/153358345901)
for `3a83e5c75`. Using that earlier main source gives 62 changed files
but 506 of 568 modules reached, including both `FirstCaseWalk` and
`SyntaxProof.Select`, compared with 520 from the work. The work's first
parent `d6583f055` would also reach 506. Only the later main save gives
158, omitting both. The logs establish the save order, not that a restore
would have found the older key or finished within 900 s. Both main jobs
recorded a cache save despite the final job failure.

### Follow-up trial inputs

Use the archived control from run 50554184953. To discover direct imports
without another permanent inventory, use the defining modules of constant
references in Lean's [editor data](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Server/References.lean#L206-L217).
Retain existing direct imports other than the draft root. Supplement them
where the remaining imports no longer supply a reference. This gives a
candidate only. Implicit instances, tactics and guards still need the full
build. Keep the resulting imports as ordinary source if the trial succeeds.
Use the original layout for this screen, before paying for a cold build
of another layout. Run original small and wide controls from the same seed.

### Restored controls and first import screen

[Run 50556208959](https://github.com/Ming-Research/Whitefoot/actions/runs/50556208959)
at `9a778959c` verified the cold archive's checksum and source before
each job. All four controls ran all six stages to exit 0, including
the axiom checks with the added declaration, the same 507 statements,
monitor counts and syntax verdicts. Every stage had swap disabled and
zero max, OOM and OOM-kill events.

| Job, edit | CPU | Predicted / built | Fixtures | Walks | Build / budget (s) | Spare (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 155996072503, View | Xeon 6975P-C | 545 / 545 | 112 | 7 | 619.83 / 290 | 4,168.36 |
| 155996072742, active theorem | EPYC 9V74 | 4 / 4 | 0 | 0 | 5.58 / 75 | 13,541.37 |
| 155996072742, draft definition | EPYC 9V74 | 94 / 119 | 113 | 7 | 289.05 / 75 | 10,480.72 |
| 155996072782, draft theorem | Xeon 8573C | 94 / 94 | 89 | 7 | 221.27 / 100 | 11,193.54 |

Only the definition rebuilt native targets, including the shared
library. The active theorem reached just its module, the active root,
`StandardAxioms` and `Conformance`. The theorem job then tried the
editor-derived import changes. The 45 edits predict a closure of four
for the draft leaf. Reject this first list. Build and runs exited 1.
`Lowering` derives `Lean.ToExpr` and `BoundContextSchedules` uses
`Lean.Elab.Command`, both absent after narrowing. `JoinHandlePositions`
failed to synthesize instances at comparisons of counts and frames.
Try importing Lean in the first two and `Whitefoot.WalkClosure` where
the latter needs the instances derived there. Keep the original tests.

### Replaying two consecutive wide builds

The engine records confirm that `5d49601faf`, `1d50f3d393` and
`b9c20cc8a6` were successive passing fast proof checks of W766.
To check the projection above, rebuild `1d50f3d393` from the archived
control, its main ancestor. Use the successful result as a seed for
`b9c20cc8a6`. Compare against a compatible main or old work cache where
available. Include the time and size of saving a replacement. Log each
cache match and never treat an unavailable entry as a comparison.

### Direct fixture imports and the first work replay

[Run 50557691710](https://github.com/Ming-Research/Whitefoot/actions/runs/50557691710)
at `6e54e412a` used four Xeon 6975P-C processors per build job.
[Job 156000764629](https://github.com/Ming-Research/Whitefoot/actions/runs/50557691710/job/156000764629)
applied the corrected imports in 46 fixtures. The six stages passed on
that seed and each edit, with the cold control's inventories, monitor
counts and verdicts, and the additional declaration on each edit. All
stages met the memory criterion.

| Edit | Predicted / built | Fixtures | Walks | Build / budget (s) | Spare (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Change imports | 90 / 90 | 89 | 7 | 210.26 / 100 | 10,985.07 |
| Draft theorem | 4 / 4 | 0 | 0 | 5.48 / 100 | 13,134.30 |
| Draft definition | 4 / 119 | 113 | 7 | 235.94 / 100 | 10,754.33 |

The theorem rebuilt the module, draft root, axiom check and theorem
checker. The definition still relinked the shared library. The source
classifier missed 115 modules. Reject direct imports alone for the
compiled edit. The [temporary workflow at the measured revision](https://github.com/Ming-Research/Whitefoot/blob/6e54e412a05e4bb7040326418a36eb0be97f16b9/.github/workflows/tmp-lean-rebuilds.yml)
contains the import replacements. The 2026-12-16 and current screens
agree on which edits still rebuild the walks.

[Job 156000764766](https://github.com/Ming-Research/Whitefoot/actions/runs/50557691710/job/156000764766)
restored the `206da0f98` control into `1d50f3d393`. The 158 changed
sources gave 593 predicted and 593 built of 643 modules, including all
119 fixtures. The six stages passed. The build took 725.16 s against
290 s and left 5,199.14 MiB spare. Packing the result took 6 s and
uploading the 511,935,015-byte artifact took 5 s. These are artifact
costs. The [lookup job](https://github.com/Ming-Research/Whitefoot/actions/runs/50557691710/job/156000764397)
found both the old w766 build and the exact main ancestor of the next
checked commit, `9f5d3cb7c8`. Try both and the archived recent work
result, always from independent directories on one host.

For storage scale, the engine's fast checks with a main ancestor at
or after `80de6beda` and jobs created by the report time above include
131 successful wide checks on distinct commits in 31 works, 23 with
more than one and a maximum of 15 in one. Saving by commit on every
success would permit 131 saves in that sample. The sequence of hits,
evictions and thus broad builds would itself change under that policy.
The count is not a prediction of storage consumed.

### Completed steps of run 50559224534

The engine cancelled the [workflow](https://github.com/Ming-Research/Whitefoot/actions/runs/50559224534)
at 25 minutes, during a second cold build and a replay from main.
Neither command has a result. The old work replay scheduled after main
never started. The following steps at `e19624753` had already finished,
including their checks of all six exits, swap, events and spare memory.

The [layout job](https://github.com/Ming-Research/Whitefoot/actions/runs/50559224534/job/156005703416)
combined the active, draft and fixture roots in one precompiled library,
keeping the two model roots, all fixture submodules and the same direct
imports as above. On four Xeon 8573C processors the cold build produced
623 C objects and 613 module libraries, up by 95 and 134 respectively.
The archived seed was 517,451,578 bytes against the control's 497,191,183.
It took 9 s to pack and 4 s to upload. The build cap was 14,611,800,064 B.

| Edit | Predicted / built | Fixtures | Walks | Build / budget (s) | Peak (B) | Spare (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Cold | — / 624 | 113 | 7 | 1,012.36 / 235 | 10,568,749,056 | 3,855.75 |
| Active theorem | 4 / 4 | 0 | 0 | 6.37 / 100 | 422,248,448 | 13,532.21 |
| Draft theorem | 4 / 4 | 0 | 0 | 7.36 / 100 | 542,728,192 | 13,417.31 |
| Draft definition | 4 / 7 | 0 | 0 | 10.80 / 100 | 1,535,356,928 | 12,470.67 |

The cold six stages took 4.03, 1,012.36, 3.08, 4.83, 31.20 and 4.43 s.
All four checks reproduced the control inventories and verdicts, with
one more declaration in the respective model for each edit. The draft
theorem's build fell from 221.27 to 7.36 s on the same CPU model. The
definition still triggered a shared link. Beyond its four predicted
modules it reached `Conformance`, `Runs` and `Syntax`. The price of
precompiling both models includes this new edge to the active checker.
The cold control was on a different CPU model.

The [cache job](https://github.com/Ming-Research/Whitefoot/actions/runs/50559224534/job/156005703151)
restored both the old work and exact main ancestor at the normal path,
moving the first directory aside before the second restore. Those actions
took 6 s for 417,599,725 B and 8 s for 502,846,307 B. Two independent
restores in one job are possible. The source records come with the
builds, so this comparison downloads both.

On `b9c20cc8a6`, the same CPU model and processor count as the original
EPYC 7763 job, the archive of the preceding successful `1d50f3d393` replay
took 7 s to download. The 30 changed files predicted 351 of 644 modules.
The build took 765.50 s, built 359 including all 119 fixtures and left
5,683.40 MiB spare (peak 8,653,361,152 of 14,612,836,352 B). The original
old work restore took 5.28 s from the start of the action to the matched
key message, with 600 modules built in 1,159.558 s. The build difference
of 394.06 s exceeds the preceding replay's 11 s packing and upload plus
the 7 s download. The artifact transfer is a proxy for cache costs.
With the completed products in place a repeat built zero modules in
0.67 s and left 13,808.99 MiB spare. It still ran all six stages,
including 37.96 s for the cases. Both checks reported the same 519
statements, 258 proved, 261 open, and zero syntax differences on 3,446
cases. A refresh can avoid much of this repeated work even when the
classifier still calls the first restore wide.

For comparison, W1178's [first](https://github.com/Ming-Research/Whitefoot/actions/runs/49800251079/job/153430248656)
and [second](https://github.com/Ming-Research/Whitefoot/actions/runs/49803263540/job/153440667076)
checks of the same proof tree each restored the old 444,914,218 B entry,
predicted 245/568 and skipped saving. The builds took 384.255 and 396.452 s
on Xeon 6975P-C. No work entry can help a new work's first check.
[W1402](https://github.com/Ming-Research/Whitefoot/actions/runs/49828003879/job/153528106188)
spent 10.17 s restoring the older main key `54073292…`, 385.64 s building,
and 7.69 s saving its work copy, from the action starts to the key messages.
The [merge check](https://github.com/Ming-Research/Whitefoot/actions/runs/49825127362/job/153518227462)
had skipped saving. An engine check before merge does not publish main's
cache. A change to fast work selection cannot make such an entry available.

### Two changes close to the time boundary

All five jobs below restored the same main key `f5af33e0…` and reported
six changed sources. Compare the classifier's estimate with the count
of distinct Lean modules on the `Built` lines. Each job passed, relinked
`Whitefoot:shared` and built every one of the 113 fixture modules.

| Work and run | CPU | Predicted / total | Built | Estimate / full (s) | Build (s) |
| --- | --- | ---: | ---: | ---: | ---: |
| [1352, 50557636251](https://github.com/Ming-Research/Whitefoot/actions/runs/50557636251/job/156000590811) | EPYC 9V45 | 98 / 626 | 123 | 229.019 / 696.430 | 236.407 |
| [1352, 50558218241](https://github.com/Ming-Research/Whitefoot/actions/runs/50558218241/job/156002459649) | EPYC 7763 | 98 / 626 | 123 | 229.019 / 696.430 | 404.293 |
| [1352, 50559050631](https://github.com/Ming-Research/Whitefoot/actions/runs/50559050631/job/156005143365) | EPYC 9V74 | 98 / 626 | 123 | 229.019 / 696.430 | 374.621 |
| [1351, 50558770787](https://github.com/Ming-Research/Whitefoot/actions/runs/50558770787/job/156004232959) | Xeon 6975P-C | 99 / 627 | 124 | 229.450 / 696.861 | 300.786 |
| [1351, 50559424319](https://github.com/Ming-Research/Whitefoot/actions/runs/50559424319/job/156006354237) | Xeon 6975P-C | 99 / 627 | 124 | 229.450 / 696.861 | 299.598 |

In the last W1352 job, `SecondCaseWalk` took 8.4 s and the existing
`OwnershipCounterexamples` and `OwnershipTargets` each took 62 s.
The path from the draft root through `Lowering` and `OwnershipCases`
reaches the former directly and the latter through `OwnershipProbes`.
Neither needs this case's proofs. In the last W1351 job the two roots
finished 240 s apart, with `Provisional` taking 3.4 s and `TypeInterface`
27 s. That interval includes many concurrent jobs. Both works change
`arrayFilledRow` in `SecondCase`, called by `Provisional`. That import
must stay. The chapter 6 examples in `TypeInterface` need the type
lemmas including `ScopeTypes`, not the second case.

Replay the last commit of each work from separate copies of their common
main parent `34717bfb1` with the combined layout. Update the direct imports
in `MemberSteps` and `TypeInterface` for the new examples since `206da0f98`.
Check actual fixture names, particularly the two ownership fixtures, the
walks and the genuine dependency above. Keep the classifier and budget
question with #1432.

To fit the engine's 25 minutes, separate the interrupted main restore,
the two real edits and the same-host definition comparison. For the
remaining controlled cold and View measurements, run only the complement
of an existing sample on its CPU model. Keep repeated matches to show
variation and report any unmatched cases separately.

### Compiled edit, wide edit and main restore

[Run 50562358198](https://github.com/Ming-Research/Whitefoot/actions/runs/50562358198)
at `21df31f62` completed three comparisons. Each of these passed the
six stages with the corresponding control's inventories and verdicts,
at least 2,048 MiB spare per stage, swap off and zero memory events as
defined above. Two other jobs found no complementary CPU and did no build.

| Job, input | CPU | Predicted / built | Fixtures | Walks | Build / budget (s) | Peak (B) | Spare (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [156015598607](https://github.com/Ming-Research/Whitefoot/actions/runs/50562358198/job/156015598607), direct imports, separate libraries, draft definition | EPYC 9V45 | 4 / 119 | 113 | 7 | 215.52 / 75 | 3,236,171,776 | 10,849.63 |
| Same job, same imports, combined, draft definition | EPYC 9V45 | 4 / 7 | 0 | 0 | 7.93 / 75 | 1,029,947,392 | 12,953.65 |
| [156015598915](https://github.com/Ming-Research/Whitefoot/actions/runs/50562358198/job/156015598915), combined, View | Xeon 6975P-C | 538 / 538 | 105 | 7 | 543.06 / 290 | 10,703,314,944 | 3,446.08 |
| [156015598881](https://github.com/Ming-Research/Whitefoot/actions/runs/50562358198/job/156015598881), W766 `b9c20cc8a6` from main | Xeon 6975P-C | 594 / 594 | 119 | 7 | 721.03 / 290 | 9,277,194,240 | 4,806.14 |

In the first job the separate-library seed took 183.54 s to update
for the imports before editing the definition. The combined library
cut the definition rebuild by 96.3% on that host. Both edits built one
C object, one module library, one shared library and one executable.
The difference is in what must load the changed library. The View
rebuild fell from 619.83 to 543.06 s on the same model of CPU. Both
View runs built 429 draft modules and no native targets. The seven
fewer fixtures do not by themselves account for the wall time difference.

For W766, restoring the exact main ancestor took 12 s. It saved only
six module builds over the old work entry (594 against 600) and built
226 C objects against the recent work replay's 17. Its 721.03 s on
Xeon cannot be compared as a speed ratio to either EPYC time. Choosing
main first would also lose the reuse in the W505 example. In contrast,
in W1337's [fast](https://github.com/Ming-Research/Whitefoot/actions/runs/49821386444/job/153504443091)
and [formal](https://github.com/Ming-Research/Whitefoot/actions/runs/49825127362/job/153518227462)
checks of the same proof tree, main predicted 239 against the work's
535 of 570. Neither priority always picks the closer source.

Within the earlier sample of 131 passing wide checks, order all recorded
fast proof builds for each work by job creation time and run number.
Of the next observations after those successes, 101 were wide (64
passed, 37 failed) and six were narrow. Of the 101, 93 had a different
main ancestor. Creation order alone does not show that the preceding
result was available in time or would have been a close match.

The [real-edit job](https://github.com/Ming-Research/Whitefoot/actions/runs/50562358198/job/156015598867)
failed preparing `34717bfb1`. The new example at line 191 of the original
`Fixtures/TypeInterface.lean` calls `SourceRecord.program_format` from
`Whitefoot/TypeProof/SourceFormat.lean` line 105. Include this direct
dependency and repeat the failed comparison. No edit in that job ran.
Also check the active leaf with the same definition probe, in case
the extra native links reach fixtures. For work-cache selection, try
exact main, then exact work source, latest work and compatible main
with small isolated marker entries. Require both exact preferences
and no match from another work, including work 10 for work 1.

### Matched cold builds and the active definition

[Run 50563901809](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809)
at `1d51f97cc` supplied the missing cold build on each CPU model.
Both used four processors, the same `206da0f98` source and Lean 4.35.0.
Two other jobs skipped building on models without a matching sample.
All measured commands below exited 0, with at least 2,048 MiB spare,
swap off and zero max, OOM and OOM-kill events at every stage.

| Cold job | Xeon | Layout | Build / budget (s) | Six stages (s) | Peak (B) | Spare (MiB) |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| [155989766905](https://github.com/Ming-Research/Whitefoot/actions/runs/50554184953/job/155989766905) | 6973P-C | Original | 871.15 / 290 | 911.27 | 10,640,367,616 | 3,787.45 |
| [156020417857](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809/job/156020417857) | 6973P-C | Combined | 776.65 / 290 | 814.37 | 9,564,557,312 | 4,813.42 |
| [156020417784](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809/job/156020417784) | 8573C | Original | 984.93 / 235 | 1,032.06 | 10,211,745,792 | 4,196.22 |
| [156005703416](https://github.com/Ming-Research/Whitefoot/actions/runs/50559224534/job/156005703416) | 8573C | Combined | 1,012.36 / 235 | 1,059.93 | 10,568,749,056 | 3,855.75 |

Each cold build produced 624 Lean modules. The new jobs reproduced
the earlier object and module library counts for their layouts, both
declaration counts, all 507 statements, cases and monitor totals.
The combined builds took 10.85% less and 2.78% more respectively, both
inside the 10% cost limit. With one sample of each layout on each model,
there is no consistent cold speedup. All builds fit 1,260 s. Whole jobs
with just one cold check took 950, 852 and 1,062 s in table order, within
24 and 30 minutes. The fourth job continued to other trials and was
cancelled. Its six-stage total excludes setup and transfer.

[Job 156020417814](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809/job/156020417814)
applied the same definition to `WhitefootProof.SealingSound` on four
Xeon 8573C processors. It checked 7,317 active and 75,481 draft declarations
with the same results on all other checks. The original built four
modules in 6.35 s (13,336.38 MiB spare). The combined library also built
`Runs`, `Syntax` and `Theorems` for a total of seven in 9.84 s (12,789.88
MiB spare). Neither reached any fixture. The extra 3.49 s in this pair
is a cost of sharing native code across the two models in this example.

### Two second-case edits with the combined library

[Job 156020417812](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809/job/156020417812)
applied the [updated imports](https://github.com/Ming-Research/Whitefoot/blob/1d51f97cc9f0cc8fd6f50d12fd82409bbc1669bd/.github/workflows/tmp-lean-rebuilds.yml)
and built the common parent on four EPYC 7763 processors. Each edit
started with its own copy of that result. The build cap was 14,612,836,352 B.

| Input | Predicted / built | Fixtures | Build / budget (s) | Peak (B) | Spare (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `34717bfb1` from the combined seed | 389 / 391 | 88 | 642.48 / 235 | 7,035,871,232 | 7,225.96 |
| W1352 `a0e144436` | 36 / 38 | 27 | 144.58 / 125 | 2,740,166,656 | 11,322.66 |
| W1351 `0289474b5` | 37 / 39 | 27 | 161.29 / 125 | 9,347,424,256 | 5,021.49 |

Both edits checked 508 statements, 257 proved and 251 open. The active
check counted 7,316 declarations. The draft counts were 77,050 and
77,044 respectively. The same 91 monitored cases gave the control totals
and all 3,446 syntax judgments agreed. Compare the module sets with the
[original jobs](#two-changes-close-to-the-time-boundary) on those commits.
Both fell by 86 fixtures. Neither rebuilt `Lowering`, `OwnershipTargets`,
`OwnershipCounterexamples` or `TypeInterface`. Each still rebuilt
`Provisional` and all seven walk modules. The original runs on those
commits used different CPU models from the replay.

### Lookup order with multiple entries

[Job 156020417476](https://github.com/Ming-Research/Whitefoot/actions/runs/50563901809/job/156020417476)
saved one marker under a main key, two under source-specific keys
for work 1, and one for work 10. All were on the same trial branch.
Five lookups with `actions/cache/restore@v4` matched the expected keys.
An exact main entry beat an exact work entry. With no exact main match
the first work source still found its own entry. A third source found
work 1's second entry even though work 10 had that third source.
A different work and a request with no work number both found main.
This checks ordering and delimiters. It measures neither production
cache retention nor transfer cost. A key per source would allow several
entries per work, changing the [current policy](proof-build-cache.md#a-fast-build-shared-within-one-work).

### Can the ownership probes read just the first execution?

Follow imports from `Fixtures.OwnershipAtomicRealizesWalk` through
`OwnershipAtomic`, `OwnershipStrands` and `FirstCase` to `Provisional`.
The first-case probes use `Fixture.codeOf` for other programs. The two
ownership fixtures use only `FirstCaseProbe.sp` and `firstMachines` from
those probes. The latter uses `picked`. Try moving these three definitions
unchanged into a single fixture importing `Whitefoot.FirstCase` and read
it from both consumers. Keep the dependency of `Provisional` on
`arrayFilledRow` and every guard and proof.

Isolate the W1352 edit of `Whitefoot/SecondCase.lean` on the combined
`206da0f98` seed. The original file is byte-identical to the one in
`34717bfb1` (blob `3e493e849`). Use that one changed file from
`a0e144436` (blob `47b11f619`) before and after extracting the definitions
on one host. Use independent copies of the seed, measuring the extraction
separately. Require the control to rebuild all seven walks, the candidate
to rebuild none, both to rebuild `Provisional` and the candidate to take
at least 10% less build time. Apply the same six-stage, memory and
inventory criteria, allowing one additional fixture. This isolates the
edge without repeating the two whole edits or the wide parent rebuild.

### Sharing the first execution

[Run 50566242061](https://github.com/Ming-Research/Whitefoot/actions/runs/50566242061/job/156027704160)
at `b51308359` ran the comparison above on one four-processor Xeon
6975P-C with Lean 4.35.0. The job verified both source blobs and the
digests of the layout patch and products. The cap was 14,316,793,856 B.

| Input | Predicted / built | Fixtures | Walks | Build / budget (s) | Peak (B) | Spare (MiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Array row, original edge | 35 / 37 | 27 | 7 | 105.33 / 100 | 2,881,183,744 | 10,905.85 |
| Extract the three definitions on the unedited seed | 18 / 22 | 17 | 7 | 94.75 / 100 | 2,932,760,576 | 10,856.66 |
| Array row, shared execution | 23 / 25 | 15 | 0 | 32.33 / 100 | 1,317,662,720 | 12,396.94 |

The two array edits built the same five draft modules and the same
native targets by count (eight module libraries, two objects, two
executables and one shared library). Both built `Provisional`. Removing
the edge to the whole first-case fixture saved twelve fixture builds
and 73.00 s (69.31%) on this input. The one-time extraction itself
rebuilt the walks. Keep the shared execution.

Every stage exited 0 in all three checks, with swap disabled, at least
2,048 MiB spare and zero max, OOM and OOM-kill events. The two edits
checked 7,316 active and 75,490 draft declarations. The unedited
extraction checked 7,316 and 75,481. All three reported 34 active and
159 draft blocks covered, 507 statements (254 proved), matching
conformance, 47 expected exits, 44 accept cases without a stuck stop,
31 chapter 12 and 27 L4 transcriptions in agreement, 10,000,493 arrivals
with 9,999,992 repeats, and zero differences on 3,445 syntax cases.

## Implications for implementation and #1432

Use direct fixture imports and the combined precompiled library. Keep
the model roots separate as the two inventories the axiom check reads.
The [definition comparison](#compiled-edit-wide-edit-and-main-restore)
shows what the library change buys beyond direct imports. Splitting
by proof directory would misplace executable data and lemmas the
fixtures import. A second inventory of native modules would have to
follow those dependencies as they change. Even with direct imports,
new uses need their defining modules. For example, relative to the
tested parent, `1ae7267a7` adds six examples to `Fixtures/TypeInterface.lean`
using theorems in `Whitefoot/TypeProof/Capabilities.lean` (lines 499–607).
The trials above predate these examples.

For fast builds, the [EPYC comparison](#wide-builds-on-epyc-7763)
and the [work replay](#completed-steps-of-run-50559224534) support
refreshing successful broad builds within a work. The replay saved
241 module builds compared with the original restore. Main saved six.
There is no evidence for always preferring main or for downloading two
builds on each check. Keeping builds by Lean source permits an exact hit
after returning to an older source. It also increases the number of
eligible saves and can displace other builds. The replay measured a
benefit for one work, not the net effect on all works sharing the cache.
The choice of how many entries to allow remains separate from the layout.

For limits, keep the [cold pairs](#matched-cold-builds-and-the-active-definition),
the [View comparison](#compiled-edit-wide-edit-and-main-restore), the
[two real edits](#two-second-case-edits-with-the-combined-library)
and the isolated edit above distinct. The least spare memory of the
combined cold and View checks was 3,446.08 MiB on View. These samples
do not establish the peak on every processor or on later proof trees.
The [historical runs](#existing-hosted-evidence-checked-on-2026-12-19)
separate the two formal main restores from the fast EPYC population.
Use completed command exits and processor-specific observations for
budgets. The 1,225.946 s EPYC build is relevant to the 1,260 s deadline
even though a different starting point helped the next check. A source
prediction can still miss native dependencies. Record predicted and
actual counts separately on the implementation revision.

### Separate the shared array operations from the example

The [isolated edit](#sharing-the-first-execution) changed the array
operation itself. A different edit, such as the change to
`secondCaseUnboundTree` in `d2969d7e1`, changes only the example.
On `2506fe9d1`, `Fixtures/Provisional.lean` reads `arrayFilledRow` and
`directSubscript` from `Whitefoot/SecondCase.lean`. The row calls
`arrayCount`, which `SecondCaseState` also uses. These three definitions
at lines 110–139 need no program bytes, tree or example parameters.

Apply the reverse-import calculation above to that tree with the 46
fixture import changes from `1d51f97cc`, the additional `Capabilities`
import and the shared first execution from `b51308359`. Compare with
one new draft module `Whitefoot.ArrayRows` containing the three
definitions unchanged, importing `Literals`, `TypeCells` and `Value`
under `Whitefoot`. Include it in the draft root and import it from
`Whitefoot.SecondCase` and `Fixtures.Provisional`. Give the latter
`Whitefoot.Rows` and `Whitefoot.OpTable` in place of the example.
`Fixtures.Rows` needs `Whitefoot.FirstCase` for `firstCaseTyping` at
line 182. These are proposed source dependencies.

| Edit | Reached before | Reached after | Fixture modules before / after |
| --- | ---: | ---: | ---: |
| Example only | 26 of 633 | 13 of 634 | 15 / 2 |
| Shared array operations | 26 of 633 | 27 of 634 | 15 / 15 |

The counts include the edited module and the fixture root. Only
`Fixtures.SecondCase` and the root remain on the example's fixture path.
The extra module on the shared path is the cost of separating the
dependencies. These are graph predictions, with no timing claim.

On the implementation, check two independent restores with the same
six-stage and memory criteria. Add the theorem probe to the example
alone. Require the second-case fixture to rebuild and `Provisional` to
stay out. Separately change only the shared `arrayCount` body to the
alternative in `0289474b5`. The diff of the original file against
`2506fe9d1` changes just this definition and its comment. Require both
consumers and their dependent second-case fixture to rebuild. Reject
either edit reaching the ownership walks. Retain the array equality
proof, full root inventories, guards and case judgments throughout.

### Checking source-specific work caches

[Run 50570556314](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314)
at `96946f371` used the fast workflow's key construction, restore order,
stage classification and save conditions with small marker archives on a
trial branch. The [seed job](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041282038)
could not save the second source under the old immutable key and restored
the first marker. It saved several source-specific entries with cold and
wide stage logs, including a newer work 10 entry for work 1's third source.
The new policy selected these entries:

| Probe | Matched entry | Save |
| --- | --- | --- |
| [Exact main and exact work](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345432) | Exact main | Skipped |
| [Return to the work's first source](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345438) | First source, ahead of the newer compatible work entry | Skipped |
| [Third source, narrow build](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345564) | Newest compatible entry of work 1 | Skipped |
| [Third source, wide build followed by a failed proof step](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345444) | Newest compatible entry of work 1 | Skipped |
| [Work with no own entry](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345445) | Compatible main | Skipped |
| [Different Lean configuration](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345428) | None | Skipped |
| [No work number, wide build](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556314/job/156041345424) | Compatible main, with no work key emitted | Skipped |

These jobs exercise cache selection and save eligibility, with a staged
shell command emitting representative proof logs and exit codes. They do
not measure runner-wide cache displacement from full-sized entries.

### Integrating with the current proof tree

The first [combined job](https://github.com/Ming-Research/Whitefoot/actions/runs/50568775759/job/156035594457),
at `b4c0d6120`, exited 1 in `proof-build` after 811.98 s. `FragmentRelations`
had relied on the draft root to supply `PlaceKind`, `PlaceCtx` and
`statedFailure`. It now imports `Whitefoot.Contract` directly. The next
[combined job](https://github.com/Ming-Research/Whitefoot/actions/runs/50570556280/job/156041282100),
at `96946f371`, passed coverage and reached the two fixture examples that
arrived with the constant-evaluation proof. On EPYC 7763, `proof-build`
exited 1 after 1,157.82 s because `TypeInterface` could not see
`constEvalTyped` and `interfaceConstantsTyped_of`. Its four subsequent
commands also exited 1. `TypeInterface` now imports
`Whitefoot.TypeProof.Constants` directly. These builds are failed import
checks, outside the cold-build timing comparisons.

[Run 50572614298](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298)
checked `ba227931a` (proof tree `3cb70dda77553a58d3b781cb17b618199021eac6`)
against its original-layout main source `1f77c71a9`. The combined cold job
used Lean 4.35.0 and four processors. It started with no restored products.
The Lake configuration hash was
`a74721c5951e50dd906eab37b79cb21df096fd0536fe7d9521e5a6a5204183d9`
and the Lean source hash was
`789dedd8b9dd035c549b97f5d5dba93d0bcf264120b9393ef4ebc0cfefb460ea`.
The independent restores read the cold job's 534,204,159-byte archive,
SHA-256 `8f4288c8a48d0c8f10315754c75f40f8468217cfd2d46d280d14a9d995e274dc`.
The original layout restored its exact main build, whose source record's
Git blob is `caca7b0da59806d566b5def0125251d2d1334e13`.

| Job | CPU | Predicted / built | Fixtures | Build / whole job (s) | Build peak (B) | Build spare (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [Original exact restore](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156047792325) | EPYC 7763 | 0 / 0 | 0 | 0.70 / 90 | 137,240,576 | 13,805.00 |
| [Combined cold](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156047792641) | Xeon 6975P-C | all / 638 | 115 | 766.21 / 852 | 10,865,262,592 | 3,291.64 |
| [Active theorem](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621517) | Xeon 6975P-C | 4 / 4 | 0 | 4.56 / 108 | 396,931,072 | 13,275.02 |
| [Active definition](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621516) | EPYC 9V74 | 4 / 7 | 0 | 8.55 / 98 | 1,197,760,512 | 12,793.61 |
| [Draft definition](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621557) | Xeon 6973P-C | 4 / 7 | 0 | 8.63 / 85 | 1,028,526,080 | 12,954.02 |
| [Example theorem](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621535) | EPYC 9V45 | 13 / 13 | 2 | 60.80 / 135 | 7,462,060,032 | 6,819.51 |

All six commands in each listed job exited 0 with swap disabled, zero
`max`, `oom` and `oom_kill` events and at least 2,048 MiB spare at every
stage. The cold job ran 637 C object jobs, 627 module link jobs, one
shared library link and five executable links. The active definition
reached three checker modules beyond the theorem edit (`Runs`, `Theorems`
and `Syntax`). The example theorem rebuilt `Fixtures.SecondCase` and the
fixture root. `Fixtures.Provisional` and the seven ownership walks stayed
out. These job times are individual observations on different CPUs.

The [coverage and guard controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621539)
observed coverage exit 1 for an omitted `Fixtures.FloatVectors` import
and build exit 1 at a false guard appended to that same fixture while it
was omitted. Thus the glob still checks an unlisted fixture. The
[restored-artifact cleanup regression](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156047792498)
also passed. The [wide job](https://github.com/Ming-Research/Whitefoot/actions/runs/50572614298/job/156051621562)
reported six exits of 0, with 552 of 638 modules both predicted and built.
The build stage took 573.45 s on Xeon 6975P-C. At its peak cgroup memory
usage, the build stage had 5,128.11 MiB spare. The engine's
25-minute overall limit cancelled the step at its close, after the
checks printed their results. The draft theorem and alternate array
body likewise reached six zero exits in their respective jobs, but the
trial's text comparison failed where the wrapper's periodic progress
line landed in the middle of the model's section A output. The separate
inventory comparison agreed on the judgment summary and reported three
more draft declarations with the combined layout. A restored trial
repeats just these outstanding comparisons and lists the declaration
names in both layouts.

[Run 50575230547](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547)
restored the same archive in separate jobs. It captured each Lean
command's output separately from the wrapper's progress messages. The
following runs agreed with the cold build's judgment and monitor summary.

| Job | CPU | Predicted / built | Fixtures | Build / whole job (s) | Build peak (B) | Build spare (MiB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [Draft theorem](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547/job/156056000883) | EPYC 7763 | 4 / 4 | 0 | 8.09 / 99 | 550,305,792 | 13,411.07 |
| [Alternate array length reader](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547/job/156056000829) | Xeon 6975P-C | 28 / 30 | 16 | 72.50 / 250 | 7,490,224,128 | 6,510.32 |
| [Wide `View` theorem](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547/job/156056000947) | EPYC 9V74 | 552 / 552 | 107 | 672.38 / 766 | 10,013,691,904 | 4,386.08 |

Each job recorded six exits of 0, at least 2,048 MiB spare at each
stage, disabled swap and zero `max`, `oom` and `oom_kill` events. The
wide build exceeded its existing 205 s stage budget and completed
within the 1,260 s build limit. The array job also spent 104 s listing
declarations separately from the six checks. The proof tree since the
source-graph screen includes `WaitRestoration`, one more fixture
consumer of the provisional rows. The array edit built `Whitefoot.SecondCase`,
`Fixtures.Provisional` and `Fixtures.SecondCase` and reached none of
the seven ownership walks. The alternate proof still returns the
equality to `String.toNat?` and its job counted one fewer draft
declaration. The theorem probes each added one declaration.

The [module and declaration comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547/job/156056674917)
checked both layouts for the same model sources, aside from the
extractions. The active axiom check enumerated 7,316 declarations in
each. The original layout had 636 modules and 78,770 draft declarations.
The combined layout added `Whitefoot.ArrayRows` and
`Fixtures.FirstCaseExecution` and counted 78,773 draft declarations.
The difference consists of generated match declarations only. Lean
placed three private `Break.runK.match_1` declarations under `ArrayRows`
instead of `SecondCase`, and replaced `secondCaseParams.match_4` with
`secondCaseParams.match_7` and three `secondCaseParams._sparseCasesOn_*`
declarations. Both layouts reported the same theorem inventory of 508
statements, 273 proved, and the same conformance and syntax judgments.

The [later-main replay](https://github.com/Ming-Research/Whitefoot/actions/runs/50575230547/job/156056000683)
at `62febfc43` predicted 580 of 646 module builds from the cold archive.
On Xeon 6973P-C it exited 1 in the build at 599.49 s. The newly merged
`Fixtures.SecondCaseWalk` had relied on the broad fixture imports for
`frameRealizedB` and now imports `Whitefoot.WalkRealizes` directly.
This failed command is excluded from successful wide timings.

The [next cold check](https://github.com/Ming-Research/Whitefoot/actions/runs/50576468056/job/156059864760)
at `0e7c82eb1` compiled the walk on EPYC 9V45 and exited 1 after
755.92 s at `SecondCasePrefixes`, which needed the two loss-of-liveness
lemmas from `Whitefoot.PremiseWalk`. The second-case answer, realization
and ownership fixtures also refer directly to the comparison,
ownership and acceptance proofs. Their imports now name the modules
that define those lemmas. This failed build is outside the accepted
cold-build timings.

The [fast proof check](https://github.com/Ming-Research/Whitefoot/actions/runs/50577708606/job/156063715310)
at `9830df090` included the second-case ownership proof and passed all
six stages. Its cold build took 1,172.729 s against a budget of 235 s.
The job took 1,269 s. The other stages took 4.198, 3.480, 5.320,
36.369 and 4.955 s in coverage, theorem, conformance, run and syntax
order. This is a successful build close to the 1,260 s build limit
on the later tree, separate from the matched layout comparison.

## Lean's module system, 30 December 2026

Measured once each on a virtual machine with 32 threads and 92 GB, on main
`de7dcff8b2`, with `lake build +Whitefoot`, which holds the 3,080 files of the
model and no fixture. Both sides had the faster repeat removal in
`Theory.lean`. In each edit, `have _p : 1 + 1 = 2 := rfl` was put first in one
proof. Before each edit the build was complete.

| What was done | Before: seconds, files built | Module system: seconds, files built |
| --- | --- | --- |
| Build from nothing | 884, 3,080 | 846, 3,080 |
| Change the proof of `Part.root` in `Store.lean` | 748, 2,981 | 21, 1 |
| Change the proof of `PlaceAt.formationRoot_known` in `StateSource.lean` | 595, 1,701 | 22, 1 |
| Change the proof of `activationEnd_scope` in `Interpreter.lean` | not measured | 25, 1 |

Adding a theorem or changing a statement or definition still rebuilds the
files that import it.

`Fixtures/MemberClauses.lean` took 1,210 s in the kept record and 7.7 s once
`elimRows` found repeats by hash in compiled code. `elimRows_eq_hashed`
proves both forms equal.
