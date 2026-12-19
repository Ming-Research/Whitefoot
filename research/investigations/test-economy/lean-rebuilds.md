# How much of the Lean check depends on a proof edit?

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
| [50517971987](https://github.com/Ming-Research/Whitefoot/actions/runs/50517971987/job/155876834551) `027771bf5` | Xeon 6975P-C | `198a286c` | 19 | 351/624 | 368 | 0.206 | 444.10 | 6,891/13,653 |
| [50519011550](https://github.com/Ming-Research/Whitefoot/actions/runs/50519011550/job/155880085166) `c008aa642` | Xeon 8370C | `90293593` | 30 | 341/625 | 348 | 0.260 | 667.15 | 8,814/13,934 |

These are separate from the EPYC 7763 comparison. The job logs round
build seconds to two decimal places. The first and second jobs built
`Whitefoot.FirstCaseWalk` in 103 and 111 s respectively. Neither job
isolates the cost of a particular change. The second job covers the
`proof/` tree `75953bd821c64db4741ffb06ccadc8df1ec33415` at `1c1f22bd6`.
Keep the earlier common source for the controlled comparison.
