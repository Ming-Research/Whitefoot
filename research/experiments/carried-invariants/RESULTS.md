# First comparison on 2026-12-19

The [criteria](../../investigations/carried-invariants/README.md#where-each-comparison-runs)
precede the comparison. The small sweep falsified the allocation
hypothesis. A passing job establishes that the comparisons ran and
the checked answers agreed. Each growth criterion has its own result.

## Reproduction and controls

Run [50554392581](https://github.com/Ming-Research/Whitefoot/actions/runs/50554392581)
used `9e6e083fc975e7e60b4f67239fc9a894ed39d3a7` on GitHub's
`ubuntu-24.04`. The [temporary workflow](https://github.com/Ming-Research/Whitefoot/blob/9e6e083fc975e7e60b4f67239fc9a894ed39d3a7/.github/workflows/tmp-carry-extract.yml)
at that revision contains the commands, toolchains and inputs for both
jobs. The [earlier combined run](https://github.com/Ming-Research/Whitefoot/actions/runs/50517845141/job/155876282388)
reached the engine's 25-minute deadline. Its missing log leaves the cause
unknown. The split run sampled the real checker only at depths 0 through 4.

The [controls before the fixes](https://github.com/Ming-Research/Whitefoot/actions/runs/50554392286/job/155990406443)
at `3c9e89274` caught a lost call whose type was unknown, the loss of the
one eligible item below declarations with different binder counts and
34 stack expansions where the bound was 3. In the
[model job](https://github.com/Ming-Research/Whitefoot/actions/runs/50554392581/job/155990407365)
the self-test caught 57 mutations. [The graph tables](first-graphs.txt)
retain the synthetic rows, the individual growth decisions and the Lean
comparison. All 52 ordered item lists matched Lean. On the array of nodes
Lean visited three prefixes and the compiler's walk visited four. Both produced one item.
On the blocked fork, whole-graph pruning still visited all 65 prefixes.
The queue checked completions with the prefix's ancestors excluded and
popped three prefixes for the two items.

## Work at the fork

The empty fork took 2 to 20,477 prefixes in the original walk at depths
0 to 12. Pruning, suffix sharing, stack and queue each recorded one probe
after construction throughout. Their construction counter records
building reverse edges on each invocation, V + E or 5n + 3. Its first
step from 3 to 8 exceeds 1.2. The log marks
construction as unjudged, so the eight passing empty checks apply only
to consumption. Counting every counter against 1.2 rejects all four.
The counters also omit the initial reachability scan. One probe does
not imply constant total work.

For refusal, the graph tool sums the recorded counters, including setup
and any witness. The table gives the worst adjacent ratio from depth 4
through 16. A, B and C have identical results here because Dᵣ = 1.

| Method | K = 1 | K = 2 | K = 4 |
| --- | ---: | ---: | ---: |
| Stack | 1.217 | 1.200 | 1.176 |
| Queue | 1.303 | 1.298 | 1.300 |
| Saturated counts | 1.218 | 1.218 | 1.218 |

Of 27 comparisons, 21 exceed 1.2. Even the saturated count, which forms
no paths, adds exactly 22 units per level in these rows. It goes from
101 to 123 at depths 4 and 5. A failed ratio alone cannot establish
exponential growth. At K = 2 the stack goes from 160 to 192 and the
queue from 319 to 414. Both emit the first three paths on refusal.
At depth 16 there are 65,536 possible paths. The check uses their binary
ordinals to predict the witness without constructing the full list.

## Allocations in the checker

The [extraction job](https://github.com/Ming-Research/Whitefoot/actions/runs/50554392581/job/155990407639)
confirmed Rust `1.102.0-nightly (e25a27c33 2026-12-10)` in the scratch
copy. [The ten calibration rows](first-sweep.jsonl) retain both functions
and both variants. Each sample gives successful allocation requests,
requested bytes on the calling thread (a resize charges the new size)
and an empty elapsed-sample list. Enumeration and lifting are separate
samples. The walk starts with fresh state and includes derivation.
These readings cannot attribute a cost to any one operation within it.

For `pass`, one entry followed by two calls, M went from 2 to 4 to 8 to
16. Entry facts equalled M, goals and proved answers each equalled 2M,
and the nonzero derivation counters doubled at each step. The declaration
at depth zero is direct and contributes no nonempty path. The empty
variant had zero lifting requests, facts, goals and derivation work.

| Allocation counter | Depth 1 → 2 | 2 → 3 | 3 → 4 |
| --- | ---: | ---: | ---: |
| Enumeration requests | 2.415 | 2.192 | 2.069 |
| Enumeration bytes | 2.634 | 2.959 | 2.681 |
| Lifting requests | 2.010 | 1.998 | 1.999 |
| Lifting bytes | 2.329 | 2.242 | 2.216 |
| Walk requests | 2.229 | 2.453 | 2.915 |
| Walk bytes | 2.802 | 3.476 | 4.076 |

Five of the six series exceed 2.2 at least once. In particular, the walk
at depths 3 and 4 requested 1,458,161 and 5,943,897 bytes in 14,419 and
42,037 requests. These are adjacent ratios by depth. They give no
estimate of peak live memory or of elapsed time at greater depths.

## Evidence at boundaries

The pilot's negative request exited 101 on exactly the missing path,
wrong field and wrong outcome. The comparisons also detected changes to
a guard, order, point, outcome, repair, claim and mapping. The range case
asked one goal and declined it with `unformed=[RangeClause]`.

In [sharing.wf](inputs/sharing.wf), `repeat` passes one pair twice at
each call. Between calls it writes 31 to the left field. All replays
gave six proofs and refuted the left field at orders 5 and 7 at the
second call, with REL-6 and `31_u64 <= 9_u64`.

| Replay | Hits | Prefixes | Shortcuts | Theory calls | Literals |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reverse then restore order | 0 | 28 | 6 | 12 | 54 |
| Cache lists per type | 6 | 6 | 6 | 12 | 54 |
| Group equal goals within a batch | 4 | 28 | 3 | 6 | 27 |

These are draft answers. The comparison cannot establish the compiler's
first diagnostic, a verdict for carried kinds, or agreement through
range discharge, atomic exits, proof roots or certificate checking.
For graph arms without replay, equal downstream answers are inferred
from the ordered lists.

[The input rows](first-inputs.tsv) combine the small and indexed-store
tables. Input paths are in [list.tsv](inputs/list.tsv) at the run revision.
The two range controls had direct items only. The derived holder had
V = 19, E = 20, D = 3, M = 5 and Dᵣ = 3 at each of three sites.
Its first allowed K was 5 for A and 2 for B and C. Both this input and
`fixture-twice` detected all four dump mutations.

Indexed-store had 8,715 recorded calls on 363 roots and no declarations.
Caching once per type across those calls would save 75,557 of 78,651
prefix visits. This is an empty-work estimate. There were 257 skipped
positions and 1,185 written roots without a resolved type. Their counts
cannot establish complete source coverage. The `shapes` row is a failed
extraction. Its function name `apart` was reserved [FORM-3, GRAM-4],
so it supplied no forms. Its zeros carry no evidence.
