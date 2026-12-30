# Wide-match checking cost

## Question and prior criterion

Q140 authorizes investigating the cost of checking a wide `match`. The owner
has selected Q155 direction A2: retain unchanged-state reuse and make index
construction demand-driven. The previous full-index prototype's M5 results
below motivate this change. The next CI comparison uses the merge base of the
measured head with current main, a byte-identical base twin, and head. Builds
are separate from checks, and all performance measurement of this investigation
ran on the self-hosted i9-14900K through CI. That machine times nothing now: a
later comparison is a measurement on the NUC, and its numbers are not compared
directly with the readings below. No machine settings are changed.

Prior criterion for the next timing experiment, retained from the resumed draft
and recorded before running that experiment: for the same source
generator with 40, 80, 160, 320 and 640 arms, checking time must grow by no
more than 2.5 times at each doubling. Every corpus and conformance verdict
must remain unchanged. The existing eager closure and eager join are the
differential oracle for unchanged state transitions; the full uncached affine
index rebuild is the prototype's direct oracle. Retained derivations must satisfy the validators in
`compiler/src/semantic/tests/entailment.rs`. A faster incorrect or incomplete
answer rejects the proposal. An unchanged cubic work count or a doubling
above 2.5 rejects the scaling claim even if the largest input gets faster.

Compare unchanged base, a byte-identical base twin as a noise control, and
the prototype on identical inputs, interleaving their order and repeating
short runs. Start with the smallest sample and inspect its duration before
scaling. Measure builds separately. Time ordinary `--check` with counters
unset. Include the maintained generator's natural stage-3 interpreter and the
plain arm series. Historical M5 `nat.wf` and optional loop-wrapped inputs are
separate panels, not implicitly pooled with these current inputs. Record
machine, compiler and settings, all exit statuses, run order, spread, and
limits of attribution.

This task permits source reads and edits only: no local builds, checks,
formatting, tests or timing, no git staging or commits, and no approval-log or
specification edits. All executable validation listed below remains for CI.

## Scope and alternatives

[ENT-4] and [ENT-5] in the active specification define derivability and
join results, not matrix construction. [DIAG-2] requires retained valid
derivations. [MSR-4] fixes the query route and finite candidate order.
None of the proposed directions changes those rules.

1. A1, reduce join materialization: compute per-term information first and
   retain only rows or pairs whose joined result cannot be rederived.
   Keep forward flow, ordinary closure, affine queries, kills and snapshots.
2. A2, reuse demanded affine index entries for unchanged closed facts and
   ordered candidate images, including ordinary queries and certificates.
   Exact-vector lookup and lazy final-family traversal implement this direction.
3. B, demand-driven proof states: retain point/edge predecessors and answer
   obligations backward, memoizing bound queries; give affine queries and
   every MSR-4 step the same demand-driven treatment.

The prototype implements A2. A1's implicit-singleton join reduction remains
removed: real arms do not assign the series' constants and a join-local change
cannot reach the measured index hotspot. B remains a broader alternative.
Neither the selected implementation direction nor timing authorizes a change
to acceptance or selected derivation parents.

## Supplied evidence

The supplied artifacts are outside the repository. Their SHA-256 identities
allow CI to use the same bytes; they do not identify the revisions of the
old compiler binaries, which the TSV schema does not record.

| Artifact | SHA-256 |
| --- | --- |
| `nat-work-base.tsv`, before C2 | `202d5f61dff3b66d46e73abf06fedae558b043bc51bb41821cd773ed8953c0c2` |
| `nat-work-c2.tsv`, with C2 | `84b479c2adbaf67256337cae76f5954dd23544bc952f7d33bee1f66693ea3a6e` |
| `series-gen.py` | `d77434bb9fd46c6e1698fbd5d006033568cd437ea52ccae67567f6f913491e57` |
| `nat.wf` | `dc8c0e703bcf9df033d992a27c755f70407c46adbe23e2ab8fe97a91f4d39f71` |

The requester reports 0.24, 1.55 and 15.1 seconds on the Mac at 160, 320
and 640 arms: **6.46× and 9.74× per doubling**, local log2 slopes 2.69 and
3.28. This supports investigating a cubic term, but three times without
repeats do not establish an exponent or separate its causes. The reported
318-arm `loop { match }` interpreter checks in 7.6 seconds. Its different
arm bodies and joins make it another workload, not another series point.

The [counter schema](../../../compiler/src/semantic/entailment/work.rs)
identifies each analysis by process and run ID, then function, kind,
ordinal, metric and unsigned value. These files each contain one `run`
and one `numeric_op` analysis. A pass's interning subtotal includes input
closures and proof preparation; it is already included in the function
total. `parent_references` includes all join node families and interning
attempts. Occupied closure cells are not relaxation counts or elapsed time:
a cheap reconstruction of a recorded-closed view also increments them.

| Function / metric | Before C2 | With C2 |
| --- | ---: | ---: |
| `run`: joins / passes | 482 / 709 | 378 / 552 |
| `run`: evaluated = retained pairs | 247,524 | 155,976 |
| `run`: largest union rows / inputs | 54 / 2 | 38 / 5 |
| `run`: join parent references | 182,345 | 143,992 |
| `run`: interning within passes | 177,654 | 135,248 |
| `run`: total interning | 1,710,477 | 1,771,353 |
| `run`: closures / occupied cells summed | 5,167 / 1,942,393 | 5,918 / 2,183,788 |
| `run`: snapshots / occupied cells summed | 1,088 / 555,278 | 1,101 / 565,804 |
| `numeric_op`: joins / passes | 123 / 123 | 123 / 123 |
| `numeric_op`: evaluated = retained pairs | 658,870 | 658,870 |
| `numeric_op`: largest union rows / inputs | 125 / 1 | 125 / 1 |
| `numeric_op`: join parent references | 0 | 0 |
| `numeric_op`: pass / total interning | 10 / 25,155 | 10 / 25,155 |
| `numeric_op`: closures / occupied cells summed | 124 / 658,871 | 247 / 1,317,741 |

C2's `run` has 342 one-input passes, 200 two-input passes, nine passes with
three through five inputs and one empty pass. There is no 318-input join
in these counters. Its pair count falls 37.0%, yet total interning rises
3.56% and occupied closure cells summed rise 12.43%; only 7.64% of its
interning attempts occur inside join passes. Across the C2 file, joins
evaluate 1,180,099 pairs; `numeric_op` accounts for 55.83%. Total interning
is 2,703,433, with 301,889 (11.17%) inside passes. A reduction in join
parents alone cannot be asserted to solve the interpreter's elapsed cost.

The exact sum of `inputs * pairs_evaluated` is 244,043 for C2's `run` and
658,870 for `numeric_op`. These upper-bound the old pair loop's numeric
reads, since contradictions and absent bounds can skip reads; they exclude
proof lookups. Zero parent references rule out parent-vector construction
as `numeric_op`'s leading join cost. Its unchanged interning alongside
doubled closure counts also rules out treating every new closure count as
a newly executed cubic fixed point.

## Profile of the stage-3 interpreter's check

Observed on 2026-10-08 on the Apple M5 under the host lock: macOS `sample`
at 1 ms over the whole `whitefootc --check` of the stage-3 interpreter
written as `loop { match }` (`gen-out/nat.wf`, 318 arms), with the gate
compiler built from 05d8a4e08 (PR #270, C2 included). The checking thread
has 4,842 samples. Inclusive, 3,098 of them (64%) are in
`affine_l0_index`, every one called from `Reasoning::affine_target_proof`.
By top of stack, the leading entries are allocation and freeing (about
1,600 samples together), `affine_l0_index` itself (637), rehashing and
inserting into the `HashMap<Box<[AffineCoefficient]>, usize>` the index
builds (about 900), `affine::merge_scaled` (330) and `ClosedState::value`
(138). Join construction does not appear among the leaders.

`affine_target_proof` reuses a built index only when its `ProofContext`
carries a closed view that matches, which certificate checking supplies;
every other affine query rebuilds the index from all pairs of
`affine_l0_candidates` (every measure term with an image and every live
integer binding), hashing a boxed coefficient vector per pair. In a large
function that is a quadratic rebuild per query at points whose state has
not changed since the previous query.

So for this program the cost that matters is the affine query's index, not
the join: a fix confined to `join_at_once` cannot reach the 64%.

## Source attribution

Let A be input edges, U the union of active closure rows, r_i each input's
rows, and B the stored pairs needing new join proofs. The supplied series
has U proportional to A because assignments introduce distinct literals.

| Work at the base in `state.rs` | Scaling and evidence | Still unresolved |
| --- | --- | --- |
| Pair enumeration in `join_at_once` | Allocates and visits U² pairs, including diagonals: quadratic time and temporary space. | Wall-time share. |
| Per-input `value` and selected-proof lookups | Up to A reads per pair: O(A U²), cubic on the series. Passive literal bounds are present, so absence does not terminate those scans. | Actual read count and wall time. |
| Parent construction | Up to A `bound_proof` calls and A `JoinParent` entries for each of B non-reused pairs: O(A B). Union-only literals often have no common stored proof. | B is not separately reported; parent counts include other join families. |
| Interning | Attempts precede deduplication. Hashing, comparing and traversing a join node visits its A parents; passive bound proofs also intern implicit/transitive nodes. O(A B) parent work can coexist with only O(U²) unique join nodes. | Attempts are not unique nodes or CPU time; most `run` attempts are outside joins. |
| Input closures | Cache hits reuse an Rc; recorded closures reconstruct views; unseeded closure has cubic row products per round, while insertion and repair differ. Small r_i in the series can coexist with quadratic total scans/allocations over a growing global term inventory. | TSV does not split closure routes, rounds, products or input closure time. |
| Post-join closure | The complete store is marked closed; `close_with_row_pruning` can copy it and re-emit implicit bounds without a transitive fixed point. Universe selection still scans U² stored cells; later kills, facts and term growth can require closure. | No evidence establishes a cubic post-join fixed point on the series. |

Thus predecessor scans and parent work have cubic constructions; pair
enumeration alone does not. No supplied measurement ranks those phases in
seconds. The current timing panel compares total checking cost; the historical work
counts above do not establish phase durations or affine-cache hit rates. A
split of these costs would need a separately authorized profile or new
counters; the current protocol includes neither.

## Direction A1: reduce or demand the join locally

Keep the current source walk, C2 frontiers and per-edge induction, affine
images and MSR-4 order. Change construction behind `join_at_once` in two
possible stages:

1. Aggregate joined zero rows once. If implicit facts fix `t=c`, every
   non-contradictory input has `d_i(x,t)=d_i(x,Z)-c`; taking the maximum
   commutes with that shift. Compose the joined zero bound and implicit
   bound in one transitive proof; scan inputs for unresolved pairs.
2. Avoid storing rederivable cells: keep joined zero rows, residual pairs
   and common disequalities. Alternatively, retain immutable predecessor
   closures and memoize `max_i d_i(x,y)` per demanded pair and layer.
   Unknown, absent and derived cells must be distinct states of the view.

A sparse variant can omit implicit singleton rows algebraically. For
other pairs, compute per-term zero maxima and the first attaining input.
If both maxima have the same attaining input and its pair equals their
sum, it witnesses that the joined zero path is exact. This is sufficient,
not necessary; undecided pairs are computed exactly and retained when
tighter. Zero maxima alone lose correlation: inputs `x=y=0` and `x=y=10`
join to `x-y<=0`, whereas their independent intervals permit `x-y<=10`.

Common disequalities are separate: `x=-1` and `x=1` both imply `x!=0`
while their joined interval does not. For passive constants, a per-term
sorted union of predecessor intervals can decide which points every input
excludes; genuine retained exclusions still require all input proofs.
General explicit disequalities and implicit components keep exact treatment.

Sparse representation must update `ClosedState::cell`, the closed-store
marker, materialization, ordinary fallbacks and delivery enumeration
together. Deleting cells while retaining `ClosureRecord::Closed` is
incorrect. Before a kill, conclusions whose endpoints survive must remain
available even if their proof used a middle that dies. A lazy snapshot may
retain a frozen pre-kill view and answer surviving pairs there; deleting
the middle and only then searching loses those consequences.

A call-dependent zero bound cannot replace an ordinary pair unless its
ordinary alternative also survives. Full and ordinary aggregates and memo
keys must be separate, including the case of an input contradictory only
in the full layer and the resulting expanded-row pass. Proofs retain join
events, predecessor order, inventory revisions and support generations;
sharing numeric values alone is insufficient. A demanded pair's proof
must acquire its original join boundary before publication.

Affine canonical intersections and current-image rules remain unchanged.
MSR-4 step 6 still visits every eligible measure, datum and current-image
binding in source-allocation order: laziness changes the bound query,
not the candidate inventory. Deterministic finite traversal has no budget.

For K demanded pairs and retained-output cost R, joining can cost
O(A K + R) beyond input closure. With implicit singleton rows omitted and
a fixed number of obligations, the series' join can approach linear work;
whole checks may remain quadratic in inventory scans or snapshots.
Arbitrary relational inputs can require U² residual pairs with A parents
each. Stage 1 is local; stage 2 needs coordinated store/view and consumer
changes plus transition differentials. The existing design's rejection of
omitting arbitrary implied cells still applies until those consumers have
complete preservation arguments.

## Direction A2: demand the affine index

The owner selected unchanged-state reuse plus lazy construction after the M5
results showed that unchanged-state reuse recovered only about 10% of the
natural interpreter's check; that most queries meet a changed state is an
inference from that result, not a measured miss rate. `affine_query_view`
still forms the complete ordered candidate vector before closing, then keys
one function-local memo by retained closed-Rc identity and exact equality of
candidate terms and images, including constants, coefficients and atom IDs.
Candidate formation may intern terms or mint images; it must precede matching.
No new mutation/revision protocol is introduced. Facts, signed goals, standing
measure metadata, snapshots, kills and joins retain the closure's existing
invalidation; image changes are covered by the complete vector comparison.

On a miss, `LazyAffineL0Index` groups candidates by coefficient vector in
candidate order. It builds no pair entries. DIRECT and every AUTO or bridge
residual request only their exact coefficient vector. For each left candidate
L and requested vector T, the lookup computes the possible right vector L-T
and probes the grouping. It visits only matching right candidates, in their
original order. Constants do not enter that grouping: each matching pair still
passes `tight_bound` and the original `from_bounded_forms` constructor, so
constant shifts, intermediate overflow and formation ceilings remain exact.
The smallest upper bound wins; only a strict improvement replaces the prior
witness. Both present and absent answers are memoized, without proof IDs.

The inverse coefficient subtraction is lookup arithmetic, not a new affine
rule. It uses checked subtraction directly: MIN-MIN=0 is representable even
though negating MIN first is not. If an inverse coefficient is out of i128,
no candidate can have it. Every successful inverse match is rechecked by the
original affine constructor, which may still reject a negation, constant or
bound intermediate. Thus this lookup neither adds nor loses representable
full-builder entries.

The final AUTO family can use every strongest canonical image, including an
image with no target atom. It has an independent row-major candidate-pair
cursor and seen-vector set. On demand for the next ordinal it scans until the
next first representable occurrence, then resolves that vector's strongest
witness across *all* matching pairs before returning it. Earlier DIRECT
lookups never change final-family order. The cursor pauses on success and
resumes on later queries of the same state. No target-overlap filter, interval
heuristic, recursive derivation or search budget omits a family member. The
two tightenings and MSR-4 bridge retain their existing loops. Contradiction
still precedes any exact lookup, and proof parents still come from the same
closed view and vocabulary ledger.

Equivalence follows separately for lookup and traversal: equality of L-R and
T selects exactly the full builder's pairs for T; the unchanged constructor,
matching-pair order and strict replacement select its identical endpoints and
bound. The cursor orders vectors by the same first representable occurrence
as the full builder, independently of where their final winners occur. Hence
every proof-family iteration receives the same inequalities in the same order
and calls `bound_proof` on the same endpoints and bound. No index operation
interns a derivation. The original full builder remains unchanged as a
test-only oracle, injected into the same proof traversal for parent comparison.

For N candidates and total image size S, initial preparation is O(S). A new
exact query scans N left images and only matching pairs; aliases can still
make one lookup quadratic. Across K distinct requests the scan cost is O(KN)
plus coefficient arithmetic and matching pairs. An exhausted final family
also scans N² pairs and may request N² vectors, so worst-case lookup work can
be cubic. This is a material performance uncertainty: the synthetic series,
natural interpreter and rejected-boundary cases must expose regressions. No
whole-check scaling improvement is claimed. Incremental per-event maintenance
remains deferred because it would require winner dependencies and deletion/tie
repair across closure and image changes; laziness preserves those interfaces.

## Direction B: backward demand throughout the proof state

Replace forward closed states by immutable program-point records for
entry, establishment, snapshot/kill, join and loop-header environments.
Each records its source-ordered predecessors, constructors and frozen
term/goal/image inventory. The ordinary semantic walk remains the only
authority, discharging required judgments at their existing source points;
there is no masked replay or second acceptance path.

The internal API would supply `contradiction(point)`,
`tight_bound(point,left,right,layer)`, `distinct(point,left,right,layer)`,
`signed_goal(point,goal,sign)` and ordered affine premise/image views.
Memo keys include point, exact question, full/ordinary layer and inventory
revision. Answers retain derivations, not merely booleans. At a join, take
the maximum tight answer across all non-contradictory predecessors; a
missing bound on one contributing input means absence. Retain contradictory
input proofs as neutral parents; all contradictory inputs give contradiction.
Disequality intersection asks derivability, not explicit flag membership.

A shortest path answers a bound only in the **saturated** difference-bound
graph. Raw source edges omit ENT-4 disequality strengthening. An unrelated
negative cycle or opposite signed goal makes every obligation derivable,
so MSR-4 step 1 needs complete combined-state consistency even when the
requested pair is elsewhere. Use finite ordered relaxation and signed-goal
worklists, or complete closure of a demanded component; Dijkstra on negative
edges, bounded search and heuristic slices cannot supply exact answers.

Kills need frozen survivor projections, not vertex deletion. From `x<=m`
and `m<=y`, a kill of m preserves `x<=y`. A later request for surviving
endpoints can query the pre-kill point and wrap its proof at that event;
a killed endpoint cannot. Eagerly enumerating all survivor pairs recovers
the old cost. Lazy projections defer it but still need ordinary fallback
and delivery-substitution semantics. This changes `state.rs`, flow state,
`events.rs`, `domain.rs` and `frontier.rs`, not just a prover cache.

The affine half also needs demand-driven views. Persist immutable value
images and source-established canonical inequalities; expose them in the
same ordered inventory, with join membership determined by canonical
intersection. Replacing intersection by "AUTO proves it on each path"
would add a rule. DIRECT requests intervals only for residual atoms. AUTO
lazily visits exactly the zero, one, unordered-pair and final-L0-image
families, with the same two tightenings, checked arithmetic and order.
Explicit PRF-1 lists stay checked as written. C2 transport uses each frozen
input's images and proves its components before simultaneous publication.

All six MSR-4 stages remain: contradiction, exact signed fact, L0, DIRECT,
AUTO, then the bridge. Step 6 needs its entire finite candidate inventory,
including terms the goal did not mention. Each candidate m requests its
tight `m-r` bound and then the one exact AUTO residual. A reachability
prefilter requires a proof that no successful candidate can be omitted.
Opaque minimum-depth parent reconstruction and cycle prevention remain;
equal L0 witnesses may vary under the existing policy.

Termination follows from finite source-derived point/question spaces and
the specified closures, not recursion depth or timeouts. Runtime loops use
existing abstract headers and per-edge induction boundaries, not unrolled
predecessor graphs. Recursive truth dependencies need a finite fixed-point
worklist. Source/term/goal order selects traversal, never hash iteration.
DIAG-2 still requires parents before children, failure-atomic publication
and final reachability/remapping; speculative memo entries cannot escape
a failed judgment.

With Q demanded bounds, a wide join can cost O(A Q) after predecessor
preparation. Q also includes consistency, DIRECT intervals, AUTO families,
bridge candidates, snapshots and delivery. Worst-case memo storage is
O(P U²) for P points, and demanding all pairs recovers eager cost. This
experiment would replace several proof-state interfaces, affine query
views and provenance consumers, requiring a transition oracle for every
point kind before corpus comparison. Its broader savings are plausible,
but neither total cost nor a complete lazy consistency/kill mechanism has
been established.

## Q155: the direction decision

**Ruled by the owner in this task:** keep the prototype's reuse across queries
on unchanged state and make the index demand-driven or incremental, rather
than rebuilding every candidate pair on each miss. The implementation uses
exact-vector lookup and lazy ordered final-family traversal as described above.
The M5 results reopen representation, not acceptance, the full-rebuild oracle,
the 2.5× series criterion or the obligation to retain identical proof parents.
A1 and B remain deferred. No archive/design-log.md or spec/log.md entry is written in
this task, as the owner explicitly prohibited both.

## Prototype and required validation

The implementation changes `flow.rs`, `flow/prover.rs` and the certificate
call site. The full builder is retained unchanged under `cfg(test)`. No
specification, conformance verdict, join algorithm or proof-family rule changes.

The reported failing test `affine_index_cache_rebuilds_on_inventory_revisions_and_contradiction`
had a wrong expectation, not an omitted cache invalidation. `GoalTable::intern`
increments its revision when adding a projection; `close` includes that
revision, and `establish_goal` clears its remembered view. A positive opaque
goal does not publish its projection back into L0: source comparison
establishment publishes that relation separately. Attaching `fresh <= 2` to
an already-held goal therefore leaves fresh's upper bound at u64::MAX, not 2.
The test now asserts that bound and absence of the supposed new L0 fact, keeps
the positive-goal assertion, checks new memo identity, and still establishes
the opposite sign and compares contradiction parents. The expectation is
supported by ENT-3 source establishment and ENT-4's L0-to-goal projection rule;
no verdict was relaxed to accommodate a compiler limitation.

The existing five cache tests remain. Their index helper now demands every
full-builder vector in reverse order, compares selected endpoints/bounds,
then exhausts the lazy cursor and compares every ordered entry and lookup map.
It also compares bound and ±1 exact-vector answers/parents. This discriminates
query-order pollution, omitted aliases, stale keys, overflow skipping and tie
changes across facts, images, inventory revisions, snapshots, kills and joins.
The proof-family test starts with an empty lazy cache for each case and injects
a separately computed full oracle for the comparison, rather than clearing the
memo and accidentally comparing two lazy executions.

Additional tests:

- `affine_index_cache_demands_only_requested_vectors_and_memoizes_absence`:
  one DIRECT target amid unrelated measures creates one entry and leaves the
  final cursor untouched; an absent vector is memoized and reused.
- `affine_index_cache_lazy_final_family_keeps_disjoint_images_and_late_winners`:
  b<=-1 and a-b<=1 prove a<=0 but not a<=-1. The winning b image is a later
  shifted alias. Cold/warm lazy proofs must match full-builder parents; target
  overlap pruning or using the first bound before finding its winner fails.

CI must construct the unit executable separately, run the smallest cache case,
inspect its duration, then run `affine_index_cache_`, retained derivation and
certificate coverage, and the exact-revision `make check` gate on Linux/macOS.
Formatting, clippy, static/design lint and their actual results also remain
unverified here. No command, including a whitespace check, ran locally.

CI must demonstrate sensitivity on disposable copies before the green gate:
remove a demanded nonzero image; omit candidate-vector matching; omit the
closed-Rc match; use first encountered rather than strongest witness; and
advance final-family order from DIRECT demand order. Require semantic assertion
failures in the affected cases, not a compilation error. Restore the source
before the final gate. Also exercise workflow guard refusal for disallowed
compiler/spec/library inputs and malformed/missing timing rows. These are
required future checks, not reported observations.

## CI artifact construction and 14900K timing

The timing ran as a temporary `check-time` experiment of
`.github/workflows/compute-bench.yml` on the work branch, removed after its
results were recorded here; the input generator `series-gen.py` stays while
the investigation uses the series. A hosted Linux job resolved the merge base
with main, refused differing compiler inputs outside the four C3 source and
test files, and built base and head sequentially with the same toolchain, the
gate profile, debug=1 and incremental=0. The twin was a byte copy of base.
The timing job ran on the self-hosted 14900K under `.github/run-check.pl`,
changed no machine settings, and used the same generated inputs for all three
binaries: the plain series from `series-gen.py` and the natural interpreter
generated by `research/experiments/match-dispatch/wasm/gen.py` without
instrumentation. Each input rotated base/twin/head, twin/head/base and
head/base/twin; GNU time recorded wall, user, system and RSS with every exit
status. A timeout would have been missing evidence, never a rejection.

## Historical full-index prototype review

The replacement separate read-only Codex reviewer (exact model identifier
unavailable) inspected `8e33ca2987af9e62fa5eb3efa2959e157d91fdc7..working tree`:
all eight tracked changes and both untracked files, including the final
push-trigger workflow and the current-image test's term-identity case. It read
the task, ownership rules, complete diff, direct consumers, closure
invalidation, ledger lifetime, relevant specification and design nodes
`compiler`, `proof-query-context`, `incremental-closure`, `closure-evaluation`,
`engine-components`, `fact-map-hashing` and relevant `verification` decisions.

F1 found a stale promise of call-graph commands in Source attribution, although
the protocol permits timing only and contains no such command. The local prose
repair now states the timing/counter limits; the reviewer inspected the fix.
No open defect remained within scope. A4, D2 after F1, T4-T8, G1-G2 and DC1-DC3
passed inspection; D1, T1 and V3 were not applicable. C4, G3 and DC4 remain
unverified for execution, broader soundness and performance. No checklist
group was omitted wholesale; design-lint node/depth counts are also unverified.

The reviewer ran no builds, tests, lint, scripts or measurements. The
implementer ran only the permitted Rust formatting and read-only patch checks,
and verified the supplied input hashes. The compiler tests, deliberate fault
runs, native gate and artifact workflow have not run. CI and requester timing
remain required; the review is neither owner approval nor a measured result.

- Q140: investigation authorized; keep the existing counters for the paired
  comparison, then remove them when their owning investigation finishes.
- Q155 at that review: open; subsequently ruled above.
  A1 is removed from this diff and deferred; B remains a design alternative.
- Found along the way: the previous advice attributed the real program too
  strongly to join costs; the new profile corrects that advice. Dense
  single-input snapshots, candidate formation and per-event rebuilds remain
  deferred in `docs/todo.md` until their elapsed cost is material.
- Baseline mismatch at that review: requester had to place the patch on 13bb0d572 before CI;
  the new workflow refuses the old baseline and unrelated compiler changes.
- Oversized state/test modules remain recorded; no unrelated file split.
- Specification delta: none. ENT-4/ENT-5/ENT-6, MSR-4, PRF-1 and DIAG-2 have
  identical required behavior; only reuse of query preparation changes.
- No owner approval/log entry, ready transition, commit, push or merge.

## M5 timing results

Observed on 2026-10-08 on the Apple M5 under the host lock, with the
binaries of CI run 37713758139 (base 13bb0d572, prototype 305e474e8, both
the gate profile with line information, built on GitHub's macos-15 arm64
runner; checksums verified) and the twin a byte copy of the base. Each
panel ran three rounds, rotating base, twin and prototype through every
position. Wall seconds, median (minimum to maximum), and peak RSS:

| input | base | twin | prototype | RSS |
|---|---|---|---|---|
| plain-40 | 0.01 | 0.01 | 0.01 | — |
| plain-160 | 0.20 (0.20–0.20) | 0.19 (0.19–0.21) | 0.19 (0.19–0.20) | 90 MB |
| plain-320 | 1.79 (1.64–1.80) | 1.68 (1.65–1.80) | 1.66 (1.66–1.69) | 433 MB |
| plain-640 | 17.70 (15.57–17.96) | 16.70 (15.40–18.01) | 16.85 (16.02–18.22) | 2.7 GB |
| nat.wf | 9.73 (9.72–9.96) | 9.76 (9.69–9.77) | 8.75 (8.74–8.86) | 0.57 GB |

The first three runs of the 40-arm sample took 0.15 to 0.33 s (a cold start)
and are not comparable. On nat.wf the prototype is 10% faster than the base,
with the twin within 0.3%. The series is unchanged within its spread: its
cost is the join, which this prototype does not touch, and it still grows
about 9 to 10 times per doubling, so the 2.5x criterion is not met.

The index is 64% of the profile, yet reusing it at an unchanged state
recovers 10%. The inference, not measured here, is that nearly every
statement changes the state, so most queries still rebuild the index; no
counter recorded the memo's hit rate. The remaining cost is the rebuild itself, all
candidate pairs per query, and its next candidates are building only the
part a target can use or updating the index across events.


## 14900K timing results

Observed on the self-hosted i9-14900K through CI
([run 37842673787](https://github.com/Ming-Research/Whitefoot/actions/runs/37842673787)):
head `2e21e2c90` against its merge base with main, a byte-identical twin, the
gate profile, ordinary `--check` with counters unset, 6 rotating rounds per
input, every check exiting 0. Medians in seconds of wall time, with the range
over 6 rounds; RSS in KiB.

| input | base | twin | head | head/base | head RSS |
|---|---:|---:|---:|---:|---:|
| plain-160 | 0.22 [0.22, 0.22] | 0.22 [0.22, 0.22] | 0.22 [0.22, 0.23] | 1.000 | 84880 |
| plain-320 | 1.61 [1.60, 1.62] | 1.61 [1.60, 1.64] | 1.60 [1.59, 1.63] | 0.994 | 414200 |
| plain-640 | 16.82 [16.28, 17.23] | 16.91 [16.26, 17.55] | 16.78 [16.49, 17.04] | 0.998 | 2630512 |
| natural interpreter | 12.51 [12.20, 12.81] | 12.44 [12.22, 12.79] | 2.69 [2.65, 2.72] | 0.215 | 528252 |

The twin stays within 0.5% of base on every input. On the natural
interpreter, demanding the affine index cuts checking time to 0.215 of base,
outside every round's spread. On the plain series it changes nothing: the head
grows 4.0, 5.5, 7.3 and 10.5 times at the doublings from 40 to 640 arms, so
the prior criterion (at most 2.5 per doubling) rejects the scaling claim. The
series' cost is not in the affine index, consistent with the
[source attribution](#source-attribution) of its cubic join work; the next
direction for it is the join, [direction A1](#direction-a1-reduce-or-demand-the-join-locally).
Gate run 37834305243 at `2e21e2c90` confirms unchanged conformance and corpus
verdicts and the full-rebuild differentials.

## Promotion after Halo's regression

A Halo-wf bisect on the 14900K (runs 37880685345 and 37882393995, the same
Halo sources, 6 rounds with a twin) placed a 12-13% slower check of Halo's
`pkg::vm` (9.16 s to 10.29 s) on the demanded index alone; the handler-word
change merged with it does not affect checking. The suspect was the final
AUTO family: exhausting it discovered up to N^2 vectors and each cold vector
demand scanned all N left candidates, cubic per exhausted family. The index
now builds the complete strongest-vector map once per residency when the
final family is entered or when cold demands reach the candidate count, so
later present and absent demands are lookups; the map equals the eager
builder's, which remains the tests' oracle.

Observed on the 14900K:

| workload | base | head | head/base | twin/base | run |
|---|---:|---:|---:|---:|---|
| Halo `--check-module pkg::vm` (Halo main `d116d6a`) | 10.265 s | 8.575 s | 0.835 | 1.002 | Halo-wf 37887766480 |
| natural wasm interpreter | 3.490 s | 3.460 s | 0.991 | 0.999 | Whitefoot 37887782082 |
| plain series, 640 arms | 16.065 s | 16.215 s | 1.009 | 1.009 | Whitefoot 37887782082 |

Base is main `64c0f956d` (release `wf-64c0f956df63`), head the promotion
change (`wf-exp-1b988b826eab` for Halo). Halo's check is now faster than
before the demanded index (9.1-9.2 s), and the wasm interpreter keeps its
gain; the natural input here is a later `gen.py` output than the earlier
table's, so only ratios compare. `WHITEFOOT_CHECK_WORK` on Halo's check under
the head counts 12,803 affine attempts, 11,244 memo hits, 11,012 final-family
starts of which 10,982 exhausted, 5,417 cold demands, 154,433 left candidates
scanned and 216 promotions: nearly every final-family entry fails, the shape
that made the lazy path cubic.

## Lazy-index read-only review and remaining evidence

A separate read-only GPT-6-based Codex agent reviewed
`70f8b19d5f283e6384713af7a330bb722083d984..working tree`, including the complete
tracked diff, both new scripts, direct consumers, affine arithmetic, closure
invalidation, ENT-3/ENT-4/ENT-6/MSR-4 and the timing workflow. It read design
nodes `compiler`, `proof-query-context`, `incremental-closure`,
`closure-evaluation`, `engine-components`, `fact-map-hashing` and `verification`.
Its limited rereview confirmed these fixes:

- F1: failed checks were eligible for timing ratios. Raw failures remain, but
  only complete successful panels produce comparative ratios.
- F2: a standalone dispatch-only workflow absent from main was not a runnable
  work-branch entry point. C3 now uses the existing manual compute-bench
  workflow; the old temporary workflow is deleted.
- F3: the design node contained progress/approval prose. It now states the
  enduring choice, grounds, alternatives and reopening condition only.

No findings remain within the inspected scope. A4, D2, T4, T6, T7, G1, G2 and
DC1–DC3 passed source inspection; T5 passed after the workflow fixes but its
execution remains unverified. C4 found no unsafe, weakened proof, heuristic
cutoff or alternate acceptance path, while universal preservation and DC4
remain unverified pending CI. G3's design examination and worst-case final
family cost are recorded above; performance remains unverified. D1, T1, V3 and
new verification-stage T8 are not applicable. Design-lint counts and readiness
are unverified. The reviewer used source/Git reads and official GitHub
reference lookup, with no execution of builds, tests, checks or measurements.


## Halo's profile and the first cost reductions

Question: can shared syntax preparation, indexed argument provenance and one
small allocation removal reduce package checking without changing any verdict,
diagnostic text, diagnostic order or source attribution? The supplied analysis
(`sol-costnext.txt`, sections 4, 1 and 3) selects these first reductions from
[Halo-wf profile run 37893283903](https://github.com/Ming-Research/Halo-wf/actions/runs/37893283903).
Its manifest pins Halo source `98114a4ded00351391ca092848178e68a3af768b`, compiler
`wf-exp-1b988b826eab`, DWARF call graphs and a plain check of 8.542 s on the
14900K. These are baseline observations, not measurements of this change.

| Profile entry | Inclusive CPU share | Self share |
|---|---:|---:|
| Syntax view construction / path sorting / destruction | 4.88% / 1.92% / 1.18% | — |
| Declaration reads | 6.69% | 0.06% |
| Descendant traversal | 3.74% | 3.43% |
| Generic template validation | 15.23% | 0.00% |
| Generic substitution / binding-site recording | 2.79% / 2.17% | 0.06% / 2.03% |
| Frontier join with transport | 18.31% | 0.00% |
| Vector growth / libc realloc / memmove | 7.58% / 6.13% / 4.51% | — / — / 4.51% |

The analysis transcribed declaration reads as 6.74%; the supplied
`children-full.txt:53` says 6.69%, used here. Inclusive entries overlap and are
not a partition of a phase or additive savings. The exports lack complete
caller trees, particularly allocator stacks; they do not attribute the growth
share to `BoundStore::slots_for`.

- **A — syntax preparation.** `DeclarationReads` builds item adjacency,
  module membership and module roots once for the target and its dependency
  queries over one resolved unit. Each query keeps its own visited set.
  `SyntaxView` constructs paths on the first path request and the sorted
  reverse index only on its first lookup; path components reserve the known
  tree depth. The immutable syntax is their only input. Those reductions left
  descendant DFS unchanged: finalized node IDs are postorder, while its result
  is preorder;
  an indexed replacement needs an additional ordered subtree representation,
  beyond these local setup changes. No semantic judgments are cached.
- **B — provenance.** A nested hash index keys the complete region-free
  substitution and parameter key, retaining exactly the smallest source-node
  index. Binding order, argument kinds and group-member identity remain part
  of equality. The map is never iterated to choose a diagnostic. Substitution
  preparation and every semantic judgment still run as before.
- **C — allocation.** The at-most-two missing terms in `BoundStore::slots_for`
  use a stack array and populated slice, retaining sort order and duplicate
  elimination. Bulk layout changes are deferred: copying selected cells and
  extra candidates is wider work with no caller-level allocation attribution.

The new Rust tests are implementation checks in the existing unit-test gate:
A compares every lazy path and reverse lookup against an eager child-walk
oracle on empty, sibling and nested syntax, including both first-request
orders; reversed components or sorting by node ID fail it. Its four-module
fixture asserts explicit direct and transitive read sets, repeats queries in
reverse order, and distinguishes unused declarations and an empty module;
sharing visited state across queries fails it. No fixture declaration is
reached only through a provisional contract use, so that adjacency input,
carried unchanged from the per-module construction, is not tested here.
B repeats and reorders registrations from two call sites with equal arguments
and different region axes, checking independent parameters and fallback for
other arguments; keeping the first/last registration or keying regions fails
it. C inserts both missing endpoints in reverse order on append and relayout,
plus equal, one-missing and existing endpoints, asserting slots, ordered cells,
selected proofs and clone independence; dropping an endpoint, failing to sort
or failing to deduplicate fails it. Existing bound-store candidate/transition,
generic source-order, interface-fingerprint and cold/warm driver tests remain.

Validation: the gate passed on the changed compiler (run 37897424627 at
`555a926b5`); later commits change only this record and leave
`docs/todo.md` as the base has it. Timing used the base/twin/head protocol
above on the 14900K with counters unset, six rotating rounds, base
`wf-exp-5f1c70cd829a` (the tree of main `c35fffd73`) and head
`wf-exp-555a926b5fbc`, the twin a byte copy of base:

| Input | Base median | Head median | Twin/base | Head/base | Run |
|---|---:|---:|---:|---:|---|
| Halo `pkg::vm` (Halo-wf main source) | 8.701 s (range 1.11%) | 7.729 s (range 1.35%) | 1.001 | 0.888 | Halo-wf 37903060714 |
| Natural wasm interpreter (v2h) | 3.460 s | 3.435 s | 0.994 | 0.993 | Whitefoot 37901726190 |
| Plain series, 640 arms | 16.165 s | 16.175 s | 0.990 | 1.001 | same |
| Plain series, 320 arms | 1.585 s [1.570, 1.600] | 1.620 s [1.610, 1.630] | 0.997 | 1.022 | same |
| Plain series, 40-160 arms | 0.010-0.220 s | equal | 1.000 | 1.000 | same |

Halo's check falls by 11.2%: every head round (7.70-7.80 s) lies below
every base and twin round (8.63-8.73 s). The panel does not apportion the
saving among the three reductions. The v2h and 640-arm
results are within twin spread, as expected: their time is in the affine
index and joins, which these changes do not touch, and the series still
grows about tenfold per doubling. The 320-arm head rounds lie above every
base round by about 2% while 160 and 640 arms show no difference; the cause
is unexplained and no consumer of that size is known, so it is recorded
rather than attributed. Allocation savings are not attributed separately.


An independent read-only Codex reviewer (inherited model; exact identifier
unavailable) inspected `c35fffd731118da889bc3c6298402f8dc470aeec` through this
working diff, all changed files, direct consumers, relevant specification and
design commitments, and the tests' failure conditions. It found none within
that scope: A4, D2, C4, T4–T6, G1–G3 and DC1–DC3 passed source inspection;
DC4 and all executable validation, design-lint counts/readiness and performance
remain unverified. The tests' claimed mutation failures are by inspection,
not executed results. D1, T1, T7, T8 and V3 are not applicable to this diff.

## The second profile and three further reductions

Question: do direct declaration lookup, indexed syntax descendants and reusable
coefficient storage reduce Halo's package check while preserving every verdict,
diagnostic, selected proof and source attribution? Compare unchanged Halo source
with base/twin/head on the 14900K (a run now is on the NUC); reject the performance hypothesis if head does
not improve beyond paired base/twin variation. The supplied `sol-next.txt`
analysis of [Halo-wf run 37906684746](https://github.com/Ming-Research/Halo-wf/actions/runs/37906684746)
uses `wf-exp-555a926b5fbc` on the 14900K; check without perf is 7.750 s.
These profile shares overlap and must not be added or read as predicted savings.

| Profile entry | Inclusive share | Self share |
|---|---:|---:|
| Effect projection (`effect_paths_for_place`) | 3.81% | 3.44% |
| Syntax descendants | 4.32% | 4.04% |
| Affine target / candidate residual proof | 12.80% / 11.77% | — |
| Residual formation | 3.02% | 1.04% |
| Join transport / frontier sealing | 22.09% / 21.87% | — |
| L0 join orchestration / `join_at_once` | 5.41% / 4.68% | — / 0.48% |
| Closure globally / predecessor closure within `join_at_once` | 9.38% / 0.45% | — |
| Kills / pre-kill materialization / all materialization | 7.10% / 5.63% / 7.49% | — |
| Contributing-input clone / all flow clones / all bound-store clones | 0.42% / 1.00% / 0.57% | — |

At least approximately 16.68 percentage points of transport lie outside
`join_at`; loop relation proving has a 13.04% global share, without isolated
frontier ancestry. Global memmove (4.26%) and bulk layout (0.93% inclusive)
do not establish join-specific savings. Kills and materialization are adjacent
flow work, not direct join calls. These observations do not select the deferred
A1 join redesign.

1. Effect projection, captured-parameter classification and atomic-binder
   classification use the dense declaration accessor, which returns the record
   formerly found by equality scan. Binding search, capture validity, missing
   records and path conversion retain their behavior.
2. The syntax view lazily builds strict subtree intervals and production lists
   in preorder. Queries slice those lists without walking the subtree, exclude
   their root and retain discovery order despite postorder NodeIds. Consumers
   keep their calls. The additional design line is proposed; the index contains
   written syntax only.
3. Pair formation borrows its premises and reuses two coefficient buffers.
   Candidate residuals and their at-most-two tightenings reuse query-local
   buffers. Interval requests read the already canonical coefficient order.
   Checked operations, limits, candidate/tightening order and selected parents
   remain in their former sequence; no proof-answer cache is added. Buffer
   growth, proof-parent vectors and unchanged L0 preparation can still allocate.
   The certificate's initial owned residual remains to preserve its diagnostic
   formation order; automatic-premise collection and other owning arithmetic
   consumers remain outside this change.

Unit tests retain the old declaration scan for every role and absent identity;
compare cold and warm descendants with an independent child walk over nested,
sibling, empty and repeated-production syntax; and compare affine arithmetic,
candidate traces, source choices and selected parents with the allocating paths.
Wrong dense lookup or role classification, root inclusion, NodeId sorting,
stale scratch after a failed candidate, regrouped MIN cancellation, dropped
formation limits, reordered tightenings and later-witness selection each have
an assertion that distinguishes them. Existing proof-family fixtures now also
compare the old traversal, including DIRECT and the final L0 family. These
failure conditions are established by inspection, not executed mutations.

Validation: the gate passed at `a71229fea` (run 37915524732); no
specification or conformance verdict changes. Timing used the same protocol on
the 14900K (Hyper-V guest, before its native reinstall), six rotating rounds of
Halo's `pkg::vm` check on Halo-wf main 638acad (Halo-wf run 37990719861): base
`wf-exp-df58869aecb0` (the first three reductions on main 21823ee86), head
`wf-exp-a71229fea094` (these three on top), twin a byte copy of base.

| Variant | Median | Range | Ratio to base |
|---|---:|---:|---:|
| base | 7.165 s | 1.67% | 1.000 |
| head | 6.358 s | 1.16% | 0.887 |
| twin | 7.168 s | 0.74% | 1.000 |

Every head round (6.35-6.42 s) lies below every base and twin round
(7.12-7.24 s): the three reductions cut Halo's check by 11.3%. The panel does
not apportion the saving among them, and the wasm interpreter and arm series
were not re-timed for this round.

An independent read-only completion review (inherited model; exact identifier
unavailable) covered the complete working diff against `df58869aec` and its
direct consumers, applicable A/D/C/T/V checks and G1–G3/DC1–DC4. It found two
issues, both fixed and re-inspected: the declaration test now calls the actual
checker methods, and the copied affine reference uses the correct work-counter
module path. No findings remain within that source-inspection scope; executable
preservation and DC4's validation evidence remain unverified. A subsequent local
allocation repair uses `reserve_exact` in the shared merge so existing owning
callers retain the former initial capacity request; its arithmetic and limits
are unchanged. This repair was inspected by the implementing agent.

## The many-arm join: implicit-bound evidence

**Question and criterion, fixed before this round.** The arm series (one
`set v = i` per arm, joined after the `match`) still grew about tenfold per
doubling after the on-demand index ([14900K timing results](#14900k-timing-results)).
The status board's acceptance, written on 2026-10-09 before this work: on the
14900K, with the same base/twin/head comparison, each doubling of the series
grows the check time by at most 2.5 times, every verdict is unchanged, and
the eager-join differential holds.

**Attribution by work counters.** `WHITEFOOT_CHECK_WORK` on a hosted
ubuntu-24.04 runner (Whitefoot run 38138266398, compiler of main 4ad4f5786)
shows one join per series input, with N inputs, N+2 union rows and every one
of the (N+2)² evaluated pairs retained. Parent references equal
N·((N+2)²−2), N parents on all but two pairs (33,178,240 at 320 arms;
263,783,680 at 640), and the join's ledger interning
is about three times that (789,297,920 at 640). Each arm's assignment creates
a commit value known only in that arm, so almost every pair joins to the
bound the two terms' types imply, yet received a proof with N parents. The
stage-3 interpreter (`nat.wf`) differs: 1,441 small joins (at most 62 rows)
and 292,117 join interns out of 4,164,570; its cost lies elsewhere.

**Change.** A join stops scanning a pair once one contributing input reaches
the exact implicit-only closed bound (the full implicit component closure)
and records implicit evidence instead of a join node with every predecessor
as a parent; stronger bounds keep their complete predecessor evidence
(design/compiler/incremental-closure.md). Bounded relation delivery had
skipped a candidate by inspecting its proof ancestry; ENT-5 selects delivered
relations by derivability in the closed state and DIAG-2 lets a redundant
delivery root be absent, so delivery now omits a substituted candidate
exactly when the implicit closure derives it (design/compiler/checker-facts.md).
A delivery root that was redundant can therefore disappear; no closed state
or verdict changes.

**Counters after the change** (Whitefoot run 38141481679, same inputs): at
640 arms parent references 410,880 and join interns 2,460,798; at 320 arms
103,040 and 615,998. Parent references now equal N·(N+2), quadratic in N,
while the (N+2)² evaluated pairs remain. For
`nat.wf` parent references fall from 311,524 to 179,966 while join interns
rise from 292,117 to 545,647 (implicit evidence nodes and derivability
queries).

**14900K timing** (Whitefoot run 38142600594, 2026-10-11; base = main
4ad4f5786, twin = a byte copy of base, head = e517e7a47 carrying this change;
six rotating rounds; `whitefootc --check`, one process at a time, no host
setting changed; every binary exited 0 on every input):

| Input (`--check`) | Base median (s) | Twin / base | Head median (s) | Head / base | Head range over 6 rounds (s) |
|---|---:|---:|---:|---:|---|
| Arm series, 160 arms | 0.261 | 1.015 | 0.036 | 0.138 | 0.034–0.042 |
| Arm series, 320 arms | 1.800 | 1.000 | 0.081 | 0.045 | 0.078–0.085 |
| Arm series, 640 arms | 17.392 | 1.000 | 0.253 | 0.015 | 0.249–0.267 |
| Stage-3 interpreter, `nat.wf` | 3.827 | 0.993 | 3.835 | 1.002 | 3.818–3.872 |
| Halo `pkg::vm` (Halo-wf 3ec418a72) | 2.657 | 1.006 | 2.599 | 0.978 | 2.559–2.620 |

**Result against the criterion.** The cubic term is gone: 640 arms check in
0.015 of the base time. The head grows 2.25 times from 160 to 320 arms and
3.12 times from 320 to 640, so the 2.5-times criterion holds for the first
doubling and fails for the second; what remains is enumerating the (N+2)²
pairs. The interpreter is unchanged within the twin's spread, and Halo's
check is 2.2% faster with all six head rounds below the base median. The
timing covers these three inputs on one machine. Meeting the criterion at
640 arms needs a join that enumerates only the pairs default values cannot
reconstruct (correlated zero bounds and disequalities are its open
obligations).

## Firn total checking comparison: prior criterion

**Question, fixed before any acquisition on the 14900K.** With integer
`match` (Whitefoot#424) in `main`, does the redundant-condition rejection rule
(Whitefoot#393) add to Firn's total checking time at least 0.5 seconds less
than 1.6 seconds, and less by more than the run's noise? The criterion is the
owner's (item `lm-r1`). The rule and integer `match` are both on `main`, so a
pair of compilers that differs only by the rule can now be built from `main`.

**Where 1.6 seconds comes from, and its limit.** It is the difference between
8.02 seconds with the rule and 6.41 seconds without it on one hosted runner,
as the owner's criterion records. No file in this repository holds those raw
runs. [The recovery argument](../redundant-tests/EXACT-RECOVERY.md) records a
different supplied pair for the same check, 8.72 and 6.11 seconds, also
without raw artifacts. Neither is a measurement made here, and a hosted
runner's seconds do not transfer to the 14900K. The comparison below
therefore measures the overhead again, on the machine that will decide it, and
reports the historical pair on that machine as a reference.

[The historical Firn workflow](https://github.com/Ming-Research/Whitefoot/blob/30169c91105990913b11f7c07dc4e49f63de6997/.github/workflows/op5-cost.yml)
timed main's compiler `58743a931a5ec6244864d37041fd1a7c1c5a145d` and the rule
branch's compiler on those revisions' Firn sources. It ran each cell once
without work counters, on a hosted `ubuntu-24.04` runner, with the gate Cargo
profile and `CARGO_INCREMENTAL=0`, and with no warmup, repeated rounds, twin
control or CPU pinning. Its command checks the whole Firn entry. This
comparison keeps the command and the profile and changes the machine, the
pinning, the repetitions and the revisions.

**Variants.** Two pairs. In a pair, `base` is a compiler without the rule,
`rule` is one with it, and `twin` is a byte-for-byte copy of `base`'s
executable; all three check the same Firn source, taken from one revision's
`apps/firn`. Compiler identity and source identity are separate inputs.

| Pair | `base` | `rule` | Firn source |
|---|---|---|---|
| `now` (the criterion uses this pair) | `aa667568707c6c10ff6d5a294feb45e85e83694d`, `main` before Whitefoot#393, with integer `match` | `bf7e033330a450b4e4fd848f69c2f35d6580f874`, `main` after Whitefoot#393 | `apps/firn` at `bf7e033330a450b4e4fd848f69c2f35d6580f874` |
| `then` (reference) | `58743a931a5ec6244864d37041fd1a7c1c5a145d`, the `main` of the historical measurement | `82fdda25ecb15171568f8b7dd3f033c47f5ab6f7`, the rule branch's head at that measurement | `apps/firn` at `82fdda25ecb15171568f8b7dd3f033c47f5ab6f7` |

`bf7e03333` is `aa6675687` plus one first-parent merge, Whitefoot#393 (read with
`git log --first-parent`), and the two revisions' `lib/std` trees are identical
(`git rev-parse <revision>:lib/std`). Each compiler embeds its own `lib/std`
through `compiler/src/library.rs` and no root override exists, so in pair
`now` the difference between `base` and `rule` is the rule and its
specification amendment, and the source is the same for both. Pair `then`
differs from pair `now` also in `lib/std` and in the many commits between its
two compilers; it reproduces the historical figure and does not isolate the
rule. If a pair `then` compiler's sample run completes without printing
exactly `firn: accepted` and exiting with status 0 (an older compiler that
does not accept the newer source, for example), the pair is voided: the report
states that compiler's exit status and first output and omits the pair. This
does not affect pair `now`, whose every failure invalidates the acquisition. A
voided pair says the pair is not measurable; it is not a verdict on the source.

**Acquisition.** Run only through the `14900k` CI runner, one compiler process
at a time, pinned to logical CPU 2, through
`.github/workflows/firn-check-time.yml`. The workflow refuses a busy host.
Each distinct compiler revision is built with the gate Cargo profile and
`CARGO_INCREMENTAL=0` in a fresh target directory; builds are outside the
measurements. The twin's bytes are verified against `base`. Every check is

```sh
taskset -c 2 "$compiler" --check --graph apps/firn/modules.wfg --entry firn
```

in the source revision's checkout, under the CI heavy-command wrapper, with no
compiler cache and no work counters. The timed interval is the compiler
process alone, from before launch until `wait` returns. First one sample per
variant: it confirms that every variant prints `firn: accepted` and decides
whether a reference pair is voided; its durations are printed and gate
nothing. Then one excluded warmup per variant and the measured rounds,
rotating the variant order between rounds. A command that fails, a missing
observation, a timeout, a matrix with fewer rounds than required, or a stdout
other than exactly `firn: accepted` invalidates the acquisition: no numbers, no
criterion. The workflow's exit status says only whether the acquisition is
valid. The number of measured rounds is the environment variable
`FIRN_TIME_ROUNDS`; the workflow fixes it at seven, and only a seven-round
matrix evaluates the criterion. A complete matrix of another round count is
valid and reports its numbers but no criterion.

**Calculation and falsifier.** For each variant report the median, minimum and
maximum of its seven measured times. For each pair, the overhead is
`O = median(rule) − median(base)`, and the twin range is `max(twin) − min(twin)`,
this run's noise. The criterion, on pair `now`, with margin
`m = 1.6 − O(now)` seconds:

> `m ≥ 0.5` seconds, and `m >` the twin range of pair `now`.

Otherwise it is not met. The twin range is an absolute range in seconds, the
owner's noise measure for this criterion: it is not compared with a recorded
noise floor of the 14900K and the difference of medians has no confidence
interval. Because 1.6 seconds is a hosted runner's figure and the 14900K is
faster, the report also gives, from the same run, `O(then) − O(now)` with both
twin ranges and whether the difference exceeds the larger of them. That
difference contains every change between the two pairs (integer `match`, later
changes to the rule and the checker, and `lib/std`), so it is a same-machine
reference for the 1.6-second figure and is not attributed to integer `match`. A
pass shows, on this input and machine, that the rule's overhead is at most 1.1
seconds and below 1.6 seconds by more than the noise; it does not establish the
1.6-second claim itself. The revisions, the claimed overhead and the required
reduction are workflow inputs, so the same workflow measures other revision
pairs.

**Lifecycle and current evidence.** The workflow and its helper are
permanent, manually dispatched, and not a gate dependency. The criterion above
was written before the acquisition below and is not changed by it. The
acquisition's artifact expires on 2026-11-04, so its numbers are recorded
here.

**Recorded acquisition.** One dispatch of `firn-check-time.yml` at `main`
`ed1a544b8072d30171ecd7bf3c8a3f6389110ff0`, with every input at its default (the
two pairs in the table above, a claimed overhead of 1.6 seconds and a required
reduction of 0.5 seconds), on 2026-10-21 UTC:
[run 39545084595](https://github.com/Ming-Research/Whitefoot/actions/runs/39545084595),
attempt 1, artifact `firn-check-time-39545084595-1`. Its manifest reports a
valid acquisition: seven measured rounds after one warmup per variant, every
check pinned with `taskset -c 2` and exiting 0 with exactly `firn: accepted`,
and an idle host (load average 0.07 before the acquisition began). In the
one-sample step every variant printed `firn: accepted`, so pair `then` is not
voided.

- Machine: the repository's `14900k` runner, Linux 7.0.0-38-generic, the
  `performance` governor on all 32 logical CPUs; the manifest's `lscpu` table
  shows logical CPU 2 (a P core) at 5000 MHz.
- Toolchain: the compilers were built with Cargo and rustc 1.99.0 (rustc
  commit `b940084d7`, 2026-09-28, LLVM 23.1.1) under the gate profile with
  `CARGO_INCREMENTAL=0`, `--locked` and `--offline`. The manifest also records
  clang and `ld.lld` 22.1.8, Python 3.14.4, `taskset` from util-linux 2.41.3
  and Perl 5.40.1. The timed command is the compiler's `--check` alone.
- Compilers: each twin is byte-identical to its `base` (SHA-256 prefixes
  `450d7772…` for pair `now` and `c9af7a97…` for pair `then`); the `rule`
  compilers are `e98b7c49…` (`now`) and `b7cc5755…` (`then`). The manifest
  records the embedded `lib/std` tree as identical between the two compilers of
  pair `now` and different between those of pair `then`.

Seven measured times per variant, in seconds:

| Variant | Median | Minimum | Maximum |
|---|---:|---:|---:|
| `now-base` | 4.718586211 | 4.705052916 | 4.765331122 |
| `now-rule` | 5.668324101 | 5.645273389 | 5.686587427 |
| `now-twin` | 4.736048862 | 4.692453209 | 4.776036746 |
| `then-base` | 5.483771831 | 5.441058668 | 5.513405467 |
| `then-rule` | 6.655721310 | 6.634152698 | 6.664488198 |
| `then-twin` | 5.475532623 | 5.429744015 | 5.507870985 |

| Pair | Overhead `O` | Twin range | `O` over the base median |
|---|---:|---:|---:|
| `now` | 0.949737890 s | 0.083583537 s | 20.1% (0.9497 / 4.7186) |
| `then` | 1.171949479 s | 0.078126970 s | 21.4% (1.1719 / 5.4838) |

The last column is computed from the medians above and is not in the run's
report. The report's other numbers were recomputed from the raw table of
individual times (`raw/times.csv`) and agree with it.

**Result.** On pair `now`, `m = 1.6 − 0.949737890 = 0.650262110` seconds,
which is at least 0.5 seconds and greater than the twin range of 0.083583537
seconds: **the criterion is met**. The same-machine reference is
`O(then) − O(now) = 0.222211589` seconds, which exceeds the larger of the two
twin ranges (0.083583537 seconds), so the two pairs differ by more than this
run's noise.

**What the result does not show.**

- The 1.6 seconds is a hosted runner's figure and the 14900K is faster: without
  the rule the check takes 4.72 seconds (`now`) and 5.48 seconds (`then`, the
  historical compilers) here against 6.41 seconds on the hosted runner. Pair
  `then` measures an overhead of 1.172 seconds on this machine, 0.428 seconds
  below 1.6 seconds before any change between the pairs, and the margin of
  0.650 seconds is that 0.428 seconds plus the 0.222 seconds of the reference.
  The run cannot say how much of the 0.428 seconds is the faster machine and
  how much is the noise of the single hosted pair.
- Measured against the historical compilers on this machine, pair `now` has an
  overhead 0.222 seconds lower, which is below the 0.5 seconds the criterion
  requires. The 0.5 seconds is reached only because the criterion measures from
  the hosted runner's 1.6 seconds.
- The 0.222 seconds contains every change between the pairs: integer `match`,
  later changes to the rule and the checker, and `lib/std`. It is not
  attributed to integer `match`, and this run has no check that could refute
  such an attribution.
- The run is one dispatch of seven rounds on one source and one machine. It was
  not repeated and has no confidence interval; its noise is the twin range the
  criterion names, not a recorded noise floor of the 14900K.
