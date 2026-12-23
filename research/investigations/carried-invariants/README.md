# How much work does carrying every invariant require?

Investigation for #1106. Can sharing keep checking
practical while preserving each path's guarantee? Which combinations
would each proposed structural limit exclude, and how much work would
it take to discover excess? Compare on identical sources. This supplies
evidence for #1105. It selects no limit or language change;
[LIMIT.md](LIMIT.md) records the limit chosen from it.

Sharing saves repeated traversal. A checker that still
consumes each path must handle all M occurrences on admission. On the
boxed fork at K = 2, both bounded searches established excess with
three items at depths 2–16. At depth 10 the full two-call check
already needed 2,048 answers. See the [choices](#what-sharing-buys),
[source transitions](#boundaries-and-repairs) and
[coverage by stage](#coverage-by-stage).

## What to count

Use the [draft](../../../spec/next/kernel-spec.md) FN-2, FN-6, OWN-15,
REL-3, REL-6 and INV-2. The [active rules](../../../spec/kernel-spec.md)
in TYPE-11 cover fewer boundary positions. Record active results separately.
Use [the earlier model](../spec-redesign/LEAN-L11.md) for its treatment
of defined reads, fresh binders and order.

Use #1095's input accounting. Count bytes and original syntax nodes once
per written record before group expansion, separating graph, interfaces,
bodies and prelude. Count expanded edges separately. Key a declaration
by package, module and declaration and a use by record and node path.
Intern ordered substitutions by exact structure, with shared child IDs,
parameter identities, symbolic operators and their ordered arguments,
evaluated concrete constants and nested function arguments. Retain the
origin, binding and use sites separately, distinguishing symbolic and
concrete checks, module visibility and composition.

For each actual root position after substitution, count distinct type
nodes V, ordered owned edges E (including parallel edges), and declaration
pairs D (declaring instance and original invariant ordinal). Record
formation failures and inactive instances separately. A charged item
is one eligible **nonempty** path to one active pair. Count a subscript
schema once, independent of slots or proof tuples. Check direct declarations
as usual and report them separately. Reuse of a type does not merge sites.
For counts m per reachable pair, let M be their sum and Dᵣ the number
of positive counts. Test the following hypotheses on the same graph.

| Proposal | Required at each root | What could be lost or admitted |
| --- | --- | --- |
| A | M ≤ K | Many independent fields, each reached once, can exceed K. |
| B | Each m ≤ K | Repetitions of a single pair can exclude a mixed structure. |
| C | M ≤ K Dᵣ | Adding a reachable but independent declaration can change a refusal. |

For a nonempty root, report the first allowed positive K as M, max m and
ceil(M / Dᵣ) respectively. A zero root costs no allowance. Try positive
neighbors of each transition and vary the source on either side of a fixed
threshold. For example, at K = 2 the multiplicities (1,1,1) separate A
from B, and (3,1) separate B from C. Compare (3) with (3,1) and with the
extra pair unreachable. Minimize each change of result and try a source
rewrite. Require a mapping of every old path, assumption, obligation and
observable result, including writes and failure exits. Record any lost
guarantee or need for a new mechanism, plus code, proof and runtime costs.

## Comparisons and falsifiers

1. Compare the [current walk](../../../compiler/src/semantic/kernel/invariant.rs)
   with independent small exhaustive lists, then add only pruning, then
   shared suffixes and parent links, then bounded enumeration. Compare a
   grouped consumer as far as the checker can actually judge and retain
   separate answers. Separate graph construction from consumption.
2. Track remaining subscript capacity 2, 1 or 0. A declaration must fit
   that capacity, even if another at the same node does not. For Dᵣ start
   with legal first steps and exclude the root nominal on the way back.
   Remove repetitions from a walk to a declaration to get a path with
   at least as much remaining capacity. Check this argument against
   actual owned steps. On cycles exclude every nominal already on the
   prefix when finding shortest feasible completions for its children.
   Keep parallel edges. Try saturated counts on acyclic graphs.
3. Order pending disjoint subtrees by shortest attainable output length
   and original step sequence. Emit matching declarations in written
   order. For refusal stop at the first excess, at latest K+1 items for
   A or K Dᵣ+1 for B and C. Check the proposed bound of 1+qV expanded
   productive prefixes through output q, charging child probes, reverse
   searches, queue storage and comparisons separately. Include setup and
   rendering in the cost of refusal. Run large refusals without a full
   enumeration. A witness establishes excess only.
4. Compare no declaration and one leaf declaration under n levels of
   two boxed fields of the same child type. With a scalar leaf field
   expect V = 2n+2, E = 3n+1 and 5·2^n−3 prefixes including the root
   before pruning. For n positive expect M = 0 and 2^n respectively.
   At zero the leaf's own declaration is direct. Compare explicit structs,
   chains, a single productive branch, repeated and distinct arguments,
   cycles with different blocked ancestors, zero through three subscripts,
   zero through two local binders, payloads and inactive instances.
5. Use the [two-file container client](../../../compiler/tests/programs/containers.rs)
   with indexed-store, [pinned Firn and Halo](../../../.github/measure-programs.pin)
   and a program using range invariants. Check [Snowghost](../range-type-invariants/DESIGN.md)
   for actual coverage. Retain input revisions, hashes, options and the
   number of roots, uses and productive paths. A zero-output input tests
   empty work only. Record a failed extraction as a gap.

Reject any missing, duplicated or reordered item, changed in-limit
judgment or first failure (site, rule, payload and repair), dependence on
cache or traversal order, doubling empty-branch work with depth, or
exponential work to find excess. Include left-only, right-only, multiple
and last failures, and excess together with another error. Keep REL-6
ordering within a site separate from DIAG-4 selection across sites.
Preserve DER-2 ceilings and PRF-2 lookups. A grouped representation
that expands at the next consumer has only saved representation work.

## Where each comparison runs

Decided on 2026-12-19, before any comparison of the arms ran.

The checker consumes the carried list one item at a time at each boundary
position ([boundary](../../../compiler/src/semantic/kernel/invariant/boundary.rs)).
An arm whose ordered list equals the walk's list therefore gives the same
facts, goals and answers there. Only a grouping that changes what the walk
consumes needs a comparison inside the checker.

The compiler takes part in two ways only:

- **Extraction.** For every boundary position of every recorded function
  instance, dump the owned-part graph of the root type, in the shape of the
  model's `CarryInputs` ([model](../../../proof/Whitefoot/Carried.lean)),
  with the walk's ordered list for that root.
- **Calibration.** Run one sweep of the boxed fork, with and without a
  leaf declaration, through the real walk and the compiler's derivation.

The arms, thresholds, synthetic matrix and transitions run on the dumps in
a research program that is independent of the compiler. Three oracles
check that program:

- the walk's list on every extracted root;
- the model's executable `carried`, on the small graphs;
- the closed forms.

The calibration sweep fails the linearity hypothesis if, from one depth to
the next once M is positive, any of the following grows by more than 2.2
times when M doubles:

- lifting work;
- entry facts;
- call goals;
- the derivation's work counters;
- allocation requests or bytes.

In the empty variant, the walk's lifting, facts, goals and derivation work
must stay zero. Its prefix count is expected to be 5·2^n−3, and that is
the baseline the pruning arms must remove. A pruning arm fails if any of
its counters on the empty variant grows by more than 1.2 times per added
level. A bounded arm fails if, at fixed K on the fork with a leaf
declaration, its total counted work to refuse grows by more than 1.2 times
per added level from depth 4 on. That work includes setup, probes, queue,
comparisons and witness.

The [model](../../../proof/Whitefoot/Carried.lean) stops a path before any
type already on it. [INV-2](../../../spec/next/kernel-spec.md) stops it
before a nominal type already on it, which is the same rule, since the draft
declares arrays and the other storage shapes as `opaque struct`s and so as
nominal types ([LIMIT.md](LIMIT.md#repeated-types-on-a-path)). The compiler's
walk, when these arms were written, gave arrays, buffers and windows no
nominal identity and went on through one that repeats; #1104 made it stop
where the model does. Prefixes and cycle exclusion in the arms follow the
earlier walk. The comparison with the model checks items only: path with step
ordinals, declaring instance and rank. A difference in items is a
discrepancy between the model and the walk, reported rather than kept as an
exception of the oracle.

Every owned-part step of a type the walk takes as not nominal leads to the
one element type (arrays, buffers and windows), and a `Box` is nominal
([owned parts](../../../compiler/src/semantic/kernel/invariant.rs)). So a
type of that kind that repeats on a path is followed by the same
steps up to a nominal already on it. That argument predicts equal items
and extra prefixes for the walk only. The extraction checks it on an array
of nodes whose field is the same array type.

## First CI sample

Compare recording the existing source walk with replay on the same
analysis form in an isolated test build using real relation derivation.
Start with two fields of one type, with and without an invariant. Check
both valid, right invalid and both invalid values. Include a subscript
that lifts a relation into a clause. Check exact ordered reads, entry
facts, obligations, calls to derivation, outcomes and first payload.
Count retained terminal roots only from evidence that actually stores
them. An unsupported clause or absent proof record has no reading.
Deliberately omit a path, merge siblings and substitute a fixed answer.
Require the respective checks to fail before trusting a passing sample.

Read deterministic counts (paths, prefixes, allocation requests, the
derivation's work counters, outcomes and payloads) from a temporary
workflow's log. Time elapsed samples only in the manual measurement
workflow on the NUC, with its published details. Verify that complete
rows can be recovered before increasing scale. Separate builds, extraction,
whole-source checks and program execution. Measure allocation requests
and requested bytes separately from elapsed samples. Calibrate against
known allocations and an empty interval. Repeat small runs and inspect
spread before sizing larger ones. Separate enumeration, lifting and
formation, fact propagation, automatic derivation, certificate checks
and proof retention where implemented. Report missing stages explicitly.
Keep tracing outside timed comparisons and compare instrumented and
untouched controls with matched inputs and caches. Attribute a change
only if removing the suspected work also moves the measured cost.

## Feasibility and design implications

The [pilot and raw observations](../../experiments/carried-invariants/README.md)
show what the compiler's derivation distinguishes on two fields.
[KeptForm](../../../compiler/src/semantic/kernel/state/recording.rs)
can replay on fresh state. The corpus audit judges it under
[TypeRanges](../../../compiler/src/semantic/kernel/sources/derivation.rs),
the draft's rules under that file's `One`. The two walks can agree on
all claims while disagreeing on both outcomes. `One` judges a relation
over values and declines a range clause. A subscript or payload turns a
plain declaration into such a clause in
[lift](../../../compiler/src/semantic/kernel/invariant.rs), and the walk
then lists it as not formed. Under the draft's rules a carried kind
decides no verdict, and a function whose parameter owes a type invariant
at entry keeps the active verdict
([draft acceptance](../../../compiler/src/semantic/check/draft_acceptance.rs)).
No draft rejection of a carried obligation exists to compare against.

The [source walk](../../../compiler/src/semantic/kernel/sources.rs) stores
draft-only answers apart from its record keys. Neither a successful answer
nor the active checker's [ledger](../../../compiler/src/semantic/entailment/state.rs)
establishes a retained DIAG-2 proof for that draft occurrence.
[ContractTable::from_records](../../../compiler/src/semantic/kernel/sources/contracts.rs)
sets the ordinal field of every type invariant to zero. Recover the
declaration ordinal from the original declaration list, matching its
node before any filtering, as the [model](../../../proof/Whitefoot/Carried.lean)
indexes before filtering in `liftedAt`. Compare two groupings separately.

- Share the declaration, suffix graph and lifting template. Bind each
  occurrence to its own subject, path, value version, guards, site and
  declaration ordinal. Enumerating every binding still costs at least M
  outputs. In particular, memoizing by the declaring pair alone gives
  the wrong answer on 7, 31.
- Share derivation work only for identical point, state and complete
  instantiated problem, retaining the obligation-to-answer mapping. Try
  two reads of the same value, then update one field. Check contradictions,
  tuple generation, ceilings and diagnostic selection independently. A
  claim of full grouping needs an independent record for every occurrence,
  even when a proof is shared. A replay without that evidence can test
  the earlier steps only.

### Separating cost of refusal from cost of proof

For an acyclic graph store the counts at each node and remaining capacity
in reverse topological order. A and C need one saturated total per state
after determining Dᵣ, B can count for one terminal pair at a time. Add
the target's count once per **edge**. Sum the root's children separately
to exclude direct declarations before saturation. This decides excess
without constructing a path. Compare with ordered enumeration for
witness production, including the cost of finding the first offending
group. A saturated count gives no evidence of a successful discharge.

For a cyclic graph, suppose a node U reaches a declaration only through
A. A prefix through A to U cannot take this suffix. A prefix through a
different B to U can. Whole-graph reachability gives a sound negative
test only. To find an exact extension, exclude the prefix's nominal
instances and consider legal children. Deleting a repeated-instance
cycle in the remaining walk leaves the same outgoing choices and never
decreases remaining capacity. Thus a shortest completion to an eligible
pair avoids repeats. This uses substituted instance identity and the
same ordered edges at each occurrence of an instance.

At each pop the earliest remaining item is in the subtree with the
least key. Ties on attainable length compare at the first differing
step of the disjoint prefixes. Charge the expansion to that item, once
per ancestor. Count the children considered but never popped separately.
With maximum productive path length L, the resulting bound is 1+qL
expanded prefixes. Check L against V on the extracted representation,
including intermediate runs. Test a second, simpler refusal walk that
keeps only a stack, stops at excess and sorts a complete admitted list
before sending it to any consumer. It can give a different excess
witness. Only use it where no canonical witness is promised.

### Inputs with and without evidence

The [indexed store](../../../tests/programs/containers/indexed-store.wf)
combines a slab, hash map and priority queue. These fields alone
establish no positive output. At Snowghost revision
`7b48e44e64ef2a35a86693e5b1c3e2edeb420ef9` the
[layout declarations](https://github.com/Ming-Research/Snowghost-wf/blob/7b48e44e64ef2a35a86693e5b1c3e2edeb420ef9/renderer/layout/module.wfm#L250-L376)
include recursive child contexts but no range invariant on Context.
The [earlier study](../range-type-invariants/DESIGN.md) measured a
model. Avoid inferring whole-program coverage from these declarations.
Use the [paged example](../../../tests/conformance/cases/ent5-pos-grow-paged-snowghost-invariant.wf)
and [dispatch program](../../../tests/conformance/cases/range2-pos-module-boxed-dispatch-backedge.wf)
as direct range controls. Check a separate derived composition with a
field containing their declaring type, and the existing
[nested range fixture](../../../compiler/src/semantic/kernel/sources/tests/invariants/adversarial.rs).
Keep real workloads, unmodified fixtures and these derived inputs separate.

## First observations

The [first comparison](../../experiments/carried-invariants/RESULTS.md)
found matching ordered items on 52 small graphs. At the fork, 21 of 27
refusal comparisons crossed the 1.2 limit. In the checker the facts,
goals and nonzero derivation counters doubled with the items, while
five allocation series crossed 2.2. This falsifies the joint linearity
hypothesis at depths already measured. The first observations leave
deeper checker runs, downstream coverage and the choice of limit open.

## Supplementary accounting

Recorded before collecting the follow-up rows. Keep the first tables and
their decisions at their original revision. Reproduce their counters,
show all additions separately and apply the same limits to both totals.
Charge each pass where it runs. Verification, oracle and reporting passes
are outside the experiment.

| Pass | Already charged | Add in the supplementary total |
| --- | --- | --- |
| Initial reachability | Nothing | Each visited node and inspected edge, V + E on the fork. Saturated counting skips this pass. |
| Reversed adjacency | Construction charges V + E on every invocation | Nothing |
| Topological walk | Completed nodes in setup | Each inspected edge and each discovered node left unfinished on a cycle |
| Minimum binders | Worklist pops and predecessor probes | Each seed node and each declaration examined |
| Distances | Propagation over states and edges | Each node-capacity state initialized or adjusted, and each declaration examined, stopping at the first fit |
| Reachable pairs | First edges, settled nodes and their edges | Starting node, final collection nodes and declaration ordinals, and pair comparisons during sorting |
| Completion under a blocked prefix | States and probes | Each examined declaration |
| Shared suffix preparation | Stored reachable nominals, suffix states and edges | Each repeated traversal of nodes and edges, non-nominals filtered, declaration ordinals examined and the separate suffix count traversal |
| Saturated counts | States and edges at each capacity | Ordinals examined and the root node and edges added again for nonempty paths, per total computed |

Count a node-capacity visit once, including when that visit also inspects
declarations. Report setup components, construction and subsequent
consumption separately. Sum the original units as before, including
retained paths, peak queue size and witness work. These are operation
counts. They do not measure elapsed time.

For prune, shared, stack and queue apply the empty criterion to **every**
counter including construction on each adjacent step at depths 0–12.
Reject the arm on any breach. Keep the first consumption-only judgments
visible. For each of A, B and C at K = 1, 2 and 4, retain refusal totals
at depths 1–16. Judge every pair from 4→5 through 15→16, listing changes
in classification. Require 5·next ≤ 6·previous or, for the checker,
5·next ≤ 11·previous before rounding. Zero to zero holds. Missing is
unmeasured. Check 160→192 at the inclusive boundary and 183→220 across
it after adding just the reachability pass. A missing scan, omitted
construction or incorrect verdict must fail the check. A correctly
classified breach rejects the hypothesis. Look for exponential expansion
separately using the witness, prefix bound and closed forms.

Count an actual lift on entry to the invariant lift, even when formation
fails. Keep each original walk's fact and claim counts by point and by
direct or nonempty path, outside replay, isolated allocation and timing
samples. The first sweep lacks this count. Predict zero on empty forks.
For positive declared depths expect M entry facts in each function and M
claims at each of the two calls in `pass`. Check direct paths separately
at zero. Reject a missing reading, an invented empty lift or a lost or
repeated lift. Discard a duplicate invocation's result in a control and
check that the semantic observations and isolated lifting sample agree.

Apply 2.2 independently to actual lift counts, facts, goals, derivation
counters and each allocation series at adjacent positive depths, for
each function. Reject the joint hypothesis on any breach. Require exactly
the requested rows. Preserve partial logs and mark incomplete or untried
depths and stages over 0–12 with reasons. Never bridge a gap or compare
different inputs, instruments or environments as one series.

## Results of the supplementary comparison

The [control run](https://github.com/Ming-Research/Whitefoot/actions/runs/50557454081/job/156000008783)
at `8ccb4fff3` found ten errors. The old checks let an absent lift
observation through and omitted the reachability scan, acyclicity
edges, declaration seeding and pair collection at depths 4 and 5.
The [model job](https://github.com/Ming-Research/Whitefoot/actions/runs/50557453927/job/156000008816)
at `3e0dc048b` caught 67 mutations and agreed with the Lean model on all
52 item lists. The array of nodes retained the prefix difference recorded
in the [first comparison](../../experiments/carried-invariants/RESULTS.md).

### Cost of empty branches and refusal

All four pruning methods fail the original empty criterion. Each builds
the reverse edges on each invocation. Construction and the newly counted
reachability pass each go from 3 to 8 and then add five per level.
Each method makes one probe after setup throughout depths 0–12.
These linear scans avoid the baseline's doubling on the empty fork.
On a cycle, a suffix reaching a declaration only through an already
visited nominal can still fool whole-graph pruning. The blocked fork
demonstrates this with 65 visited prefixes for two outputs. Repeating
its parallel edges above the blocked return doubles that wasted work.

The [component tables](../../experiments/carried-invariants/supplementary-graphs.txt)
give each adjacent ratio, the depths at which it fails, and every count.
Here are the maxima from 4→5 through 15→16. Each cell shows original
and supplemented totals' ratios. The three rules agree on this fork
because all paths reach one pair.

| Method | K = 1 | K = 2 | K = 4 |
| --- | ---: | ---: | ---: |
| Stack | 1.217 / 1.2143 | 1.200 / 1.2018 | 1.176 / 1.1832 |
| Priority queue | 1.303 / 1.2742 | 1.298 / 1.2745 | 1.300 / 1.2811 |
| Saturated counts | 1.218 / 1.2061 | 1.218 / 1.2061 | 1.218 / 1.2061 |

The three K = 2 stack series change from passing to failing, taking
failures from 21 to 24 of 27. Their first pair goes from 160→192,
exactly at the inclusive limit, to 183→220 with reachability alone,
and 218→262 with all charges. The last comparison is 1,310 > 1,308
after cross multiplication. The saturated decision still adds a
constant per level. The two enumerators stop on three actual items
at K = 2 even at depth 16. Neither result requires an exponential
search for excess. The bound above counts productive expansions,
with graph scans, retained steps and order comparisons charged apart.

### Calibration coverage

The [extraction job](https://github.com/Ming-Research/Whitefoot/actions/runs/50557453927/job/156000008453)
on the same revision used the pinned nightly and gate profile on a
hosted Linux runner. It failed. The table distinguishes the completed
observations from the interrupted requests. The [22 complete rows](../../experiments/carried-invariants/supplementary-sweep.jsonl)
give the ordered call counts, lift sites, facts, goals, answers,
derivation counters and three allocation samples of each function.
No hosted row measures elapsed time.

| Run and command | Variant and depths | `need` | `pass` |
| --- | --- | --- | --- |
| 50554392581, first sweep | both 0–4 | all except actual lifts | all except actual lifts |
| 50557453927, `sweep.sh controls`, `early`, `five` | both 0–5 | complete | complete |
| 50557453927, `sweep.sh empty` | empty 6–12 | complete | complete |
| 50557453927, `sweep.sh leaf` | declared 6–8 | complete | complete |
| same command, `CARRY_CALIBRATE=9` | declared 9 | unreached | incomplete, last log from cached replay |
| same command | declared 10–12 | unattempted | unattempted |

The depth 9 command hit its 90 s deadline and exited 124. The expected
row was missing and the check failed. The loop stopped there. The
earlier combined job 50517845141 had no usable log, so no depth is
inferred from its cancellation. The failures of the other steps in
50557453927 were a prelude name collision in `shapes` (TYPE-6, line
22, after the first FORM-3 refusal) and the 240 s deadline during
recording of the pinned Halo composition. The ordinary Halo entry
check accepted its 106 sources. The last recording message named the
entry. Exit 124 gives no cause or path counts.

Empty inputs had zero lifts, facts, goals and derivation work. The
declared depth-zero case gave one direct fact lift per function and
two direct claims in `pass` before the calls, discharged by the active
records. At positive measured depths `need` made M fact lifts and
`pass` made M fact lifts and M claims at each of two calls. At depth
1 the extra discarded lift changed the first claim count from 2 to
3 and only its total with it. The items, facts, answers and isolated
sample were unchanged. The ordinary check rejected this record.

The [per-series comparisons](../../experiments/carried-invariants/supplementary-growth.txt)
give all seven adjacent doublings and mark missing pairs. The positive
counts of lifts, facts, goals, answers and derivation work doubled.
Nine allocation series breach 2.2, rejecting the joint hypothesis.
Enumeration requests and bytes, isolated lifting bytes and walk bytes
breach it in both functions, and walk requests also do in `pass`.
At depth 8 the 512 answers were proved. A fresh replay of `pass`
requested 7,384,145,769 bytes on the calling thread, 7.1156 times
the depth 7 reading. This sum includes derivation. It establishes
neither peak live memory, a whole-source ratio, a particular cause,
nor a prediction of checking time.

### Boundaries and repairs

The [generator](../../experiments/carried-invariants/transitions.py)
starts with a single group with fields in digit order. The
[first 27 programs](../../experiments/carried-invariants/transitions.txt)
and [two additional splits](../../experiments/carried-invariants/rewrites.txt)
cover both sides of the transitions below. Equal digits denote
the same declaring type and rank. Each leaf declares one bound on
its own field. Minimal sources retain just the reference parameter
beside the entry point. The table gives the least positive K. For
each entry above one, the immediately smaller K refuses the root.

| Fields | A | B | C | At K = 2 |
| --- | ---: | ---: | ---: | --- |
| 0 | 1 | 1 | 1 | all admit |
| 00 | 2 | 2 | 2 | all admit |
| 01 | 2 | 1 | 1 | all admit |
| 012 | 3 | 1 | 1 | A refuses |
| 000, also with an unreachable extra declaration | 3 | 3 | 3 | all refuse |
| 0001 or 0100 | 4 | 3 | 2 | A and B refuse |
| 0011 | 4 | 2 | 2 | A refuses |
| 00001 | 5 | 4 | 3 | all refuse |

With two fields no rule refuses at K = 2. Three independent fields
first separate A from B and C. Three identical fields first exceed
the single-pair allowance. A fourth field of another type is the
smallest way to make C admit that multiplicity while B still refuses.
The fifth field in 00001 takes C back across its two-pair limit.
In general A bounds the whole list by K. B bounds each multiplicity
and C bounds their average. Both B and C admit up to K·Dᵣ items,
but C allows one pair to consume capacity gained from unrelated
reachable declarations. Reordering declarations does not affect the
thresholds. No reading selects K.

At K = 1 the first two-field repetition `00` exceeds all three
limits and the first independent pair `01` exceeds only A. Splitting
each into two singleton owners brings both to (1,1,1). At K = 2 the
split of each larger group puts field i in parameter ⌊i/2⌋ at local
ordinal i mod 2, starting at zero. Keeping singleton
wrappers preserves the nonempty path of every leaf. The original entry
facts and call obligations correspond in order. Both callers own their
parameters and only the negative one writes the last field before
passing references. The callees have no writes, every exit returns
unit, and no relation connects groups. The checker proved every good
call and refuted exactly the last bad obligation, with REL-6 and
`31_u64 <= 9_u64`. Redirecting the first field to its sibling in
a dump failed the comparison.

Each additional group adds 74 source bytes in these complete examples,
one more root prefix in `need` and two in each caller. It adds no
proof clause or path guarantee. It adds an owned argument at each
caller boundary and a reference at the callee. There is no additional
source allocation or dynamic check. Runtime cost was not measured.
The examples do not justify splitting a joint invariant, an aliased
owner or a whole-value result without a way to retain the original
relation and ownership at recombination.

#### Splitting larger values

The [additional trials](../../experiments/carried-invariants/rewrites.txt)
measure thresholds over all roots and visits over all recorded uses.
Each triple is the smallest K for A, B and C respectively. The last
two original programs include shared fixture declarations absent
from their splits, so the byte differences there include that change.

| Input and split | Thresholds | Source bytes | Prefix visits | Result |
| --- | --- | ---: | ---: | --- |
| [Depth-two fork](../../experiments/carried-invariants/inputs/fork-split.wf) | (4,4,4) → (2,2,2) | 392 → 513 | 75 → 79 | All eight answers proved in order |
| [Nested fields](../../experiments/carried-invariants/inputs/need-split.wf) | (3,2,2) → (2,1,1) | 624 → 649 | 42 → 46 | Order changed, OP-2 remains |
| [Variant fields](../../experiments/carried-invariants/inputs/twice-split.wf) | (4,2,2) → (2,2,2) | 615 → 471 | 12 → 13 | Order and possible tags changed |

For the fork, move the outer `left` and `right` boxes to separate
owners in that order. Each still contains both inner branches.
At both entries and both calls, each of the four original paths
retains its fields, box contents and bound. Both sources pass.
The split adds one owned parameter, one extra reference per call
and 22 syntax nodes. The caller still takes eight shortcuts, eight
theory calls and 32 literals. Both functions are pure, make no writes
and return unit. There is no extra proof or allocation in the source.

For [the nested original](../../../compiler/src/semantic/kernel/sources/tests/invariants.rs),
the split keeps the reads of `mid.pad` and the separate leaf's `v`,
the sum, and the direct leaf argument. The other top-level field
gets its own parameter. Both versions have no writes. The three
carried goals prove, but `mid, leaf, mid.leaf` becomes
`mid, mid.leaf, leaf` at entry and at the call. A first failure
could move. Preserving order would require interleaving the owners'
items. The active check leaves `a + b` unproved in both versions
(line 23, column 11 in the split).

In [the payload original](../../../compiler/src/semantic/kernel/sources/tests/invariants/adversarial.rs)
one tag selects either `Left.one` or both `Right.two` and
`Right.three`. The split moves `Right.three` before the two ranks
on `Right.two`. It also admits a right leaf paired with a left
second argument that has no `two`. Recovering the original requires
both a common tag and the old order. Both pure functions pass, have
no call or write and return unit. Neither this extra reference nor
the extra argument in the nested trial restores the missing guarantee.
No trial measures runtime costs.

### Isolated retry

[Run 50559800164](https://github.com/Ming-Research/Whitefoot/actions/runs/50559800164/job/156007515037)
at `56525e9df` used a different runner (Xeon Platinum 8573C) and
observed `need` first. Each request ran
`CARRY_VARIANT=leaf CARRY_CALIBRATE=n bash "$PREPARE" calibrate`
in the same build. Keep this series separate from the EPYC readings.

| Declared n, in request order | Command | `need` | `pass` |
| --- | --- | --- | --- |
| 9 | exit 0 | complete | complete |
| 8 | exit 0 | complete | complete |
| 10 | exit 124 at the 635 s deadline | all counters and replays | all counters, replays incomplete |
| 11–12 | unattempted in this job | outside request | outside request |

The [two complete rows](../../experiments/carried-invariants/retry-sweep.jsonl)
are ordered by depth. The [depth 10 checkpoint](../../experiments/carried-invariants/depth-10-before-replay.jsonl)
was printed before the comparison arms of `pass`. The file for the
completed request had no row and failed the depth check. At that
checkpoint, each function had lifted 1,024 facts. The two calls had
each lifted 1,024 claims and all 2,048 answers proved. The fresh
`pass` walk requested 434,628,746,361 bytes cumulatively. There is no
comparison of replay answers for that function in this job.

### Extracted inputs and checker comparisons

The [inventory comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/50559799941/job/156007514837)
at `955451c68` records [counts](../../experiments/carried-invariants/inventory-inputs.tsv),
[source and dump digests, roles, thresholds and controls](../../experiments/carried-invariants/inventory-observations.txt)
and [Lean comparisons](../../experiments/carried-invariants/model.tsv).
All 75 ordered lists agreed, including the 52 synthetic graphs.
Besides the array of nodes, `shapes` root 7 had four model prefixes
and five in the walk. Both returned the same one item. Stopping at
the repeated array saves a prefix here. Continuing down the only
element edge would return to a nominal already on that path.

The job failed on Firn. The ordinary entry check succeeded and all
101,994 recorded lists reproduced, but 960 discrepancies remained
between the signature positions and the walk. The Firn row is
provisional. The earlier missing signatures in indexed-store were
resolved. The borrowed-form run completed on Halo. Its 76,449
observations, the 8,715 in indexed-store and the 77,958 in the pinned
Snowghost renderer contained no carried item. These are controls for
empty work only. The two range controls have direct declarations
and no productive nonempty paths. The adversarial fixtures `mend`
and `need` still give active FN-9 and OP-2 refusals respectively.
Their observations describe only the forms reached.

The accepted [derived composition](../../experiments/carried-invariants/inputs/derived.wf)
has multiplicities (1,2,2) and thresholds (5,2,2). The
[split](../../experiments/carried-invariants/inputs/derived-split.wf)
retains the context, array and boxed field under separate owners.
At both entries and at the call the ordered five paths map to groups
of 1, 2 and 2, reducing the program thresholds to (2,1,1). The
index introduces one binder, irrespective of the array's capacity.
The checker proves the same single ordinary relation. Four range claims form on
each side and `One` declines all four, listed under `unformed` as
`RangeClause`. The split preserves the written relations, with no
write, effect, new proof, or change of unit result. It adds 166
source bytes, two parameters and two reference arguments. Visits
rise from 87 to 93. The range obligations still need a derivation
before their guarantees can be checked. No runtime speed follows.

In [the repeated-read case](../../experiments/carried-invariants/inputs/sharing.wf)
the two arguments denote the same value. After the write both
left-field claims fail. The per-function type cache cuts visits from
28 to 6 with the same work. Reusing four answers within their own
batches halves shortcut decisions, theory calls and literals from
6/12/54 to 3/6/27. A separate derivation control also halves 2/12/44.
Its four hits preserve complete goals. Looking at the claim alone
gives six hits and loses a contradiction and the instance ceiling.
The two tuple rounds, repairs and named proof lookups have separate
compiler controls. These do not supply missing carried range
discharge, atomic exits, proof roots, certificates or DIAG-4 selection.
Carried answers are draft observations outside the verdict. Only
the replay arms compare them inside the checker. For the other
complete graph arms, identical consumer answers are inferred from
ordered list equality.

### Reconciliation and the older renderer

The [position control](https://github.com/Ming-Research/Whitefoot/actions/runs/50562371710/job/156015645428)
failed in both directions. A reference without a usable window looked
like a lost call, and an observed call at such a gap could pass. The
[follow-up](https://github.com/Ming-Research/Whitefoot/actions/runs/50562372495/job/156015648053)
at `f0b8dcc81` resolved all 960 discrepancies. Two deliveries
were due at awaits. Of 102,943 written positions, 606 launches and
350 deliveries had no single convertible window. One further launch
and delivery had no type at the resulting path. Each of the 29
signature types at these gaps had an empty list when considered
separately. These are still 958 unobserved positions. Of the 101,994
recorded lists, nine are additional consultations for checker records
and 101,985 match the remaining positions one for one.

The [counts](../../experiments/carried-invariants/inventory-inputs.tsv)
of all 17 inputs reproduced exactly. The [position log](../../experiments/carried-invariants/resolved-positions.txt)
also retains the source and dump hashes, file, byte and node counts
by role, the module graph sizes, the form inventories and mutations.
For each checkout the digest marked `-` covers the ordered source
checksums. The syntax total includes the bundle root once. Each
module row covers its named entry composition. The ordinary entry
verdict is recorded separately.

| Input | Revision | Syntax nodes | Root types | Recorded lists | Skipped | Direct | Nonempty | Prefixes avoidable by type |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| indexed-store with client | f0b8dcc81 | 34,484 | 363 | 8,715 | 257 | 0 | 0 | 75,557 |
| Halo test | 555dac4f9 | 362,463 | 330 | 76,449 | 2,096 | 0 | 0 | 10,571,082 |
| Firn test | 97b419016 | 737,004 | 1,097 | 101,994 | 6,062 | 13 | 0 | 7,346,451 |
| Snowghost layout oracle | d807aa783 | 950,493 | 964 | 77,958 | 2,566 | 0 | 0 | 3,484,224 |
| Paged range control | f0b8dcc81 | 5,653 | 7 | 9 | 0 | 2 | 0 | 11 |
| Dispatch range control | f0b8dcc81 | 5,922 | 5 | 29 | 0 | 16 | 0 | 66 |
| Derived holder | f0b8dcc81 | 5,725 | 5 | 9 | 0 | 0 | 15 | 56 |
| Split holder | f0b8dcc81 | 5,747 | 7 | 15 | 0 | 0 | 15 | 60 |

Skipped counts are range or run positions and formal calls, separate
from missing windows. The last column subtracts one traversal per
distinct observed type from the sum over all its uses. This assumes
a cache spanning an inventory with identical descriptions. It does
not include lookup, storage, lifting or proof work. The actual replay
cache spans only one form.

The job failed only on the additional old Snowghost lead at
`7b48e44e6`. The unmodified renderer stops at
`css/values/declarations.wf:1299:15` under FORM-3. The local name
`held` is reserved. No function reached observation. This remains a
failed extraction, with no inferred count. The separate pin in the
table above completed.

### What the deeper runs established

The [counter recheck](https://github.com/Ming-Research/Whitefoot/actions/runs/50562372495/job/156015647842)
compared the two complete retry rows, then the [pre-replay counters](../../experiments/carried-invariants/retry-growth.txt)
over 8→9 and 9→10. Walk requests for `pass` rose by factors of
7.4529 and 7.7257, requested bytes by 7.5738 and 7.7715. The
corresponding nonzero proof counters, facts, claims and lift
invocations each doubled. The joint 2.2 limit fails on this series too.

[Run 50562372118](https://github.com/Ming-Research/Whitefoot/actions/runs/50562372118/job/156015646447)
at `c8fc46f60` used the same source and a Xeon 6975P-C. Its independent
[`need` request](../../experiments/carried-invariants/need-sweep.jsonl)
completed declared depths 0–12 with exit 0. All lift counts and facts
doubled on the eleven positive transitions, reaching 4,096. Calls and
derivation work stayed zero. The [results by counter](../../experiments/carried-invariants/need-growth.txt)
reject the allocation criterion for enumeration requests and bytes,
isolated lifting bytes and walk bytes.

The serial and parallel replay controls at depth 1 returned identical
rows. With independent replays after sampling, declared depth 10
completed for both functions with exit 0. Its row was byte-identical
to the [earlier checkpoint](../../experiments/carried-invariants/depth-10-before-replay.jsonl).
All three `pass` replays retained 2,048 shortcut decisions, 2,048
theory calls and 8,192 literals. Within the form, four cache hits
cut visits from 15,354 to 5,118. Grouping had no hits. The depth
10 row is a replication, separate from the preceding ratio series.

The [next controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50564465512/job/156022187118)
at `0e5b0aea7` found that checking the first launch missed a lost
second one, a repeated work field could overwrite the first reading,
and an earlier failed check could suppress a batch comparison.
At `0200814d2` the [model job](https://github.com/Ming-Research/Whitefoot/actions/runs/50564465679/job/156022187568)
caught 79 mutations and reproduced the supplementary graph table.
The [extraction job](https://github.com/Ming-Research/Whitefoot/actions/runs/50564465679/job/156022187383)
reproduced all 75 model comparisons and the pinned compositions.
The pilot through `One` exited 0, the altered observations exited 101
with all three mismatches, and a discarded duplicate changed only the
first call's lift count and the total.

In that job `CARRY_VARIANT=leaf CARRY_ISOLATED=1` completed declared
depths 1–12 with exit 0 on an EPYC 9V45. The [caller samples](../../experiments/carried-invariants/isolated-sweep.jsonl)
matched the complete caller's enumeration and isolated lift allocations
at every depth 1–5 in the same job. The [eleven comparisons](../../experiments/carried-invariants/isolated-growth.txt)
reject 2.2 for enumeration requests, enumeration bytes and isolated
lifting bytes. Isolated lifting requests meet it throughout.
The 10→11 enumeration byte ratio of 2.2004 still exceeds the limit.
These are independent list operations before any derivation.

[Run 50564465836](https://github.com/Ming-Research/Whitefoot/actions/runs/50564465836/job/156022187858)
at `24dc5e402` requested the declared depth 11 alone with
`CARRY_PARALLEL_REPLAY=1` on an EPYC 7763. The entry walk recorded
2,048 fact lifts and all three replays completed. After the message
`judging fork depth=11 declared=true pass` the command reached its
1,070 s deadline with exit 124. The required row was absent and the
comparison failed. This log does not identify the responsible operation.

The [focused retry](https://github.com/Ming-Research/Whitefoot/actions/runs/50567404408/job/156031290585)
at `7e74751db` on a Xeon 6975P-C added `CARRY_PROGRESS=1` to
`CARRY_VARIANT=leaf CARRY_PARALLEL_REPLAY=1 CARRY_CALIBRATE=11 bash "$PREPARE" calibrate`.
The depth-one control logged two lift entries at each of the caller's
three points and completed with six lifts and four proved answers.
At depth 11, `need` again finished including the three replays. The
last progress messages in the original `pass` walk were as follows.

| Consumer | Point | Last observed lift entry |
| --- | --- | ---: |
| Entry facts | [0,0] | 2,048 |
| First call | [0,2] | 2,048 |
| Second call | [0,4] | 256 |

Each message reports entry at a power of two. These are lower bounds.
The last invocation's result and the total work are unknown. The
command again exited 124 at 1,070 s. With no row for the requested
(11, declared) pair, the calibration check exited 1.

### Coverage by stage

This table combines availability only. The ratios above use adjacent
samples within each series. The walk column includes observed boundary
lists, original lift counts by consumer, facts, goals, answers,
derivation counters, fresh-walk allocations and all three comparisons.
Isolated phases cover requests and bytes for list production and
one lift per item. Elapsed samples are separate for all three phases.

| Variant | Function | Depths | Walk | Isolated phases | Elapsed |
| --- | --- | --- | --- | --- | --- |
| Empty | Both | 0–1 | Complete | Complete | Complete |
| Empty | Both | 2–12 | Complete | Complete | Unattempted |
| Declared | Both | 0–1 | Complete | Complete | Complete |
| Declared | Both | 2–8 | Complete | Complete | Unattempted |
| Declared | Both | 9–10 | Complete on retry | Complete | Unattempted |
| Declared | `need` | 11–12 | Complete in the entry series | Complete | Unattempted |
| Declared | `pass` | 11 | Interrupted twice | Complete in isolation | Unattempted |
| Declared | `pass` | 12 | Unattempted | Complete in isolation | Unattempted |

The first sweep at 0–4 lacks actual lift readings. The supplementary
sweep supplies them independently. After two interruptions before
even the first full caller walk at 11, the larger caller was left
untried under the same hosted command deadline. The 10→11 and 11→12
caller walk comparisons remain unmeasured. The isolated series
cannot fill those gaps. Timings stop at the calibration below.

### Elapsed samples on the NUC

The [calibration and retrieval](../../experiments/carried-invariants/README.md#elapsed-controls)
match the measured revision and sources to run 50562378569. The
[full table](../../experiments/carried-invariants/nuc/comparison.txt)
gives eleven batches per phase on each build for both variants and
both functions at depths 0 and 1. For the two-call function at depth
1 with a leaf declaration, the readings in nanoseconds per invocation
were as follows.

| Phase | Batch | Meter min / median / max | Plain min / median / max |
| --- | ---: | ---: | ---: |
| List | 1,024 | 1,358.91 / 1,361.41 / 1,411.03 | 1,384.52 / 1,386.17 / 1,388.91 |
| One lift per item | 256 | 5,340.50 / 5,343.98 / 5,500.50 | 4,726.26 / 4,748.69 / 4,888.28 |
| Fresh walk including derivation | 16 | 107,370.25 / 107,820.88 / 110,322.56 | 99,708.38 / 100,254.56 / 112,307.75 |

The walk intervals overlap. Removing the allocator instrumentation
moved the list and isolated lifting medians in opposite directions.
Each build used the same warmup schedule, with the metered build
first. The samples do not isolate a cause of the allocation growth.
Depth zero has only a direct declaration, so this timing sample gives
no positive-M doubling. Depths 2–12 have no elapsed samples. The
registered linearity test concerns the counters, already falsified,
and supplies no elapsed threshold to distinguish with a larger run.
Neither build times a whole-source check inside these intervals.

### Checking boundary identities, goals and written uses

The [position controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50572053097/job/156046023036)
at `e10239d14` showed that substituting a second observation of
parameter 0 for parameter 1 could preserve the counts. An extra
consultation for a record could even name a nonexistent launch.
The [replay controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50572053097/job/156046023249)
changed a declined clause's guard or roots and an answered goal in
the split fork. All three comparisons still exited 0. The inventory
also lacked the binding member used in the priority queue call.

At `de2ce9dc1` the [model job](https://github.com/Ming-Research/Whitefoot/actions/runs/50572053863/job/156046025708)
passed the slot and record controls. The
[extraction job](https://github.com/Ming-Research/Whitefoot/actions/runs/50572053863/job/156046025463)
checked the [revised observations](../../experiments/carried-invariants/README.md#positions-with-no-observed-list).
The second argument of `need_both` had slot 1 at both launch points
(0,3) and (0,8). Replacing slot 1 with slot 0 failed. Firn's nine
additional list consultations matched the guarded boundaries, four
for requirements, three for exits and two for constructions. The
958 gaps remained. The per-type savings above did not change.

Both alterations of the reversed replay now failed at `pass_row`
with exit 101, even though the derivation declined the clause in
both walks. The edited fork claim failed with exit 1. The job checked
all 29 generated programs and compared the bound goals of the
generated callers, the fork pair and the holder pair. The holder's
five questions matched in original field
order after checking each caller's bindings. This establishes the
identity of the four declined questions and leaves their proofs open.

For [indexed-store](../../../tests/programs/containers/indexed-store.wf),
the declaration of `record_due_compare` on line 103 supplies the
`compare` member on line 132 of `RecordDueOrder` on line 131. The
call of `priority_queue_heapify` on line 194 uses the group at byte
6899. Its expanded slot 2 takes the function from byte 3899. For
example, in this dump concrete caller 23 selected callee 79 and
symbolic caller 334 selected callee 338. Both selected function term
2 for that slot. Removing the binding failed the join.

| Composition | Distinct binding members | Symbolic member uses | Concrete member uses |
| --- | ---: | ---: | ---: |
| indexed-store with client | 9 | 123 | 128 |
| Halo test | 3 | 49 | 98 |
| Firn test | 13 | 146 | 284 |
| Snowghost layout oracle | 0 | 0 | 0 |

Uses count expansions at observed call requests, including repeated
requests. They do not add written nodes. All requested function keys
in these four compositions appeared in the signature snapshots.
These observations concern the recorded entry compositions only.

### Two substitutions that preserve counts

The [first run](https://github.com/Ming-Research/Whitefoot/actions/runs/50574603643/job/156054037562)
at `7af3a209f` accepted both altered observations with exit 0. The
[repeat](https://github.com/Ming-Research/Whitefoot/actions/runs/50574603989/job/156054038402)
at `d17ca43e7` accepted both originals and rejected each alteration
with exit 1.

* In the depth-zero declared row, the calls at (0,4) and (0,7)
  have direct proofs at (0,3) and (0,6). Replacing (0,6) with (0,3)
  in both the record list and the claim lift kept the total at three.
  Both records still preceded their calls. The comparison now also
  requires distinct proof points.
* In the concrete call of `priority_queue_heapify_indexed` on
  [line 997](../../../tests/programs/containers/indexed-membership-program.wf#L997),
  slot 2 still selected function term 2, `record_due_compare`, from
  `RecordDueOrder`. Only the recorded source moved from the binding
  member at byte 3899 of `indexed-store.wf` to the argument at byte
  42512 of the client. The group and the function target now require
  a matching member even when the two recorded sites coincide.

The repeat recovered the same member counts in all four compositions
above. It also reproduced the saved NUC comparison and checked all
22 supplementary rows. Nine allocation series still exceed their
growth bound, so the joint linearity hypothesis still fails.
The first run's self-test summary counted attempted
mutations even when the log reported misses. The
[reproduction instructions](../../experiments/carried-invariants/README.md#reproduce-the-proof-and-binding-controls)
include the separate check of the corrected count.

## What sharing buys

The [negative controls](https://github.com/Ming-Research/Whitefoot/actions/runs/50567403783/job/156031288540)
showed that the tool missed duplicate ranks, missing formation records
and a binder on a plain declaration. The generator also lacked the
two-field splits. At `53c441c51`
the [model job](https://github.com/Ming-Research/Whitefoot/actions/runs/50567403995/job/156031289632)
caught 83 mutations. The [extraction job](https://github.com/Ming-Research/Whitefoot/actions/runs/50567403995/job/156031289360)
repeated the pilot, the checker comparisons, the pinned compositions
and the 29 boundary programs. Altering a fork field while retaining
the counts failed the path comparison. All 83 ordered lists matched
Lean. The array and `shapes` prefix differences remained the only two.

In the [21 extracted inputs](../../experiments/carried-invariants/rewrites.txt),
every declaration pair in the observed root graphs formed and
appeared in at least one list, direct items included. The inactive
synthetic graph separately exercised a declaration with no eligible
path. Unformed goals and unobserved signature positions remain distinct
from failures to form declarations.

| Method | Work saved or guarantee retained | Limit of the evidence |
| --- | --- | --- |
| Original walk | Defines the ordered reference at each use | Even with M = 0 the depth-12 fork visits 20,477 prefixes |
| Whole-graph pruning | One probe after setup on each empty fork | The blocked fork still visits 65 prefixes for two items |
| Shared suffixes | Seven states on that blocked fork | Reconstructing the ordered list still follows a link per retained prefix, including blocked branches |
| Bounded stack | Stops on actual excess, sorts admitted items into order | The witness need not be the earliest one |
| Priority queue | Preserves the first excess in path order, pops three prefixes on the blocked fork | Pays for distances, comparisons and searches excluding ancestors |
| Saturated counts | Decides excess on acyclic graphs without materializing a path | B can require one pass per pair. A witness needs another walk |
| Per-type cache | Avoids repeated list production within a form | Each use still binds the items in its own state |
| Equal problems at one point | Reuses derivation work within a batch | Claim alone loses context. Separate answers and diagnostics remain necessary |

The [synthetic matrix](../../experiments/carried-invariants/first-graphs.txt)
and [setup counts](../../experiments/carried-invariants/supplementary-graphs.txt)
support separating a structural decision from proof. All four empty
criteria and 24 of 27 supplemented refusal series failed the registered
growth test. Bounded productive expansion and acyclic counting still
avoid enumerating every excess path. No such saving removes the need
to discharge the admitted paths. The measured allocation failures
rule out estimating checker cost from their count alone.
