# How much work does carrying every invariant require?

Investigation for #1106, before measurement. Can sharing keep checking
practical while preserving each path's guarantee? Which combinations
would each proposed structural limit exclude, and how much work would
it take to discover excess? Compare on identical sources. This supplies
evidence for #1105. It selects no limit or language change.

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

Use the manual measurement workflow only. Verify that complete rows
can be recovered before increasing scale. Separate builds, extraction,
whole-source checks and program execution. Measure allocation requests
and requested bytes separately from elapsed samples. Calibrate against
known allocations and an empty interval. Repeat small runs and inspect
spread before sizing larger ones. Separate enumeration, lifting and
formation, fact propagation, automatic derivation, certificate checks
and proof retention where implemented. Report missing stages explicitly.
Keep tracing outside timed comparisons and compare instrumented and
untouched controls with matched inputs and caches. Attribute a change
only if removing the suspected work also moves the measured cost.
