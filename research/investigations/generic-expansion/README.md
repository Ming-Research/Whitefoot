# How much implicit specialization do real programs need?

Can a structural limit keep the combinations needed by container clients,
Firn and Halo while allowing a checker to refuse excessive expansion cheaply?
The comparison is for #1095. It makes no change to acceptance. #1094 chose
[a limit that grows with the written code](LIMIT.md), judged in each module's
own check, and proved its bound for one module's input. The draft states it as
FN-12, which the compiler judges under the draft's rules.

The [measured comparison](../../experiments/generic-expansion/COMPARISON.md)
reports where the limits first fail, the effect of unrelated clients
on C and what it costs to reduce the indexed program's demand.

The [draft](../../../spec/next/kernel-spec.md) requires instance checking
(FN-2), group expansion (FN-3), direct calls (FN-5) and a finite dependency
graph with restrictions on cycles (FN-6). Finiteness leaves the number of
distinct vectors open. The [earlier experiment](../containers-and-resources/BEHAVIOR.md)
counted emitted functions. Its elapsed times describe that compiler only.
This study distinguishes reaching a vector, checking a body, proving its
obligations and emitting code.

## Comparisons fixed before measurement

Count source bytes and original syntax nodes once per written record. Keep
graph rows, interfaces, bodies and the compiler-supplied prelude identifiable.
Also report expanded edges, without counting generated group members as new
written applications. Identify declarations by package, module and declaration
and sites by record and node path. A target is a function or nominal template.
Preserve the complete ordered arguments after group expansion. Intern equal
subterms by structure, with the declaration and children of each nested
function or nominal application, binder identities for parameters and the
operator and ordered operands of symbolic constants. Use evaluated values at
concrete instantiation after CONST-1. Count unique terms and references to
them separately. Display names and rendered type strings do not decide equality.

An origin is an ordinary declaration root, a template's own symbolic seed
or an independently written closed application site. Only closure visible in
the written arguments resets an origin. An application that becomes closed
by substitution inherits the origin. At a bound call preserve the binding
site and the call site. Include supplied functions even if uncalled, and
charge an operand-directed prelude request at the operation selecting it.
Count a seed as a discovered key and show it separately from implicit
arrivals. A return to the same key via an implicit edge counts once among
implicit arrivals. A new incoming origin propagates even at a shared key.
Keep symbolic and concrete results separately identifiable, and count
distinct keys across both when testing a limit in a given checking context.

For a target d, compute eligible origins E(d) by reachability over written
edges before instantiation. A path from a seed must contain at least one
implicit edge, and stops at the next independently closed application,
which starts its own paths. Include the written flow of function bindings.
Keep the actual set of sites, including those whose possible edges prove
infeasible. Use only the records visible to the module for its verdict
(MOD-8), with a separate composition analysis. Let V(s,d) be the distinct
implicit vectors actually reached from s at d, preserving correlations.

| Candidate | Condition at each target | Least positive K for a complete graph |
| --- | --- | --- |
| A | Each V(s,d) has at most one member | B at 1 |
| B | Each V(s,d) has at most K members | Maximum set size, at least 1 |
| C | The union over s has at most K times the size of E(d) members | Maximum ceiling of union size divided by eligible origin count, at least 1 |

An empty target needs no allowance. A charged target with no eligible
origin is an instrument error. Compare K = 1, 2, 4, 8 and the positive
integers at and immediately around each observed transition. These values
sample sensitivity. Frequency in this corpus cannot select a language rule.

For complete inputs, compare a written-graph traversal with a separate trace
of compiler requests before deduplication. Reconcile both directions by phase,
requesting instance, site, request kind and full target key. Preserve repeated
requests as evidence of work. Compare origin propagation independently.
Explain differences against the rules and the input. Withhold conclusions
from a graph with unexplained differences. Compute all thresholds from one
reconciled graph.

For refusal, start again with the written graph alone. Expand only unseen
origin and key pairs. On the first excess, retain the eligible origins,
distinct excess vectors and predecessor evidence. Count attempts, expanded
pairs, term insertions and repeated arrivals through that point. A and B
admit at most K times the number of origins times the number of targets
charged pairs, taking K = 1 for A. C bounds keys by that product but may
propagate each key for every origin. Account additionally for seeds, each
key's outgoing edges, the work of constructing a vector and its shared
subterms, and witness output. Test larger refusals without a completed trace.
Time, work spent and traversal order never select a verdict.

## Independent controls

| Input | Required observation |
| --- | --- |
| Two disjoint injective constructors at each of n levels | 2^n concrete step keys at the last level and 2^(n+1) − 1 in all |
| Same constructor twice, then a single call | n + 1 concrete step keys in either case, with different site counts |
| n positions independently reset from u8 to u16 | 2^n reachable concrete vectors including the seed, one per subset |
| One chain applying Pair to the same child twice | One new shared constructor per level, two links to the preceding term |
| Two eligible sites s,t contributing {x,y} and {x} | Exactly s,t, union {x,y}, B minimum 2, C minimum 1 |
| Change only t to contribute {z} | Exactly s,t, union {x,y,z}, B and C minima 2 |
| Small const circuits using u8 inputs, complement and product | Compare every input with its truth table, including correlated inputs, an unsatisfiable condition and one final 256 outside u8 |
| Last reachable error in either traversal order | The complete in-limit check reports CONST-1 at the intended application. Structural refusal supplies no evidence about later errors |
| Closed callback cycle, growing arguments, permuted positions | Preserve the existing FN-6 positive and negative controls |
| Remote generic receives an allocating callback | Both implementations retain the component edge and caller verdict. Only the implementation calling it reaches it from the no-heap entry |

Check the two-source expectations independently on the complete analysis
and the bounded walk at K = 1 and 2, reversing arrival order. Test unrelated
source additions and unchanged interfaces with changed implementations.
Distinguish CALL-6 component edges from MOD-17 execution edges. The active
counterparts are FN-9 and STOR-8. Keep formal cases unchanged.

## Workloads and measurement

Use the [container test bundles](../../../compiler/tests/programs/containers.rs)
for indexed membership (both files) and the hash map. Preserve the repeated
lookup sites, differing bindings, callback identities and capacities. Use
the [downstream pins](../../../.github/measure-programs.pin) and the graph,
entry, dependency and option selections in the
[build measurement](../../../.github/measure-firn.py) for firn-test and
halo-e2e. Record revisions and input hashes. A build failure is a reportable
gap and cannot silently remove an input.

Only the manually dispatched measurement runs the instrument and its
self-tests. First show that wrong or missing evidence fails, then that the
corrected controls pass. Start with the smallest distinguishing examples.
Record command statuses, repetitions, spread, machine, toolchain, compiler
revision, options and cache state before choosing larger sizes. Check that
the pilot's rows are retrievable. Keep compiler construction apart from
program compilation. Alternate stock and instrumented runs on identical
source with fresh caches and compare verdicts, rejection locations and
output bytes. Collect detailed traces separately from elapsed times.

Report actual body checks, reuse, analyses and proof roots separately from
vector counts and shared terms. Distinguish checking, traversal, lowering,
IR emission and native build time, IR bytes, emitted definitions and native
text bytes. Follow the [research method](../../README.md) before attributing
proof cost. An absent phase has no reading. Keep stock costs for a refused
input separate from the cost of finding the structural witness.

## What would rule a proposal out

Reject a counting implementation that duplicates equal keys exponentially,
misses a terminal error within its boundary, relies on an already expanded
inventory for refusal or changes its answer with iteration order. Reject a
restriction that changes a caller's verdict on a remote implementation edit,
allows unrelated declarations to decide a verdict or loses a required
composition without a feasible rewrite. For each affected pattern minimize
the example, try an explicit closed application or a split helper in a copy,
check behavior, direct targets and contracts, and measure the change in
source, checks, proofs, times and bytes separately. Report retained patterns
and counterexamples per candidate and K. A bounded instance count alone
does not bound rendering repeated subterms or all invariant paths.
