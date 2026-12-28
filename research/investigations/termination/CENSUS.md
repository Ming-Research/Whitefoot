# Step 3. What the termination rules would change

The [candidate](README.md#candidate-rules) would make a difference even
if every writer were willing to add annotations. A test deliberately
holds an object until another context signals. Firn can run arbitrary
Lua after writing data without releasing its objects. Neither has a
finite bound supplied by the writer of the holding block. A finite
scan, on the other hand, can look just as bad when the operation's
contract omits progress.

**Recommendation for step 4:** refine the rules first. Keep the
distinction between a finite hold and a service that can keep waiting.
Settle what progress a library can expose, what entry reads a recursive
contract adds, and whether a service may reserve data indefinitely
between finite statements. Treat the per-trip wait requirement as a
separate decision. It excludes deliberate computation without proving
that a service eventually releases data. Corpus size measures the editing
work, not the merits of the guarantee.

## What was counted

[Run 52111461825](https://github.com/Ming-Research/Whitefoot/actions/runs/52111461825)
compared ordinary source outcomes with recording off and on. All matches
include the rejection rules. No unsupported input, missing verdict or
harness failure remained. The two successful suites below count only
previously accepted inputs. Firn is one historical composition. Its
current module results are a **subset for comparison**, never added to it.

| Input | Functions with bodies | Counted loops | Ordinary loops | Recursive functions | Cyclic components | Cyclic transfers | Atomic statements |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Firn with Halo and std | 2,383 | 551 | 426 | 135 | 22 | 292 | 234 |
| tests/programs | 1,658 | 663 | 198 | 55 | 42 | 89 | 377 |
| Conformance | 6,433 | 610 | 179 | 55 | 48 | 68 | 272 |
| Firn current module subset | 572 | 140 | 151 | 27 | 2 | 62 | 5 |

* The [manifest](../../../tests/conformance/manifest.jsonl) supplied
  5,444 IDs, 2,478 accepted and 2,966 prior rejections. Each ID is an
  independent input. The accepted set includes seven package bodies and
  six std bodies. One ordinary loop is in std. All recursion is local to
  cases. Fifty inputs yielded multiple module or entry views.
* [Programs](../../../tests/programs/) supplied 205 accepted inputs.
  Group each graph directory as one input and the other files by their
  main. Of 210 WF files, the three raw_deflate decoder files are shared by
  vectors, probe and boundary. The slab membership and indexed store
  helpers accompany their respective clients. The two graph inputs have
  multiple views. Check the bundle once irrespective of driver count,
  runtime arguments or alternative invocations. The 135 std bodies
  contribute 12 ordinary loops and 27 recursive declarations.
* The largest view per accepted input alone had 7,070 body occurrences
  and 182 ordinary loops for cases, 2,462 and 352 for programs. Use the
  union across views, collapsing instances by source, for edits. Shared
  library and decoder declarations count once within a corpus. Affected
  programs include every user containing such an edit.
* The [original graph](corpus-probes.md#two-baselines-for-firn) had
  2,574 concrete body instances and 13,599 calls. Firn, Halo and std
  contribute respectively 1,428 / 860 / 95 declarations, 213 / 208 / 5
  ordinary loops and 1 / 111 / 23 recursive functions. Two concrete
  script evaluators share one declaration. Project each concrete
  strongly connected component to its set of declarations and count
  equal sets once. A transfer counts once per caller, call node and
  resolved destination.
* Scope is all bodies with executable instances in the checked views.
  Uninstantiated templates and interface-only declarations have no
  independent body count. As a sensitivity check, following actual calls
  from functions named main gives 2,356 bodies / 421 loops / 135 recursive
  declarations for Firn, 1,641 / 198 / 55 for programs and 4,233 / 113 / 40
  for cases. Only 2,335 accepted cases supply such a root. A source check
  need not have an entry. This check does not select a different entry
  or run the sources.

## Two annotation policies

**Bare** supplies no measures. **Scalar** supplies a measure only when
one candidate works on all continuing edges and observed instances of
the site. Try a changing integer or its mathematical negative, also a
direct length or boxed window length on owned storage. A constant suffices
if no edge goes back. For recursion use the same owned integer parameter
ordinal across the entire component and require strict descent at every
transfer. Use the first common coordinate in lexical order. Leave formal
transfers unmeasured in this policy. A mandatory site left blank blocks
the statement. No inference from the blank to nontermination is valid.

| Input | Mandatory loops / recursive functions / components / transfers | Scalar assignments, mandatory loops / recursive functions | Discretionary loops / recursive functions | All ranked components / transfers |
| --- | --- | --- | --- | --- |
| Firn | 299 / 108 / 20 / 230 | 127 / 1 | 46 / 0 | 1 / 5 |
| Programs | 12 / 0 / 0 / 0 | 3 / 0 | 88 / 11 | 11 / 17 |
| Cases | 10 / 9 / 8 / 9 | 5 / 9 | 96 / 21 | 27 / 34 |

Mandatory means a loop written in a block or work required through
the calls of a guard or block, including bindings of required formals.
There were 2, 2 and 7 local ordinary loops respectively. Firn alone
requires **126 of 213** ordinary loops, with 54 scalar assignments.
Halo adds 168 mandatory loops with 69 assignments and std adds 5 with
4. The earlier 124 came from text reachability. Extrapolating the
six difficult loops in a sample of 40 would conflate missing proof
facts with actual rewrites.

| Input | Marked functions bare → scalar | Marked formals both | Inputs with edits both | Blocked statements bare → scalar | Inputs blocked bare → scalar |
| --- | ---: | ---: | ---: | ---: | ---: |
| Firn | 1,452 → 1,237 | 127 | 1 | 100 → 95 | 1 → 1 |
| Programs | 498 → 359 | 0 | 91 | 22 → 18 | 11 → 9 |
| Cases | 331 → 146 | 1 | 195 | 18 → 5 | 18 → 5 |

Firn's split is 940 → 794 of its own, 459 → 397 in Halo and 53 → 46
in std. Programs have 428 → 304 of their own and 70 → 55 in std.
Cases have 329 → 144 of their own and two in std throughout. A mark on
a body may coexist with a proved measure elsewhere in it. A marked
caller still owes a finite guard and block. Scalar leaves 196, 16 and
one marked block calls respectively and no marked guard calls. Several
violations can share a statement.

The **82 programs and 190 cases** with edits and no remaining blocked
statement are annotation candidates in this model. The other 114 programs
and 2,283 accepted cases have no edit. The controls below show why
neither the candidate set nor the blocked set estimates a universal
minimum. In particular no scalar assignment adds a reference read.
Changing the measure language or the available contracts can change
both counts.

## Which changes need more than an annotation?

[Repair run 52196384380](https://github.com/Ming-Research/Whitefoot/actions/runs/52196384380)
checked the original sources and temporary variants, without running
them. The table holds scalar fixed and accounts for its nine blocked
programs and five blocked cases. Sites in a shared helper count once.

| Source | Inputs | What a repair costs |
| --- | ---: | --- |
| [memory_statistics](../../../tests/programs/memory_statistics.wf#L318-L359) | 1 program | One more expression suffices. On Next the cursor increases, on Needs the limit increases. The other value is retained. The derivation proved the negative of their sum, bindings 17 and 18. |
| [unit_set](../../../tests/programs/unit_set.wf#L82-L92) and the five scan cases in [blocks](blocks.tsv) | 1 program, 5 cases | One missing prelude result relation, plus exit placement where zero goes back to the header. The unit_set variant below was checked. Budget one edited loop per input, roughly 1–5 changed lines each for control flow. The other five variants are estimates. |
| [hash_map_rebuild](../../../lib/std/collections/hash_map/) used by map_hash_map_values | 1 program | Outer length proved. The inner owner retry can return a pair to pending. Need an occupancy invariant, coverage of the probe sequence and an exchange success fact for a vacant bucket. One shared loop and its helper contracts remain open, including in Firn. A blind retry cap could lose the owned pair. |
| [busy_ring_receive](../../../tests/programs/busy_ring_receive.wf#L1-L15) | 1 program | Decision polling under the hold has no bound on the peer. One changed loop head removes the failure but can end before the peer signals. Preserving the exact test requires a different coordination experiment. |
| crossed_statements, guards_beside_held_targets, meta_commit_held, meta_commit_overlap, sleeper_beside_held_statements | 5 programs | A clock can return the same reading repeatedly. A deadline alone supplies no strict per-trip progress. One bounded head per helper changes the duration guarantee. In [crossed_statements](../../../tests/programs/crossed_statements.wf#L17-L28) this removed all five blocked statements. The other four are analogous estimates. |

Thus six timing or coordination tests need a semantic or experimental
choice under today's contracts. One program has a demonstrated extra
proof, one has a checked scan rewrite, and one is unresolved. All five
cases concern scan progress. No call or binding change was forced by a
scalar recursive assignment. Keeping the original time or synchronization
guarantees would require more than the six one-line substitutions.

The original unit_set update is

```whitefoot
set next = map_scan::<unit>(map: map, cursor: next, count: 0_u64, keys: keys);
```

The checked replacement consumes the last batch before leaving.

```whitefoot
let end = map_scan::<unit>(map: map, cursor: next, count: 0_u64, keys: keys);
if end <= next {
  break;
}
set next = end;
```

The [operation](../../../spec/kernel-appendix.md) returns zero or a
larger cursor. Its published contract only states that key count does
not fall. The old loop can return to its head with zero. Now every
continuing edge strictly increases next. With the result relation
published, a test for zero suffices. In the every-key-once case the
present error arm records a bad cursor but continues. A repair should
keep that diagnostic and exit on failure.

The checked bounded substitutions use `for @computing (attempt in
0_u64..1024_u64)` and `for @run (attempt in 0_u64..1024_u64)` in
place of the ordinary heads. These are demonstrations of lost behavior,
not proposed replacements for the tests.

### Where the original Firn work remains

The 172 mandatory loops without a scalar and 107 unranked mandatory
recursive declarations are a work list, not 279 demonstrated rewrites.
They split into 72 / 99 / 1 loops and 1 / 83 / 23 recursive declarations
in Firn / Halo / std. At least the two direct EVAL holds need a
behavioral decision for the original script semantics. The other 93
blocked statements may share causes. No percentage of inevitable
rewrites follows. [Source excerpts from the repair run](https://github.com/Ming-Research/Whitefoot/actions/runs/52196384380/job/161407735300)
illustrate distinct reasons.

* In protocol/protocol.wf:196, clear_args removes one item per trip.
  In commands/sets.wf:96, add_all also calls a map helper after removal.
  Try one nested reference length each, args^.inner.len and
  client^.items.inner.len. The latter also needs preservation across
  the call and termination of the map helper. Neither path was in the
  owned-root trial.
* commands/eviction.wf:117 rejects samples past the largest multiple of
  count. Repeated draws are legitimate. A bound needs evidence about
  the generator's orbit, absent from the count-positive requirement.
  A finite retry limit plus fallback needs a counter, an exit and a
  fallback policy at this loop. Taking a remainder on exhaustion can
  bias the result. The map sample in commands/scan.wf:344 likewise
  cannot assume a successful draw from a nonzero live count.
* scripting/replies.wf:383 advances pos^.at with saturating arithmetic.
  A remaining-byte measure needs room and progress through nested
  replies. Recheck the four self calls and command_reply in the ledger
  if adding that read. Descent, coverage and the need to change the
  parser remain open. The VM's drive has six continuing edges and
  executes user-directed jumps. Its issue is different from parsing a
  finite reply.

## The additional wait rule

Keep the scalar assignments and signature marks fixed. For each input,
identify its blocked statements and exclude only the unmeasured loops
mandatory in that input. An input is hit if any remaining loop has a
wait-free continuing path. It is newly blocked if it had no blocked
statement. Then combine the eligible paths of each written loop across
inputs and count that site once. Count only returns to the same ordinary
header. An exit, a recursive transfer by itself and work on another strand do not
count as waits. A completed atomic statement counts even if uncontended.
A waiting host operation and a context join at its actual WAIT-3 point
count. Starting a child, a compute overlap join and the word waits on a
user signature provide no must-wait guarantee.

| Scope | No returning path | None wait | Some wait | All wait | Extra loops | Inputs hit / newly blocked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Firn, interfaces | 0 | 47 | 11 | 23 | 58 | 1 / 0 |
| Firn, closed graph | 0 | 47 | 5 | 29 | 52 | 1 / 0 |
| Programs, either | 0 | 47 | 1 | 51 | 48 | 31 / 30 |
| Cases, either | 1 | 62 | 1 | 9 | 63 | 61 / 61 |

[Run 52197801923](https://github.com/Ming-Research/Whitefoot/actions/runs/52197801923)
replayed all three corpora. Of 101 declarations shared between program
inputs, only [hash_map_rebuild](../../../lib/std/collections/hash_map/hash-map.wf#L331)
has an unmeasured loop mandatory in some inputs and optional in others.
The owner retry is already required to terminate in map_hash_map_values.
Four other inputs can keep its mark until the wait rule applies.
For example [hash-map-program](../../../tests/programs/containers/hash-map-program.wf#L101)
can reach the retry through this insertion outside any atomic statement.

```whitefoot
let first = hash_map_put::<HashMapScalarKey, u64, 8>(map: &map, key: 7_u64, value: 70_u64, env: &env);
```

The retry can return to the header without waiting. It adds this input,
hash-map-model-program and hash-map-scan-witness to the affected set.
The fourth user, indexed-membership-program, already has other wait
violations. Of the 31 inputs hit, only busy_ring_receive was already
blocked. The original corpus-wide exclusion missed one site and three
inputs. No declaration key spans multiple conformance inputs, and Firn
is one composition. Their counts are unchanged.

These are control-flow paths. They can include infeasible branches.
At an unknown waiting user call, allow both kinds of normal return for
the interface estimate. For the closed estimate start with no returns
and propagate possible returns with and without a wait to a fixed point
through actual calls. Do not import those bodies into modular checking.
A proved nonempty counted range enters its body on the first trip.
That distinction matters in type6-pos-counted-enclosing-break.

For example [probe](../../../tests/conformance/cases/continue-pos-initializer-reference-effects.wf)
can repeatedly take an outer continue without waiting. The inner
lines loop of [wfgrep](../../../tests/programs/wfgrep.wf#L796) can work
in memory or reach output. Firn's connection_events.dispatch changes
from mixed to all in the closed graph. The [service](examples/service.wf)
waits on every continuing path. The optional rule would also make a
finite decoder prove progress where a bare marker would have sufficed.

## Firn. What to do after a script writes

[The four direct EVAL observations and source links](corpus-probes.md#can-a-script-keep-the-statement-open)
cover the two paths in scripting/entry.wf at lines 511 and 578.
A finite SET followed by return 7 gave 7 and a competing GET got v.
A loop before a write was killed. With one declared key the following
ran inside one hold.

```lua
redis.call('SET',KEYS[1],'v'); while true do end
```

The version with zero declared keys used the literal key x. Neither
GET nor SCRIPT KILL replied within its observation window in either
post-write case. The source explains why the hold can last forever.
Both paths resume with an unlimited sentinel after exhaustion following
a write. A backward jump can keep succeeding without consuming anything.
Even pre-write retry doubling can saturate at that sentinel. Merely
making each resume's initial allowance finite still allows arbitrarily
many resumes under one hold.

Compare both repairs also on this **unrun sketch** with enough iterations
to cross the chosen boundary and a GET x arriving after SET.

```lua
redis.call('SET',KEYS[1],'v')
for i=1,1000000 do local j=i+1 end
return 7
```

| Decision | Cumulative finite cap | Resumable slices |
| --- | --- | --- |
| Extent | Debit one invocation balance across starts, retries, fallback and both resume paths. Reserve a distinct finite maximum. Never reset the balance at a write. | Use a finite allowance per slice. Leave both blocks on exhaustion and save the VM, pending command, key scope, phase and outputs. Reacquire access for the same invocation. |
| What GET sees | Keep one isolated final decision. For a prefix-commit policy GET sees v after a limit error, even for the finite sketch. An all-or-nothing error needs staging or undo and GET sees the old value. | Hide intermediate effects until the final decision. The finite sketch still returns 7 and GET sees v afterwards. Simply unlocking between slices permits observations or intervening writes that break isolation. |
| Kill and release | A control request may wait until the cap. Order kill acceptance against first write admission. At exhaustion finish the selected error policy and release even for the infinite input. | Permit controls between slices. Serialize kill and first write admission by invocation identity. A successful pre-write kill forbids that write. A post-write kill can promptly report refusal. An infinite writer can still exclude GET indefinitely. |
| Persistence | Publish the committed prefix and corresponding recovery records once, or discard the staged update and its outputs together. Do not re-run a published SET. | Keep log, reply, notifications and replication pending across slices. Snapshots, eviction, expiry and diagnostics need the same admission rule. Recover only decided effects. Clear ownership after ordered publication, including on disconnect or shutdown. |
| Minimum scope estimate | Two budget branches, one retry policy, shared charging and resume logic, one terminal error path with publication policy. Undo adds a record per touched value or equivalent private storage. | Two exit and re-entry sites plus a saved continuation, busy data state, independent control path, admission at every conflicting operation and finalization. A whole-store reservation is simpler but also delays unrelated keys. |

Both designs need finite dispatch, native operations and callbacks
between charges, including repeated transitions with no backward jump.
A bytecode counter alone supplies no proof for those calls. For work W
in charged units and slice size S, uninterrupted completion takes at least
ceil(W/S) slices if each consumes at most S. Each extra slice adds a
handoff and admission plus state retention. It can avoid restarting the
read-only prefix. A total cap bounds repeated work but truncates some
finite scripts. It avoids per-slice admission and can hold the store for
the whole budget. These are costs in operations, not measured throughput.
The [control study](../places-and-progress/SCRIPTS.md#back-up-one-step-what-must-stay-together)
extends the problem to transactions as a proposed stress case. Neither
repair was implemented in Firn. Both are additional to the existing
SHARE-2 migration.

## Evidence and reproduction

The [full trial workflow](https://github.com/Ming-Research/Whitefoot/blob/a018d37c87c5af506091915f40feabc5b14fe3ff/.github/workflows/tmp-termination.yml)
and [repair workflow](https://github.com/Ming-Research/Whitefoot/blob/27fc40dd9ddc812daf94291241bad58468801fdd/.github/workflows/tmp-termination.yml)
are immutable recipes. Use disposable checkouts of those revisions and
run the named jobs in their stated working directories with fresh
RUNNER_TEMP and the pinned downstream sources. The jobs use gate,
the repository command wrapper and independent caches. The observer
and its CI driver are absent from the resulting tree. No daily check
loads this study.

1. In comparisons, build with the inventory hook and the source-only
   [adapter](https://github.com/Ming-Research/Whitefoot/blob/a018d37c87c5af506091915f40feabc5b14fe3ff/.github/termination-corpus.rs).
   Leave WF_EXTRA absent. Compare WF_STUDY off and on with WF_CENSUS
   enabled. The workflow compiles module run cases to select the entry
   but executes no corpus binary. The [report](https://github.com/Ming-Research/Whitefoot/blob/a018d37c87c5af506091915f40feabc5b14fe3ff/.github/termination-report.py)
   independently enumerates input names and challenges equality by
   deleting a row, adding an input and changing an outcome.
2. In historical, the active checker of Whitefoot
   `2137ff44edd2aa7f81d1d39cd039ffb60cd56b09` accepts the original
   [Firn pin and bound Halo](corpus-probes.md#two-baselines-for-firn)
   in both modes. Run its side-by-side visitor with the same
   [observation code](https://github.com/Ming-Research/Whitefoot/blob/a018d37c87c5af506091915f40feabc5b14fe3ff/compiler/src/semantic/kernel/sources/study.rs).
   Use only the composed graph for this count. In comparisons the
   switched checker accepts 19 of 29 modules. Ten modules and the entry
   still fail with the original EFF-1 or OP-7 diagnostics. Separate entry
   checking also exits 1 at the VM interface. No switched whole-program
   verdict on termination can be inferred.
3. Compare old.json and new.json as in compare. To recover the tables
   below from raw job output, select lines beginning with the indicated
   word followed by a tab, drop that field, sort by the complete remaining
   text in byte order and prepend the table header. The separate repair
   job checks additional expressions without changing the scalar policy.
4. For the wait table use the [per-input workflow](https://github.com/Ming-Research/Whitefoot/blob/efc4d2d09abff0290367c44a3dedad61fa38111e/.github/workflows/tmp-termination.yml)
   and its [comparison](https://github.com/Ming-Research/Whitefoot/blob/efc4d2d09abff0290367c44a3dedad61fa38111e/.github/wait-inputs.py).
   It checks the original assignment, mark and blocked-statement sets
   and applies the same two-user assertion before and after the change.
   Read AFTER 0 for interface counts and AFTER 1 for closed counts.
   The BEFORE diagnostic uses the closed graph only.

| Record | Interpretation |
| --- | --- |
| [LEDGER](sites.tsv) | Group, declaration, L plus loop ID or R for recursion, mandatory bit, selected measure or dash, two wait masks, incoming calls and binding slots. b is a zero-based binding ID, p a parameter ordinal, minus is mathematical negation. A call suffix after # is an analysis node. Masks 0, 1, 2, 3 mean no return, wait-free only, waiting only and both. Use the per-input rows below for the additional wait rule. |
| [WAITROW](waits.tsv) | One row per input and unassigned loop. Blocked records any existing atomic failure in this input. Mandatory records this loop’s obligation here. Select mandatory 0 and mask 1 or 3, then count distinct sites and inputs. Restrict to blocked 0 for newly blocked inputs. |
| [TRANSFER](transfers.tsv) | Concrete cyclic calls projected to written caller, node and destination. |
| [MARK](marks.tsv) | Bare signature edits including @ plus formal ordinal. One means still marked after scalar. |
| [BLOCKED](blocks.tsv) | Remaining scalar failures by enclosing declaration and zero-based atomic ordinal. |
| [MATCH](comparison.tsv) | Original Firn site, comparison, maximum local historical prerequisite gaps and the two answer sets. Loop rows give header, continuing blocks and candidate binding directions in edge order. Call rows give block, callee, formal bit and decreasing parameter ordinals. Empty candidate strings mean no recorded strict candidate. |

The partial group contains the switched module views alone. Its 70 Firn
and 81 Halo loops yield 38 and 32 scalar assignments. Of these 70
assignments, 52 are mandatory in the original composition. Of 151 shared
loops, 98 are mandatory there. Its 27 recursive functions have no
complete scalar component. In all, **151 loop and 62 transfer rows agree**,
zero differ, 275 loops and 230 transfers are historical only, zero are
switched only. The three eval loops each inherit the same five missing
ordinary prerequisites locally. A zero gap count at a caller cannot
exclude missing transitive premises. Treat the entire original graph's
proof counts as conditional. Only the switched subset has current local
evidence. The comparison matches pinned source, site and recorded edge
answers across observed instances. It does not assert identical generic
substitutions, identical proof contexts or interchangeable proofs across
revisions. There was no site with multiple distinct recorded answers
on either side.

### Which obligations match across revisions?

The 213 agreements above compare source positions. Only **three** pass
the stricter comparison in [strict.tsv](strict.tsv). Each row gives the
site, first classification reached, instance counts and query key counts
(historical then switched in each pair). The 718 sites cover 801 and 213
instance occurrences and 1,118 and 228 query keys respectively.

* 505 sites occur only in the historical graph.
* 8 lack stable binding evidence, including unresolved instance names
  or a missing unique concrete signature.
* 163 differ in recorded parameter signatures and 39 in query contexts.
  Internal identifiers are retained, so even a renumbering can prevent
  a match. These are coverage gaps.
* All six paired queries agree. Halo's `compile.int2fb` L0 has zero
  strict directions in two queries. `lex.numeral_valid` L1 has one in
  three and L2 one in one. No recursive transfer passed these filters.
  This evidence cannot establish equivalence for the remaining sites.

The comparison requires no recorded local prerequisite gap, a unique
pairing of concrete caller and applicable callee symbols with their
ordered function arguments, equal parameter modes and types, and equal
edges. Each coordinate and program point must have one observation on
each side. Before comparing directions we compare SHA-256 digests of
the recorded point, operand IDs, point and edge facts and every interned
value node with its type and range. Withholding a prerequisite, changing
a binding or changing the facts independently excluded the matched
`int2fb` row.

To reproduce, follow the [extraction workflow](https://github.com/Ming-Research/Whitefoot/blob/2b2a693c0035a3743eddb01539d79e2728d24f99/.github/workflows/tmp-termination.yml)
through both uploads. The [extraction run](https://github.com/Ming-Research/Whitefoot/actions/runs/52201349251)
produced both files but a separate control used noncanonical empty loop
syntax. The [successful rerun](https://github.com/Ming-Research/Whitefoot/actions/runs/52204493846)
used multiline blocks and reused those files. Run the
[classifier](https://github.com/Ming-Research/Whitefoot/blob/1fcfcc59232a5dfde9e6b452fd2c05b34fefee2c/.github/termination-match.py)
with `compare old.json new.json` in the trial environment. Keep the
tab-separated STRICT rows without their first field. The repeated
PAIRED line selects the mutation control and contributes no extra row.

### What the controls establish

The observer builds a fresh state for the candidate queries after the
ordinary walk. It compares header values to delivered values with edge
facts, and activation entry to evaluated actuals before writes. The
ordinary walk publishes no new fact. The [initial failing comparison](https://github.com/Ming-Research/Whitefoot/actions/runs/52104367441)
caught missing rows with all ordinary checks successful. The
[positive and negative controls](https://github.com/Ming-Research/Whitefoot/actions/runs/52104740477)
then separated scan and half from their unchanged variants. The
[extended controls](https://github.com/Ming-Research/Whitefoot/blob/a018d37c87c5af506091915f40feabc5b14fe3ff/.github/termination-controls.py)
also distinguish reset from entry, a two-coordinate descent, fallthrough
and labeled continue out of a nested loop. The mutual even and odd
case proves both transfers on parameter 4. A withheld bound gives Open,
a missing operand gives unavailable and inconsistent assumptions give
Contradictory. None supports an assignment. The program inventory also
observed a contradictory input in deque_rebase. A failed supplied
measure remains failed even when another reason marks the function.
The scalar policy omits unsuccessful attempts.

The [joint controls](https://github.com/Ming-Research/Whitefoot/blob/1fcfcc59232a5dfde9e6b452fd2c05b34fefee2c/.github/termination-controls.py)
exercise the [final decision](https://github.com/Ming-Research/Whitefoot/blob/1fcfcc59232a5dfde9e6b452fd2c05b34fefee2c/.github/termination-decision.py)
separately from scalar selection. In `work`, an empty loop L0 when
`n == 0_u64` independently marks the function. A second empty loop L1
keeps the mark with no error when unmeasured. Supplying unchanged
`n` at L1 keeps the mark and reports Refuted there. Both ordinary
checks accept. The same decision retains Open, unavailable and
Contradictory for the three exceptional queries above. Even Proved
with a missing prerequisite yields premise-gap. An empty answer list
yields no-answer.

The graph reconciles resolved calls with body inventories, then computes
the least set of marks by following users from unmeasured sites. Binding
an actual constrains its formal, while a call through it constrains the
caller. Removing the service start loses the mark on main. A detached
cycle without a cause contributes nothing. The callback clients have
the same nondecreasing apply edge, but only the recursive client puts
it on a cycle. In both clients the resolved binding of slot 0 of
`library.apply_smaller` to `visit_smaller` has two proved transfers.
Holding both results fixed, formal n and actual n confirm the binding.
Changing only the proposed actual to n+3 gives boundary-failure at
that binding. Zero witnesses the difference. This test compares a
single integer parameter ordinal and offset. Composition uses
actual transfers rather than CALL-6's summary reach.

The structural controls trace entry paths through payloads and moves.
[recursive_tree](../../../tests/programs/recursive_tree.wf) selects
two children under an existing whole-tree read, with two recursive
and one outside call. [tail_list](../../../tests/programs/tail_list.wf)
moves a child by value with one recursive and one outside call. Neither
has a binding. One structural annotation each could remove four marks
including their mains, outside the scalar table. A sibling replacement
preserves the selection, replacing the selected child loses it.
[Window removal](examples/window.wf) requires an entry prefix preserved
by removals. The [first trial](https://github.com/Ming-Research/Whitefoot/actions/runs/52109930774)
missed this origin. The [corrected controls](https://github.com/Ming-Research/Whitefoot/actions/runs/52110974335)
accept removal and withhold credit after restocking despite the same
valid index. Other unrecognized origins remain unknown.

### Descent and added reads are independent

The study treats all recursive coordinates as erased contract reads
at entry. A by-value integer adds no reference footprint. Across the
ranked functions in the ledger there are respectively 6, 36 and 69
incoming call sites in Firn, programs and cases, with zero binding
slots for those functions. No wider row, extra requirement, new
separation or formal edit follows from these coordinates. The binding
column lists actual-to-formal slots, not invocation counts. Unranked
functions have no proposed scalar read to approve.

The [six EFF-5 and FN-4 cases](https://github.com/Ming-Research/Whitefoot/actions/runs/52109932391)
establish the existing boundary. A separate replay inserts one field
into contract reads before caching. In the trials step decreases n
strictly. Its second coordinate is either frame^.marker or frame^.value.
The other parameter writes value. All fields are total. The second
coordinate cannot reverse descent.

| Probe | Result with the extra read | Least repair demonstrated |
| --- | --- | --- |
| Two arguments alias, read marker | Disjoint, unchanged effects | None |
| Same object, read value | EFF-5 overlap at the outside caller | Use n alone, or separate objects if the semantics permit |
| Separate objects | Pass | None |
| Forwarding through two parameters | EFF-5 unnamed read | Declare the read on the forwarder, then revisit users |
| Supplied function reads more than formal | FN-4 uncovered | Widen the formal and forwarding contract together, recheck binding and users |
| Widened interface with aliasing client | EFF-5 overlap even on ordinary widened source | Widening alone fails. Drop the redundant coordinate before changing callers |

Successful pairs compare declared effects. The original graph defines
the required transfers independently of replay with the extra read.
The separate-object replay covers the outside call and self call.
The widened formal replay covers the outside call to apply, formal
call, binding and self call. Both complete sets confirm. Removing one
result at a time while retaining the read, proved descent and every
other success yields missing-boundary in all six trials. None qualifies
as an annotation-only repair. These are constructed boundary
examples. They count no real program as needing a rewrite. The trial
does not decide arbitrary indexed path separation, prove every structural
origin, or synthesize annotations for unobserved generic instances.
