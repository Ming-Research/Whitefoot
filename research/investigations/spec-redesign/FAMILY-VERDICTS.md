# The new checker's verdicts on the contract and invariant family

Item 842 checks the new checker's conclusions on the contract and invariant family (FN, INV, PRF and HOLD of the
active rules) against the draft's targets. Under `RuleSet::Draft` a function takes its verdict from the new checker only
where `compiler/src/semantic/check/draft_acceptance.rs` selects it. This record shows what happens when that selection
widens, stage by stage, on the ledger test. It also gives a verdict on each older report the item names.

Measured 2026-12-21 on trial commits that are not merged. The record serves the works that carry out the stages. It is
deleted at the switch (item 480), as `NEW-CHECKER-PENDING.md` is.

## What decides today

On main (f9a0dc310), the new checker already decides a function's written requirements and postconditions.
`decides` covers Bounds, IntegerDomain, ConversionDomain, RangeFormation, CallRequirement and Postcondition. A function
keeps the active verdict when any of these holds:

- it has a local invariant (a `SourceProof` record, kind `LocalInvariant`, its certificate included) or a loop-header
  invariant (a `LoopInvariant` record, kind `HeaderInvariant`): neither kind is in `decides`, so `deciding` keeps the
  function as `Kept::NotJudged` (`kernel/sources/obligations.rs`, `kind`);
- it has a type-invariant requirement or a carried record (`Kept::TypeInvariant`, `NotJudged`);
- it has a range fact, an inconclusive range obligation or a certified loop (`Kept::Range`);
- a record is unanswered, unformed or unselected.

The FN part of the family is therefore already compared by the ledger test. The INV and PRF parts, type invariants and
range clauses are not. HOLD-1 is retired in the draft: the 26 HOLD cases are `removed` ledger entries
(capability-retired), so HOLD has no verdict to compare.

## Method

Each trial commit replaces the selection with a staged one (`TRIAL_STAGE`). It prints one line per function ("decides"
before, "decided"/"kept" after, the first failure) and appends lines to the ledger files:

- every ready line of the family's records (`T3-READY-LINES.jsonl`, `T4-READY-LINES.jsonl`, the ready lines in
  `T1-TARGETS.md`);
- the pending lines of `NEW-CHECKER-PENDING.md`;
- one line for each implicit manifest case of the family's rules, at its manifest verdict;
- the witness programs below (`tests/conformance/next/cases/t842-*.wf`).

The workflow `tmp-842-widened-ledger.yml` runs
`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules` and sorts each entry by origin and
outcome.

| Run | Commit | Selection | Entries | Failed |
| --- | --- | --- | --- | --- |
| [50795404897](https://github.com/Ming-Research/Whitefoot/actions/runs/50795404897) | ca3a4f89d | as on main | 2712 | 270, all appended lines |
| [50797203758](https://github.com/Ming-Research/Whitefoot/actions/runs/50797203758) | 7233e1fd9 | stage I: local and header invariants, certificates | 2717 | 257 (13 green entries) |
| [50797202675](https://github.com/Ming-Research/Whitefoot/actions/runs/50797202675) | 0d984a809 | stages I and II: also type invariants and carried records | 2717 | 260 |
| [50795405807](https://github.com/Ming-Research/Whitefoot/actions/runs/50795405807) | b7d12bbad | all: also range clauses and the draft-only goals | 2712 | 296 (60 green entries) |

In every stage, a certified loop keeps the active verdict, as today. Stage I decides 6569 functions where main decides
6296. Stages I and II decide 6838.

## Stage I: invariants and certificates

### Green entries stage I breaks (13)

**Four positive targets whose certificate the derivation does not need.** The decision `redundant-certificate-rejected`
applies, with [PRF-1] and [DER-3]. C6 (`C6-COMPARISON.md`) already judged these redundant, and the draft rejects each
at PRF-1:

- `op4-pos-recursive-window-contract` (t5, accept);
- `prf1-pos-integer-tightening-midpoint` (t3, run 0);
- `prf1-pos-binder-multiplicity-comparison-step` (t3, run 0);
- `share2-pos-binding-named-only-in-use-step-one-object` (t7, run 0). C6 gives its corrected line.

T3 sets a pattern for this: the entry becomes the rejection, and a `-without-certificate` case keeps the point.

**Eight entries that need a window's capacity at a loop header.** The failing atom is `‹the value a loop iteration
starts with› < ‹the value a loop iteration starts with›`, at `place_back` inside a counted loop whose only invariant
states the length:

- `op10-pos-clear-every-shape`;
- `par2-pos-paged-element-subtree`, `par2-pos-paged-page-subscript` and `par2-pos-paged-run-partitions`;
- `par2-run-emit-fragments-natural` and `par2-run-emit-fragments-reads-the-previous-slot`, whose loop mirrors
  Snowghost's `finish_lines`;
- `ref4-pos-paged-run-reslice`;
- `msr1-pos-the-four-measure-readers`. Here `sum_two + run_capacity` reads the capacity after such a loop, which bounds
  it from below only.

The draft gives this rejection. `place_back`'s row marks its window left [EFF-5], so the step writes the whole window,
its `cap` included. This is the reading T7 records as certain for the same case (`T7-TARGETS.md`, PAR-1 table). At the
header, every path at or below a place the loop may write gets a value of its own [STATE-5]. The row's result fact
`cap(w') == cap(w)` [OP-17] belongs to a next-header input, and no fact of an input enters the header [STATE-5]. No
STATE-2 row gives the capacity of a `Box<Slots<T>>` or `Box<Paged<T>>`. So `len < cap` at the call is not derived
[REL-6]. The targets in the ledger were written against the active rules, where `place_back`'s declared row writes only
`next` and `len`.

Under the draft, the program keeps its point when it states the capacity in the loop, for example with
`invariant room: p.inner.cap == 1025_u64`.

**One read of a named constant's field.** In `type5-pos-measure-named-source-fields`,
`cvt.defined::<u32, u8>(static_len)` fails, where `static_len = fixed.len` and
`const fixed: Span = Span(len: 7_u32, ...)` is a source struct whose field is named `len`. The draft's STATE-2 row for a
constant read gives `static_len == 7`. The new checker does not derive it.

- Guess, not confirmed: the field step is read as the measure `len` rather than the field, or the constant row does not
  follow field steps.

### Lines stage I reaches (32 beyond main)

From `T3-READY-LINES.jsonl` (26):

- `inv1-neg-l0-join-missing`, `inv1-neg-l0-scaled`, `inv1-neg-l0-three-term`;
- `prf1-neg-fact-killed-by-write`, `prf1-neg-inexact-combination`, `prf1-neg-wrapped-index-certificate`;
- `prf1-pos-chained-weighted-premises-without-certificate`;
- `prf1-pos-explicit-affine-proof` and `-without-certificate`;
- `prf1-pos-explicit-factor-without-certificate`;
- `prf1-pos-full-use-capacity` and `-nonredundant`;
- `prf1-pos-measure-named-field-factor` and `-without-certificate`;
- `prf1-pos-mixed-named-and-relation-without-certificate`;
- `prf1-pos-multiplied-relation-use-without-certificate`;
- `prf1-pos-one-proof-many-consumers` and `-without-certificate`;
- `prf1-pos-proof-to-postcondition` and `-without-certificate`;
- `prf1-pos-reprove-replacement-image` and `-without-certificate`;
- `prf1-pos-scaled-invariant-after-exhaustion`, `prf1-pos-scaled-invariant-in-header-body`;
- `prf1-pos-three-weighted-premises-without-certificate`;
- `prf1-pos-write-after-scaled-invariant`.

From `T1-TARGETS.md` (6): `ent5-neg-header-frozen-flat`, `-nested` and `-nested-release`, and
`ent5-pos-header-real-boundary`, all reject PRF-1; and `ent5-neg-offset-derived-only` and
`ent5-neg-offset-delivery-derived-only`, both accept.

### Lines main already reaches (17)

These were never moved into the ledger:

- `call4-pos-indexed-writable-set-result`, `call4-pos-result-field-stored-in-array-element`;
- `fn10-neg-reference-requires`, `fn10-neg-release-requires`;
- `fn8-neg-guard-through-rebound-local-holder`, `fn8-neg-old-holder-guard-through-original-target`,
  `fn8-neg-requires-non-bool-check`;
- `fn9-neg-return-call-result`, `fn9-neg-return-subscript-element`;
- `rel1-neg-requirement-bool-disequality-unproved`, `rel1-pos-requirement-struct-disequality`;
- `type11-neg-measure-read-keeps-debt`, `type11-pos-box-content`, `type11-pos-nested-inner-outer`,
  `type11-pos-received-value-sealed` (T3);
- `const2-neg-enum-const-with-a-window-payload` (T4);
- `call4-neg-indexed-writable-set-result` (T1, accept). The trial appended it at its manifest verdict, reject FN-8,
  and the draft front end accepted it, which is T1's ready target [CALL-6, STATE-3].

Five pending lines also pass: `type11-neg-enum-payload-argument`, `type11-pos-enum-payload-field-argument`,
`type11-pos-enum-payload-interface-member`, `type11-pos-enum-payload-option-argument` and
`type11-pos-payload-binder-sealed`. Item 891's plan moves its five passing pending lines back, so they are left to it.

## Stage II: type invariants

Stage II breaks 11 more green entries:

- carried requirements: `ent5-pos-value-carrier-enum-delivery`, `type11-pos-range-spelled-element-beside-debt`;
- carried-invariant drafts with no checker record: `type11-neg-join-unrefined-payload`,
  `type11-pos-enum-payload-error-variant`, `type11-pos-enum-payload-source-enum`,
  `type11-pos-recursive-enum-payload-producer`, `type11-pos-recursive-mutual-producer`;
- a written call's type-invariant facts: `type11-neg-written-referent-ancestor-window`,
  `type11-pos-requirement-and-index-after-written-call`, `type11-pos-window-reference-after-written-call`,
  `type11-pos-written-field-referent-window`.

It also turns the pending line `type11-pos-enum-payload-option-argument` from passing to failing.

It reaches 9 lines:

- `type11-neg-construction-operand-broken`, `type11-neg-enum-payload-struct-field` (T4);
- `type11-neg-move-up-list-keeps-debt`, `type11-neg-option-payload-broken`;
- `type11-neg-swap-below-level-becomes-cover`, `type11-neg-unknown-position-whole-container`;
- `type11-pos-enum-payload-struct-field`, `type11-pos-grow-keeps-length-sealed`, `type11-pos-stored-field-holder`.

31 C7 ready lines still fail. Element invariants of a container stay unanswered, so the active checker keeps those
functions and accepts their negative targets. The active front end also refuses generic arenas at TYPE-11 or INV-1
before the new checker runs.

Item 1104 (the carrying rule and the identity of generated obligations) changes exactly this code. Stage II is part
of item 1103 (the boundaries and diagnostics of carried invariants), which waits for item 1104.

## Stage III: range clauses

Stage III breaks 36 more green entries.

**25 callee range requirements at calls** (`draft RangeRequirement`, no checker record), for example
`forall zero(k in 0_u64..1_u64): source^[i] == 0_u64`:

- `eff5-pos-contract-*-separate` (6, with `eff5-pos-contract-definition-measure-beside-element`);
- `range1-pos-aggregate-*` (10), `range1-pos-equality-nongeneric`, `range1-pos-generic-instance`;
- `range2-pos-bool-guard-implicit-else`;
- `range3-pos-aggregate-projections-one-instance`;
- `range3-pos-ok-routed-postcondition`, `range3-pos-routed-postcondition`, `range3-pos-result-list-postcondition`,
  `range3-pos-postcondition-producer`;
- `rel6-pos-atoms-within-the-ceiling`.

**8 call requirements:**

- `range1-pos-payload-binder-box-content`, `range1-pos-variant-bool-operand`;
- `range2-pos-bool-guard-binding`, `-payload` and `-then`;
- `range2-pos-helper-append-affine-frame`, `-boundary` and `-frame`.

**3 others:** `range2-neg-free-empty-requirement` (wants OP-14, reaches REL-6),
`share2-pos-binding-named-only-in-inactive-range-use-one-object` (reaches PRF-1) and `type11-neg-range-construction`.

It reaches 1 line, `inv1-neg-false-target-with-range-fact`.

The callee's range requirement at a call needs its own record and a derivation of a `forall` goal from range facts.
Today it is the draft-only goal `RangeRequirement` and decides nothing. Stage III is item 1664, which also takes O375,
O406 and O5144.

## Witness programs

The witnesses are the programs in `tests/conformance/next/cases/t842-*.wf` on the trial commits, judged in run
50797203758 (stage I).

| Report | Program | Draft verdict wanted | Reached at stage I | Reading |
| --- | --- | --- | --- | --- |
| O403 | a copyable struct given from both arms, then `original.value == chosen.value` required | accept | accept, its control (one arm gives a new value) rejected REL-6 | the new checker already decides it on main: a join keeps a value both inputs share [STATE-3] |
| O449 | clamp, lockstep counters | accept | accept, both controls rejected | already decided on main |
| O449 | binary search, header `low <= high`, `high <= keys^.len` | accept | accept, its control (`set high = target`) rejected at the header invariant | main keeps the active verdict, which rejects OP-4 at `keys^[mid]`: the report reproduces on the active checker only |
| O373 | local invariant `n + rows^[index].len == n + rows^[index].len` with const generic `n`, index 0 | accept | accept | the symbolic instance has no run; no "unsupported" stop |
| O373 | the same at index 4 | reject REL-6 (REL-4's definedness owed by REL-6) | reject OP-4 | the new checker leaves the record unanswered: a const generic read has no value (`resolve` in `kernel/sources/contracts.rs` answers `Root::ConstGeneric` with none), against [MSR-6]; the active checker rejects |
| O375 | `let r = &v; need(value: r);` under a range fact | accept | reject FN-8 | the function has a range fact, so stage I keeps the active verdict, which rejects; the new checker's verdict waits for stage III |
| O375 | controls `set v = 9_u64` and a weaker range | reject | reject | |
| O402 | `requires p is Some` | accept | reject GRAM-2 | the active grammar refuses the form under Draft; REL-1 admits variant atoms; waits for the switch |
| O415 | `ensures result == value` on a struct | accept | reject FN-9 | the active formation refuses it; REL-1 admits value equality; waits for the switch |

## The older reports

"Reproduces" names the checker it reproduces on. "Gone" means the draft or the new checker no longer has the defect.

| Report | Verdict | Ground |
| --- | --- | --- |
| #474 stand-ins, #484 counterexamples | stage I checks invariants and certificates on the real derivation. Of #484's type-invariant counterexamples, those stage II reaches are rejected; the C7 container ones are not reached | stages I and II above |
| O373 | the "unsupported" stop is gone. A new-checker gap remains: const generic reads have no value | witness table |
| O375 | reproduces on the active checker. The new checker's verdict waits for stage III (item 1664) | witness table |
| O387 | 44 clauses counted. Precise effects could remove 7 (4 class A, 3 B-n); 37 need EFF-2 row truncation or the prelude's front rows | O387 table below |
| O402 | (1) sums of entry lengths in postconditions: REL-2 admits them, but the active formation refuses FN-9; the ready line `rel2-pos-ensures-sum-of-two-entry-lengths` waits for the switch. (2) `requires p is Some`: REL-1 admits it, the active grammar refuses GRAM-2. (3) an element's field in a postcondition: REL-2 admits subscripted reads, so it waits for the switch | REL-1, REL-2 |
| O403 | gone in the new checker, decided on main | witness table |
| O406 | the call site's per-element facts are callee range requirements, so this is stage III, item 1664 (`eff5-pos-contract-definition-measure-beside-element` fails there). Defines are substituted before formation [REL-1] | stage III |
| O5143 | the three certificates and `share2-pos-binding-named-only-in-use-step-one-object` are redundant; their targets change | stage I |
| O5144 | `share2-pos-binding-named-only-in-inactive-range-use-one-object` reaches PRF-1 at stage III. Whether the certificate is redundant at its one active instance is judged by item 1664 | stage III |
| O415 | REL-1 admits a value equality between two values of one non-integer type that has `==`: structs, enums and arrays of equality types [OP-16], and a type parameter at each concrete instance that has `==`, the symbolic instance taking it as an integer [REL-3]. The theory step reads such an equality as its parts' comparisons [DER-1]: a struct's field equalities, an enum's variant and its payload's, an array's elements'. A loop invariant compares with a copy taken before the loop, since `entry(...)` is only in postconditions [MSR-3]. No rule needs adding. The active formation refuses the form under Draft, so it waits for the switch | witness table |
| O420 | constants at a call enter as values and are not folded. A merged coefficient beyond i128 makes the relation unformed (`relation/form.rs`, `Limit::BeyondI128`), and the function keeps the active verdict. REL-2 bounds no constant, so this is a remaining deviation, which item 1653 takes (O5505) | code reading |
| O434 | REL-6 binds a function formal's contract. The new checker stops at `Unsupported::FormalContract`, and the active front end refuses RANGE-1 under Draft. Waits for the switch | REL-6, code reading |
| O435 | `fn9-neg-enum-generic-nondata-instance` (t3, reject REL-6) misreads the draft. Relations form at the symbolic instance and at each concrete one [REL-3], and Bool is an equality type [OP-16], so its target is run 0. The ledger keeps the reached entry beside a ready line (decision `a-reached-target-keeps-its-entry-beside-a-ready-line`) | REL-3, OP-16 |
| O439 | an unformed postcondition makes the whole function keep the active verdict under Draft (`Kept::Unformed`), so a shifted number cannot change a draft verdict. The active behavior is not compared here | `draft_acceptance.rs` |
| O447 | gone with HOLD-1, which the draft retires. The one-object atomic statement [SHARE-2] replaces it | rule map |
| O449 | the active checker loses the header bound. The new checker keeps it at stage I | witness table |
| O452 | REL-5 condition 4 keeps "each field private, or public and readonly". This is a language proposal only | REL-5 |

## O387: the "capacity unchanged" postconditions

A subagent counted the clauses in `lib/std/collections`, and the totals were checked again: priority queue 15, deque
10, vector 8, slab 6, hash map 5, so 44 in all. 19 of the 44 are the declaration's copy in `module.wfm` beside the
definition, which MOD-7 requires.

| Class | Clauses | What would remove them |
| --- | --- | --- |
| A: the row already leaves `cap` out | 4 (`deque_push_back`, `deque_pop_back`, declaration and definition) | nothing: the clause is redundant under exact rows, and deleting it changes no derivation (inferred, not run) |
| B-n: a narrower legal row exists | 3 (`grow_vector_remove` ×2, `hash_map_exchange`) | writing the narrower row |
| B-w: a computed-index element write forces the whole-window row | 31 | EFF-2 path truncation at a computed subscript (proposal 1C in `research/investigations/layout-friction`) |
| B-p: front operations call `place_front` or `take_front`, which mark the window left | 6 | a narrower row for those operations in the draft's table |

Under the draft, a row's `cap(w') == cap(w)` is a result fact at the call [OP-17]. A library function's clause states
it again for its own callers. Across a loop header no row fact survives [STATE-5], as the eight entries above show.

There are two ways to keep the capacity:

- A row that leaves `cap` unwritten keeps it at every header, since STATE-5 gives an unwritten path its entering value.
  For library functions this removes the A and B-n clauses, and the B-w and B-p clauses once their rows can be narrowed.
- A form that states "this function keeps a measure" removes the clauses but not the header loss, unless STATE-5 also
  reads it.

This item makes neither change.

## Limits

- The trials append lines to the ledger files and print from the selection code. They do not change what a decided
  function's rejection prints. The rule and span of each failure are those of the trial's mapping: REL-6 for invariant
  failures and the certificate's own rule for certificates.
- The cause of the `type5-pos-measure-named-source-fields` failure, and the absence of other causes for the eight
  capacity entries, are not confirmed by a fix.
- The test times the runs print (65 s on main, 84 s at stage I, 77 s at stages I and II, 104 s with everything) come
  from different runners, with printing and added lines. They are not a measurement of the widening's cost.
