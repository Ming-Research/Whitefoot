# Rechecking old reports of over-strict rejection (#1697)

Question: which of the 27 reports of #1697 still hold under the active checker,
and which under the draft specification's rules (`RuleSet::Draft`)?

`probes/NN-<what>-pos` is a program that item NN of #1697 wants accepted;
`-neg` is one it wants refused. The suffix is the report's wish, not a verdict
of either specification. For items 02 and 08 every program is accepted and the
wish concerns the parallel permission. A directory holds a module program,
where a field can be `public readonly`.

## Runs

A temporary test printed, for each probe, both verdicts, the draft's decision,
the new checker's answer to each record and both permission reports.

| Run | Commit | What it judged |
| --- | --- | --- |
| 51156444130 | fa78df0c7 | the compiler of main at 02eb7cb0a |
| 51158254795 | d7cbdf731 | the same with the two trial changes below, and 156 kernel, analysis-form and effect tests, which passed |
| 51160781930 | 40a9d3a0e | the first compiler again, with the four `17-product-callee-fact` probes and the rewrites of items 1a and 9 added |
| 51162749251 | 66da39711 | the first compiler, with the rewrites of items 10, 23 and 27 added |
| 51162749881 | c09e29717 | the same with one rule of `kernel/derive/problem.rs` taken out, for item 11 |
| 51164015093 | 2b592cf0d | the first compiler, with the three `16-rebind` probes added |
| 51177694321 | 4699e0c58 | every probe on the compiler with the repairs below, and 160 kernel tests, which passed |
| 51186590849 | 78e863f9c | every probe again after main at 789e110c0 (#1656) was merged, and what each ledger entry of this work reaches |

Nine probes were repaired between the first two runs; the answers for items 3, 25
(recorded subscript, written allocation count) and 26 (module form) are from
the second.

## Verdicts

The table gives the verdicts of the last run. Where this work changed one, the
State column names the repair, numbered as in "Repairs" below, and what held
before it.

"New proves" means that the new checker proves the obligation in question and
that the function keeps the active verdict for another reason.

| Item | Active | Draft | State |
| --- | --- | --- | --- |
| 1a swapped references | rejects | rejects, EFF-5 | the draft's own rule: REF-1 checks every member of the set |
| 1b `x != 4` after a join | rejects | accepts; the control rejects | reached |
| 2 loop reading through an alias | denies the alias form | new permission grants it and denies both controls | repair 1; it granted the controls before |
| 3 nested subscript, readonly fields | rejects | accepts; the control rejects | reached since #1656, which answers a requirement's subscripts |
| 3, 20, 26 writable fields | refuse the clause | refuse the clause | the front end's formation; the draft admits the read (REL-2) |
| 4 element through a range | rejects | rejects | #1664, change 4 |
| 5 function argument of a nominal | accepts equal, rejects different (TYPE-5) | same | reached; no unsound acceptance |
| 6 `+wrap`, `-wrap`, `*wrap`, `ishl` | rejects | rejects, REL-6 | the draft's own rule: OP-17 publishes no equality |
| 7 per-element bound at a call | accepts, with and without the invariant | new proves | reached |
| 8 Paged loops | permits five forms, denies the neighbour | same | the five minimal forms are reached; the 415 Snowghost loops of the report were not rechecked |
| 9 page beside an element | rejects | rejects, EFF-5 | the draft's own rule: OWN-7 |
| 10 page count from the length | rejects | rejects | the new checker takes no fact from the page count; TYPE-12 defines it, OP-13 gives B no acceptance fact |
| 11 inner join in an outer arm | rejects | accepts; the control rejects | reached since #1655, which removed the reported cause: see below |
| 12 rebound parameter | rejects | accepts | reached |
| 13 Box payload, no fact | rejects | rejects | reached |
| 13 `jump_to^` in a header invariant | refuses the clause | refuses the clause | the front end's formation |
| 14, 25 a measure or payload written directly as a subscript | accepts; the control rejects, OP-4 | same | repair 4; unsupported (CompositeValues) before |
| 25 the same measure subscript in a guard and in the read after it | rejects, OP-4 | accepts; the control rejects | repair 4; the active checker compares no fact on it, because a measure offset is no ENT-2 term |
| 15 page length in `ensures` | unsupported | accepts; the control rejects | reached since #1774, which answers a postcondition's subscripts; see below |
| 17 `bor(x < 2, x > 2)` | rejects | new proves; the control stays open | #1664 |
| 17 product of two elements | rejects | rejects, OP-17, decided by the new checker | the draft's own rule: see below |
| 18 rebound cursor | rejects | not decided | #1664 |
| 19 sibling field in one range | unsupported | not decided | #1664 |
| 19 origin through a join | accepts | new proves | reached |
| 19 subscript of a function parameter's row | accepts; the control rejects, FN-4 | same | repair 3; FN-4 before |
| 20 sum of element fields, readonly | rejects | accepts; the controls reject | reached since #1656 |
| 20 in `ensures` or a local invariant | refuse the clause | refuse the clause | the front end's formation |
| 21 result in a field; a sum | rejects | accepts; the control rejects | reached |
| 22 `values^[at].Held.value` in its arm | accepts; the controls reject, REF-1 | same | repair 5; REF-1 before |
| 23 `clear` with a broken element | accepts | keeps the active verdict | #1103; by reading, INV-2 with REL-3 rejects it, a rule of the draft's own; repairing the element first is accepted by the active checker, and the new one does not decide it either |
| 23 broken element at an exit | accepts | keeps the active verdict | #1103; by reading, INV-2 with REL-3 rejects it |
| 23 reference binder, then a subscript | rejects | accepts; the control rejects | repair 1; the new checker had no value for it before |
| 23 field invariant for a range goal | rejects | not decided | #1664, #1103 |
| 24 length of a nested segment | rejects | accepts; the control rejects | reached since #1656 |
| 25 other positions | accept direct and `let` forms, reject after a write | same | reached |
| 26 readonly field | accepts | new proves | reached |
| 27 prefix after `take_back` or `remove_at` | rejects | rejects, REF-2 | the draft's own rule: OP-10 |

## What the owner answered

The draft itself rejects these programs, all of them safe. The rewrites are
listed below.

| Item | Answer |
| --- | --- |
| 1a swapped references | the rejection stays |
| 6 wrapping forms and shifts | the rejection stays: the exact operation already states the equality |
| 9 a page beside an element of another page | the rejection stays |
| 10 page count from the length | to be relaxed by a separate item, see below |
| 17 product of two elements | the rejection stays |
| 27 a reference across `take_back` or `remove_at` | the rejection stays, and OP-10's sentence is cleared |

Item 10: the draft is to gain three facts that do not name the page length B. A
length of 0 gives 0 pages, a length above 0 gives a page count above 0, and the
page count is at most the length. They make `10-paged-first-page-pos` and
`10-paged-empty-count-pos` accepted. `10-paged-full-page-second-neg`,
`10-paged-empty-first-page-neg` and also `10-paged-second-page-pos`, which is
safe, stay rejected. No case of this work changes its verdict then.

Item 27: OP-10 said that a reference stays valid while its bound holds and that
an end take or a removal ends it. It now says that the bound is necessary and
that the two operations end every earlier reference, even one whose bound still
holds. The rejection is of the direct operation. The call of a function that
may remove elements keeps a reference whose bound its postconditions prove
(`ref2-pos-slot-reference-after-user-length-ensures`), which the rule now says
outright. No verdict changed.

The Lean model of the draft ended every reference at such a call. It now asks
for the bound after it, for an element and a range reference. A page reference
still ends there, because the model's page step does not hold the extent
captured at formation (`callKeeps` in `proof/Whitefoot/References.lean`).

## The product of two elements (item 17)

A function that states a range requirement keeps the active verdict, so
`17-product-goal-pos` shows only the new checker's answer: not proved. In
`17-product-callee-fact-pos` the fact "every element equals 2" comes from a
callee's `ensures`, and the new checker decides the function: it rejects
`x * y` by OP-17. The same fact proves `x == 2` and `y == 2` at a call
(`17-product-callee-fact-reaches-pos`), so it does reach the point; by
reading, OP-18's interval takes no instance of it. Stating
each factor with an `invariant` first is accepted
(`17-product-callee-fact-invariant-pos`), and with `>=` in place of `==` the
product stays rejected (`17-product-callee-fact-invariant-neg`).

## An inner join in an outer arm (item 11)

The report named the cause: `bypasses` concluded that an inner join was
bypassed where the outer join took an arm that had not passed it, but not that
it was passed where the outer join took an arm that had. Commit ec5a47db9
(#1655) added the second rule after the report. With only that rule taken out,
`11-inner-join-in-arm-pos` is rejected again and `11-inner-join-before-pos`
stays accepted (run 51162749881).

## Rewrites that both checkers accept

- Item 1a: call in each branch (`01-joined-references-call-in-branch-pos`).
- Item 6: the exact `+`, `-` or `*` where the bound is known
  (`06-exact-add-pos`, `06-exact-subtract-pos`,
  `06-exact-multiply-constant-pos`), and `* 8_u64` in place of a shift by 3
  (`06-exact-multiply-for-shift-pos`).
- Item 9: name both through their pages (`09-paged-both-pages-pos`).
- Item 10: a guard on `pages.len` (`10-paged-second-page-guarded-pos`).
- Item 27: form the reference again after the window operation
  (`27-prefix-formed-again-after-take-back-pos`, and the same for
  `remove_at`).
- Item 17, product: an `invariant` for each factor
  (`17-product-callee-fact-invariant-pos`).

These verdicts are from runs 51158254795, 51160781930, 51162749251 and
51177694321.

## Repairs

1. **Reads the new permission did not have.** A `match` on a reference
   recorded no read, while GRAM-13's row for `match` says that the dispatch
   reads the storage that holds the tag, so iterations could overlap although
   one read the tag another wrote (`02-loop-alias-next-neg`,
   `02-loop-alias-fixed-neg`). It now reads the referent. The new permission is
   printed only in tests, so no built program was affected.
2. **A comparison of the two checkers' accesses.** For every statement of the
   conformance corpus, a test requires each read and write of the active
   checker to have a counterpart in the new checker's list. Two kinds are left
   out (`permission/own_footprints.rs`), both by REF-1: the read of a place
   that an operand only names (`leave_out_named`), as forming or passing a
   reference reads nothing of its referent, and the write of the places a
   rebound reference variable names (`leave_out_rebound`), as a rebinding
   writes no storage. Where a variable names several places in the function,
   one covered place answers for the others, and the test counts these. It also
   counts the statements it does not compare: those with an access the active
   checker does not resolve, and those with no reached instruction (run
   51210912856).

   The test found the accesses of repair 1, of the item 16 section below, and two more:
   the length a page reference's extent is taken from, and the key bytes that
   select a map's entry (runs 51167637250, 51167635320, 51169645741;
   run 51171417481 has none left). The active checker goes at the switch
   (#480), and the test with it.
3. **FN-4 and subscripts in a row.** `check/behavior.rs` renamed only the root
   of an actual's path before comparing it with the formal's, so
   `writes(xs[at])` never matched itself. It renames the subscripts too. A call
   through such a formal now also resolves the row's selector, so a range fact
   the call may break is rejected at RANGE-3 where the compiler reported an
   unsupported capability.
4. **Any offset as a subscript.** A measure, a payload or an element read
   written directly in brackets is captured as a preceding `let` captures it.
   For an element read, `&rows^[ids^[k]]` and `rows^[ids^[k]][1_u64]` stopped
   as unsupported before (run 51199722590) and are accepted where a range
   requirement bounds the elements of `ids` (run 51199717639).

   A goal guarded by such a bound has no answer, because the ordinary judgment
   skips it and the range walk does not judge it:
   `&rows^[ids^[k]][1_u64..3_u64]`, `rows^[ids^[ids^[k]]]`. The compiler
   failed internally there (`ObligationContract`), and already did with
   `let at = ids^[k];` and `&rows^[at][1_u64..3_u64]` (run 51199722590). It
   now reports the unsupported capability `RangeOrdinaryGoal` at that goal.
5. **A payload step below a repeated subscript.** In a `match` arm the payload
   may be named again through the same subscript while neither the subscript nor
   the element was written.

Repair 2 also found a gap in the active checker that gave wrong results. A
statement that selects a map's entries by a key or a key set recorded no read
of the key's bytes or of the key set, so it could overlap with a statement that
writes them. With the key bytes rewritten just before the entry is formed, 143
of 200 runs under `--par` gave a wrong result and ThreadSanitizer reported a
race in all 40 (run 51151225449, #1755). `permission.rs` now records both
reads. The loop permission collects its reads apart, in `loop_permission.rs`,
and missed the same two, so iterations could overlap although one wrote the key
every iteration reads (`fixed_bytes`, `fixed_variable` and `fixed_set` in
`tests/loop_permission/keys.rs`, run 51210910101; not run under `--par`). It now
takes them from the same function, `key_places` (run 51210911978). A loop whose
iterations each write and read their own key keeps its permission where the key
is a borrow written in the subscript, and loses it in the active checker where a
`let` names the key or the set first, as other reads through such a reference
do. A use of the reference after its formation is #1755's.

### The page length in a postcondition (item 15)

The new checker has a value for a page's length in a relation: TYPE-9's
extent, as REF-4 gives it to a page reference. At the time of this recheck the
program still stopped, because the new checker did not answer the subscript
`pages[k]` of the postcondition, so the function kept the active result. Since
#1774 it answers the subscripts of postconditions at each exit that selects
the clause, and decides the program.
`15-page-length-ensures-pos` with its `ensures` is the minimal example.

## One definition of accesses (item 16)

`kernel/state/accesses.rs` defines an instruction's accesses; loop write sets
and the permission both read it. The list of roots in `analysis_form/roots.rs`
only adds an unresolved access where no resolved place covers a root. Repair 1
was in what the instructions say, which both readers share.

A reference variable was recorded one-sidedly there: a rebinding was a write of
the variable, but a use through it was no read of it. The new checker therefore
let `set p = &b^;` overlap with the `set p^ = 1_u64;` after it, whose target
depends on the rebinding (`16-rebind-then-write-through-neg`,
`16-rebind-then-read-through-neg`; run 51164015093). A use through a reference
variable now reads the variable, so both pairs stay ordered, while two writes
through one unchanged reference stay apart
(`16-one-reference-two-fields-pos`). A loop that rebinds an outer reference
variable is refused, since its writes of the variable meet
(`16-rebind-in-loop-neg`).

The active checker gives no permission to a rebinding and a use through the
reference after it, so no built program had the gap (the test
`a_rebinding_set_and_a_use_through_the_reference_stay_ordered`, run
51171421001).

## Where each item's cases are

"T3" marks a ready line in `../spec-redesign/T3-READY-LINES.jsonl`, which names
what it waits for.
The other cases are in the conformance manifest or, where only the draft gives
the verdict, in its ledger.

| Item | Accepted | Rejected, or the permission denied |
| --- | --- | --- |
| 1a | `eff5-pos-a-call-in-each-arm-names-its-own-places` | `eff5-neg-joined-references-may-name-one-place` |
| 1b | `state4-pos-a-disequality-from-a-bound-on-each-side` | `state4-neg-a-disequality-one-side-does-not-give` |
| 2 | `par2-pos-tag-of-its-own-element-through-a-reference` | `par2-neg-tag-of-a-fixed-element-through-a-reference` |
| 3 | `op4-pos-a-field-of-an-element-as-a-subscript` | `op4-neg-a-nested-field-subscript-after-an-element-write` |
| 4 | `op4-pos-an-element-length-through-a-range` (T3) | `op4-neg-an-element-length-through-a-range-after-its-write` |
| 5 | `type5-pos-nominal-of-the-same-binding` | `type5-neg-nominal-of-another-binding` |
| 6 | `fn8-pos-exact-sum-publishes-its-equality` | `fn8-neg-wrapping-sum-publishes-no-equality` |
| 7 | `fn8-pos-element-bound-proved-at-a-call` | `fn8-neg-element-bound-too-weak-at-a-call` |
| 8 | `par2-pos-paged-loop-with-its-length-read-outside` | `par2-neg-paged-loop-reads-the-next-element` |
| 9 | `eff5-pos-paged-page-beside-an-element-through-its-page` | `eff5-neg-paged-page-beside-an-element-of-another-page`, `eff5-neg-paged-page-overlaps-element` |
| 10 | `op4-pos-paged-second-page-under-a-page-count-guard` | `op4-neg-paged-second-page-from-the-length` |
| 11 | `state4-pos-a-value-of-a-join-inside-one-arm` | `state4-neg-a-value-of-a-join-inside-one-arm-too-large` |
| 12 | `state3-pos-a-parameter-reference-read-before-it-is-rebound` | `eff5-neg-a-rebound-parameter-names-the-other-argument` |
| 13 | `state3-pos-a-subscript-below-a-reference-payload`, `inv1-pos-a-header-invariant-over-a-reference-payload` (T3) | `rel6-neg-a-payload-in-a-box-with-no-fact`, `inv1-neg-a-header-invariant-over-an-unbounded-reference-payload` (T3) |
| 14, 25 | `op4-pos-payload-written-as-a-subscript`, `op4-pos-measure-written-as-a-subscript`, `op4-pos-element-written-as-a-subscript`, `op4-pos-a-measure-subscript-repeated-under-its-guard` | `op4-neg-payload-subscript-after-its-write`, `op4-neg-measure-subscript-after-an-append`, `op4-neg-element-subscript-after-its-write`, `op4-neg-a-measure-subscript-after-its-window-changed` |
| 15 | `rel4-pos-a-page-length-in-an-ensures` (T3) | `rel4-neg-a-page-length-in-an-ensures-unbounded` |
| 16 | `par1-pos-one-reference-writes-two-fields` | `par1-neg-rebind-then-write-through-the-reference` |
| 17 disjunction | `range2-neg-ordinary-disjunction`, rejected by the active rules; the line that accepts it under the draft is in `../spec-redesign/T2-TARGETS.md` and waits for #1664 | `rel6-neg-disjunction-not-derived` |
| 17 product | `op2-pos-product-of-elements-each-stated-by-an-invariant` | `op2-neg-product-of-elements-known-from-a-range-fact` |
| 18 | `state5-pos-a-rebound-cursor-keeps-other-range-facts` (T3) | `state5-neg-a-rebound-cursor-writes-the-elements-of-a-fact` (T3) |
| 19 | `fn4-pos-row-subscript-by-ordinal`, `der1-pos-a-call-writes-a-sibling-field-in-one-range` (T3) | `fn4-neg-row-subscript-of-another-parameter`, `rel6-neg-a-call-writes-the-field-of-a-range-fact` (T3) |
| 20 | `op17-pos-a-sum-of-element-fields`, `rel2-pos-an-element-field-in-an-ensures` (T3), `rel2-pos-an-element-field-in-a-local-invariant` (T3) | `op4-neg-a-sum-of-element-fields-after-the-index-changed` |
| 21 | `op4-pos-a-conversion-result-kept-in-a-field`, `op4-pos-a-conversion-result-of-a-sum` | `op4-neg-a-conversion-result-in-a-field-may-be-the-length` |
| 22 | `ref1-pos-payload-through-the-same-subscript` | `ref1-neg-payload-through-a-rewritten-subscript`, `ref1-neg-payload-through-a-replaced-element` |
| 23 | `inv2-pos-clear-after-the-element-is-repaired`, `state3-pos-a-subscript-below-a-reference-payload`, `inv2-pos-a-field-invariant-gives-a-range-requirement` (T3) | `op4-neg-a-subscript-below-a-reference-payload-past-its-length`, and T3: `inv2-neg-clear-of-a-broken-element`, `inv2-neg-a-broken-element-at-the-exit`, `rel6-neg-a-field-invariant-too-weak-for-a-range-requirement` |
| 24 | `ref4-pos-a-range-of-a-segment-under-its-length` | `ref4-neg-a-range-of-a-segment-past-its-length` |
| 26 | `fn8-pos-readonly-field-below-subscript-requirement`, `fn8-pos-writable-field-below-subscript-requirement` (T3) | `ent2-neg-requirement-readonly-field-unbounded-subscript`, `fn8-neg-writable-field-below-subscript-requirement` |
| 27 | `ref2-pos-first-element-reference-formed-again-after-take-back` | `ref2-neg-first-element-reference-after-take-back` |
