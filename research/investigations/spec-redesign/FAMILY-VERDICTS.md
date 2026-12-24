# The new checker's verdicts on the contract and invariant family

Item 842 checks the new checker's conclusions on the contract and invariant family (FN, INV, PRF and HOLD of the
active rules) against the draft's targets. Under `RuleSet::Draft` a function takes its verdict from the new checker only
where `compiler/src/semantic/check/draft_acceptance.rs` selects it. This record shows what happens when that selection
widens, stage by stage, on the ledger test. It also gives a verdict on each older report the item names.

Measured 2026-12-21 on trial commits that are not merged, and on the commits of item 842, which carries out stage I.
The record serves the works that carry out the other stages. It is deleted at the switch (item 480).

## What decided before stage I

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

- every ready line of the family's records (`tests/conformance/next/ready/t3.jsonl`, `tests/conformance/next/ready/t4.jsonl`, the ready lines in
  `T1-TARGETS.md`);
- the pending lines, entries then out of the ledger because the new checker did not reach them;
- one line for each implicit manifest case of the family's rules, at its manifest verdict;
- first drafts of the witness programs below, as `t842-*.wf` cases of the trial commits.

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

Item 842's own commits were judged by the fast check (`ledger/<id>`, one entry at a time), and the whole ledger by
temporary workflows that are not merged: with every waiting ready line appended (runs 50811702598 and 50813755215), and
as it stands on the work's last code (run 51061275623).

## Stage I: invariants and certificates

Item 842 makes this stage. `decides` takes `HeaderInvariant` and `LocalInvariant`; a failed invariant instance rejects
at REL-6 (`RelationPlace::LoopHeaderInvariant` or `LocalInvariant`), a certificate at its own PRF-1 or PRF-2 (cited
as the active RANGE-4 until the switch). A named step takes a range fact or a type invariant. Since item 1664 the new
checker decides a function whose step names a range fact, but the active formation refuses a wrong name or number of
values at RANGE-4 first, as `range4-neg-local-non-range-fact` and `range4-neg-local-wrong-arity` show. Since item 1103
it decides a function whose step names a type invariant's fact too, and the active formation refuses a wrong name there
at INV-1 first (`inv1-neg-arena-invariant-step-names-no-first-value`). So a unit test holds the mapping. The first failure is the failing answer of least walk order, header inputs and certificates included.

A certificate's rejection names the disposition of its derivation, a redundant certificate's being redundant [DIAG-1].
Whether a certificate is redundant and whether a step repeats another are judged of the written body [FN-2, PRF-1]: once
at a generic body's symbolic instance, and not again at a concrete one, where an argument may decide a target or make two steps
one that the generic body needs. FN-2 names these judgments beside OWN-16's and OP-5's. A step that is an inactive
instance [REL-3] states nothing there: the certificate is judged by the steps that remain [PRF-1].

Two fact sources were added on the way. A const generic is one symbolic constant at the symbolic instance, also where a
type fixes a measure at it or at a const expression over it, such as `Slots<T, n * 2>` [MSR-6, MSR-1, CONST-1]. A named
constant's field is the integer the constant holds there, read in a body or named in a relation [CONST-2].

The whole ledger reaches its targets on the work's code (2428 entries, 0 failed, 0 unsupported; run
[51061275623](https://github.com/Ming-Research/Whitefoot/actions/runs/51061275623), where the corpus comparisons, 10,
pass too).

### Green entries stage I broke, and what became of them

**Four positive targets whose certificate the derivation does not need** now target reject PRF-1 (decision
`redundant-certificate-rejected`, [PRF-1], [DER-3]), each beside a `-without-certificate` new case that keeps the point;
the PRF-1 of each is at its own invariant (run 50809115558):

- `op4-pos-recursive-window-contract` (t5);
- `prf1-pos-integer-tightening-midpoint` (t3), the midpoint's bound a result fact of the `/` row [OP-17];
- `prf1-pos-binder-multiplicity-comparison-step` (t3), the comparison a result fact of the `*` row [OP-17];
- `share2-pos-binding-named-only-in-use-step-one-object` (t7). C6's corrected line is this entry.

**Eight entries that append to an allocated window in a loop** keep their targets: `op10-pos-clear-every-shape`,
`par2-pos-paged-element-subtree`, `par2-pos-paged-page-subscript`, `par2-pos-paged-run-partitions`,
`par2-run-emit-fragments-natural`, `par2-run-emit-fragments-reads-the-previous-slot`, `ref4-pos-paged-run-reslice` and
`msr1-pos-the-four-measure-readers`. Stage I broke them through a defect of the new checker, not through the draft. A
call's accesses are exactly its substituted row's [EFF-5], and the record of `place_back` writes `window.next` and
`window.len` [PRE-1]; `cap` is another word of the descriptor [EFF-1, OWN-7], so a header keeps the value it had on
entering the loop [STATE-5]. The Lean model reads EFF-5 the same way (`callAccesses`, `proof/Whitefoot/Effects.lean`).
The new checker counted every prelude storage row as a write of the whole window, so `cap` took a new value at the
header. `call_accesses` (`compiler/src/semantic/kernel/state/accesses.rs`) now takes a storage row's accesses from its
declared row, as any other call's:

- the eight fail without the change (run 51044446040) and reach their targets with it, as every other ledger entry does
  (run 51061275623);
- `fn2-pos-a-const-parameter-beside-a-region-parameter` loses its obligation pair: the new checker refused two
  statements the active one grants, an append and a call that reads only `cap`, for the same reason;
- a copy of the standard `deque_rebase` is accepted on trial commit c2441e3e0 (run 51042676918), and is rejected REL-6 at
  `place_back` without the change (run 51042675053);
- a control that fills a ring with `place_front`, whose record writes the whole window, still rejects REL-6 (run
  51041364634).

**One read of a named constant's field.** `type5-pos-measure-named-source-fields` failed
`cvt.defined::<u32, u8>(static_len)` with `static_len = fixed.len`: the constant facts did not follow a field step.
Fixed; the entry stays.

**Five entries the const generic value exposed.** Once a const generic had a value, the new checker decided fill loops
over `Slots<T, n>` and rejected `msr6-pos-a-const-generic-is-an-affine-atom`, `inv1-pos-a-measure-former-is-an-affine-factor`,
`msr3-pos-own-operand-call-datum`, `msr5-pos-a-requirement-side-is-an-affine-expression` and
`x-result-buffer-transform-run` (runs 50809117517, 50813749438). The draft accepts them: a constant measure equals its
const argument in every state [STATE-2, MSR-1], so `cap == n` survives the header. The new checker read a fixed
capacity only where the argument is written. Fixed; the entries stay.

### Lines that moved into the ledger (52)

From `tests/conformance/next/ready/t3.jsonl` (39): the 26 lines this stage reaches (`inv1-neg-l0-*`, `prf1-*`), and 13 that #796's
later merges had already brought within reach (`call4-pos-*`, `fn10-neg-*`, `fn8-neg-*`, `fn9-neg-return-*`,
`rel1-*`, four `type11-*`). On a commit with the lines but without the selection change the 26 fail and the others pass
(run 50807671339). Item 891 moved two more of the latter, `fn8-neg-guard-through-rebound-local-holder` and
`fn8-neg-old-holder-guard-through-original-target`.

From `T1-TARGETS.md` (13): `ent5-pos-header-real-boundary`, `ent5-neg-offset-derived-only` and
`-delivery-derived-only`, which this stage reaches; `call4-neg-indexed-writable-set-result` and
`ent5-neg-header-frozen-flat`, `-nested` and `-nested-release`, already within reach; and, after the fact-source
fixes, `call4-neg-result-field-stored-in-array-element`, `rel2-pos-cancelling-products-fold-exactly` and the four
`ent5-pos-header-*-certificate-deleted` new cases (run 50813755215).

`const2-neg-enum-const-with-a-window-payload` (T4) passes but stays a ready line: it reaches its target only because
the draft front end refuses every enum const (`T4-TARGETS.md`). The five passing pending type11 lines are left to item
891. `msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted` was not reached then and is in `t1.jsonl` since #1656.

## Stage II: type invariants

Item 1103 makes this stage: the new checker decides a function that owes the invariants a type carries, at each call,
formation, exit and edge that leaves an atomic block [REL-3, INV-2], whether or not the active checker forms a record
of them, a type's range clauses among them.

The trial of this stage, before item 1104 fixed the carrying rule and the identity of generated obligations, broke 11
more green entries. On item 1103's code each reaches its target:

- carried requirements: `ent5-pos-value-carrier-enum-delivery`, `type11-pos-range-spelled-element-beside-debt`;
- carried-invariant drafts with no checker record: `type11-neg-join-unrefined-payload`,
  `type11-pos-enum-payload-error-variant`, `type11-pos-enum-payload-source-enum`,
  `type11-pos-recursive-enum-payload-producer`, `type11-pos-recursive-mutual-producer`;
- a written call's type-invariant facts: `type11-neg-written-referent-ancestor-window`,
  `type11-pos-requirement-and-index-after-written-call`, `type11-pos-window-reference-after-written-call`,
  `type11-pos-written-field-referent-window`.

`type11-pos-enum-payload-option-argument`, which the trial turned from passing to failing, is an entry and passes.

### Lines that moved into the ledger (40)

32 of family T3's ready lines, 5 of T4's, `ent5-neg-grow-then-element-write-invariant` (T1),
`share1-neg-frozen-range-type-invariant` (T7) and `range3-neg-helper-length-only` (T8). The 9 lines the trial reached
are among them. The whole ledger reaches its targets with them (2928 entries, run 51362586708), but for
`type11-neg-shared-close-function-actual`, which stopped as unsupported (run 51350170270) and went back to the ready lines.

### Targets corrected

Each of these cases had a target the redesigned rules do not give. The entry's `why` holds the full ground.

| Case | First target | Target | Ground |
| --- | --- | --- | --- |
| `type11-neg-atomic-field-unchecked`, `type11-neg-atomic-element-unchecked`, `type11-neg-atomic-recursive-value` | reject REL-6 | accept | the invariants a state carries hold where the statement takes hold of the object [STATE-2, REL-3] |
| `type11-pos-shared-close-state-field-checked` | accept | reject REL-6 | each edge that leaves an atomic block owes them, so a later check does not make up for a broken one [REL-3] |
| `type11-pos-container-element-restored-in-iteration` | accept | reject REL-6 | a loop's header is no position of REL-3, and keeps of a written place only what its own invariants state [STATE-5]; `inv2-pos-an-element-restored-under-a-range-header-invariant` states it there and is accepted |
| `type11-neg-give-broken` | reject REL-6 | reject OP-4 | a `give` is no position of REL-3; the subscript that reads the given value's field owes its bound |
| `type11-neg-swap-below-level-becomes-cover` | reject REL-6 | accept | the exchange owes no type invariant [OP-11, REL-3], and the value is repaired before it is handed on |
| `type11-pos-release-broken` | accept | reject REL-6 | `release` is a supplied function called by the ordinary call row, which owes its parameter's invariants [REL-3] |
| `type11-neg-generic-storage-result` | reject REL-6 | accept | at the instance, the value handed out is an element the window held, whose invariant holds from the entry on [OP-17, INV-2] |
| `type11-pos-loop-reference-restored` | run 3 | reject OP-17 | the loop writes through a rebound reference, whose header keeps of the value it names only what its own invariants state [STATE-5], so nothing bounds `cursor^.v` before the next `+ 1`; the ground of the container element above |

### Lines about a type invariant that wait

These lines of T3 and T4 about a type invariant wait:

- `type11-neg-shared-close-function-actual`: a function formal's contract stops as unsupported; the switch;
- `type11-neg-payload-field-check-redundant`: no check outside a certificate is judged redundant yet [OP-5]; C8;
- the three arena lines of stage III's table: the active front end refuses the form; the switch.

### A constant that waits

The new checker judges functions and no constant. A constant whose type declares an invariant that the active checker
has no form of, one of a generic struct or of a relation wider than TYPE-11's comparison, therefore stops as unsupported
(`UnjudgedConstantInvariant`), whether or not its value satisfies the invariant. The draft judges it [INV-2, CONST-2].
It waits for the switch, item 480, which takes constants off the active checker. The test
`a_constant_of_an_invariant_only_the_new_checker_judges_stops_as_unsupported` pins the stop. An invariant inactive at
the constant's instance [REL-3] is not owed and stops nothing.

### An element a function leaves broken

The active checker accepts a function that leaves an element of a container broken (O5881). This is no unsoundness of the
active rules: they give a reader no invariant of an element, so a reader that needs one is rejected at FN-9. It is
rejected whether it takes the container as a parameter or runs after the function that broke the element. The draft gives
the reader each element's invariant and owes it at every position, so it rejects the function that leaves one broken
(`inv2-neg-a-broken-element-at-the-exit`).

### The value of a frozen object a function receives

A function that receives a frozen object learns no invariant of its value. TYPE-12 gives `Frozen<T>` a value that is
reached and not owned, and INV-2 follows owned parts, so `Frozen<T>` carries nothing.

```
struct Sealed {
  value: u64;
  invariant small(it): it.value <= 30_u64;
}

fn look(it: &Sealed) -> result: unit pure {
  return unit;
}

fn reader(f: &Frozen<Sealed>) -> result: unit pure {
  look(it: &f^.inner);
  return unit;
}
```

The new checker rejects the call of `look` at REL-6 and the active one at FN-8, and both do so for a parameter
`f: Frozen<Sealed>` too. `f^.inner.value` as a subscript of an `Array<u8, 31>` is rejected at OP-4 (run 51528532928).
The program is safe: `frozen_new` owes its argument's invariants (a value broken before it is rejected in the same run),
and nothing writes the value afterwards [SHARE-1]. Item 1825 leaves this gap open. It gives the function that creates
the object what `frozen_new` was given [OP-13] and no function that receives it.

### Range references, results of constructions and closes

Item 1825 closed three gaps that stage II had left, each of which refused a safe program:

- The run a `&[T]` or a `&Run<T>` names carries its elements' invariants [INV-2, REL-3]. A callee may use them, and
  owes them again at its exit once it writes the run. So a function that leaves an element of its range broken now
  rejects (`type11-neg-range-parameter-element-broken`), as does a call that hands a range with a broken element on.
- A construction's result holds what it was given [OP-13]: the content of a box or a frozen object, each element of a
  conversion at its index, the value at every index of a filled array or run.
- A close of a shared object gives the invariants of the state it hands back, where the result holds `Some` [STATE-2].

A generic function that writes elements in a loop gains nothing. A header keeps nothing of a written place but what the
loop's own invariants state [STATE-5], and a generic function cannot state its type argument's invariant. Over a
`&Slots<T, 4>` it rejected at REL-6 before. Over a `&[T]` it was accepted while the range carried nothing (run
51526459668), and now rejects at its own return (`inv2-neg-a-generic-loop-over-a-range`).

## Stage III: range clauses

Item 1664 lets the new checker decide a function with range clauses: a callee's range requirement at each call, the
function's own range postcondition at each exit, a loop's range invariant at each header input, and the reads in the
ranges of the function's own range requirement at its entry [REL-3, REL-4, REL-6]. The active verdict stays for a
separation clause, a function formal's contract and a goal that is unanswered or not formed. An atomic statement's exits
and a type invariant with a range clause followed with item 1103 (stage II).

Deciding these functions with no other change broke 36 green entries. What each came to:

| Entries | Outcome |
| --- | --- |
| 25 callee range requirements at calls: `eff5-pos-contract-*-separate` (6, with `eff5-pos-contract-definition-measure-beside-element`); `range1-pos-aggregate-*` (10), `range1-pos-equality-nongeneric`, `range1-pos-generic-instance`; `range2-pos-bool-guard-implicit-else`; `range3-pos-aggregate-projections-one-instance`, `range3-pos-ok-routed-postcondition`, `range3-pos-routed-postcondition`, `range3-pos-result-list-postcondition`, `range3-pos-postcondition-producer`; `rel6-pos-atoms-within-the-ceiling` | derived, target kept |
| 8 call requirements: `range1-pos-payload-binder-box-content`, `range1-pos-variant-bool-operand`; `range2-pos-bool-guard-binding`, `-payload` and `-then`; `range2-pos-helper-append-affine-frame`, `-boundary` and `-frame` | derived, target kept |
| `range2-neg-free-empty-requirement` | target corrected from OP-14 to REL-6: the `requires` of the declaration is the obligation's source, as item 1682 decided |
| `share2-pos-binding-named-only-in-inactive-range-use-one-object` | target corrected to reject PRF-1: the basis decides the invariant, so its certificate is redundant. `-one-object-without-certificate` is accepted, and `share2-pos-binding-named-only-in-needed-inactive-range-use-one-object` keeps the point where the certificate is needed |
| `type11-neg-range-construction` | rejects, target kept |

Two more entries changed. `range5-pos-children-fresh-values` rejects at [REL-6]: its loop invariant
is a guarded range fact over a write one arm makes, which DER-1 step 4 does not derive, and its run target waits for item
1749 (T2-TARGETS.md, group G). `range1-pos-generic-unformed-postcondition` rejects at [REL-5]: no exit selects its range
postcondition at the symbolic instance, which FN-2 judges like any other instance, as an ordinary postcondition's is.

70 ready lines reached their targets and moved to the ledger, 66 of T2 and 4 of T3, `inv1-neg-false-target-with-range-fact`
among them. A walk of the waiting lines of every record whose case holds a `forall` (run 51233935207) moved 15 more, 12
of T8, 2 of T1 and 1 of T7, and run 51283551379 one more of T7, `par3-neg-certificate-over-sorted-starts`. The first
of these runs showed one target that the redesigned rules do not give:
`range3-neg-unchanged-copied-window` assigns a copy of the whole array back, so each element keeps its content, and
`P unchanged` is the equality of the two versions' reads [MSR-3, STATE-3]. It is accepted, and
`msr3-pos-an-element-written-and-given-back-is-unchanged` is the same for one element. A field that is written and
given back below the selected element is not derived, though the claim is true: the later version's read of the whole
element is a value of its own there, and DER-1 opens no unchanged atom that is to be derived into parts. A rule that did so would have to hold
for a type parameter and for parts with no `==`, and no target of this item needs it.
`msr3-neg-an-element-whose-field-is-written-and-given-back` rejects at REL-6, and the claim written for each field is
accepted (`msr3-pos-the-fields-of-an-element-are-unchanged-after-one-is-given-back`; run 51259629840).

A caller does get the fields (O6120; decision `caller-expands-unchanged-lazily`). A fact that states `cell^[k] unchanged`
has an instance at each path below the element that a read of the problem takes, and that instance is the equality of the
two versions' reads along it [DER-1]. An atom to be derived is not opened so, which keeps the rejection above. With it
`der1-pos-a-caller-keeps-a-field-of-an-unchanged-element` and `range2-pos-helper-append-boundary`, both rejected at REL-6
before item 1825 (run 51525747808), are accepted. The lines that wait, with the cause that run 51323403677 printed on this item's code:

| Lines | Stopped by | Waits for |
| --- | --- | --- |
| T2 groups B, C, E and `rel1-pos-range-clause-bool-disequality`, `rel2-pos-a-routed-postcondition-reads-one-element`, `rel2-neg-a-routed-postcondition-reads-one-element-unguarded` | the active formation refuses the relation at MSR-3, RANGE-1, OP-17 or GRAM-5 before the new checker runs | the switch |
| `inv1-pos-*-arena-invariant-written-instance` (2), `inv1-neg-arena-invariant-step-names-no-first-value`, `prf1-pos-a-step-naming-an-inactive-type-invariant`, `prf1-pos-a-step-naming-an-invariant-over-a-const-parameter`, `inv1-neg-loop-range-invariant-name-before-loop`, `-after-loop` | the active front end refuses at INV-1 or TYPE-11 | the switch |
| `range2-neg-call-formal-row-not-narrowed`, `range3-neg-unrelated-formal-index-write`, `-range-write`, and the three `fn4-*` lines of O434 | a function formal's contract: the active verdict stays, or RANGE-1 refuses the formal's clause | the switch |
| `par3-pos-certificate-over-ordered-runs` and `share2-pos-binding-named-only-in-*-apart-use-one-object` (2) of T7, `range5-neg-order-changed-old-inverse` of T2 group F | the active rules judge `apart` | C9 |
| `range1-neg-unchanged-*` of T8, `msr3-neg-entry-range-type-invariant` of T1 | the active formation refuses the relation at RANGE-1 or MSR-3 | the switch |
| `gram9-neg-range-binder-call` and `range1-neg-bool-guard-*` (4) of LEAN-L2.md | the active grammar refuses the form at GRAM-9 or GRAM-5 | the switch |
| `range5-pos-children-fresh-values` and `der1-pos-a-guarded-range-fact-after-one-arm-writes` of T2 group G | DER-1 step 4 has no case for an undecided guard: REL-6 | item 1749 |

The checks behind it: O375's argument forms (a whole array, a slice, a slice of a slice, each named or formed in the
argument) read the base's elements, since a read through a slice is a read of its base [REF-4]; each has a control that
rejects.

## Witness programs

Each witness is a new case under `tests/conformance/next/cases/` with its control. Where the head reaches it, it is a
`t3.jsonl` entry; otherwise it is a ready line in `tests/conformance/next/ready/t3.jsonl`, whose row in `T3-TARGETS.md` says what it
waits for. A negative case that reaches its rule only through an earlier refusal of its form waits with its positive
case.

| Report | Cases | Verdict on the head | Reading |
| --- | --- | --- | --- |
| O373 | `msr6-pos-a-const-generic-in-a-local-invariant` (index within) and `msr6-neg-a-const-generic-local-invariant-past-the-end` (index 4) | accept; the index-4 case rejects at REL-6, since #1669 by the new checker's own decision | no "unsupported" stop; a const generic is a value (kernel tests, run 50809124227 red before); the definedness of a read inside an invariant [REL-4] is owed at the invariant's point, before the invariant (#1669). `msr6-pos-a-const-generic-is-an-affine-atom` and `msr6-neg-a-const-generic-affine-atom-is-unproved` already show a proved and a refused invariant naming a const generic |
| O402 (1) | the ready line `rel2-pos-ensures-sum-of-two-entry-lengths` | waits for the switch | REL-2 admits the sum; the active formation refuses FN-9 |
| O402 (2) | `rel1-pos-a-variant-requirement`, `rel1-neg-a-variant-requirement-unproved` | ready lines: GRAM-2 | REL-1 admits `p is Some` |
| O402 (3) | `rel2-pos-a-routed-postcondition-reads-one-element`, `-unguarded` | ready lines: GRAM-5 | a one-element range `forall at(k in index..index + 1)` states the element's fact; the draft's `range_binder` takes affine bounds, the active one atoms |
| O403 | `state3-pos-a-copy-given-from-both-arms-keeps-its-fields`, `state3-neg-an-arm-giving-a-new-value-keeps-no-equality` | accept; reject REL-6 at the call | a join keeps a value both inputs share [STATE-3, STATE-4]. A read after a move is an ordinary OWN-17 rejection, shown by the existing cases |
| O415 | `rel1-pos-a-struct-equality-postcondition`, `rel1-neg-a-swapped-struct-equality-postcondition` | ready lines: FN-9 | REL-1 admits value equality of an equality type [OP-16] |
| O420 | `rel6-pos-a-call-requirement-near-the-i128-maximum`, `-broken` | accept; reject REL-6 at the call | partial sums reaching 2^127 fold to the mathematical integer [REL-2]. Where a merged coefficient passes i128 the relation is unformed and the active verdict stands, which item 1653 takes (O5505) |
| O434 | `fn4-pos-a-range-guarantee-bound-to-a-function-formal`, `fn4-neg-an-actual-requiring-more-than-the-formal`, `fn4-neg-an-actual-guaranteeing-less-than-the-formal` | ready lines: RANGE-1 at the formal's range clause (run 50811135997) | REL-6 binds a formal's contract [FN-4]; the new checker stops at `Unsupported::FormalContract` |
| O435 | `rel3-pos-an-option-route-at-a-bool-instance`, and the ready line of `fn9-neg-enum-generic-nondata-instance` | ready lines: FN-9 | the relation is formed at the symbolic instance and at each concrete one [REL-3]; Bool is an equality type [OP-16]. The active checker refuses at the `retain::<Bool>` call, node `1.0.4.0.0` of `retain` (run 50810345375), which the entry's obligation pair names |
| O439 | `rel3-pos-a-later-postcondition-after-a-generic-route`, `rel3-neg-no-later-postcondition-after-a-generic-route` | ready lines: FN-9 refuses the routed postcondition over a `copy` parameter first | an unformed postcondition keeps the whole function at the active verdict under Draft (`Kept::Unformed`), so a shifted number cannot change a draft verdict |
| O447 | `share2-pos-an-element-observed-before-an-append-one-object` | accept | HOLD-1 retires; the reference's use ends before the append |
| O449 | `state4-pos-a-clamp-keeps-the-bound-both-arms-give`, `state4-pos-counters-stepped-together-stay-equal`, `state5-pos-a-binary-search-header-keeps-its-bounds`, each with a control | accept; the controls reject REL-6 (the binary search's at `ordered`, the first invariant in written order) | the binary search fails at OP-4 at `keys^[mid]` without the selection change (run 50807671339): the report reproduces on the active checker only |

## The older reports

"Reproduces" names the checker it reproduces on. "Gone" means the draft or the new checker no longer has the defect.

| Report | Verdict | Ground |
| --- | --- | --- |
| #474 stand-ins, #484 counterexamples | stage I checks invariants and certificates on the real derivation. Of #484's type-invariant counterexamples, those stage II reaches are rejected; the C7 container ones are not reached | stages I and II above |
| O373 | the "unsupported" stop is gone, and a const generic is a value, also where a type fixes a measure at it. The definedness of a read inside an invariant is answered at the invariant's point (#1669), and O373's index-4 case is in the ledger at REL-6 | witness table |
| O375 | reproduces on the active checker. The new checker derives the callee's range requirement for each argument form, and the control of each rejects at REL-6 | stage III, `rel6-pos-range-requirement-through-*` |
| O387 | 44 clauses counted. Precise effects could remove 7 (4 class A, 3 B-n); 37 need EFF-2 row truncation or the prelude's front rows. The class A clauses are redundant under both rule sets (trial below) | O387 table below |
| O402 | (1) sums of entry lengths in postconditions: REL-2 admits them, the active formation refuses FN-9. (2) `requires p is Some`: REL-1 admits it, the active grammar refuses GRAM-2. (3) an element's field at a returned index: a one-element range states it, REL-2 admits its affine bound, the active grammar refuses GRAM-5. All three wait for the switch | witness table |
| O403 | gone in the new checker | witness table |
| O406 | gone in the new checker: the call site's per-element facts are the callee's range requirements, which are derived (`eff5-pos-contract-definition-measure-beside-element`). Defines are substituted before formation [REL-1] | stage III |
| O5143 | the three certificates and `share2-pos-binding-named-only-in-use-step-one-object` are redundant; their targets change | stage I |
| O5144 | `share2-pos-binding-named-only-in-inactive-range-use-one-object` is judged at its written body, where the step is active and the basis decides the target: redundant, PRF-1. The ledger has that target, and `share2-pos-binding-named-only-in-needed-inactive-range-use-one-object` is the accepted form | stage III |
| O415 | REL-1 admits a value equality between two values of one non-integer type that has `==`: structs, enums and arrays of equality types [OP-16], and a type parameter at each concrete instance that has `==`, the symbolic instance taking it as an integer [REL-3]. The theory step reads such an equality as its parts' comparisons [DER-1]: a struct's field equalities, an enum's variant and its payload's, an array's elements'. A loop invariant compares with a copy taken before the loop, since `entry(...)` is only in postconditions [MSR-3]. No rule needs adding. The active formation refuses the form under Draft (FN-9), so its witnesses wait for the switch | witness table |
| O420 | a requirement whose constants' partial sums reach 2^127 is judged exactly at a call, both ways. A merged coefficient beyond i128 makes the relation unformed (`relation/form.rs`, `Limit::BeyondI128`), and the function keeps the active verdict. REL-2 bounds no constant, so this is a remaining deviation, which item 1653 takes (O5505) | witness table, code reading |
| O434 | REL-6 binds a function formal's contract [FN-4]. The active front end refuses the formal's range clause at RANGE-1, and the new checker stops at `Unsupported::FormalContract`. The three bindings wait for the switch | witness table |
| O435 | the active checker refuses the routed postcondition at the Bool instance's call (FN-9). The draft forms it at the symbolic instance and at each concrete one [REL-3], and Bool is an equality type [OP-16], so `fn9-neg-enum-generic-nondata-instance`'s target is run 0. The ledger keeps the reached entry with an obligation pair beside a ready line (decision `a-reached-target-keeps-its-entry-beside-a-ready-line`) | REL-3, OP-16, witness table |
| O439 | an unformed postcondition makes the whole function keep the active verdict under Draft (`Kept::Unformed`), so a shifted number cannot change a draft verdict. Its witnesses wait for the switch: the active formation refuses their routed postcondition over a `copy` parameter, which is O435 | `draft_acceptance.rs`, witness table |
| O447 | gone with HOLD-1, which the draft retires: observing the one element and then appending is accepted | witness table |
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
| B-p: front operations call `place_front` or `take_front`, whose records write the whole window | 6 | a narrower row for those records |

Under the draft, a row's `cap(w') == cap(w)` is a result fact at the call [OP-17]. A library function's clause states
it again for its own callers. Across a loop header no row fact survives [STATE-5]; a capacity survives where no step of
the loop writes it.

There are two ways to keep the capacity:

- A row that leaves `cap` unwritten keeps it at every header, since STATE-5 gives an unwritten path its entering value.
  For library functions this removes the A and B-n clauses, and the B-w and B-p clauses once their rows can be narrowed.
- A form that states "this function keeps a measure" removes the clauses but not the header loss, unless STATE-5 also
  reads it.

This item makes neither change, and the library keeps its promises.

A trial checked class A. With the capacity clauses of `deque_push_back` and `deque_pop_back` removed from the
declaration and the definition, a probe that saves the deque's `cap`, calls each and then requires `cap` to equal the
saved value is accepted under the active rules (`whitefootc --check`, run 50809121028), and the same probe after
`deque_push_front` and `deque_pop_front`, their clauses removed too, is rejected (FN-8). Under the draft the whole
program was rejected inside the library, at `deque_rebase`'s `place_back` in its copy loop (REL-6, run 50809147386), by
the defect of the storage rows above, since fixed. Copies of the two back operations with the same rows and no capacity clause, in
the probe's own file, give the same verdicts under both rule sets: the probe is accepted and the front control
rejected (runs 50810352072 and 50810348836). The row alone keeps the capacity at the call.

## Limits

- The trial stages printed from a trial selection and mapped failures in their own way; the verdicts of stage I above
  are those of item 842's own code.
- Under the draft, only `deque_rebase` of the standard library was judged after the storage rows' correction, as a
  copy. Library loops around `place_front` or `take_front` that need a capacity were not judged.
- A measure fixed at a quotient, a remainder or a product of two const generics is one value of which nothing else is
  known, since none is an affine sum. The formation stops at `Limit::DerivedConstArgument` where a relation takes one.
- A relation that names an element of a named constant, or a value of it that is no integer, has no value in the new
  checker (`Binder::resolve`), so its function keeps the active verdict.
- The active front end refuses a field in an invariant (INV-1) before the new checker runs, so a named constant's field
  can reach it only in a contract.
- The test times the runs print come from different runners, with printing and added lines. They are not a
  measurement of the selection's cost.
