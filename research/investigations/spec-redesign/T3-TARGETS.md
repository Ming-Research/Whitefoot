# T3: the targets of the FN, INV, PRF and HOLD cases that the draft front end cannot reach yet, and the hand-offs

Item 483 (T3). This record serves the checker blocks named in the tables below (C2 state, C3 derivation, C4 fact
sources, C5 relation language, C7 invariants, C8 redundancy, C12 diagnostics, and S2's grammar), and the T items that
exchange cases with this one. It states what each line rests on; it is not an implemented capability and states no
rule. It is deleted with `spec/next/` at the switch (item 480, C13), like `T7-TARGETS.md`.

Line numbers and rule ids are those of `spec/next/kernel-spec.md` at the commit this record is committed with. A verdict
that rests on chapter 11's derivation is *inferred*: the checker blocks for it (#473, #474) have not merged, so the
reading is of the rules, not a run.

## 1. Which cases are T3's

A case belongs to the T item of the family of the first rule its manifest line cites (the owner's answer to
`case-ownership`). The command that counts them:

```sh
grep -v '^#' tests/conformance/manifest.jsonl | jq -r 'select(.id) | ((.rules // [])[0] // "-") | split("-")[0]' | sort | uniq -c
```

gives FN 390, INV 71, PRF 40 and HOLD 23: 524 cases. The owed count is the summary line of
`python3 -I .github/check-spec-next.py` ("manifest cases still owe a ledger entry"):

| | Before the item | After |
| --- | --- | --- |
| all manifest cases owed (X) | 1280 | 905 |
| FN | 335 | 28 |
| INV | 71 | 12 |
| PRF | 13 | 8 |
| HOLD | 16 | 12 |

N1, the T3-family cases that left the owed set, is 375 (1280 - 905: the difference is wholly in the four families, as
`python3 -I` over both revisions shows). The ledger holds an entry for 382 manifest cases: the other seven are removed
entries of retired step spellings whose rule ids were never ambiguous (`prf1-neg-duplicate-use`,
`-duplicate-named-and-relation`, `-duplicate-scaled-use`, `-mismatched-coefficient-vector`, `-redundant-mixed-bound`,
`-certified-image-after-replacement` and `prf1-pos-binder-multiplicity`), so they were never owed. N2, the rows of #490
already on the branch, is 0: #490's rows are not merged yet (section 8). The 48 FN, INV and PRF cases still owed each
have a ready line below (acceptance 2); the 12 HOLD cases still owed are #490's rows.

## 2. What the ledger holds

`tests/conformance/next/ledger/t3.jsonl` has 479 entries. The ledger test judged each one that has a target under
the draft's rules and found every one at its target.

| Class | Entries | What they are |
| --- | --- | --- |
| `renumbered` | 361 | the case keeps its verdict; `rules` names the new ids its source exercises, and a reject names the new rule that owns the failing condition (REL-5 formation, REL-6 an instance not derived, GRAM-8, FN-10, SHARE-2 and the like) |
| `relation-shape-widened` | 2 | `fn8-neg-element-offset-in-clause-place` and `fn8-neg-writable-field-below-subscript-requirement`: the shape is now admitted [REL-2] and the case is rejected for its own unbounded subscript [REL-4, REL-6] |
| `now-redundant` | 1 | `prf1-neg-box-content-field-factor`: the shape is admitted and the certificate is redundant [PRF-1, DER-3] |
| `tightened` | 14 | ten removed entries of cases whose source writes a retired step spelling, each replaced by a case in the new spelling (section 9), and the four one-object cases of T7's hand-off (two second-target cases, two `shared_map_new` cases) |
| `capability-retired` | 4 | `snapshot-neg-outside-atomic`, `-local-cut`, `-shared-write`, `-projected-write`: removed with an empty `replaced_by`; their source uses `std::snapshot` and their first rule HOLD-1 retires whole |
| `new-case` | 97 | cases of the redesigned rules whose verdict the draft reaches (PR #484's and PR #540's redone cases, the key-set one-object forms, #335, PR #481, the section 5 example, #215, and seven replacements of retired step spellings) |

The classes of the conclusion's section 6, over the ledger and the ready lines together:

| Section 6 kind | Class | Ledger | Ready lines | Cases |
| --- | --- | --- | --- | --- |
| reject to accept: a contract shape that could not be written | `relation-shape-widened` | 2 (they stay reject) | 12 | the five `fn9-neg-*` shape cases, `fn9-neg-aggregate-field-result-selector`, `fn9-neg-enum-field-without-data`, four `inv1-neg-*` factor cases and `fn8-neg-requires-noncopy-cvt-local` |
| reject to accept: values keep their facts | `transfer-keeps-facts` | 0 | 4 | `fn9-neg-return-call-result`, `fn9-neg-return-subscript-element`, `fn9-neg-formal-subscript-offset-rebound`, `fn9-neg-range-formal-subscript-offset-rebound` |
| reject to accept: the one derivation proves what the fast steps did not | `derivation-stronger` | 0 | 6 | `fn8-neg-guard-through-rebound-local-holder`, `fn8-neg-old-holder-guard-through-original-target`, `fn8-neg-disjunctive-guard-through-rebound-alias`, `inv1-neg-l0-join-missing`, `inv1-neg-l0-three-term`, `inv1-neg-l0-scaled` |
| accept to reject, kind 1: a redundant test or certificate | `now-redundant` | 1 | 15 | `prf1-pos-explicit-affine-proof`, `-one-proof-many-consumers`, `-proof-to-postcondition`, `-measure-named-field-factor`, `-reprove-replacement-image`, `-full-use-capacity`, the reject `prf1-neg-fact-killed-by-write`, whose certificate is redundant before its later failure, and the eight removed weighted-premise accepts of section 9, whose certificates are redundant by the basis |
| accept to reject, kind 2: over the ceiling | `over-ceiling` | 0 | 0 | none: DER-2's two ceilings are 4096 atoms and 256 instances, and no T3 case has a problem near them |
| accept to reject, kind 3: left behind of the eight items | | 0 | 0 | none found; the eight items are the derivation's and the operation table's, and the T5 and T1 cases hold them |
| accept to reject, kind 4: `std::snapshot` or a `held` clause | `capability-retired` | 4 | 0 | the four `snapshot-neg-*` of this item, and #490's 19 rows |
| outside the four kinds: a step in a retired spelling | `tightened` | 10 (removed) | 4 (two removed, two reject GRAM-4) | 22 cases write a decimal multiplicity, a bare name or a multiplied name as a step, which `proof_use` no longer derives [GRAM-4]; eight of them are in the kind 1 row above (section 9) |
| rule ids change, or the reason of a rejection changes with the verdict | `renumbered` | 361 | 18 | the rest |

## 3. Where the draft front end differs from a target

The draft front end ([`RuleSet::Draft`]) has the shared-state rules and the type property table; its derivation, its
relation formation and its grammar are the active ones. A target needs a ready line when it needs one of these:

- a rule id of chapters 10 and 11 that the active checker does not report: it reports OP-4, FN-8, FN-9, INV-1 or PRF-1
  where the target is REL-6 (for a rule whose map has several destinations the test accepts any of them, so most
  `renumbered` rejects pass; a target that is a single destination the active checker does not report fails);
- a derivation of chapter 11 stronger than the active one (`transfer-keeps-facts`, `derivation-stronger`,
  `now-redundant`, and every accept of an invariant carried to a part [INV-2]);
- a shape that the active relation formation or the active grammar refuses (`relation-shape-widened`, the `rel1-*`
  sources, GRAM-4 for the retired step spellings).

The ledger test ran twice on this item's candidates (runs 47826076629 and 47828708156 of the fast workflow). The first
found 98 `new-case` entries whose target the draft does not reach; the second judged the rows written for existing cases
and the repaired programs and found 70 more. Two further rows, `inv1-neg-header-invariant-moving-index-write` and
`range3-neg-written-err-propagated-route`, were moved by hand: their target is REL-6, the active checker reports RANGE-3
and the map gives RANGE-3 the one destination DER-1. A third run (run 47833902694) judged the cases of section 9 and found four
more: `inv1-neg-loop-range-invariant-name-before-loop` and `-after-loop` want PRF-2 and the draft reports INV-1, whose map has
no destination PRF-2 (its rows end in REL-1 to REL-6, STATE-2, STATE-5, PRF-1, DER-1 and GRAM-4; PRF-2 is RANGE-4's alone), and `prf1-neg-explicit-factor-one` and `prf1-neg-literal-factor-zero` want GRAM-4 and the draft's grammar
is the active one. All four were moved here, with the removed entries of `inv1-neg-forward-proof-name` and
`inv1-neg-header-name-after-loop`, whose replacements they are. In all, 172 lines, each with the target the redesigned rules give it.

## 4. Ready lines: the ledger lines that are correct once the block named reaches them

Each line is a ledger line; the block named moves it into `ledger/t3.jsonl`. They are in
`research/investigations/spec-redesign/T3-READY-LINES.jsonl`, one per line in the ledger's own form, sorted by case.
`cat T3-READY-LINES.jsonl >> tests/conformance/next/ledger/t3.jsonl` moves all of them; a block moves the lines it
reaches. Their sources are in `tests/conformance/next/cases/` (the cases new to the redesigned language) or in
`tests/conformance/cases/` (the cases of the manifest).

#796 answered C4's sources by C3's one derivation and let the new checker decide, under the draft's rules, each
function whose records it answers. Its temporary ready-line walk (fast run 48028590890, commit c055500a0) reached six
lines of section 4.2, which moved into `t3.jsonl`: `ent2-pos-indexed-writable-goal-datum`,
`ent2-pos-placement-indexed-writable-field`, `-placement-moved-owned-integer-field`, `-placement-range-writable-field`,
`ent5-pos-element-reference-selector-alias` and `ent5-pos-element-set-rhs-selector-write`. For every other line that
named C2, C3 and C4, the last column now gives the verdict the draft's rules give on that commit and what the line
waits for. Twelve entries of `t3.jsonl` that the new checker did not reach moved out of the ledger, with every
other family's, to `NEW-CHECKER-PENDING.md`, and none is there now: item 1653 moved three back and item 1654
six, and `type11-neg-received-value-keeps-debt` and
`type11-pos-call-result-sealed-at-receiver` reached their targets in #796's fourth judgment of them (fast run
48118630365) and are back in `t3.jsonl`. The line of section 4.1 `fn8-neg-disjunctive-guard-through-rebound-alias`
moved into `t3.jsonl` once a computed truth value was what it states.

#842 let the new checker decide, under the draft's rules, functions with local and loop header invariants and
certificates. 41 lines then reached their targets and moved into `t3.jsonl`, their rows deleted below: 26 that this
widening reaches (the `inv1-neg-l0-*` and `prf1-*` lines) and 15 that #796's later merges had already brought within
reach (the `call4-pos-*`, `fn10-neg-*`, `fn8-neg-*`, `fn9-neg-return-*`, `rel1-*` and four `type11-*` lines).
By class: 22 `new-case`, 7 `now-redundant`, 5 `derivation-stronger`, 5 `renumbered` and 2 `transfer-keeps-facts`.
The tallies of sections 2 and 3 predate the move (`FAMILY-VERDICTS.md`). #842 also added the witnesses of its older
reports: those the head reaches are `t3.jsonl` entries, and the thirteen new cases below and the redesigned target of
`fn9-neg-enum-generic-nondata-instance` wait here, each row saying for what.

### 4.1 Cases of the manifest (40)

| Case | Class | Target | Reached by |
| --- | --- | --- | --- |
| `fn8-neg-formal-requirement-place-unbounded-subscript` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn8-neg-requires-noncopy-cvt-local` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-affine-composite-unit-coefficient` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-affine-parameter-coefficient` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-affine-two-parameter-terms` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-aggregate-field-result-selector` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-entry-page-selector-past-entry-pages` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-entry-place-subscript-past-entry-length` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-enum-field-without-data` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-enum-generic-nondata-instance` | `relation-shape-widened` | run 0 | the entry in `t3.jsonl` keeps the reached [REL-6] beside an obligation pair; the active formation refuses the routed postcondition at the Bool instance at [FN-9]; waits for the switch (item 480) [REL-3, OP-16] |
| `fn9-neg-exit-place-subscript-past-exit-length` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-formal-subscript-offset-rebound` | `transfer-keeps-facts` | accept | C2 state and C3 derivation |
| `fn9-neg-formal-subscript-place-unbounded` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-nested-subscript-below-rebound-offset` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-range-formal-subscript-offset-rebound` | `transfer-keeps-facts` | accept | C2 state and C3 derivation |
| `fn9-neg-range-place-guard-after-rebinding` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-range-place-subscript-past-entry-range` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-readonly-field-below-subscript-relation` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `fn9-neg-routed-formal-subscript-selected-return` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `fn9-neg-scaled-result-field-relation` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `inv1-neg-a-subscript-inside-an-invariant-owes-its-bound` | `renumbered` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `inv1-neg-an-affine-factor-is-not-a-measure-former` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `inv1-neg-box-content-field-factor` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `inv1-neg-false-target-with-range-fact` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `inv1-neg-forward-proof-name` | `tightened` | removed, replaced by `inv1-neg-loop-range-invariant-name-before-loop` | C8 redundancy and certificate steps (PRF-2 lookup) |
| `inv1-neg-head-field-factor` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `inv1-neg-header-invariant-moving-index-write` | `renumbered` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `inv1-neg-header-name-after-loop` | `tightened` | removed, replaced by `inv1-neg-loop-range-invariant-name-after-loop` | C8 redundancy and certificate steps (PRF-2 lookup) |
| `inv1-neg-len-field-factor` | `relation-shape-widened` | accept | C5 relation language and C3 derivation |
| `prf1-neg-explicit-factor-one` | `tightened` | reject GRAM-4 | S2 grammar (the parser) |
| `prf1-neg-literal-factor-zero` | `tightened` | reject GRAM-4 | S2 grammar (the parser) |
| `prf1-pos-active-scaled-header-reference` | `now-redundant` | removed, replaced by `prf1-pos-scaled-invariant-in-header-body` | C8 redundancy (the basis of C3) |
| `prf1-pos-chained-weighted-certificates` | `now-redundant` | removed, replaced by `prf1-pos-chained-weighted-premises-without-certificate` | C8 redundancy (the basis of C3) |
| `prf1-pos-explicit-factor` | `now-redundant` | removed, replaced by `prf1-pos-explicit-factor-without-certificate` | C8 redundancy (the basis of C3) |
| `prf1-pos-mixed-named-and-relation` | `now-redundant` | removed, replaced by `prf1-pos-mixed-named-and-relation-without-certificate` | C8 redundancy (the basis of C3) |
| `prf1-pos-multiplied-relation-use` | `now-redundant` | removed, replaced by `prf1-pos-multiplied-relation-use-without-certificate` | C8 redundancy (the basis of C3) |
| `prf1-pos-scaled-certificate-after-exhaustion` | `now-redundant` | removed, replaced by `prf1-pos-scaled-invariant-after-exhaustion` | C8 redundancy (the basis of C3) |
| `prf1-pos-three-weighted-premises` | `now-redundant` | removed, replaced by `prf1-pos-three-weighted-premises-without-certificate` | C8 redundancy (the basis of C3) |
| `prf1-pos-write-after-certificate` | `now-redundant` | removed, replaced by `prf1-pos-write-after-scaled-invariant` | C8 redundancy (the basis of C3) |
| `range3-neg-written-err-propagated-route` | `renumbered` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |

### 4.2 New cases (115)

| Case | Class | Target | Reached by |
| --- | --- | --- | --- |
| `der1-pos-a-call-writes-a-sibling-field-in-one-range` | `new-case` | accept | waits for #1664 |
| `eff5-neg-ordinary-element-contract-alias` | `new-case` | reject EFF-5 | C5 and C12 (the checker that reports the new rule id) |
| `eff5-neg-ordinary-element-selector-alias` | `new-case` | reject EFF-5 | C5 and C12 (the checker that reports the new rule id) |
| `eff5-pos-ordinary-element-contract-separate` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `eff5-pos-ordinary-element-selector-separate` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `ent2-pos-counted-subscript-endpoint` | `new-case` | accept | rejected at [ENT-2]'s counted endpoint (`InvalidCountedEndpoint`), which the front end applies under the draft's rules too; waits for the draft's front end to drop it [STATE-5] |
| `ent2-pos-indexed-aggregate-goal-datum` | `new-case` | accept | the new checker rejects at [OP-17]: `ref^.len.value +defined 254_u8` is not derived, the field read back through the reference not being the written value; waits for C4 (`NEW-CHECKER-PENDING.md` names the family of such reads) |
| `ent2-pos-placement-entries-writable-payload-field` | `new-case` | accept | the new checker rejects at [OP-17]: the payload field read through `cell` is a value from before a later write, so `cell^.value +defined 254_u8` is not derived; waits for C4 |
| `ent2-pos-placement-page-writable-field` | `new-case` | accept | rejected at [OP-2] as the active checker rejects it: `probe` keeps the active verdict because the subscript of its own requirement, owed in its entry state [REL-3, REL-4], is a record the new checker does not answer; waits for C5 |
| `ent2-pos-placement-segment-writable-field` | `new-case` | accept | rejected at [OP-2] as the active checker rejects it: `probe` keeps the active verdict because the subscript of its own requirement, owed in its entry state [REL-3, REL-4], is a record the new checker does not answer; waits for C5 |
| `ent2-pos-writable-field-below-subscript-endpoint` | `new-case` | accept | rejected at [ENT-2]'s counted endpoint (`InvalidCountedEndpoint`), which the front end applies under the draft's rules too; waits for the draft's front end to drop it [STATE-5] |
| `ent5-neg-element-array-replacement-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-consumed-owner-reset` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-holder-reassignment-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-loop-continuing-selector-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-offset-reassignment-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-projected-callee-write-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-same-write-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-struct-replacement-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-unproved-alias-write-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-element-unproved-index-write-kills` | `new-case` | reject OP-17 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-neg-loop-head-sibling-element-measure` | `new-case` | reject OP-4 | C5 and C12 (the checker that reports the new rule id) |
| `ent5-pos-element-copy-retains-old-value` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `ent5-pos-element-sibling-and-distinct-writes` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn4-neg-an-actual-guaranteeing-less-than-the-formal` | `new-case` | reject REL-6 | the active front end refuses the formal's range clause at [RANGE-1]; waits for the switch (item 480) |
| `fn4-neg-an-actual-requiring-more-than-the-formal` | `new-case` | reject REL-6 | the active front end refuses the formal's range clause at [RANGE-1]; waits for the switch (item 480) |
| `fn4-pos-a-range-guarantee-bound-to-a-function-formal` | `new-case` | accept | the active front end refuses the formal's range clause at [RANGE-1], and the new checker stops at `Unsupported::FormalContract`; waits for the switch (item 480) |
| `fn8-pos-element-aggregate-definition-selector` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-element-computed-definition-selector` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-element-projected-named-const-selector` | `new-case` | run 0 | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-element-read-offset-subscripted` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-element-requirement-call-substitution` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-ordinary-element-offsets` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn8-pos-writable-field-below-subscript-requirement` | `new-case` | accept | rejected at [FN-8]'s formation of the requirement (`InvalidRequires`) before any checker judges it; waits for the draft's formation to admit the read (C5, [REL-5]) |
| `fn9-pos-element-exit-publication-two-indices` | `new-case` | run 0 | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-element-projected-selector-publication` | `new-case` | run 0 | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-element-projected-selector-writeback` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-element-selector-index-actual` | `new-case` | run 0 | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-element-selector-reassigned` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-owned-result-element` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-readonly-field-below-subscript-relation` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `fn9-pos-routed-element-forwarded-error-exclusion` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `inv1-neg-a-header-invariant-over-an-unbounded-reference-payload` | `new-case` | reject REL-6 | waits for the front end to form the clause, which it refuses under the active rules (#480) |
| `inv1-neg-arena-invariant-step-names-no-first-value` | `new-case` | reject PRF-2 | C8 redundancy and certificate steps (PRF-2 lookup) |
| `inv1-neg-loop-range-invariant-name-after-loop` | `new-case` | reject PRF-2 | C8 redundancy and certificate steps (PRF-2 lookup) |
| `inv1-neg-loop-range-invariant-name-before-loop` | `new-case` | reject PRF-2 | C8 redundancy and certificate steps (PRF-2 lookup) |
| `inv1-pos-a-header-invariant-over-a-reference-payload` | `new-case` | accept | waits for the front end to form the clause, which it refuses under the active rules (#480) and #1664 for the range fact |
| `inv1-pos-concrete-arena-invariant-written-instance` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `inv1-pos-generic-arena-invariant-automatic` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `inv1-pos-generic-arena-invariant-written-instance` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `inv1-pos-strict-above-i128-minimum` | `new-case` | accept | rejected at [INV-1]'s formation (the affine sides overflow i128) before any checker judges it; waits for the draft's exact sides (C5, [REL-2]) |
| `inv2-neg-a-broken-element-at-the-exit` | `new-case` | reject REL-6 | waits for #1103 |
| `inv2-neg-clear-of-a-broken-element` | `new-case` | reject REL-6 | waits for #1103 |
| `inv2-pos-a-field-invariant-gives-a-range-requirement` | `new-case` | accept | waits for #1664 and #1103 |
| `msr6-neg-a-const-generic-local-invariant-past-the-end` | `new-case` | reject REL-6 | the invariant's subscript records are unanswered (`NoInstruction`), so the active [OP-4] stands; waits for item 1669, which answers a read's definedness inside an invariant [REL-4] |
| `op17-pos-a-sum-of-element-fields` | `new-case` | accept | waits for #1669, which answers the subscripts of the requirements |
| `op4-neg-indexed-exit-measure-after-shrink` | `new-case` | reject REL-6 | C5 and C12 (the checker that reports the new rule id) |
| `op4-pos-a-field-of-an-element-as-a-subscript` | `new-case` | accept | waits for #1669, which answers the subscript of the requirement |
| `op4-pos-an-element-length-through-a-range` | `new-case` | accept | waits for #1664 |
| `rel1-neg-a-swapped-struct-equality-postcondition` | `new-case` | reject REL-6 | reaches REL-6 only through the active [FN-9] refusal of the form; waits for the switch (item 480) |
| `rel1-neg-a-variant-requirement-unproved` | `new-case` | reject REL-6 | the active grammar refuses `p is Some` in a requirement at [GRAM-2]; waits for the switch (item 480) |
| `rel1-pos-a-struct-equality-postcondition` | `new-case` | accept | the active formation refuses a non-integer postcondition at [FN-9]; waits for the switch (item 480) |
| `rel1-pos-a-variant-requirement` | `new-case` | accept | the active grammar refuses `p is Some` in a requirement at [GRAM-2]; waits for the switch (item 480) |
| `rel1-pos-loop-invariant-bool-disequality` | `new-case` | accept | C5 relation language |
| `rel1-pos-postcondition-bool-disequality` | `new-case` | accept | C5 relation language |
| `rel1-pos-range-clause-bool-disequality` | `new-case` | accept | C5 relation language (formation in a range clause) with S2 grammar |
| `rel1-pos-requirement-bool-disequality` | `new-case` | accept | C5 relation language |
| `rel1-pos-requirement-enum-disequality` | `new-case` | accept | C5 relation language |
| `rel2-neg-a-routed-postcondition-reads-one-element-unguarded` | `new-case` | reject REL-6 | the active grammar takes only atoms as range bounds and refuses `index + 1_u64` at [GRAM-5]; waits for the switch (item 480) |
| `rel2-pos-a-routed-postcondition-reads-one-element` | `new-case` | accept | the active grammar refuses the affine range bound at [GRAM-5]; waits for the switch (item 480) |
| `rel2-pos-an-element-field-in-a-local-invariant` | `new-case` | accept | waits for the front end to form the clause, which it refuses under the active rules (#480) and #1669 for the subscript of a local invariant |
| `rel2-pos-an-element-field-in-an-ensures` | `new-case` | accept | waits for the front end to form the clause, which it refuses under the active rules (#480) and #1669 for the subscript of a postcondition |
| `rel2-pos-ensures-sum-of-two-entry-lengths` | `new-case` | accept | rejected at [FN-9]'s formation of the postcondition before any checker judges it; waits for the draft's formation to admit it (C5, [REL-5]) |
| `rel3-neg-no-later-postcondition-after-a-generic-route` | `new-case` | reject REL-6 | reaches REL-6 only through the active [FN-9] refusal of the routed postcondition over a `copy` parameter; waits for the switch (item 480) |
| `rel3-pos-a-later-postcondition-after-a-generic-route` | `new-case` | accept | the active formation refuses the routed postcondition over a `copy` parameter at [FN-9]; waits for the switch (item 480) |
| `rel3-pos-an-option-route-at-a-bool-instance` | `new-case` | run 0 | the active formation refuses the routed postcondition at [FN-9]; waits for the switch (item 480) |
| `rel4-neg-a-page-length-in-an-ensures-unbounded` | `new-case` | reject REL-6 | waits for #1669 |
| `rel4-pos-a-page-length-in-an-ensures` | `new-case` | accept | waits for #1669, which answers the subscripts of a postcondition; the active stop PageLengthPostcondition does not reach a function the new checker decides |
| `rel6-neg-a-call-writes-the-field-of-a-range-fact` | `new-case` | reject REL-6 | waits for #1664 |
| `rel6-neg-a-field-invariant-too-weak-for-a-range-requirement` | `new-case` | reject REL-6 | waits for #1664 and #1103 |
| `state5-neg-a-rebound-cursor-writes-the-elements-of-a-fact` | `new-case` | reject REL-6 | waits for #1664 |
| `state5-pos-a-rebound-cursor-keeps-other-range-facts` | `new-case` | accept | waits for #1664 |
| `type11-neg-atomic-recursive-value` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-construction-operand-broken` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-container-element-broken-across-iterations` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-container-element-mutated` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-give-broken` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-move-up-list-keeps-debt` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-option-payload-broken` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-payload-field-check-redundant` | `new-case` | reject OP-5 | C7 invariants (INV-2) with C3 |
| `type11-neg-range-parameter-element-broken` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-shared-close-function-actual` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-shared-close-generic-wrapper` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-shared-close-result-given-whole` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-shared-close-result-stored-whole` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-swap-below-level-becomes-cover` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-neg-unknown-position-whole-container` | `new-case` | reject REL-6 | C7 invariants (INV-2) with C3 |
| `type11-pos-container-element` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-enum-payload-struct-field` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-generic-arena` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-generic-storage-result` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-generic-type-parameter-datum` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-grow-keeps-length-sealed` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-joined-reference-call-write-restored` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-joined-reference-store-restores` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-joined-reference-swap-write-restored` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-loop-reference-restored` | `new-case` | run 3 | C7 invariants (INV-2) with C3 |
| `type11-pos-measure-read-sealed` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-option-payload-field` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-reference-two-targets-restored` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-release-broken` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-shared-close-state-own-invariant` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-stored-field-holder` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-swap-broken-then-restore` | `new-case` | accept | C7 invariants (INV-2) with C3 |
| `type11-pos-swap-elements` | `new-case` | accept | C7 invariants (INV-2) with C3 |

## 5. The cases of PR #484, PR #540 and PR #481 on the redesigned rules

The three branches are far behind main and are not merged; their sources were read with `git show <branch>:<path>`.
PR #484 adds 102 manifest ids that main lacks and PR #540 adds 65 (167 together, `run-syspath-dotdot-preserved` in both). Each is redone on the
redesigned rules: a source in `tests/conformance/next/cases/` with a `new-case` entry (in the ledger where the draft
reaches its target, as a ready line otherwise), and none is handed to another T item: TYPE-11 is gone into chapter 10, so
a case about a type invariant starts at REL-3, REL-5, REL-6 or INV-2.

| Branch | Cases new to main | Same id, in the ledger | Same id, ready line | Renamed (the verdict flips to accept), in the ledger | Renamed, ready line | Dropped |
| --- | --- | --- | --- | --- | --- | --- |
| PR #484 (`claude/invariant-sealed-values`), item #147 | 102 | 64 | 36 | 0 | 1 | 1 |
| PR #540 (`lang-contract-element-term`), item #149 | 65 | 17 | 42 | 0 | 5 | 1 |

The one case dropped is `run-syspath-dotdot-preserved`, on both branches and on PR #481's: main deleted it in
`a4769761f` ("Confine open_read paths to their root"), and the branches are behind that commit; it asks nothing of
contracts or invariants. The six renamed cases are the branch's `neg` cases whose reason for refusal is gone under the
new rules, so the redone case is a `pos`:

| The branch's case | The case here |
| --- | --- |
| `type11-neg-generic-type-parameter-datum` | `type11-pos-generic-type-parameter-datum` |
| `fn8-neg-element-read-offset-not-tracked` | `fn8-pos-element-read-offset-subscripted` |
| `fn8-neg-element-computed-definition-selector` | `fn8-pos-element-computed-definition-selector` |
| `fn9-neg-element-selector-reassigned` | `fn9-pos-element-selector-reassigned` |
| `fn9-neg-owned-result-element` | `fn9-pos-owned-result-element` |
| `fn9-neg-element-projected-selector-writeback` | `fn9-pos-element-projected-selector-writeback` |

No case of the 165 was dropped for duplicating another: each kept case differs from the others in the place the
relation is written (a requirement, a postcondition, a definition, an invariant) or in the write that follows. The PR #481 branch adds 20 ids; `inv1-neg-strict-below-i128-minimum` and `inv1-pos-strict-above-i128-minimum`
are this item's (`msr5-*`, `range1-*`, `ref2-*`, `set1-*` and `call4-neg-*` belong to other families); both have a
`new-case` entry, the neg in the ledger and the pos as a ready line.

## 6. The four other items and #472's gap

| Item | Case | State |
| --- | --- | --- |
| #215 target projection and the checker | `fn8-pos-call-requirement-through-offset-chain` and its control `fn8-neg-call-requirement-past-offset-chain` | `i + 1_u32 <= b` at a call whose caller states only `x + 1 <= y` and `y + 1 <= z`; chapter 10 has no projection, so the one derivation derives it. The pair is in the ledger when the draft reaches it, otherwise it is in section 4.2 |
| #335 generic invariants | `inv1-pos-generic-arena-invariant-automatic`, `inv1-pos-generic-arena-invariant-written-instance` (`LengthMath<L>` with `use left_before(at)`), `inv1-pos-concrete-arena-invariant-written-instance` (the control without a type parameter), `inv1-neg-arena-invariant-step-names-no-first-value`, `type11-pos-generic-arena`, `type11-neg-generic-arena-writer-exit` | sources taken from `research/investigations/arena-invariant-witness/` of `claude/arena-invariant-witness`; REL-5 condition 4 admits the type parameters and PRF-2's type lookup names the invariant |
| PR #481 | `inv1-neg-strict-below-i128-minimum`, `inv1-pos-strict-above-i128-minimum` | REL-2 folds a constant expression exactly with no bound, so the neg forms and fails at its base instance, and the pos forms and is derived |
| #472's gap, a `!=` of two values that are not integers | `rel1-pos-requirement-bool-disequality`, `-enum-`, `-struct-`, `rel1-pos-postcondition-bool-disequality`, `rel1-pos-loop-invariant-bool-disequality`, `rel1-pos-range-clause-bool-disequality`, `rel1-neg-requirement-bool-disequality-unproved` | a requirement, an `ensures` and a header invariant of a Bool, an enum and a struct, the range clause of two Bool parts, and a reject control. The relation-formation record's list is completed: see its section "Shapes added by item 483" |
| conclusion section 5, the FN-9 row | `rel2-pos-ensures-sum-of-two-entry-lengths` and `rel2-neg-ensures-sum-of-two-entry-lengths-off-by-one` | `ensures destination^.len == entry(destination)^.len + entry(source)^.len` and its control that changes one operand |

The first two `rel1-` sources of the earlier commit did not parse (a nested call as an argument, [GRAM-9], and two blank
lines between items, [FORM-2]); all seven were rewritten in canonical form and with bound arguments.

## 7. Hand-offs received

| Handed by | Cases | What this item wrote |
| --- | --- | --- |
| T5-TARGETS.md section 5, reject to accept (shadow) | `fn8-neg-guard-through-rebound-local-holder`, `fn8-neg-old-holder-guard-through-original-target` | accept, `derivation-stronger`, ready lines (4.1) |
| the same | `inv1-neg-l0-join-missing`, `inv1-neg-l0-scaled`, `inv1-neg-l0-three-term` | accept, `derivation-stronger`, ready lines: `2 * x <= 8` and `x != 4` give `x <= 3` in the theory step |
| the same | `range3-neg-written-err-propagated-route` | not followed: the case rejects at the wrapper's range postcondition at the propagated Err exit (the callee promises `<= 7`, the wrapper `<= 6`), which the conversion record `Op6` the shadow proves does not touch; target REL-6, ready line. The manifest cites RANGE-3, which the map renames DER-1, and DER-1 has no rejection |
| T5-TARGETS.md section 5, OP-5 decided today and not by the bounds | `fn9-neg-enum-halo-wrong-arm`, `fn9-neg-formal-subscript-place-unbounded`, `fn9-neg-routed-formal-subscript-selected-return` | the cases keep their rejection: the unbounded subscript is owed at the exit [REL-4, REL-6], so dropping the OP-5 judgment of the condition changes no verdict. `fn9-neg-forwarded-route-place-context` is T1's |
| T6-LEDGER-ROWS.md, the 40 rows marked #483 | FN-1, FN-2, FN-4, FN-7, FN-8, FN-9 and INV-1 cases whose cited ids became EFF-2, REF-4 or OWN-1 | all 40 have an entry whose `rules` names the id T6 gives; `fn8-neg-requires-noncopy-cvt-local` has a ready line with OWN-1 among its rules |
| T7-TARGETS.md, second target | `fn8-neg-guard-through-rebound-atomic-binder`, `fn8-pos-guard-through-alias-of-rebound-atomic-binder` | reject at SHARE-2, `tightened` (both in the ledger); `hold-*` and `snapshot-pos-*` are #490's, and `snapshot-neg-local-cut`, `-projected-write`, `-shared-write` are removed here |
| T7-TARGETS.md, `shared_map_new` | `inv1-neg-key-set-scan-stale-length`, `inv1-pos-key-set-entry-length-call` | removed, `tightened`, replaced by `inv1-neg-key-set-scan-stale-length-one-object` and `inv1-pos-key-set-entry-length-call-one-object` |
| T8-HANDOFFS.md, the 44 cases of "#483" | PRE-2, GRAM-2, GRAM-8, FN-5, CALL-6, DIAG-4 renames | every case has an entry or a ready line, or needs none; `fn10-neg-position-named-arguments` and `fn10-neg-callee-named-arguments` target GRAM-8, `fn10-neg-reference-requires` and `fn10-neg-release-requires` target FN-10 (two rejections at one call: the rule defined first is cited [DIAG-4]), the four `snapshot-neg-*` are removed |

## 8. HOLD-1 and the 19 rows of #490

HOLD-1 and `held_clause` do not enter the redesigned specification (the recommendation of `held-contracts`); the owner's
answer is not in this branch's record, so this item follows the recommendation. #490's rows (the 17 `hold-*` cases and
`snapshot-pos-function-actual`, `snapshot-pos-forwarded-capture`) are not on this branch, so N2 is 0 and the 12 owed
`hold-*` rejects stay owed until #490 merges. They agree with this item's four rows if #490 writes them as removed with
an empty `replaced_by` and the class `capability-retired`: each source writes `requires held(...)`, which chapter 10's
`requires_clause` does not derive, and the first rule HOLD-1 retires whole. If the owner's answer differs from the
recommendation, only those 19 rows change, and the four rows here with them.

#490 wrote its 19 rows in that form (the owner chose it in that work's question retired-syntax-ledger), and its merge
of this item adds them to `t3.jsonl` beside the four rows here, which it had also written and drops in favour of this
item's: the file then has 498 entries, and the 12 `hold-*` rejects are no longer owed.

## 9. The retired step spellings: a finding of this item

Chapter 11 retires a decimal multiplicity, a bare name and a multiplied name as steps: `proof_use` has two productions
left, `use NAME(values);` and `use [MULT times] (comparison);` (chapter 4, in GRAM-4's fence). A source that writes
one stops at the step's token [GRAM-4], and the record CHAPTER-11.md lists 34 conformance cases that write one. The
command that finds them, run over `tests/conformance/cases`, names 36 cases: 22 whose first rule is FN, INV or PRF
(this item's), the two `gram4-neg-*` cases (T8's, which already reject at GRAM-4) and 12 of other families.

```sh
grep -rlE '\buse ([0-9]+ times|[a-z_][a-z0-9_]*;|[a-z_0-9]+ times [a-z_][a-z0-9_]*)' tests/conformance/cases
```

The 22 had no entry, so the overlay would have kept their old verdicts. Rejecting all of them at GRAM-4 would leave
the judgments chapter 11 still makes (a repeated step, a redundant certificate, a multiplicity, a name's scope, a
replacement after a certificate) without a case, so each case was decided by what it tests, not by its spelling:

- (a) the question still stands in the new rules: the case is removed, `replaced_by` a case in the new spelling (an
  existing new case where one already asks it); the removed entry is in the ledger when every replacement is, and
  otherwise a ready line, because `replaced_by` must name `new-case` entries of the ledger;
- (b) only the spelling is the point: the case keeps a `tightened` line with the target reject GRAM-4, whose `why` cites
  GRAM-4 and PRF-1 and says the kind is outside the four of conclusion section 6;
- (c) the question may not survive: the reason is given here.

| Case | What it asks | Decision | Entry | Replacement |
| --- | --- | --- | --- | --- |
| `fn8-neg-grow-vector-free-after-push` | the wrapper's published postcondition at the free operation's requirement | (a) | removed, `tightened`, ledger | `fn8-neg-grow-vector-free-after-wrapped-push`: the same module without `fill`, whose steps are the only retired spellings and which nothing calls (ledger, reject REL-6, reached through FN-8's map) |
| `inv1-neg-forward-proof-name` | a name used before its declaration | (a) | removed, `tightened`, ready | `inv1-neg-loop-range-invariant-name-before-loop`: a loop range invariant's name is in its header's scope, so a step before the loop finds no `kept` (ready, reject PRF-2) |
| `inv1-neg-header-name-after-loop` | a header invariant's name used after its loop | (a) | removed, `tightened`, ready | `inv1-neg-loop-range-invariant-name-after-loop` (ready, reject PRF-2) |
| `prf1-neg-certificate-redundant-after-l0-header` | a certificate over a target the header decides | (a) | removed, `tightened`, ledger | `prf1-neg-certificate-redundant-after-header-bound` (ledger, reject PRF-1; the ground is the basis, DER-3) |
| `prf1-neg-certificate-redundant-after-l0-exhaustion` | the same after exact exhaustion | (a) | removed, `tightened`, ledger | `prf1-neg-certificate-redundant-after-exhaustion` (ledger, reject PRF-1) |
| `prf1-neg-redundant-mixed-bound` | a mixed named and relation block the entering bound decides | (a) | removed, `tightened`, ledger | `prf1-neg-redundant-mixed-bound-comparison-steps` (ledger, reject PRF-1) |
| `prf1-neg-mismatched-coefficient-vector` | factors that do not match the target; no subset or multiplier search | (a), partly (c) | removed, `tightened`, ledger | `prf1-neg-mismatched-multiplicities-redundant` (ledger, reject PRF-1): the derivation solves the linear system over every combination, so "no multiplier search" has no counterpart; what survives is that redundancy is judged before the steps and their multiplicities are used |
| `prf1-neg-certified-image-after-replacement` | a conclusion cited after one operand is replaced | (a) | removed, `tightened`, ledger | `prf1-neg-step-over-replaced-image` (ledger, reject PRF-1): a step is derived in the entering state, where the bound on the replaced operand does not hold |
| `prf1-neg-duplicate-use`, `prf1-neg-duplicate-named-and-relation` | one premise written twice | (a) | removed, `tightened`, ledger | `prf1-neg-duplicate-comparison-step` (existing new case) |
| `prf1-neg-duplicate-scaled-use` | one premise under two multiplicities | (a) | removed, `tightened`, ledger | `prf1-neg-duplicate-step-two-multiplicities` (existing new case) |
| `prf1-pos-binder-multiplicity` | a counted loop binder as a multiplicity | (a) | removed, `tightened`, ledger | `prf1-pos-binder-multiplicity-comparison-step` (ledger, run 0, `use i times (x <= y);`) |
| `prf1-pos-explicit-factor`, `prf1-pos-multiplied-relation-use` | a scaled sum with an explicit factor of three | (a) | removed, `now-redundant`, ready | `prf1-pos-explicit-factor-without-certificate`, `prf1-pos-multiplied-relation-use-without-certificate` (ready, run 0) |
| `prf1-pos-three-weighted-premises`, `prf1-pos-chained-weighted-certificates`, `prf1-pos-mixed-named-and-relation` | weighted combinations of bounds | (a) | removed, `now-redundant`, ready | `prf1-pos-three-weighted-premises-without-certificate`, `prf1-pos-chained-weighted-premises-without-certificate`, `prf1-pos-mixed-named-and-relation-without-certificate` (ready, accept) |
| `prf1-pos-write-after-certificate` | a later write does not invalidate an earlier proof | (a) | removed, `now-redundant`, ready | `prf1-pos-write-after-scaled-invariant` (ready, accept) |
| `prf1-pos-scaled-certificate-after-exhaustion`, `prf1-pos-active-scaled-header-reference` | scaled targets over the exported or the active header bound | (a) | removed, `now-redundant`, ready | `prf1-pos-scaled-invariant-after-exhaustion`, `prf1-pos-scaled-invariant-in-header-body` (ready, accept) |
| `prf1-neg-explicit-factor-one`, `prf1-neg-literal-factor-zero` | a decimal multiplicity of one or zero is noncanonical | (b) | `tightened`, reject GRAM-4, ready | none: no decimal multiplicity can be written, and a multiplicity written as a named const of that value is a step of PRF-1 like any other |

The eight weighted-premise accepts are in the kind 1 row of section 2: the targets are linear, so the basis decides them
and a certificate with steps over them would reject as redundant [PRF-1, DER-3]; the question that stands is that the
scaled target is accepted, and the repaired program asks it with a certificate without steps, which is never redundant.
Of the 22, 20 are (a), two are (b), and the one partly (c) is `prf1-neg-mismatched-coefficient-vector`. The new
PRF-1 rejects of the ledger pass under the draft because the active checker also rejects them at PRF-1 (by its own
reason), so their ground is read from chapter 11 and is inferred.

Twelve more cases of other families write a retired step. They are not this item's, and no entry here replaces theirs.
The same standard, and what the other item's ledger says:

| Case | Other ledger | What it asks | Reading and handling |
| --- | --- | --- | --- |
| `inv1-neg-operation-is-not-a-proof-name` | t5: `renumbered`, reject REL-6 | an operation family name is not a proof name | (a): no step names a local invariant now; the question is PRF-2's lookups finding nothing, which `inv1-neg-arena-invariant-step-names-no-first-value` and this item's `inv1-neg-loop-range-invariant-name-*` ask. t5's entry is a disagreement: the source stops at GRAM-4 before REL-6, and a GRAM-4 entry alone would lose the question |
| `inv1-neg-expired-operation-proof-name` | none | an expired header name cannot be cited | (a): `inv1-neg-loop-range-invariant-name-after-loop` asks it; its owner (T4, first rule TYPE-6) removes the case with it as `replaced_by` |
| `inv1-neg-proof-names-redundant-after-l0-header` | t5: `renumbered`, reject PRF-1 | a certificate the header and the exhaustion decide | (a): `prf1-neg-certificate-redundant-after-header-bound` and `-after-exhaustion` ask it; t5's entry is a disagreement (the source stops at GRAM-4) |
| `inv1-pos-scaled-operation-and-mode-proof-names` | t5: `renumbered`, run 0 | proof-only names `cvt` and `checked` beside a `cvt` call, with scaled certificates | (c): the scaled targets are linear (certificate-free they are accepted), and I found no rule of the new specification that reserves an operation name against an invariant's label (REL-5 asks only that names in one header be distinct), so the question may not survive; T5 decides. t5's entry is a disagreement |
| `op5-neg-redundant-explicit-use-published` | t5: `renumbered`, reject OP-5 | the test after a certificate that states its comparison is redundant | (a): the target, once derived, is a fact [STATE-2] that decides the test [OP-5]; the case wants named multiplicities (`const two: u8 = 2_u8;`, `use two times (...)`) in the new spelling. t5's entry is a disagreement |
| `op5-pos-redundant-comparison-not-l0` | none (T5 lists it as owed) | a certificate whose target is nonlinear through definitions does not decide the later test | (a): the basis has no definitions, so the test is not decided and the accept stands; the case wants its steps respelled |
| `mod6-pos-grow-vector-boundary` | t8: `renumbered`, run 17 | the boundary of a generic push through a supplied function, run to 17 | (a): in `fill`, `use counted;` and `use 2 times (index < half);` restate the header's facts, which the basis already has; the step that matters is `use (2_u64 * half <= count);`, because the `/` row's facts are not in the basis. t8's entry is a disagreement (the source stops at GRAM-4) |
| `msr4-neg-shift-quotient-amount-replaced`, `-multiplier-not-one`, `-other-amount`, `msr4-neg-wrapping-shift-quotient-bound`, `msr4-pos-shift-quotient-digit-stored-as-byte` | none | MSR-4's shift quotient and the power atom; the step `use 10 times remainder_bound` is incidental | (a): the certificate's target is proved by the one derivation from the definitions, so the question stands with the block replaced by `;`; the T1 and T4 items decide whether each OP-6 reject keeps its ground |
| `gram4-neg-multiplied-use-relation-bare`, `gram4-neg-typed-multiplicity` | none | the retired spellings themselves | they already reject at GRAM-4; the kept id is the rule's |

The four t5 entries and the t8 entry disagree with this reading: each keeps the old verdict for a source that no longer
parses, with no replacement, and each also goes to the return's observations.

## 10. Other cases of other families that these rules change

| Case | Family | Other ledger | Reading |
| --- | --- | --- | --- |
| `ent2-neg-indexed-writable-goal-datum`, `ent2-neg-placement-entries-writable-payload-field`, `ent2-neg-placement-indexed-writable-field`, `ent2-neg-placement-moved-owned-integer-field`, `ent2-neg-placement-range-writable-field`, `ent2-neg-placement-segment-writable-field` | T1 | none | T5 lists them reject to accept (record `Op2`); the accepted forms are this item's `ent2-pos-indexed-writable-goal-datum` and the five `ent2-pos-placement-*` cases (ready lines), so T1's targets agree when accept |
| `ent5-neg-grow-reference-supported-fact`, `ent5-neg-grow-page-reference-supported-fact` | T1 | none | #472 lists the invariants they write as formed; the new `ent5-pos-*` and `ent5-neg-element-*` cases are the pairs this item redid from PR #540 |
| `range1-neg-*` of the formation lists, `type11-neg-no-binder-datum`, `type11-neg-not-a-comparison`, `type11-neg-two-datums-on-a-side` | T2, T4 | none | formation only; the verdict is the T item's |
| `fn9-neg-forwarded-route-place-context` | T1 | none | not read here |

## 11. What this record does not settle

- Every `relation-shape-widened` accept, `transfer-keeps-facts`, `derivation-stronger` and `now-redundant` target is read from
  chapters 10 and 11 and is inferred. The shapes the merged formation forms are #472's measured evidence for
  formation only: a formed relation is not a derived one.
- The case `fn8-neg-requires-noncopy-cvt-local` is the least sure: it depends on REL-5 condition 1 reading a struct-typed
  read as a definition's value.
- A range clause's `!=` of two values that are not integers: REL-1 admits it, #472's formation refuses it as
  `NoSiteAdmits`, and `rel1-pos-range-clause-bool-disequality` follows REL-1 (C5 is to form it, or chapter 10 to say why not).
- The draft's `ledger_entries_are_held_to_their_targets_under_mapped_rules` accepts a reject at any destination of a
  mapped id, so a passing `renumbered` reject shows the rule map and not that the new rule is the first to reject.
- The cases of section 9 rest on chapter 11 read, not run. The new redundant-certificate rejects (`prf1-neg-certificate-redundant-after-*`,
  `prf1-neg-redundant-mixed-bound-comparison-steps`, `prf1-neg-mismatched-multiplicities-redundant`) pass under the draft only because
  the active checker also reports PRF-1 for them, by its own families; that the basis [DER-3] decides each target, and that a
  failing name is PRF-2's and not the certificate's, is the reading of PRF-1's order of failures and of PRF-2's two lookups. The
  weighted-premise repairs are accepted by the one derivation only if it proves a linear invariant from the state's facts
  [DER-1], which is the claim of `now-redundant` itself.
- `prf1-neg-mismatched-coefficient-vector` and `inv1-pos-scaled-operation-and-mode-proof-names` are the two cases whose question
  may not survive the new rules (section 9, (c)); the first is replaced by the redundancy it still exhibits, the second is T5's.
