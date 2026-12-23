# T6 ledger notes: ownership, references, effects and errors (item 486)

This note serves T6 (#486), the other T items (#481 to #485, #487 and #488) for the cases they own, and the
checker blocks that move the rows of the table below into the ledger. It is a design record, not an
implemented capability, and it is deleted with `spec/next/` at the switch (C13).

## What `tests/conformance/next/ledger/t6.jsonl` holds

The family is the manifest cases whose first cited rule is OWN, REF, EFF or ERR: 437 cases (reject 235, run 109, accept 93). Of them, 306 cite an id with several
destinations and 2 reject by OP-2, which the redesign renames OP-17, so 308 are owed an entry. The ledger holds
306 entries for them, one for each case but the two of the table below, and 13 `new-case` entries. The
other 129 cases of the family cite only ids with one destination, whose verdicts the manifest and the rule map already give,
so they have no entry. Sixteen of the entries were out of the ledger while #796's new checker did not reach them, and all
are back.

Every entry of an existing case has class `renumbered` except four of class `tightened` (below). Its `why` names
each id it splits and the sentence of the redesigned rule the case exercises. The family follows the owner's
two rulings on the eight T items (W487, question of 12-07): a case belongs to the T item of the family of the
first rule in its manifest list, and a target the draft rules do not reach today is a ready ledger row in the table
below, which the checker block named beside it moves into the ledger when it merges.

## How each id with several destinations was split

The destinations are the rows of `spec/next/rules/`. The split of a case is read from its source and its doc;
the criterion of each id is:

| Old id | Destinations | The case exercises |
| --- | --- | --- |
| OWN-1 | OWN-1, OWN-16, OWN-17, TYPE-12, FN-2 | by the case: a rejection by the old compiler's own kind (below); an accepted or run case by what its source does: a written `move` or a bare copy use is OWN-16, a binding killed and revived is OWN-17, a derived copy or drop class is TYPE-12, a type parameter's bound is FN-2 |
| REF-4 | REF-4, TYPE-12 | REF-4; and TYPE-12 when the source's base is a Ring, a Paged, a run, a Segments or an Entries, whose reference-origin cell decides the range kind (the column equals the old table cell for cell) |
| EFF-2 | EFF-2, GRAM-13, SCOPE-3 | EFF-2; and GRAM-13 where the verdict is what one construct contributes to the row (a match's tag read, a page formation, allocation and release contributing nothing); SCOPE-3 for no case |
| FN-8 | REL-6 and others | REL-6 where the case's verdict is a requirement derived at a call; REL-2 and REL-3 where it is the requirement's reads compared in EFF-5's contract footprint (every `eff5-*-contract-*` case) |
| FN-9 | REL-1, REL-6 and others | REL-1 and REL-6 for an ensures clause owed at exits and derived at a call; REL-1 and REL-3 for its reads in the contract footprint |
| RANGE-1 | REL-1, REL-3, MSR-3 and others | REL-1 and REL-3, and MSR-3 when the clause reads `unchanged` or an entry version |
| TYPE-11 | REL-3 and others | REL-3: a type invariant read over a value is the type invariant row of the place table (every such case is a contract-footprint case) |
| CALL-4 | REL-3, REL-5 | REL-3: the result binders as roots |
| PRE-2 | PRE-2, HOST-3, HOST-2 | PRE-2 and HOST-3: a host function is an ordinary callable boundary; no case of the family asks when a host call completes |
| FN-1 | FN-1, GRAM-13, FN-11 | FN-1; and FN-11 with GRAM-13 for the `continue` cases, FN-11 for the loop-backedge payload cases |
| PROV-6 | PROV-6, TYPE-12, OWN-13, STOR-3, PROV-7, FN-2, DIAG-2 | OWN-13 for a struct destructuring, TYPE-12 for lacking drop by declaration or a derived copy, FN-2 for a bound, PROV-6 for the two routes of a value without drop |
| WIN-3 | WIN-3, WIN-4, STOR-3, PROV-6 | WIN-3 for a consumption out of a field; WIN-4 for the reinitialization of a dead binding releasing nothing |
| GIVE-1 | GIVE-1, GIVE-2 | GIVE-1; GIVE-2 would be the agreement of the deliveries, which no case of the family asks |
| ERR-4 | ERR-4, PAR-1 | ERR-4: the classification of failures; no case of the family asks a permission |
| OP-1 | OP-17, OP-7 | OP-17: the operation's signature is a row of the operation table |
| STOR-3, STOR-8, SHARE-1, GRAM-10, DIAG-1, OP-5, INV-1 | see the rule map | STOR-3, STOR-8 and OP-5 keep their lines; SHARE-1 becomes SHARE-1 and EXEC-2 for a handle's close; GRAM-10 becomes GRAM-8; DIAG-1 becomes GRAM-2 and DIAG-4 (the independent segments); INV-1 becomes REL-3 and REL-6 for a header invariant |

Where a chosen destination is less certain than these criteria say, the entry's `why` names it, and a reviewer
finds the case by its id. The ledger test judges no choice among destinations: it accepts a target whose rule is any
destination of the rule the compiler cited, so the choices are held by this reading of the source and the 38-case
check below, not by a run.

## The 38 rejections that cite OWN-1

The old compiler prints its own rejection kind before the redesign's rules choose a destination. OWN-1's lines
went to four rules: the spelling of a use to OWN-16, liveness after a consumption to OWN-17, the capabilities
to TYPE-12 and FN-2, and the root kind to OWN-1. The kinds map as follows, read against OWN-16 and OWN-17's text:

| Old kind | New rule |
| --- | --- |
| `UseAfterMove`, a use of a binding a consumption killed | OWN-17, at the later use or the target place |
| `BareAffineUse`, a bare affine or linear place, and `MoveOfCopy`, a `move` written on a copy value | OWN-16, at the complete place |
| `MoveThroughReference`, a consumption of a place rooted in no own-mode binding | OWN-1 |

Six cases that the old compiler reported as `BareAffineUse` or `MoveOfCopy` consume a place rooted in a reference
variable, so OWN-1 and OWN-16 are both established at the one node, and DIAG-4 cites the rule the redesign
defines first, OWN-1 (`own1-neg-return-through-shared-borrow`, `own1-neg-match-move-through-borrow`,
`own5-neg-match-borrow-affine-payload-move`, `prov6-neg-dispose-of-a-view`, `view1-neg-a-move-of-a-shared-view`,
`own1-neg-affine-destructuring-reference-without-move`). Their verdict is the same and only the citation differs.

| Case | Old kind | Target rule |
| --- | --- | --- |
| `xfail-own1-bare-affine-use` | BareAffineUse | OWN-16 |
| `own1-neg-use-after-move` | UseAfterMove | OWN-17 |
| `own1-neg-bare-affine-call` | BareAffineUse | OWN-16 |
| `x-ownmove-payload-binder-consumed-twice` | UseAfterMove | OWN-17 |
| `x-ownmove-partial-move-kills-binding` | UseAfterMove | OWN-17 |
| `x-ownmove-borrow-after-match-move` | UseAfterMove | OWN-17 |
| `own1-neg-move-of-copy` | MoveOfCopy | OWN-16 |
| `own1-neg-index-atom-after-move` | UseAfterMove | OWN-17 |
| `own1-neg-match-move-copy` | MoveOfCopy | OWN-16 |
| `own1-neg-index-move-copy-offset` | MoveOfCopy | OWN-16 |
| `type7-neg-propagate-reference-holder` | MoveThroughReference | OWN-1 |
| `own1-neg-return-through-shared-borrow` | MoveOfCopy | OWN-1 |
| `own1-neg-return-borrowed-box` | MoveThroughReference | OWN-1 |
| `own1-neg-match-move-through-borrow` | MoveOfCopy | OWN-1 |
| `own5-neg-match-borrow-affine-payload-move` | MoveOfCopy | OWN-1 |
| `own1-neg-set-rhs-kills-root` | UseAfterMove | OWN-17 |
| `sys14-list-handle-affine` | UseAfterMove | OWN-17 |
| `reject-sysfile-permit-used-twice` | UseAfterMove | OWN-17 |
| `own1-neg-an-unproved-candidate-index-pair-does-not-separate-a-cross-path` | UseAfterMove | OWN-17 |
| `prov6-neg-dispose-through-a-shared-borrow` | MoveThroughReference | OWN-1 |
| `prov6-neg-dispose-of-a-view` | MoveOfCopy | OWN-1 |
| `own1-neg-nodrop-tag-only-enum-duplicated` | UseAfterMove | OWN-17 |
| `view1-neg-a-move-of-a-shared-view` | MoveOfCopy | OWN-1 |
| `systcp-neg-local-address-after-close` | UseAfterMove | OWN-17 |
| `own1-neg-moved-directory-source` | UseAfterMove | OWN-17 |
| `own1-neg-implicit-match` | BareAffineUse | OWN-16 |
| `own1-neg-implicit-propagate` | BareAffineUse | OWN-16 |
| `own1-neg-dead-linear-if-join-before-reinit` | UseAfterMove | OWN-17 |
| `own1-neg-affine-destructuring-without-move` | BareAffineUse | OWN-16 |
| `own1-neg-linear-destructuring-without-move` | BareAffineUse | OWN-16 |
| `own1-neg-copy-destructuring-with-move` | MoveOfCopy | OWN-16 |
| `own1-neg-use-after-release` | UseAfterMove | OWN-17 |
| `own1-neg-affine-destructuring-reference-without-move` | BareAffineUse | OWN-1 |
| `own1-neg-move-measure` | MoveOfCopy | OWN-16 |
| `opaque-holder-neg-bare-duplicate` | BareAffineUse | OWN-16 |
| `own1-neg-linear-state-handle-used-after-its-close` | UseAfterMove | OWN-17 |
| `own1-neg-leader-puts-the-parked-file-back-twice` | UseAfterMove | OWN-17 |
| `own1-neg-leader-puts-the-file-back-through-a-closed-handle` | UseAfterMove | OWN-17 |

## Verdicts that change

Reading the redesigned chapters 7 and 9 against the active ones rule by rule, the judgments of REF-1 to REF-3,
EFF-1, EFF-3, EFF-5, ERR-1 to ERR-3, OWN-11 and LIV-1 agree, REF-4's origin column equals the old table cell for
cell, and the one access definition [EXEC-3] says the three sentences about a `move` argument [EFF-2, EFF-5, PAR-1]
once without admitting or refusing a program that the three did not (a consumed place is always a local
binding's, which no effect row names). The verdicts that change are these four:

| Case | Old verdict | New verdict | Class |
| --- | --- | --- | --- |
| `eff5-neg-contract-atomic-targets` | reject EFF-5 | reject SHARE-2 | tightened |
| `eff5-pos-contract-atomic-disjoint-fields` | accept | reject SHARE-2 | tightened |
| `eff1-pos-entries-indexed-payload-row` | run, exit 41 | reject EFF-1, and SHARE-2 with its row in order | tightened (table below) |
| `share-neg-map-entries-as-a-range` | reject REF-4 | reject SHARE-2 | tightened (table below) |

None of these four is in the four classes that conclusion section 6 lists for a program that goes from accepted to
rejected (redundant-rule fallout, over the ceiling N, left out of the eight, snapshot and held programs). Their ground is
section 5, chapter 12, one shared object per atomic statement, and the SHARE-2 row of the rule map; section 6's list leaves
that tightening out, which the owner should know, and each `why` says so.

The first two name two targets in one atomic statement, which SHARE-2 refuses; the draft rules already reach that
rejection, so they are in the ledger, and their single-target forms are the new cases
`eff5-pos-contract-single-atomic-target-disjoint-fields` and `eff5-neg-contract-single-atomic-target-overlapping-fields`.
The last two use an entry or key-set target `&store[keys]` and the prelude's map-making function, which the
rule map's SHARE-2 row says leave with the map becoming a field of the state.

The cases for #216 and #217 (`own7-pos-inner-pair-below-unrelated-outer-indices`,
`own7-pos-exchange-of-field-ending-targets`) and the control of the first
(`own7-neg-inner-pair-not-proved-below-unrelated-outer-indices`) reach their targets under the draft rules, as the
ledger test showed on the revision that wrote them, so they are in the ledger and no row of the table below stands
for them. The draft rules accept the first of them although the active OWN-7 text compares the two places at
the first differing position and overlaps them: the compiler is the more precise of the two there.

The exchange of #217 has its refusal already: `op11-neg-wildcard-ancestor-exchange` (first rule REF-1, so T6's,
citing REF-1, REF-2, OWN-7 and OP-11, which are kept) rejects the exchange of a place with its own ancestor by OP-11, so
it has no entry and is not rewritten.

## Rows the draft rules cannot judge yet

A row here is a complete ledger line. The ledger test judges each entry of `t6.jsonl` under the draft rules and
fails an entry whose target they do not reach, so these three are held here, and the block named beside each moves
it into `t6.jsonl` when its checker merges and the row's target holds.

| Row | What the draft rules reach today | Moved by |
| --- | --- | --- |
| `eff1-pos-entries-indexed-payload-row` | judgment differs: reject OP-1, the unresolved `shared_map_new`, an earlier stage than EFF-1's | C10, as the row below |
| `eff1-pos-entries-indexed-payload-row-in-order` | judgment differs: reject OP-1, the unresolved `shared_map_new` | C10, the shared-state checker with a map a field of a state |
| `share-neg-map-entries-as-a-range` | judgment differs: reject OP-1, the unresolved `shared_map_new` | C10 |

```jsonl
{"id":"eff1-pos-entries-indexed-payload-row","target":{"kind":"reject","rule":"EFF-1"},"rules":["EFF-1"],"class":"tightened","why":"[EFF-1] orders the entries of a category by their reference parameters, and those of one parameter by the bytes of their paths, and a row of this source is in another order, so it is rejected at its complete `effects`. The row before was reject SHARE-2, which the case eff1-pos-entries-indexed-payload-row-in-order now has."}
{"id":"eff1-pos-entries-indexed-payload-row-in-order","target":{"kind":"reject","rule":"SHARE-2"},"rules":["EFF-1","EFF-2","SHARE-2"],"class":"new-case","why":"eff1-pos-entries-indexed-payload-row with its effect row in EFF-1's order. Not one of the four classes of conclusion section 6 for an accepted program that becomes rejected (redundant-rule fallout, over the ceiling N, left out of the eight, snapshot and held): its ground is section 5, chapter 12, one shared object per atomic statement, and the rule map's row of SHARE-2. The binding of an atomic statement is the whole state of one handle's object, and entry and key-set targets leave, with the map a field of the state. The target `&store[keys]` names no handle's place, so under the redesigned rules the statement is SHARE-2's rejection at its handle (the failed condition is that the place is a handle). This is a reading of the map row and of SHARE-2's text: the shared-state work (C10 with T7) settles the form of the rejection when the new checker lands."}
{"id":"share-neg-map-entries-as-a-range","target":{"kind":"reject","rule":"SHARE-2"},"rules":["REF-4","SHARE-2"],"class":"tightened","why":"Not one of the four classes of conclusion section 6 for an accepted program that becomes rejected (redundant-rule fallout, over the ceiling N, left out of the eight, snapshot and held): its ground is section 5, chapter 12, one shared object per atomic statement, and the rule map's row of SHARE-2. The binding of an atomic statement is the whole state of one handle's object, and entry and key-set targets leave, with the map a field of the state. The target `&store[keys]` names no handle's place, so under the redesigned rules the statement is SHARE-2's rejection at its handle (the failed condition is that the place is a handle). This is a reading of the map row and of SHARE-2's text: the shared-state work (C10 with T7) settles the form of the rejection when the new checker lands."}
```

The last two rows read the target as SHARE-2's rejection at the handle, from the rule map's note on SHARE-2 and the text of
SHARE-2; if C10 or T7 settles another rule or location for an entry target, the row changes before it moves.

## The cases of other families that cite OWN-1, REF-4, EFF-2 or ERR-4

These cases have a first cited rule outside OWN, REF, EFF and ERR, so the T item of that family writes their
entries, and this item writes none. The four ids' destinations are OWN-1: OWN-1, OWN-16, OWN-17, TYPE-12, FN-2;
REF-4: REF-4, TYPE-12; EFF-2: EFF-2, GRAM-13, SCOPE-3; ERR-4: ERR-4, PAR-1. The criteria above apply to them.

| Item | First rule family | Cases |
| --- | --- | --- |
| #481 | ENT, MSR, CALL, GIVE | 57 |
| #482 | RANGE | 14 |
| #483 | FN, INV, PRF, HOLD | 40 |
| #484 | TYPE, STOR, PROV, WIN, LIV, CONST | 54 |
| #485 | OP, SET | 35 |
| #487 | PAR, SHARE, WAIT | 25 |
| #488 | GRAM, FORM, MOD, PROG, DIAG, PRE, SNAP, SCOPE | 36 |
| | total | 261 |

| Case | First rule | Cited among the four | Item |
| --- | --- | --- | --- |
| `call1-pos-a-shared-borrow-keeps-every-fact` | CALL-1 | EFF-2 | #481 |
| `call2-pos-a-copy-actual-at-an-own-parameter-is-not-a-consume` | CALL-2 | OWN-1 | #481 |
| `call3-neg-inline-range-write-kills-element-measure` | CALL-3 | REF-4 | #481 |
| `call3-neg-inline-reslice-write-kills-element-measure` | CALL-3 | REF-4 | #481 |
| `call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths` | CALL-3 | REF-4 | #481 |
| `call3-pos-inline-range-write-keeps-origin-length` | CALL-3 | REF-4 | #481 |
| `call3-pos-range-write-beside-element-keeps-its-measure` | CALL-3 | REF-4 | #481 |
| `call5-pos-view-write-measure-transport-1` | CALL-5 | REF-4 | #481 |
| `ent2-neg-borrowed-page-length-as-current` | ENT-2 | REF-4 | #481 |
| `ent2-neg-contiguous-range-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-neg-local-range-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-neg-paged-run-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-neg-placement-moved-owned-integer-field` | ENT-2 | OWN-1 | #481 |
| `ent2-neg-placement-page-writable-field` | ENT-2 | REF-4 | #481 |
| `ent2-neg-placement-range-writable-field` | ENT-2 | REF-4 | #481 |
| `ent2-neg-placement-segment-writable-field` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-joined-arms` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-length-short` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-rebound` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-rebound-before-read` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-source-rebound` | ENT-2 | REF-4 | #481 |
| `ent2-neg-range-alias-write-kills-source` | ENT-2 | REF-4 | #481 |
| `ent2-pos-array-length-survives-root-replace` | ENT-2 | OWN-1 | #481 |
| `ent2-pos-borrowed-page-length-after-append` | ENT-2 | REF-4 | #481 |
| `ent2-pos-contiguous-range-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-pos-local-range-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-pos-paged-page-through-exact-alias` | ENT-2 | REF-4 | #481 |
| `ent2-pos-paged-run-element-measure-requirement` | ENT-2 | REF-4 | #481 |
| `ent2-pos-range-alias-call-argument` | ENT-2 | REF-4 | #481 |
| `ent2-pos-range-alias-chain` | ENT-2 | REF-4 | #481 |
| `ent2-pos-range-alias-element-measure` | ENT-2 | REF-4 | #481 |
| `ent2-pos-range-alias-shares-length` | ENT-2 | REF-4 | #481 |
| `ent2-pos-readonly-field-below-subscript-endpoint` | ENT-2 | REF-4 | #481 |
| `ent2-pos-run-borrow-length-at-formation` | ENT-2 | REF-4 | #481 |
| `ent3-neg-bool-origin-written-by-callee` | ENT-3 | EFF-2 | #481 |
| `ent4-pos-offset-range-length` | ENT-2 | REF-4 | #481 |
| `ent5-neg-a-callee-write-through-a-uniq-extent-kills-the-room` | ENT-5 | EFF-2 | #481 |
| `ent5-neg-callee-uniq-buffer-replace-kills-length` | ENT-5 | EFF-2 | #481 |
| `ent5-neg-grow-page-reference-supported-fact` | ENT-5 | REF-4 | #481 |
| `ent5-neg-grow-user-wrapper-facts` | ENT-5 | EFF-2 | #481 |
| `ent5-neg-indexed-measure-stale-negative` | ENT-5 | EFF-2 | #481 |
| `ent5-neg-readonly-field-callee-writes-base` | ENT-5 | EFF-2 | #481 |
| `ent5-neg-readonly-field-field-subscript-callee-write` | ENT-2 | EFF-2 | #481 |
| `ent5-neg-readonly-field-inline-range-callee-write` | ENT-5 | EFF-2, REF-4 | #481 |
| `ent5-neg-readonly-field-inline-reslice-callee-write` | ENT-5 | EFF-2, REF-4 | #481 |
| `ent5-neg-readonly-field-row-writes-field` | ENT-5 | EFF-2 | #481 |
| `ent5-pos-callee-sibling-fact` | ENT-5 | EFF-2 | #481 |
| `ent5-pos-close-before-scope-kill` | ENT-4 | EFF-2 | #481 |
| `ent5-pos-range-element-measure-survives-append` | ENT-5 | REF-4 | #481 |
| `ent5-pos-readonly-field-field-subscript-callee-sibling-write` | ENT-2 | EFF-2 | #481 |
| `msr1-neg-range-element-page-count-borrow` | MSR-1 | REF-4 | #481 |
| `msr1-neg-range-reference-length-borrow` | MSR-1 | REF-4 | #481 |
| `msr1-neg-run-reference-length-borrow` | MSR-1 | REF-4 | #481 |
| `msr1-neg-segment-length-borrow` | MSR-1 | REF-4 | #481 |
| `msr1-pos-declared-ring-measure-borrows` | MSR-1 | EFF-2 | #481 |
| `msr1-pos-the-four-measure-readers` | MSR-1 | REF-4 | #481 |
| `op4-neg-paged-page-through-rebound-alias` | ENT-2 | REF-4 | #481 |
| `range2-neg-call-formal-row-not-narrowed` | RANGE-1 | EFF-2 | #482 |
| `range2-neg-call-page-forgets-logical-elements` | RANGE-1 | REF-4 | #482 |
| `range2-neg-call-slice-keeps-range-index-barrier` | RANGE-1 | REF-4 | #482 |
| `range2-neg-copy-is-not-its-source` | RANGE-2 | OWN-1 | #482 |
| `range2-neg-copy-keeps-value-after-binding-replaced` | RANGE-2 | OWN-1 | #482 |
| `range2-neg-match-binder-copy` | RANGE-2 | OWN-1 | #482 |
| `range2-neg-revived-binding-keeps-moved-value` | RANGE-2 | OWN-1 | #482 |
| `range2-pos-call-interval-keeps-outside-element` | RANGE-1 | REF-4 | #482 |
| `range2-pos-call-nested-segment-slice-keeps-sibling-field` | RANGE-1 | REF-4 | #482 |
| `range2-pos-call-nested-slice-keeps-sibling-field` | RANGE-1 | REF-4 | #482 |
| `range3-neg-copy-does-not-see-later-write` | RANGE-2 | OWN-1 | #482 |
| `range3-neg-unrelated-formal-index-write` | RANGE-1 | EFF-2 | #482 |
| `range3-neg-unrelated-formal-range-write` | RANGE-1 | EFF-2 | #482 |
| `range3-pos-copy-keeps-source-payload` | RANGE-2 | OWN-1 | #482 |
| `accept-sysentry-command-all-inputs` | FN-7 | EFF-2 | #483 |
| `eff2-neg-installed-owner-read-omitted` | FN-1 | EFF-2 | #483 |
| `fn1-neg-returned-slice-arena-origin` | FN-1 | REF-4 | #483 |
| `fn1-pos-exclusive-owner-exit-state` | FN-1 | EFF-2 | #483 |
| `fn1-pos-returned-slice-const-run` | FN-1 | REF-4 | #483 |
| `fn1-pos-returned-slice-inputs-run` | FN-1 | REF-4 | #483 |
| `fn2-pos-a-const-parameter-beside-a-region-parameter` | FN-2 | EFF-2 | #483 |
| `fn2-pos-a-result-only-region-is-written-at-the-call` | FN-2 | EFF-2 | #483 |
| `fn2-pos-the-template-is-the-spelling-authority` | FN-2 | OWN-1 | #483 |
| `fn3-pos-normalized-region-effects` | FN-1 | EFF-2 | #483 |
| `fn4-neg-descendant-write-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-neg-formal-region-position` | FN-4 | EFF-2 | #483 |
| `fn4-neg-index-alias-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-neg-member-effect-ordinals-2` | FN-4 | EFF-2 | #483 |
| `fn4-neg-nonframe-result-binding` | FN-4 | EFF-2 | #483 |
| `fn4-neg-pure-member-binds-release` | FN-4 | EFF-2 | #483 |
| `fn4-neg-written-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-affine-field-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-cross-parameter-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-indexed-field-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-member-effect-ordinals-1` | FN-4 | EFF-2 | #483 |
| `fn4-pos-partial-row-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-pure-frame-binding` | FN-4 | EFF-2 | #483 |
| `fn4-pos-reads-only-host-binding` | FN-4 | EFF-2 | #483 |
| `fn8-neg-paged-page-length-per-formation` | FN-8 | REF-4 | #483 |
| `fn8-neg-requires-noncopy-cvt-local` | FN-8 | OWN-1 | #483 |
| `fn8-pos-affine-requirement-measures` | FN-8 | REF-4, EFF-2 | #483 |
| `fn8-pos-requires-affine-row` | FN-8 | REF-4 | #483 |
| `fn8-pos-two-independent-input-lengths` | FN-8 | REF-4 | #483 |
| `fn9-neg-inline-range-element-measure` | FN-9 | REF-4 | #483 |
| `fn9-neg-inline-range-endpoint-written` | FN-9 | REF-4 | #483 |
| `fn9-pos-inline-range-user-postcondition` | FN-9 | REF-4 | #483 |
| `fn9-pos-range-alias-returned-length` | FN-9 | REF-4 | #483 |
| `fn9-pos-segments-count-inline-range` | FN-9 | REF-4 | #483 |
| `fn9-pos-segments-count-postcondition` | FN-9 | REF-4 | #483 |
| `inv1-neg-linear-container-reinit-stale-length` | INV-1 | OWN-1 | #483 |
| `inv1-pos-linear-container-reinit-length` | INV-1 | OWN-1 | #483 |
| `inv1-pos-measure-table-places` | INV-1 | REF-4 | #483 |
| `run-generic-priority-behavior` | FN-2 | EFF-2 | #483 |
| `type7-neg-return-box-as-referent` | FN-1 | OWN-1 | #483 |
| `blk1-pos-a-run-element-type-is-a-type-parameter` | TYPE-9 | OWN-1 | #484 |
| `const2-neg-array-view-domain-7` | CONST-2 | REF-4 | #484 |
| `const2-neg-copied-array-bound` | CONST-2 | OWN-1 | #484 |
| `const2-neg-move-const` | CONST-2 | OWN-1 | #484 |
| `const2-neg-whole-linear-struct` | CONST-2 | OWN-1 | #484 |
| `const2-neg-whole-nocopy-struct` | CONST-2 | OWN-1 | #484 |
| `const2-pos-a-fixed-vector-const-run` | CONST-2 | REF-4 | #484 |
| `const2-pos-linear-struct-field-read` | CONST-2 | OWN-1 | #484 |
| `const2-pos-nocopy-struct-field-read` | CONST-2 | OWN-1, EFF-2 | #484 |
| `const2-pos-whole-array-argument` | CONST-2 | OWN-1, EFF-2 | #484 |
| `const2-pos-whole-array-copy-patch` | CONST-2 | OWN-1, EFF-2 | #484 |
| `const2-pos-whole-struct-copy` | CONST-2 | OWN-1, EFF-2 | #484 |
| `const2-pos-whole-value-operands` | CONST-2 | OWN-1, EFF-2 | #484 |
| `liv1-neg-branches-disagree-on-liveness` | LIV-1 | OWN-1 | #484 |
| `opaque-holder-neg-copy-bound-refuses-owned-box` | PROV-6 | OWN-1 | #484 |
| `opaque-token-pos-field-read-write-move` | TYPE-2 | OWN-1 | #484 |
| `prov6-neg-discard-linear-result` | PROV-6 | OWN-1 | #484 |
| `prov6-neg-generic-struct-affine-substitution-at-copy-bound` | PROV-6 | OWN-1 | #484 |
| `prov6-neg-linear-value-partially-consumed` | PROV-6 | OWN-1 | #484 |
| `prov6-neg-nodrop-tag-only-enum-reaches-exit` | PROV-6 | OWN-1 | #484 |
| `prov6-neg-runtime-array-fill-noncopy-nested-element` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-copy-destructuring-nested-array` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-copy-destructuring-reference` | PROV-6 | OWN-1, EFF-2 | #484 |
| `prov6-pos-copy-destructuring-source-live` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-discard-copy-affine-results` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-generic-copy-destructuring` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-linear-value-moved-out-whole` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-nodrop-tag-only-enum-consumed` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-tag-only-nodrop-through-unbounded-parameter` | PROV-6 | OWN-1 | #484 |
| `prov6-pos-the-bound-chain-admits-every-lower-class` | PROV-6 | OWN-1 | #484 |
| `run-exclusive-nested-field` | WIN-2 | EFF-2 | #484 |
| `shared-read-neg-range-consume` | WIN-3 | REF-4 | #484 |
| `stor5-pos-direct-nested-slice-type` | STOR-5 | REF-4 | #484 |
| `type10-pos-member-spellings-reserve-nothing` | TYPE-10 | EFF-2 | #484 |
| `type2-neg-an-affine-element-moved-outside-its-own-commit` | WIN-3 | OWN-1 | #484 |
| `type2-pos-buffer-tagonly` | TYPE-2 | OWN-1 | #484 |
| `type2-pos-twostate-enum-i1` | TYPE-2 | OWN-1 | #484 |
| `type5-neg-array-view-domain-6` | TYPE-5 | REF-4 | #484 |
| `type5-neg-paged-run-as-slice` | TYPE-5 | REF-4 | #484 |
| `type5-neg-paged-slice-as-run` | TYPE-5 | REF-4 | #484 |
| `type5-pos-index-element-type-derived` | TYPE-5 | EFF-2 | #484 |
| `type5-pos-measure-named-source-fields` | TYPE-2 | REF-4 | #484 |
| `type8-pos-paged-run-function-kind` | TYPE-8 | REF-4 | #484 |
| `type8-pos-reference-kinds-in-parameter-position` | TYPE-8 | REF-4 | #484 |
| `type9-pos-segments-fill-and-join` | TYPE-9 | REF-4 | #484 |
| `view2-neg-an-exclusive-view-of-a-named-const` | CONST-2 | REF-4 | #484 |
| `view2-neg-an-exclusive-view-takes-a-unique-borrow` | TYPE-5 | REF-4 | #484 |
| `win2-pos-paged-append-preserves-references` | WIN-2 | REF-4 | #484 |
| `win2-pos-part-effect-row` | WIN-2 | EFF-2 | #484 |
| `win2-pos-range-within-length-beside-append` | WIN-2 | REF-4 | #484 |
| `win3-neg-move-out-of-window-slot` | WIN-3 | OWN-1 | #484 |
| `win3-pos-destructuring-consume` | WIN-3 | OWN-1 | #484 |
| `x-borrowed-pool-tree-run` | TYPE-9 | OWN-1, EFF-2, REF-4 | #484 |
| `x-wc-chunk-summary-run` | TYPE-9 | OWN-1, EFF-2 | #484 |
| `liv2-pos-entry-dead-owner-initialization` | SET-1 | EFF-2 | #485 |
| `liv2-pos-read-out-keeps-the-root-and-its-other-fields` | OP-12 | OWN-1 | #485 |
| `op11-neg-swap-copy-place` | OP-11 | OWN-1 | #485 |
| `op11-pos-swap-exchanges-values` | OP-11 | OWN-1 | #485 |
| `op12-pos-atomic-in-place-update` | OP-12 | OWN-1 | #485 |
| `op13-pos-segments-empty-run` | OP-13 | REF-4 | #485 |
| `op15-pos-measure-read-is-a-place` | OP-15 | EFF-2 | #485 |
| `op2-pos-division-obligation-discharged` | OP-2 | EFF-2 | #485 |
| `op2-pos-overflow-obligation-discharged` | OP-2 | EFF-2 | #485 |
| `op4-neg-array-view-domain-3` | OP-4 | REF-4 | #485 |
| `op4-neg-paged-page-bound` | OP-4 | REF-4 | #485 |
| `op4-neg-paged-page-place-element-bound` | OP-4 | REF-4 | #485 |
| `op4-neg-paged-page-place-offset-written` | OP-4 | REF-4 | #485 |
| `op4-neg-paged-page-place-stale-length` | OP-4 | REF-4 | #485 |
| `op4-neg-paged-page-value` | OP-4 | REF-4 | #485 |
| `op4-neg-segment-count-is-not-element-length` | OP-4 | REF-4 | #485 |
| `op4-neg-segment-place-by-value` | OP-4 | REF-4 | #485 |
| `op4-neg-segment-place-element-bound` | OP-4 | REF-4 | #485 |
| `op4-neg-segment-place-measure-bound` | OP-4 | REF-4 | #485 |
| `op4-neg-segment-place-write` | OP-4 | REF-4 | #485 |
| `op4-neg-segments-index-past-count` | OP-4 | REF-4 | #485 |
| `op4-pos-nested-run-places` | OP-4 | REF-4 | #485 |
| `op4-pos-paged-page-place` | OP-4 | REF-4 | #485 |
| `op4-pos-segment-place-measure-and-element` | OP-4 | REF-4 | #485 |
| `set1-neg-array-view-domain-2` | SET-1 | REF-4 | #485 |
| `set1-neg-dead-linear-root-field` | SET-1 | OWN-1 | #485 |
| `set1-neg-row-index-write-after-conditional-index-parameter-write` | SET-1 | EFF-2 | #485 |
| `set1-neg-row-index-write-after-index-parameter-write` | SET-1 | EFF-2 | #485 |
| `set1-neg-row-index-write-after-index-parameter-write-in-loop` | SET-1 | EFF-2 | #485 |
| `set1-neg-row-index-written-by-the-rhs` | SET-1 | EFF-2 | #485 |
| `set1-pos-dead-linear-if-join-continue` | SET-1 | OWN-1 | #485 |
| `set2-pos-a-run-element-is-a-replace-target` | OP-11 | OWN-1 | #485 |
| `set2-pos-replacement-root-live` | OP-11 | OWN-1 | #485 |
| `share-neg-indexed-handle-place-range-reference-unbounded` | OP-4 | REF-4 | #485 |
| `view1-neg-an-element-write-through-a-shared-view` | SET-1 | REF-4 | #485 |
| `accept-par3-staged-iteration-own-scratch` | PAR-1 | EFF-2 | #487 |
| `decision-cell-pos-cell-free-generic-guard` | SHARE-2 | EFF-2 | #487 |
| `par1-pos-a-view-argument-is-a-footprint-on-its-origin` | PAR-1 | REF-4 | #487 |
| `par2-neg-indexed-range-formation` | PAR-2 | REF-4 | #487 |
| `par2-pos-paged-page-subscript` | PAR-2 | REF-4 | #487 |
| `par2-pos-paged-run-partitions` | PAR-2 | REF-4 | #487 |
| `par2-pos-range-origin-measure-read` | PAR-2 | REF-4 | #487 |
| `par2-pos-runtime-stride-range-helper` | PAR-2 | REF-4 | #487 |
| `share-neg-map-key-read-outside-row` | SHARE-2 | EFF-2 | #487 |
| `share-pos-indexed-handle-place-range-reference` | SHARE-2 | REF-4 | #487 |
| `share-pos-indexed-handle-places-range-reference-proved-apart` | SHARE-2 | REF-4 | #487 |
| `share-pos-key-set-bytes-read` | SHARE-1 | EFF-2 | #487 |
| `share-pos-map-callee-key-and-set` | SHARE-2 | EFF-2 | #487 |
| `share-pos-map-entries-through-a-set-reference` | SHARE-2 | EFF-2 | #487 |
| `share-pos-map-whole-target-passed-to-callee` | SHARE-2 | EFF-2 | #487 |
| `share1-neg-frozen-move-inner` | SHARE-1 | OWN-1 | #487 |
| `share1-neg-frozen-range-wrong-value` | SHARE-1 | EFF-2 | #487 |
| `share1-neg-frozen-writing-row` | SHARE-1 | EFF-2 | #487 |
| `share1-pos-frozen-context-workers` | SHARE-1 | EFF-2 | #487 |
| `share1-pos-frozen-facts-survive-reads` | SHARE-1 | EFF-2 | #487 |
| `share1-pos-frozen-range-read` | SHARE-1 | EFF-2 | #487 |
| `share1-pos-frozen-read-in-atomic` | SHARE-1 | EFF-2 | #487 |
| `shared-read-neg-map-helper-write` | SHARE-1 | EFF-2 | #487 |
| `wait3-neg-discarded-result-without-drop` | WAIT-3 | OWN-1 | #487 |
| `wait3-pos-discarded-droppable-result` | WAIT-3 | OWN-1 | #487 |
| `accept-syseff-conditional-release-union` | PRE-2 | EFF-2 | #488 |
| `accept-sysrelease-return-unit-declared` | PRE-2 | EFF-2 | #488 |
| `decision-cell-neg-guard-function-kind` | PRE-1 | EFF-2 | #488 |
| `decision-cell-neg-guard-interface-group` | PRE-1 | EFF-2 | #488 |
| `decision-cell-neg-guard-nested-helper` | PRE-1 | EFF-2 | #488 |
| `decision-cell-run-atomic` | PRE-1 | EFF-2 | #488 |
| `decision-cell-run-context-alias` | PRE-1 | OWN-1 | #488 |
| `ent5-neg-integer-exclusion-call-write` | GRAM-12 | EFF-2 | #488 |
| `gram3-pos-modes` | GRAM-3 | REF-4 | #488 |
| `gram9-neg-slice-upper-call` | GRAM-9 | REF-4 | #488 |
| `io-description-neg-missing-write` | PRE-2 | EFF-2 | #488 |
| `memory-neg-heap-read-effect` | PRE-2 | EFF-2 | #488 |
| `memory-neg-resident-read-effect` | PRE-2 | EFF-2 | #488 |
| `memory-pos-declarations` | PRE-2 | EFF-2 | #488 |
| `pre1-pos-affine-opaque-empty-drop` | PRE-2 | EFF-2 | #488 |
| `pre1-pos-linear-opaque-ordinary-transfer` | PRE-2 | OWN-1, EFF-2 | #488 |
| `pre1-pos-release-box` | PRE-1 | OWN-1 | #488 |
| `pre1-pos-release-copy` | PRE-1 | OWN-1 | #488 |
| `pre1-pos-release-generic-drop-forwarding` | PRE-1 | OWN-1 | #488 |
| `pre2-neg-local-offset-pure` | PRE-2 | EFF-2 | #488 |
| `pre2-neg-raise-open-files-limit-reads-only` | PRE-2 | EFF-2 | #488 |
| `pre2-pos-local-offset-reads-wall-clock` | PRE-2 | EFF-2 | #488 |
| `pre2-pos-open-files-limit-reads-factory` | PRE-2 | EFF-2 | #488 |
| `reject-syseff-conditional-release-narrow` | PRE-2 | EFF-2 | #488 |
| `run-sysout-redirect-same-sink-order` | PRE-2 | EFF-2 | #488 |
| `share-neg-key-set-bytes-pure` | PRE-1 | EFF-2 | #488 |
| `share-neg-map-release-reserve-read-meter` | PRE-2 | EFF-2 | #488 |
| `share-pos-map-release-reserve-read-handle` | PRE-2 | EFF-2 | #488 |
| `snapshot-neg-job-reaped-twice` | SNAP-3 | OWN-1 | #488 |
| `snapshot-pos-job-lifecycle` | SNAP-3 | OWN-1 | #488 |
| `syscreate-neg-root-read-row` | PRE-2 | EFF-2 | #488 |
| `x-buffer-borrowed-columns-run` | GRAM-4 | EFF-2, REF-4 | #488 |
| `x-option-byte-scanner-run` | PRE-1 | EFF-2, REF-4 | #488 |
| `x-requires-output-capacity-run` | GRAM-4 | EFF-2, REF-4 | #488 |
| `x-result-buffer-transform-run` | PRE-1 | OWN-1 | #488 |
| `x-struct-of-buffers-checksum-run` | GRAM-4 | OWN-1 | #488 |

## Gaps noted while writing the entries

- REF-4's Rejection line names only a base whose row gives no range kind, while the rule's first sentence forms a
  range reference only under the obligation `lo <= hi` and `hi <= x.len`. The six cases that fail that obligation
  keep REF-4 as their target, as the rule that owns the obligation in the construct table; the rule's text does not
  yet say that its Rejection line also covers the unproved obligation or give its payload.
- OWN-1's sentence on where it forms no candidate lists three situations; the case of a copy place read through
  a reference is the opposite situation, where both OWN-1 and OWN-16 are established, and only DIAG-4's
  precedence selects OWN-1. A reader of OWN-16 alone would take it for OWN-16's case.
