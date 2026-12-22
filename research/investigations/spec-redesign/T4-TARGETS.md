# T4: the targets of the TYPE, STOR, PROV, WIN, LIV and CONST cases that the draft front end cannot reach yet, the audit of the type property table, and the hand-offs

Item 484 (T4). This record serves the checker blocks named in the tables below (C5 relation language, C7 invariants,
C8 redundancy, C10 concurrency, C11 property table, C12 diagnostics) and the T items that exchange cases with this one.
It states what each line rests on; it is not an implemented capability and states no rule. It is deleted with
`spec/next/` at the switch (item 480, C13), like `T3-TARGETS.md`.

Line numbers and rule ids are those of `spec/next/kernel-spec.md` (draft, written `D`) and `spec/kernel-spec.md`
(active, written `A`) at the commit this record is committed with. A verdict that rests on the draft rules of a block
that has not merged is *inferred*: the reading is of the rules, not a run. The ledger test
(`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`) reached the other verdicts, and
each "reaches today" cell below is what that test printed for the line.

## 1. Which cases are T4's

A case belongs to the T item of the family of the first rule its manifest line cites (the owner's answer to
`case-ownership`). The command that counts them:

```sh
grep -v '^#' tests/conformance/manifest.jsonl | jq -r 'select(.id) | ((.rules // [])[0] // "-") | split("-")[0]' | sort | uniq -c
```

gives TYPE 310, CONST 58, PROV 55, STOR 26, WIN 21 and LIV 2: 472 cases (reject 264, run 131, accept 77). 826 cases
cite at least one of the six families' rules; the 354 whose first rule is another family's are the other items', and the
123 of them that cite a rule id owned here with several destinations are listed in section 9.

The cases the item owed an entry are those that cite a rule id with several destinations
(`python3 -I .github/check-spec-next.py`, "manifest cases still owe a ledger entry"):

| | Before the item | After |
| --- | --- | --- |
| T4 cases that cite an id with several destinations (TYPE-11 99, PROV-6 63, FN-9 40, OWN-1 36, FN-8 31, WIN-3 26, STOR-3 19, REF-4 17, STOR-8 17, EFF-2 13, PRE-2 13, SHARE-1 13, OP-1 11, FN-1 10, DIAG-1 10, GRAM-10 8, CALL-4 8, GRAM-2 7, DIAG-2 6, INV-1 6, MOD-9 6, GIVE-1 5, MOD-6 5, STOR-5 3, WAIT-2 2, RANGE-1 1; a case may cite several) | 278 owed | 267 have an entry in `t4.jsonl`, 11 have a ready line (section 4) |
| the other 194 of the 472 map by id alone | no entry owed | 2 have an entry, because their verdict changes (`type9-neg-map-field`, `type9-neg-map-box-content`) |

## 2. What the ledger holds

`tests/conformance/next/ledger/t4.jsonl` had 275 entries when this item wrote it (four of them, which #796's new
checker does not reach yet, are in `NEW-CHECKER-PENDING.md` until a later work brings them back): 269 manifest cases of the six families and six cases new to
the redesigned language (`type11-neg-atomic-rebound-binder` and `type11-neg-range-atomic-rebound-binder`, item 487's
hand-off; `stor3-pos-release-cell-parts`; `type9-neg-ring-field`; `type9-neg-runtime-array-field`; and item 490's
`x-base64-rfc-vectors-exact-product-run`, which replaces `x-base64-rfc-vectors-run`). The ledger test judged each entry under the draft's rules and found it at its
target. No entry belongs to another family: the `t4.jsonl` entries' first rules are all in the six.

| Class | Entries | What they are |
| --- | --- | --- |
| `renumbered` | 243 | the case keeps its verdict; `rules` names the new ids it exercises, and a reject names the new rule that owns the failing condition (PROV-7, WIN-4, FN-2, OWN-16, REL-5, REL-6, PROG-5, MOD-17, SHARE-2 and the like) |
| `tightened` | 24 | the atomic-alias cases of item 487's hand-off: the statement names a second target, which SHARE-2 refuses (11 accepted cases become rejected; 12 rejected ones keep their verdict at another rule); and `x-base64-rfc-vectors-run`, removed by item 490: its contract definition writes the infix row `*wrap`, which no relation derives [REL-1, REL-2] |
| `property-cell` | 2 | `type9-neg-map-field` (reject TYPE-9 becomes accept) and `type9-neg-map-box-content` (reject TYPE-9 becomes reject EFF-2): the map's Placement cell (section 7) |
| `new-case` | 6 | the six new cases above |

Twelve entries change a case's verdict kind: the eleven `type11-pos-range-atomic-alias-*` cases (accept to reject
SHARE-2) and `type9-neg-map-field`. The rejected cases whose cited rule changes, as (active rule to rule the entry
names), are: PROV-6 to FN-2 10 (a bound refuses an instantiation), PROV-6 to PROV-7 4, WIN-3 to WIN-4 1, OWN-1 to
OWN-16 2, STOR-8 to PROG-5 6 and to MOD-17 4, TYPE-11 to REL-6 10, to SHARE-2 7 and to REL-5 4, FN-8 to REL-6 8 and to
REL-5 1, FN-9 to REL-6 10, RANGE-3 to SHARE-2 5 and TYPE-9 to EFF-2 1. The `why` of each entry begins with its
conclusion section 6 category, and the new cases' with their section 5 example.

## 3. The classes of conclusion section 6, over the ledger and the ready lines

The `class` of an entry is the checker's set (`spec/next/README.md`); the section 6 category is the first words of its
`why`. The conclusion's section 6 lists, for programs that change: rejected becomes accepted (a value moved without
losing its facts, a contract shape that could not be written, an obligation with `or`, a cell the table did not fill,
a derivation stronger than the fast steps); accepted becomes rejected in four kinds, none of them a safety reason;
the rejected rule id changes; and the conformance cases that pinned a lost fact are re-judged one by one.

| Section 6 category (the `why`'s opening) | Class | Ledger | Ready lines |
| --- | --- | --- | --- |
| the rejected rule id changes (rule ids change, a rule's duplicate refusal has one owner) | `renumbered` | 243 | 6 |
| accepted programs change: a cell of the type property table | `property-cell` | 2 | 3 |
| rejected programs become accepted: a contract or relation shape that could not be written | `relation-shape-widened` | 0 | 3 |
| rejected programs become accepted: the one derivation proves what the fast steps did not | `derivation-stronger` | 0 | 1 |
| outside the four accept-to-reject kinds: one shared object for each atomic statement (chapter 12) | `tightened` | 23 | 0 |
| outside the four accept-to-reject kinds: a relation writes no infix operation row (chapter 10) | `tightened` | 1 | 0 |
| new cases of the section 5 examples | `new-case` | 5 | 3 |
| new case replacing a removed one: a relation writes no infix operation row (chapter 10) | `new-case` | 1 | 0 |

No case of this family is `transfer-keeps-facts`, `now-redundant`, `over-ceiling`, `capability-retired` or
`run-behavior`; the four accept-to-reject kinds of section 6 (redundant-rule fallout, the ceiling N, a fact left out of
the eight, snapshot and `held`) do not occur here.

## 4. The lines the draft front end does not reach

Seventeen lines are in `T4-READY-LINES.jsonl`, the same form as a ledger entry, each one a case whose target the ledger
test does not hold today. Sixteen of them were placed by running them: one file held the eighteen lines the item first wrote and the
release-cell case, and the ledger test printed the verdict the draft front end reached for each (run 47944561169);
three held (`const2-neg-enum-const-with-a-window-payload`, `type9-neg-map-box-content`, `type9-neg-map-field`) and the
release-cell case held once its source was respelled. `type9-neg-map-box-content` and `type9-neg-map-field` moved to
`t4.jsonl`. The window-payload case held only because the draft refuses every enum const, so it went back to the ready
lines (a test review point); the other fifteen lines stand here. Each
line moves into `t4.jsonl` when the block named beside it merges and the ledger test holds it; the block that moves it
runs the ledger test first, and a line that still misses is a defect of the block or of the line, never a reason to
change a verdict.

| Line | Target | The draft reaches today | Moved by |
| --- | --- | --- | --- |
| `const2-neg-enum-not-const-eligible` | accept | reject CONST-2 at the type `Mode` | C11 property table (#478): CONST-2 reads the Placement cell of the type and its owned parts [CONST-2, TYPE-12]; today the check reads a closed list that has no enum |
| `const2-pos-enum-const-with-payload` | run 7 | reject CONST-2 at the type | C11 |
| `const2-pos-prelude-enum-consts` | run 9 | reject CONST-2 at `Bool` | C11 |
| `const2-neg-enum-const-with-a-window-payload` | reject CONST-2 | reject CONST-2 at the type, whatever the payload: the draft refuses every enum const | C11 (the payload's Placement cell is then the only refusal) |
| `inv1-neg-expired-operation-proof-name` | reject PRF-2 | reject INV-1 at the name in `use 3 times cvt;`; INV-1's destinations do not include PRF-2 | C8 redundancy and certificate steps (the PRF-2 lookup), with T3's `inv1-neg-loop-range-invariant-name-after-loop` |
| `ref4-pos-a-range-of-a-segment-under-its-length` | accept | reject REF-4, the active verdict: the subscript of the function's own requirement is a record the new checker does not answer | #1669 |
| `share-pos-map-handle-in-an-entry` | run 18 | reject OP-1: the draft's prelude has no `shared_map_new` | C10 concurrency; the source is respelled with `map_new` and `shared_new` as PR 523's code does |
| `shared-read-run-map-selections` | run 0 | reject OP-1, as above | C10 |
| `type11-neg-enum-payload-struct-field` | accept | reject FN-8 | C7 invariants: INV-2 lifts a part's invariants through a payload, with C5 |
| `type11-neg-generic-struct` | accept | reject TYPE-11 | C5 relation language (REL-5 refuses an opaque declaring type only) |
| `type11-neg-not-a-comparison` | accept | reject TYPE-11 | C5 (REL-1's `defined` atom) |
| `type11-neg-two-datums-on-a-side` | accept | reject TYPE-11 | C5 (REL-2's affine expression) |
| `type11-neg-range-writer-exit` | reject REL-6 | reject RANGE-3; RANGE-3's only destination is DER-1 | C7 invariants (REL-6 at the exit of a range type invariant), with C3 |
| `type7-neg-atomic-entries-implicit-header-measure` | reject TYPE-7 | reject OP-1 (`shared_map_new`) | C10 |
| `type9-neg-map-entry-value` | accept | reject OP-1 (`shared_map_new`) | C10 |
| `type9-neg-map-type-argument-in-a-result` | reject EFF-2 | reject OP-1 (`shared_map_new`) | C10 |
| `win3-neg-arm-rest-covers-linear-payload` | reject PROV-7 | reject WIN-3 at the arm; WIN-3's destinations are WIN-3, WIN-4, STOR-3 and PROV-6 | C11 (the arm reads the drop cell of the covered part) and C12 diagnostics (the citation PROV-7 and its payload) |

The five `shared_map_new` lines keep their case ids, and their sources are respelled when C10 moves them: PR 523
modified 103 case sources in place (`ONE-OBJECT.md`), and C10 brings its respelled sources of the cases that call
`shared_map_new`; a line whose source C10 does not respell moves with its own respelling. Two more of item 487's list for this family
(`share-neg-map-key-computed-in-block`, `type7-neg-atomic-entries-implicit-index`) cite no id with several destinations and keep their manifest verdict
in the redesigned language (inferred); they have no line, and judge OP-1 today for the same missing prelude function. A third,
`type9-pos-map-type-argument-behind-a-handle`, is a removed entry of `t4.jsonl`, replaced by its form with `map_new`,
`type9-pos-map-type-argument-behind-a-handle-one-object`.

`const2-neg-enum-const-with-a-window-payload` initialises its const with the payload-free variant `Held::Empty()`, so
the payload field `Slots<u64, 2>` is the only thing that can refuse it once the enum row admits a const. Today the draft
refuses every enum const, whatever its payload, so the case would hold for the wrong reason; its line waits for C11 with
the three accepted enum cases.

`inv1-neg-expired-operation-proof-name` is the one case where this record and `T3-TARGETS.md` (section 9) disagree.
T3 reads the case as writing a retired step spelling, so that T4 removes it with
`inv1-neg-loop-range-invariant-name-after-loop` as its replacement. The draft front end parses the case and rejects
it at INV-1 at the name `cvt` of its `use 3 times cvt;` step, so the case still asks its question (an expired header name
cannot be cited) and stays, retargeted to PRF-2, which owns that lookup [PRF-2]; the new case of T3 asks the same
question of a range invariant. If C8 finds `use 3 times cvt;` no longer parses, the line becomes a removed entry with
that replacement, class `tightened`.

## 5. #259 item 8: the partial consume has one owner

The residual refusal (a part left behind that lacks drop) is PROV-7's alone [PROV-7, WIN-3]; the owner's question
`partial-consume-owner` took option 1. The cases that pin it, with the rule each cites today and in the ledger:

| Case | Manifest rule | Target | Where |
| --- | --- | --- | --- |
| `prov6-neg-linear-value-partially-consumed` | PROV-6 | reject PROV-7 | `t4.jsonl` |
| `prov6-neg-a-partial-consume-cannot-abandon-a-symbolically-linear-member` | PROV-6 | reject PROV-7 | `t4.jsonl` |
| `prov6-neg-a-partial-consume-cannot-abandon-storage-without-its-provider` | PROV-6 | reject PROV-7 | `t4.jsonl` |
| `systcp-connection-moved-half-kills-binding` | PROV-6 | reject PROV-7 | `t4.jsonl` |
| `win3-neg-arm-rest-covers-linear-payload` | WIN-3 | reject PROV-7 | ready line (section 4) |
| `win3-neg-overwrite-linear-place` | WIN-3 | reject WIN-4 | `t4.jsonl`: the assignment over a live linear place is WIN-4's own [WIN-4] |

No entry or line of this family, and none of another family's entries, targets PROV-6 or WIN-3 for a partial consume:
the other `PROV-6` targets in the ledger are whole-value routes (a linear value left unconsumed, a copy bound that
refuses an affine argument, which is FN-2's), and the `WIN-3` targets are an element move-out. The section of
`S4-HANDOFFS.md` that named these cases is deleted, and the note of `spec/next/rules/07.tsv` for WIN-3 points here and to
the `t4.jsonl` targets.

## 6. Coverage of the rules this family owns

Each row lists the cases that give the rule its accept side and its reject side in the redesigned language, and
whether a case was written for a gap. A new case states the gap it fills and costs one front-end compile of the
draft; none costs a native build, because the ledger test compiles to the front end only.

| Rule or cell | Accept side | Reject side | New case and its gap |
| --- | --- | --- | --- |
| PROV-7 | `prov6-pos-drop-bounded-partial-box-consume`, `win3-pos-destructuring-consume`, `prov6-pos-commit-reinitialises-the-consumed-sub-place` | the five PROV-7 targets of section 5 | none: the retargeted cases cover a consumed field, a final `..` of an arm and a destructuring |
| WIN-4 | `win3-pos-overwrite-releases-affine`, `win3-pos-affine-set-target-releases-old-value` | `win3-neg-overwrite-linear-place` | none |
| CONST-2, enum items [CONST-2, TYPE-12] | `const2-neg-enum-not-const-eligible` (now accept), `const2-pos-enum-const-with-payload`, `const2-pos-prelude-enum-consts` | `const2-neg-enum-const-with-a-window-payload` (an owned part whose cell excludes a const item) | the enum cases: no manifest case accepted an enum const, and the three cover a source enum without payload, with a payload, and the prelude's `Bool` and `Option<u8>`; the reject case: the enum row admits a const, so a non-const-eligible payload must still be refused |
| CONST-2, other types | `const2-pos-struct-const`, `const2-pos-item`, `const2-pos-generic-struct-const` | `const2-neg-noneligible`, `const2-neg-a-cell-is-not-const-eligible`, `const2-neg-generic-struct-window`, `const2-neg-fielded-opaque-zero-array` | none |
| STOR-3, the Release cell | `stor1-pos-paged-empty-header`, `op14-pos-paged-linear-empty`, `fn10-pos-key-set-release`, and the new case | the reject side is FN-10's, a reference live across a self-transfer that must release: `fn10-neg-key-set-release`, `fn10-neg-shared-release`, `fn10-neg-pending-release` (STOR-3 itself has no rejection) | `stor3-pos-release-cell-parts`: no case released a `ConcurrentHashMap` or a `KeySet` that is a field of a struct by the derived walk, nor all three of its `storage`, `parts, then storage` and `parts, then pages` cells in one release; it runs the walk and reads the heap meter (exit 0 is inferred, not run). No FN-10 case holds a `ConcurrentHashMap` or a `Paged` part: handed to T3 (section 8) |
| TYPE-9, the Placement cell `cell content` | `type9-pos-constant-and-runtime-capacity-placement`, `type9-pos-box-content-read-write-unbox` | `prov1-neg-a-provider-in-a-stored-position` (`Slots<T>` field), `type9-neg-segments-parameter`, `type9-neg-paged-field`, `stor5-neg-zero-extent-array-cannot-hide-provider`, and the exchange place of each shape (`type9-neg-runtime-slots-content-swap`, `-array-`, `-ring-`, `-segments-`, `-paged-`) | `type9-neg-ring-field` and `type9-neg-runtime-array-field`: the `Ring<T>` and `Array<T>` rows each have their own cell, and no case wrote either as a field |
| TYPE-9, the map's cell `any but const item` | `type9-neg-map-field`, `type9-neg-map-entry-value` | `type9-neg-map-box-content` and `type9-neg-map-type-argument-in-a-result` (EFF-2, the next fault once the placement stands), and the const side: a map has no `cvalue`, so CONST-2 refuses it as it does `const2-neg-fielded-opaque-zero-array` | none; the cell is the owner's question `map-placement-cell` (section 7) |
| PROV-6, whole-value routes | `prov6-pos-linear-value-moved-out-whole`, `prov6-pos-discard-copy-affine-results` | `prov6-neg-linear-value-not-consumed`, `prov6-neg-discard-linear-result` | none |

The bare `Slots<T>` and `Ring<T>` of conclusion section 5, chapter 7 (the `free_empty` row) are judged by OP-14 in the
operation table, which is T5's: section 8.

## 7. The type property table against the active rules

TYPE-12's table has 30 data rows and Appendix B's table one, for the fieldless host structs: 31 rows in all.
For each column the table's cells were compared with the active rule that decides the same question, over the six
families' cases and over every case of another family that reads the cell. A cell is *same* when both texts give every
type the same acceptance verdict, *relaxed* when the draft accepts a type, place or program the active text rejects, and
*tightened* when it rejects what the active text accepts. Cells marked ‡ were read in both texts by the author; the
others were read by a helper from the quoted lines and are not re-read.

| Column | Rows | Active rule that decides it | Verdict |
| --- | --- | --- | --- |
| Parts | struct, enum, opaque, the shapes, `Box` | PROV-6 (A816) | same |
| Parts | `Shared`, `SharedRead`, `Frozen` | PROV-6 (A816) | same, the state's drop being the `as state` cell of the Drop column |
| Parts | `ConcurrentHashMap<V>` `entries owned` | TYPE-9 (A616) confined a map to a shared state | follows the Placement cell below |
| Parts | `Entries<V>` `entries reached` | SHARE-2 (A2488) walked "map entry" parts | relaxed for a guard that reaches a self-changing handle in the entries; T7 re-judged the case (`share-neg-guard-reads-clock-in-key-set-entries-one-object`, reject SHARE-2) |
| Copy, Drop | every row | OWN-1 (A703), PROV-6 (A813 to A817), TYPE-2 (A453), the prelude's `nocopy` and `nodrop` modifiers | same ‡. Same only because every prelude shape, `Shared`, `SharedRead`, `Frozen`, `ConcurrentHashMap`, `KeySet`, `Entries`, `DecisionCell` and every host handle carries `nocopy` or `nodrop`: `by parts` would make a part-less one copy otherwise. The draft's prelude declarations (`spec/next/kernel-appendix.md` lines 14 to 65) are byte-identical to the active ones (A2514 to A2565) |
| `==` | every row | OP-16 (A1326) | same ‡: the equality types are the integers, `unit`, enums, structs and `Array<T, N>` by parts; no other shape, handle or float is one |
| Placement | primitives, `unit`, struct, `Array<T, N>` `any`; the shapes and handles `any but const item`; the runtime-capacity forms, `Segments`, `Paged` `cell content` | CONST-2 (A690), TYPE-9 (A611 to A618), PRE-1 | same ‡ |
| Placement | enum `any` | CONST-2 (A690): "`enum`, `Box`, `Slots`, and `Ring` are not const-eligible" | **relaxed ‡**: a const may have an enum type. Decided: the owner's question `enum-const-items`, option 1 (item 459). The cases are in sections 4 and 6 |
| Placement | `ConcurrentHashMap<V>` `any but const item` | TYPE-9 (A616): the home of a map is the state of a shared object and the exchange of a `swap` | **relaxed ‡**: a map is an ordinary affine value, which may be a field, a `Box` content, an entry value or a type argument. It is the one-object design (`ONE-OBJECT.md`; the draft's prelude makes the map with `map_new`). It flips four cases of this family: `type9-neg-map-field`, `type9-neg-map-box-content`, `type9-neg-map-entry-value`, `type9-neg-map-type-argument-in-a-result`. Asked as `map-placement-cell` |
| Storage, Release does work | every row | STOR-1 (A864), STOR-8 (A904), PROV-6's list of non-empty types (A840), STOR-3 (A909 to A929) | same. The active list (A840) names `KeySet` and `ConcurrentHashMap<V>`, the two types that the conclusion's example says v0.151's list missed, and the table has a row for each |
| Changes by itself | every row | PRE-2 (A2803 to A2810): the self-changing handles are `Clock`, `WallClock`, `MemoryMeter`, `HandleFactory` | same |
| Shared access | `Shared`, `SharedRead`, `Frozen`, host handles | SHARE-1 (A2441) | same |
| Shared access | `DecisionCell` `one-word cell` | SHARE-2 (A2487): every call in the guard has a decision-cell-free boundary | **relaxed ‡**: D2109 says "The guard and the block may read one-word cells". The ledger entries of T8 for `decision-cell-neg-guard-*` keep reject SHARE-2 and the ledger test holds them, so the draft's text and the draft front end disagree. Not this family's cases; reported as an observation |
| Subscript, offset and measure kinds | every row | OP-4 (A1118 to A1124), WIN-1 (A875) | same |
| Subscript | `injective` rows | OWN-7 (A776): two places that agree at a position overlap however their later steps read | **relaxed ‡**: D1211 and D1216 make `rows^[a][k]` and `rows^[b][l]` disjoint when `k < l` is proved. T6 recorded the case (`own7-pos-inner-pair-below-unrelated-outer-indices`, new-case accept) |
| Subscript | `Entries<V>` `entry offset`, `ConcurrentHashMap<V>` `key` | OWN-7 (A770): two index steps whose offsets are proved distinct are disjoint | **tightened ‡ (a likely defect of the table)**: neither cell holds `injective`, and D1211 lets two index steps be disjoint only "on bases whose subscript is injective", so `e[i]` and `e[j]` of one key set would overlap, though distinct offsets name distinct keys. `share-pos-entries-run-call-separation` (SHARE first rule, T7's; manifest accept) would be rejected by the letter of the draft; it has no entry. Reported as an observation |
| Measures | every row but the Ring's `head` | MSR-1 (A3773 to A3801) | same |
| Measures | `Ring<T, N>`, `Ring<T>` `head bounded` | MSR-2 (A3839): `Z <= P.head` and `P.head <= P.cap` are standing facts | **tightened ‡ (undecided)**: the draft names no standing `head <= cap` (its STATE-1 gives a length at most the capacity); the draft appendix keeps `ensures window^.head <= window^.cap` on the prelude operations (lines 211 and 218), so a fact reaches a program through a call. A function that reads the `head` of a `Ring` parameter and needs `head <= cap` loses it. No manifest case pins it. Reported as an observation |
| Layout ceiling | every row but the map | OP-9 (A1235 to A1241) | same |
| Layout ceiling | `ConcurrentHashMap<V>` `(8, 8)` | A1235: every other fieldless opaque struct is (32, 16) | tightened for target qualification only: a map header larger than a word fails it. No source program shows it (the active text refused a map outside a shared state); the one-object record states the change |
| Reference origin | every row | REF-4 (A753 to A762) | same |

Cells and rules the audit could not settle, read from the draft's silence rather than a verdict: a run selector
(`s[i]`, `p.pages[k]`) has no row, and `&s.all` over a `Segments` is admitted by the draft's REF-4 while the Segments
row's Reference origin is `none`; the cell meanings of `entry offset` and `key` still cite SHARE-2 for key-set targets
that the draft SHARE-2 no longer has. These are chapter 6's and chapter 12's to settle, and no case of this family is
affected.

## 8. The examples of conclusion section 5, and who judges them

| Example (section 5) | Judged by | Cases | Handed to |
| --- | --- | --- | --- |
| chapter 6: `Paged` is one row, and whether a release does work is one cell of it (v0.151's list lacked `KeySet` and `ConcurrentHashMap`, and a reference dangled after a tail call) | STOR-3 (T4) and FN-10 (T3) | the accept side `stor3-pos-release-cell-parts` (section 6). After a tail call a reference must not dangle over a part whose release does work; the FN-10 cases hold a key set, a box and a shared handle, and none holds a `ConcurrentHashMap` or a `Paged` | T3: add the two FN-10 pairs; this family writes no FN-10 case |
| chapter 6: the owned parts are defined once (the three walks that listed different members: map entries, shared and frozen contents) | OWN-15 (T6), SHARE-1 and SHARE-3 (T7) | none here; the draft's OWN-15 defines owned parts and the Parts cell says which steps they are | T6 and T7, whose cases read it |
| chapter 7: `free_empty` takes "a window whose length is proved zero", not the bare `Slots<T>` and `Ring<T>` that TYPE-9 refuses | OP-14 (T5) | `op14-neg-free-empty-nonempty-window`, `op14-pos-paged-linear-empty`; D1153 still lists bare `Slots<T>` and `Ring<T>` forms that no source can write | T5, and the table row is reported as an observation for chapter 8 |
| chapter 7: one rule owns the refusal of a consume that leaves a linear part | PROV-7 (T4) | section 5 | done here |
| chapter 6: a type argument's placement is judged at each place (the cell `by argument`) | TYPE-9 (T4) | `type9-pos-map-type-argument-behind-a-handle` (removed, replaced by its `-one-object` form), `type9-neg-map-type-argument-in-a-result` (ready line) | C10 moves the second |
| chapter 12: `PAR-2` index accumulation conditions on the property "slot map injective" | PAR-2 (T7) | no case of this family | T7 |
| chapter 8: `swap` is one row of the construct table | OP-11 (T5) | `type9-pos-runtime-box-swap`, `type9-pos-generic-runtime-box-swap` and the `type9-neg-*-content-swap` cases keep their verdicts as renumbered entries | T5 judges the exchange |
| chapter 6: enum const as an arm label | GRAM-12 (T8) | no case here; `give1-pos-integer-value-match-run` stays T8's | T8 |

## 9. Cases of other families that cite this family's rule ids

These cases have a first cited rule outside TYPE, STOR, PROV, WIN, LIV and CONST, so the T item of that family writes
their entry, and this item writes none. Each cites at least one of the six rule ids that split among several
destinations and are owned here: PROV-6 (PROV-6, TYPE-12, OWN-13, STOR-3, PROV-7, FN-2, DIAG-2), STOR-3 (STOR-3,
TYPE-12), WIN-3 (WIN-3, WIN-4, STOR-3, PROV-6), STOR-8 (STOR-8, PROG-5, MOD-17), TYPE-11 (REL-5, REL-3, REL-6, CALL-6)
and STOR-5 (STOR-5 and its row of the Placement cell). There are 123: T1 14, T3 25, T5 13, T6 28, T7 19, T8 24 (none of
T2). 121 have an entry in their item's file or ready lines, shown below with the destinations of the cited ids that the
entry chose; `removed` is an entry that retires the case with the `snapshot` capability. Two have none and are owed:
`ent5-neg-grow-then-element-write-invariant` and `ent5-neg-header-frozen-nested-release` (T1). One entry,
`fn8-neg-requires-noncopy-cvt-local` (T3), chose none of the destinations: its source is a retired step spelling.

The criteria of this record apply to the rows: a rejection of a partial consume cites PROV-7 and not PROV-6 or WIN-3
(section 5); a copy-bound refusal at an instantiation cites FN-2; a refusal of a type at a place cites TYPE-9 with the
cell of its row.

| Case | Item | Cited, owned by T4 | Destinations the entry chose |
| --- | --- | --- | --- |
| `ent5-neg-grow-then-element-write-invariant` | T1 | TYPE-11 | no entry: owed |
| `ent5-neg-header-frozen-nested-release` | T1 | STOR-3 | no entry: owed |
| `ent5-pos-grow-paged-snowghost-invariant` | T1 | TYPE-11 | REL-3 |
| `ent5-pos-grow-slots-filled-invariant` | T1 | TYPE-11 | REL-3 |
| `ent5-pos-value-carrier-enum-delivery` | T1 | TYPE-11 | REL-3, REL-6 |
| `ent5-pos-value-carrier-invariant-delivery` | T1 | TYPE-11 | REL-3, REL-6 |
| `ent6-neg-field-image-weak-invariant` | T1 | TYPE-11 | REL-3 |
| `ent6-pos-field-image-by-value-type-invariant` | T1 | TYPE-11 | REL-3 |
| `ent6-pos-field-image-call-result` | T1 | TYPE-11 | REL-3 |
| `ent6-pos-field-image-front-shift` | T1 | TYPE-11 | REL-6, REL-3 |
| `ent6-pos-field-image-type-invariant` | T1 | TYPE-11 | REL-6, REL-3 |
| `msr3-neg-entry-bare-type-invariant` | T1 | TYPE-11 | REL-3 |
| `msr3-neg-entry-ordinary-type-invariant` | T1 | TYPE-11 | REL-3 |
| `msr3-neg-entry-range-type-invariant` | T1 | TYPE-11 | REL-3 |
| `accept-sysentry-command-all-inputs` | T3 | PROV-6 | PROV-6 |
| `cancel-drop-neg-tail-borrow` | T3 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `continue-pos-counted-update` | T3 | STOR-3 | STOR-3 |
| `eff2-neg-installed-owner-read-omitted` | T3 | PROV-6 | PROV-6 |
| `fn1-pos-exclusive-owner-exit-state` | T3 | PROV-6 | PROV-6 |
| `fn10-neg-key-set-release` | T3 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `fn10-neg-pending-release` | T3 | STOR-3 | STOR-3 |
| `fn10-neg-shared-release` | T3 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `fn10-pos-key-set-release` | T3 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `fn10-pos-loop-summary-release` | T3 | STOR-3 | STOR-3 |
| `fn10-pos-self-transfer` | T3 | STOR-3 | STOR-3 |
| `fn10-pos-zero-array-empty-release` | T3 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `fn2-pos-generic-store-confinement` | T3 | STOR-8 | STOR-8 |
| `fn2-pos-the-template-is-the-spelling-authority` | T3 | PROV-6 | FN-2, PROV-6 |
| `fn3-pos-bare-type-parameter-without-interface-marker` | T3 | PROV-6 | FN-2, PROV-6 |
| `fn4-neg-member-region-bound` | T3 | PROV-6 | PROV-6 |
| `fn7-pos-the-entry-receives-the-general-store` | T3 | STOR-8, PROV-6 | STOR-8, PROV-6 |
| `fn8-neg-requires-noncopy-cvt-local` | T3 | PROV-6 | none of them |
| `fn9-pos-recursive-written-clause` | T3 | TYPE-11 | REL-6, CALL-6, REL-3 |
| `form8-pos-a-run-element-region-is-determined-by-the-actual` | T3 | PROV-6 | FN-2, PROV-6 |
| `inv1-neg-linear-container-reinit-stale-length` | T3 | WIN-3, PROV-6 | WIN-3, PROV-6 |
| `inv1-pos-linear-container-reinit-length` | T3 | WIN-3, PROV-6 | WIN-3, PROV-6 |
| `reject-sysentry-input-type-mismatch` | T3 | PROV-6 | PROV-6 |
| `reject-sysentry-label-out-of-order` | T3 | PROV-6 | PROV-6 |
| `run-generic-owning-map-behavior` | T3 | PROV-6 | FN-2, PROV-6 |
| `blk2-pos-a-refused-take-leaves-the-store-unmoved` | T5 | STOR-8 | STOR-8 |
| `op10-pos-clear-every-shape` | T5 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `op13-pos-construction-functions` | T5 | STOR-8 | STOR-8 |
| `op14-neg-free-empty-nonempty-window` | T5 | PROV-6 | PROV-6 |
| `op14-pos-free-empty-empty-window` | T5 | PROV-6, WIN-3 | PROV-6, WIN-3 |
| `op14-pos-paged-linear-empty` | T5 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `par3-pos-a-per-iteration-run-from-the-store-is-iteration-own` | T5 | PROV-6 | PROV-6 |
| `prov6-neg-an-empty-run-release-needs-a-proof` | T5 | PROV-6 | PROV-6 |
| `run-exclusive-owning-map-put` | T5 | PROV-6 | PROV-6 |
| `set1-neg-dead-linear-root-field` | T5 | PROV-6 | PROV-6, TYPE-12 |
| `set1-pos-dead-linear-binding-reinitialized` | T5 | WIN-3, PROV-6 | WIN-3, PROV-6, TYPE-12 |
| `set1-pos-dead-linear-if-join-continue` | T5 | WIN-3, PROV-6 | WIN-3, PROV-6, TYPE-12 |
| `stor2-pos-box-new` | T5 | STOR-8 | STOR-8 |
| `eff5-neg-contract-range-invariant-alias` | T6 | TYPE-11 | REL-3 |
| `eff5-neg-contract-type-invariant-alias` | T6 | TYPE-11 | REL-3 |
| `eff5-neg-contract-zero-weight-range-invariant` | T6 | TYPE-11 | REL-3 |
| `eff5-pos-contract-range-invariant-separate` | T6 | TYPE-11 | REL-3 |
| `eff5-pos-contract-result-invariant` | T6 | TYPE-11 | REL-3 |
| `eff5-pos-contract-type-invariant-separate` | T6 | TYPE-11 | REL-3 |
| `own1-neg-affine-destructuring-reference-without-move` | T6 | PROV-6 | OWN-13 |
| `own1-neg-affine-destructuring-without-move` | T6 | PROV-6 | OWN-13 |
| `own1-neg-copy-destructuring-with-move` | T6 | PROV-6 | OWN-13 |
| `own1-neg-dead-linear-if-join-before-reinit` | T6 | WIN-3, PROV-6 | WIN-4, PROV-6 |
| `own1-neg-linear-destructuring-without-move` | T6 | PROV-6 | OWN-13 |
| `own1-neg-nodrop-tag-only-enum-duplicated` | T6 | PROV-6 | TYPE-12 |
| `own1-pos-a-copy-bounded-body-duplicates-its-value` | T6 | PROV-6 | FN-2 |
| `own1-pos-explicit-consumers` | T6 | PROV-6 | FN-2, OWN-13 |
| `own1-pos-generic-struct-copy-substitution` | T6 | PROV-6 | TYPE-12, FN-2 |
| `own1-pos-structural-copy-aggregates` | T6 | PROV-6 | TYPE-12 |
| `own11-pos-dead-linear-binding-reinitialized-in-loop` | T6 | WIN-3, PROV-6 | WIN-4, PROV-6 |
| `prov6-neg-dispose-through-a-shared-borrow` | T6 | WIN-3 | WIN-3 |
| `prov6-pos-dispose-writes-the-operands-storage-origin` | T6 | STOR-8, STOR-3 | STOR-8, STOR-3 |
| `ref2-neg-copy-field-reference-after-sibling-move` | T6 | WIN-3 | WIN-3 |
| `ref2-neg-owner-reference-after-field-move` | T6 | WIN-3 | WIN-3 |
| `ref2-neg-reference-after-sibling-move-releases-it` | T6 | WIN-3, STOR-3 | WIN-3, STOR-3 |
| `ref2-neg-reference-after-sibling-moved-into-call` | T6 | WIN-3, STOR-3 | WIN-3, STOR-3 |
| `ref2-pos-reference-formed-after-owner-reinitialized` | T6 | WIN-3 | WIN-3, WIN-4 |
| `ref2-pos-reference-used-before-sibling-move` | T6 | WIN-3 | WIN-3 |
| `x-child-reborrow-run` | T6 | STOR-3 | STOR-3 |
| `x-eff-allocating-fn-calls-only-pure` | T6 | STOR-8 | STOR-8 |
| `x-eff-pure-fn-calls-allocating-fn` | T6 | STOR-8 | STOR-8 |
| `share1-neg-frozen-destructure-inner` | T7 | PROV-6 | PROV-6 |
| `share1-neg-frozen-generic-function-part` | T7 | PROV-6 | FN-2, PROV-6 |
| `share1-neg-frozen-generic-struct-part` | T7 | PROV-6 | FN-2, PROV-6 |
| `share1-neg-frozen-range-type-invariant` | T7 | TYPE-11 | REL-3, REL-6 |
| `share1-neg-generic-state-instance-holds-its-own-handle` | T7 | PROV-6 | PROV-6 |
| `share1-neg-linear-state-holds-its-own-handle` | T7 | PROV-6 | PROV-6 |
| `share1-neg-symbolic-state-holds-its-own-handle` | T7 | PROV-6 | PROV-6, FN-2 |
| `share1-pos-droppable-generic-state-holds-its-own-handle` | T7 | PROV-6 | PROV-6, FN-2 |
| `share1-pos-frozen-context-workers` | T7 | STOR-3 | STOR-3 |
| `share1-pos-frozen-nested-release-heap` | T7 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `share1-pos-frozen-no-heap-handle` | T7 | STOR-8 | STOR-8 |
| `share1-pos-frozen-release-heap` | T7 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `share1-pos-frozen-share-then-traverse` | T7 | STOR-3 | STOR-3 |
| `share1-pos-linear-state-handle-passes-through-another-object` | T7 | PROV-6 | PROV-6 |
| `share1-pos-linear-state-last-close-takes-a-nodrop-ledger` | T7 | PROV-6 | PROV-6 |
| `share1-pos-linear-state-leader-appends-to-a-parked-file` | T7 | PROV-6 | PROV-6 |
| `share1-pos-linear-state-parks-a-write-file` | T7 | PROV-6 | PROV-6 |
| `share1-pos-linear-state-queue-hands-tickets-to-a-running-context` | T7 | PROV-6 | PROV-6 |
| `share1-pos-linear-state-queue-of-tcp-receive-halves` | T7 | PROV-6 | PROV-6 |
| `accept-syseff-conditional-release-union` | T8 | PROV-6 | PROV-6 |
| `accept-sysrelease-return-unit-declared` | T8 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `cancel-drop-run-exits` | T8 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `cancel-drop-run-shared-generation` | T8 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `cancel-pos-handle-lifetimes` | T8 | PROV-6 | PROV-6 |
| `decision-cell-neg-frozen-nested` | T8 | PROV-6 | PROV-6 |
| `decision-cell-run-context-alias` | T8 | STOR-3 | STOR-3 |
| `gram10-pos-arm-rest-releases-covered-payload` | T8 | WIN-3, STOR-3 | WIN-3, STOR-3 |
| `mod4-pos-alias-header-after-heap-declaration` | T8 | STOR-8 | STOR-8 |
| `pre1-neg-release-linear` | T8 | PROV-6 | PROV-6 |
| `pre1-pos-affine-opaque-empty-drop` | T8 | STOR-3 | STOR-3 |
| `pre1-pos-linear-opaque-ordinary-transfer` | T8 | PROV-6 | PROV-6 |
| `pre1-pos-release-box` | T8 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `pre1-pos-release-copy` | T8 | PROV-6 | PROV-6 |
| `pre1-pos-release-generic-drop-forwarding` | T8 | PROV-6, STOR-3 | FN-2, PROV-6, STOR-3 |
| `reject-syseff-conditional-release-narrow` | T8 | PROV-6 | PROV-6 |
| `reject-syseff-return-unit-pure` | T8 | PROV-6, STOR-3 | PROV-6, STOR-3 |
| `snapshot-neg-job-dropped` | T8 | PROV-6 | removed |
| `snapshot-neg-reserve-dropped` | T8 | PROV-6 | removed |
| `snapshot-pos-job-lifecycle` | T8 | PROV-6 | removed |
| `sys14-directory-release` | T8 | PROV-6 | PROV-6 |
| `x-buffer-mutable-checksum-run` | T8 | STOR-3 | STOR-3 |
| `x-result-buffer-transform-run` | T8 | STOR-3 | STOR-3 |
| `x-struct-of-buffers-checksum-run` | T8 | STOR-3 | STOR-3 |


## 10. What this record does not settle

- Whether any of the five lines that wait for C10 changes verdict when the source is respelled: they are written from the
  rules, and C10 runs them.
- `type9-neg-map-field`, `type9-neg-map-box-content`, `type9-neg-map-entry-value` and
  `type9-neg-map-type-argument-in-a-result` stand on the map's Placement cell, which is the owner's question
  `map-placement-cell`; if the answer keeps a map in a shared state's state, the first two return to reject TYPE-9, the
  last two lines are deleted, and chapter 6's table changes.
- The three observations of section 7 (`DecisionCell` in a guard, the `injective` omission of `entry offset` and
  `key`, the missing `head <= cap` fact) are chapter 6's and chapter 12's, and are reported with the return.
- The exit statuses of `stor3-pos-release-cell-parts`, `const2-pos-enum-const-with-payload` and
  `const2-pos-prelude-enum-consts` are inferred from the source; the native run happens at the switch.
