# T1: ENT, MSR, CALL and GIVE cases, their targets under the draft

Item 481 (T1) gave the cases whose first cited rule is in the ENT, MSR, CALL or GIVE family their target
verdicts under `spec/next/`: statements about values that no longer lose their facts when the value moves, the
cases that must stay rejections, the new cases of the join, subscript, exchange and returned-call examples of the
redesign's conclusion (section 5), and the witnesses the item collected. This record serves the checker blocks that
move its lines into the ledger (C3, the one derivation; C4, the state and the fact sources; C5, the relation
language; C8, the redundancy rule) and the T items that take the hand-offs of section 6. It states what each line
rests on; it is not an implemented capability and no specification rule is stated here. It is deleted with
`spec/next/` at the switch (item 480, C13), like `T5-TARGETS.md`.

Rule numbers are those of `spec/next/kernel-spec.md` at the commit this record is committed with; the line numbers
of `S4-HANDOFFS.md` and `T5-TARGETS.md` are not repeated.

## 1. What the family is and where each case went

The owner assigned each case to the family of its first cited rule (question `case-ownership`, option 1, of item
487, answered 2026-12-07). 488 cases of `tests/conformance/manifest.jsonl` cite an ENT, MSR, CALL or GIVE rule
first: 228 reject, 156 accept and 104 run cases; none cites a SNAP or HOLD rule. Each is in exactly one place:

| Place | Cases | What |
| --- | --- | --- |
| `tests/conformance/next/ledger/t1.jsonl`, class `renumbered` | 317 | the cases that cite an id with several destinations, or reject at an id the rule map merges into another, whose verdict is unchanged: 151 reject, 97 accept, 69 run |
| section 4, ready lines of existing cases | 35 | the cases whose target differs from the manifest's verdict or rule and which the draft compiler cannot reach: 33 reject, 2 accept |
| section 7, read and unchanged | 136 | the cases that cite only ids with one destination and keep their verdict, so the ledger holds no entry: 44 reject, 58 accept, 34 run |

317 + 35 + 136 = 488. `t1.jsonl` also holds 16 `new-case` entries whose verdict the draft compiler reaches, and
section 4 holds 15 new-case lines it does not reach (their sources are in `tests/conformance/next/cases/`).

### The section 6 kinds

| Conclusion section 6 kind | Class used here | Cases |
| --- | --- | --- |
| reject to accept: a value moved, copied, exchanged, passed or returned keeps its facts | `transfer-keeps-facts` | 16 existing cases (15 with a target of accept; `ent1-neg-generic-transitive-callee-postconditions` stays a rejection, at REL-6) and 6 new ones (class `new-case`), all ready lines (section 4) |
| reject to accept: a form the old rules could not write | `relation-shape-widened` | the 3 counted-endpoint cases, ready lines; the new `rel2-pos-*` cases (clause constants beyond `i128`) |
| reject to accept: a stronger derivation | `derivation-stronger` | 3 cases, ready lines |
| accept to reject: a test or certificate that is now provable (kind 1) | `now-redundant` | 2 accept cases and 3 reject cases whose rejection moves to PRF-1, ready lines; 5 accepting pairs |
| accept to reject: over the ceiling N (kind 2) | none | there is no N (`research/investigations/derivation-ceiling/DESIGN.md`, "What the owner chose") |
| accept to reject: the eight items left behind (kind 3, which must be zero) | none | see section 3 |
| accept to reject: `std::snapshot` or a `held` clause (kind 4) | none | no case of the family cites SNAP or HOLD (checked by script) |
| rule ids change | `renumbered` | the 317 entries, and 8 ready lines whose rejection moves to REL-6 |

## 2. The destinations chosen

A case that cites an id with several destinations needs its `rules`. The criteria, read from each case's source and
doc, for the ids of the family:

| Old id | Destinations chosen |
| --- | --- |
| FN-8 | REL-6; and REL-3 for the cases whose place is formed in a requirement |
| FN-9 | REL-1 and REL-6; and REL-3 when the clause reads a result binder |
| INV-1 | REL-3 and REL-6; and STATE-5 for a loop header invariant, PRF-1 for a written certificate |
| REF-4 | REF-4; and TYPE-12 where the base is a Paged, Segments, Ring, Entries or run (the reference-origin column) |
| CALL-4 | REL-3; and REL-5 where the case is about a route or an ordinal |
| TYPE-11 | REL-3 |
| GIVE-1 | GIVE-1; GIVE-2 for the case whose deliveries disagree in type |
| OWN-1 | OWN-16 for a copy actual at an own parameter; the others keep OWN-1 |
| GRAM-10 | GRAM-8 |
| RANGE-1 | REL-1 and REL-3 |
| EFF-2, FN-1, STOR-3, GRAM-2 | themselves (the part holding the first sentence) |

A rejection cited at FN-8, FN-9 or INV-1 is REL-6 (REL-5 for `fn9-neg-narrowing-conversion-relation`, whose clause is
not formed), at CALL-4 is REL-5, and at an id the map merges (OP-2, OP-6 to OP-17) is the destination. The ledger
test accepts a target whose rule is any destination of the rule the compiler cited, so these choices are held by
this reading and not by a run.

## 3. How each case was judged, and what was not

- **Every reject was read** (228): its doc in all cases, its source where the doc did not decide it. Each was put in
  one of two sorts. A case that pins that a fact is lost when a value moves, is copied, is exchanged, is passed or is
  returned has a target of accept. A case that uses a fact after a write to a place that overlaps its support, or
  that reads a value the join does not pass, or that asks for a relation the facts do not give, stays a rejection:
  after the write the read is of the root's new version, which no fact about the old version describes
  ([STATE-3]), the places are held apart only by [OWN-7], and a join records a bound only where every input that is
  not contradictory states it ([STATE-4]). The `why` of each ledger entry names which of these holds for it. By
  mechanism the 151 rejects in the ledger are: 64 a write, replacement, exchange or callee write reaches the fact,
  1 the two places are not held apart by [OWN-7], 7 a join that does not state the bound on every input, 57 a
  relation the facts and the table's rows do not give, and 22 a construct or declaration refused by its own
  admission condition, which no fact decides. No case that stays a rejection has a target of accept.
- **Reject to accept, the check that matters for the switch**: the 21 existing rejects whose target is accept
  (section 4, classes `transfer-keeps-facts`, `relation-shape-widened` and `derivation-stronger`) were re-read
  against the draft text after the first reading. For each, the program contains no write to a place that
  overlaps the place the fact is about, or the read after the write is of the place the write gave its value
  ([STATE-3]: along the written path the written value; along a disjoint path the old version). The draft
  compiler does not judge these, so this is a reading and not a run: a defect in it is found when C3 and C4
  merge, which run these lines.
- **Accept to reject (section 6, kind 1)**: the nine accept and run cases of the family with a written `use`
  certificate were each read; two have a certificate that the basis decides ([DER-3]) and are ready lines, and
  the others' certificates are needed: the basis does not decide them. The accepted twins of the flipped rejects
  were read for a test or `let` that wins the fact back; none is rejected by a redundancy rule (a `let` is no
  rejection). What was **not** done: the `if` tests of the other 146 accept and run cases were not each judged
  against [OP-5]'s basis. The prototype's shadow of [OP-5] (`T5-TARGETS.md`, sections 3 and 5) lists no case of
  this family as accept to reject, but it does not implement [STATE-3], so a test that only wins back a fact
  that a transfer now keeps is not shown by it. Those cases stay accepted until C8 runs the redundancy rule;
  any it rejects is then a ledger line of class `now-redundant`.
- **Kind 3, the eight items left behind (expected zero)**: no case of the family rejects under the draft for
  an item the new rules leave out. This follows from the reading above (each reject's mechanism is a fact the new
  rules also withhold) and is confirmed only when the old and new conclusions are compared case by case before
  the switch.
- **The draft compiler's reach**: the ledger test (`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`)
  judges all 333 entries of `t1.jsonl` and passes on the commit this record is committed with (the run is in the
  completion report). The 15 new-case accept lines it did not reach are in section 4; they are not in the ledger. Its first run of the `state6-*` and
  `give2-*` cases failed on the sources (an effect row out of order, a control whose row was not exhibited, a call
  as an argument), which were then corrected, not the targets.

## 4. Ready lines: targets the draft compiler cannot reach

A ready line is written as the ledger would hold it. It moves into `tests/conformance/next/ledger/t1.jsonl` when the
block named in the table merges and its change makes the ledger test judge it; the new cases' sources are already in
`tests/conformance/next/cases/`. The ledger test is not changed.

The draft compiler rejects each existing case below where the manifest says, for the old reason, and rejects the
new accept cases at the old rule: the output of the ledger test (fast run 47820208747) shows
`want Run(0) reached Reject(...)` for the new accept lines, at `FN-9`, `OP-2`, `INV-1` or `FN-8`. The first column of the
table names the block whose merge makes the draft compiler reach the line.

| Block | Class | Existing cases | New cases |
| --- | --- | --- | --- |
| C4 | `transfer-keeps-facts` | `msr3-neg-a-rebind-carries-the-run-and-not-its-elements`<br>`msr3-neg-a-boundary-row-carries-no-measure-through-the-slot`<br>`call4-neg-result-field-stored-in-array-element`<br>`ent1-neg-generic-transitive-callee-postconditions`<br>`ent5-neg-grow-rebound-reference-origin`<br>`call4-neg-indexed-writable-set-result`<br>`ent2-neg-placement-indexed-writable-field`<br>`ent2-neg-placement-range-writable-field`<br>`ent2-neg-placement-page-writable-field`<br>`ent2-neg-placement-segment-writable-field`<br>`ent2-neg-placement-entries-writable-payload-field`<br>`ent2-neg-placement-moved-owned-integer-field`<br>`ent2-neg-indexed-writable-goal-datum`<br>`ent2-neg-indexed-aggregate-goal-datum`<br>`ent2-neg-range-alias-rebound-before-read`<br>`ent6-neg-field-image-element-field` | none |
| C4 | `relation-shape-widened` | `ent2-neg-counted-subscript-endpoint`<br>`ent2-neg-writable-field-below-subscript-endpoint`<br>`ent2-neg-element-offset-readonly-field-endpoint` | none |
| C3 | `derivation-stronger` | `ent3-neg-s4-scaled-requirement-chain`<br>`ent5-neg-offset-derived-only`<br>`ent5-neg-offset-delivery-derived-only` | none |
| C5 | `renumbered` | `ent2-neg-requirement-names-append-slot-element`<br>`ent2-neg-requirement-readonly-field-unbounded-subscript`<br>`ent2-neg-requirement-measure-unbounded-subscript`<br>`ent2-neg-definition-expanded-before-bound`<br>`ent2-neg-requirement-place-offset-through-definition-unbounded`<br>`ent5-neg-grow-then-element-write-invariant`<br>`ent5-neg-grow-nested-old-capacity-range`<br>`ent5-neg-grow-capacity-dependent-range` | none |
| C8 | `now-redundant` | `msr4-pos-shift-quotient-digit-stored-as-byte`<br>`ent5-neg-header-frozen-flat`<br>`ent5-neg-header-frozen-nested`<br>`ent5-pos-header-real-boundary`<br>`ent5-neg-header-frozen-nested-release` | none |
| C5 | `new-case` | none | `rel2-pos-cancelling-products-fold-exactly`<br>`rel2-pos-an-ensures-side-beyond-i128-is-exact`<br>`rel2-pos-a-side-below-the-i128-minimum-is-exact`<br>`rel2-pos-a-strict-bound-below-the-i128-minimum-is-exact` |
| C4 | `new-case` | none | `state3-pos-a-write-under-another-outer-subscript-keeps-the-fact`<br>`state3-pos-a-swap-of-two-boxed-windows-carries-the-length-bound`<br>`call6-pos-a-returned-call-is-the-callee-s-value`<br>`msr3-pos-a-rebound-parameter-keeps-its-entry-value`<br>`state3-pos-a-result-held-in-a-field-keeps-its-routed-fact`<br>`state3-pos-a-result-held-in-an-element-keeps-its-routed-fact` |
| C3, C4 | `new-case` | none | `ent5-pos-header-frozen-flat-certificate-deleted`<br>`ent5-pos-header-frozen-nested-certificate-deleted`<br>`ent5-pos-header-frozen-nested-release-certificate-deleted`<br>`ent5-pos-header-real-boundary-certificate-deleted`<br>`msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted` |
| C13 (item 480), or the draft's rules forming a type invariant before the active checker's MSR-3 judgment | `renumbered` | `msr3-neg-entry-bare-type-invariant`<br>`msr3-neg-entry-ordinary-type-invariant`<br>`msr3-neg-entry-range-type-invariant` | none |

A row whose block names C4 is reached once item #796 answers the fact sources (C4, #471) by the one derivation
(C3, #470): both blocks are on main without that, and the draft compiler reaches none of these lines, so #796 moves
the rows of `C4` and of `C3, C4` into the ledger.

What each block gives: C4 states that a value keeps its facts when it moves ([STATE-3], [STATE-4]) and the
state's fact sources ([STATE-2], [STATE-5], [STATE-6]); C3 is the one derivation ([DER-1]); C5 is the relation
language ([REL-2], [REL-4], [REL-6]), which also moves the eight existing rejections whose rule changes to REL-6
and the new `rel2-pos-*` cases; C8 is the redundancy rule ([PRF-1], [DER-3]). The five `*-certificate-deleted`
accepting pairs wait for C3 and C4: they are accepted only when the state derives the consumer invariant from the
joined values.

The existing-case lines (35):

```jsonl
{"id": "msr4-pos-shift-quotient-digit-stored-as-byte", "target": {"kind": "reject", "rule": "PRF-1"}, "rules": ["PRF-1", "DER-3", "OP-17", "STATE-2", "REL-3", "REL-6", "STATE-5"], "class": "now-redundant", "why": "The certificate `use 10 times remainder_bound` is a weighted premise of the target `total <= 10 * mask + 9`; the `*` row with a constant operand states `scaled == 10 * remainder` [OP-17], so the facts of the state decide the target by the basis alone [DER-3] and PRF-1 rejects the certificate as redundant. Pair: the same program with the certificate deleted, which keeps the run."}
{"id": "ent3-neg-s4-scaled-requirement-chain", "target": {"kind": "accept"}, "rules": ["DER-1", "STATE-2", "REL-6"], "class": "derivation-stronger", "why": "Each requirement is a relation of the entry state [STATE-2] and the theory step combines the three scaled premises over the integers [DER-1]; `n - j3` is derived without the old projection's restriction to unscaled sides."}
{"id": "ent5-neg-offset-derived-only", "target": {"kind": "accept"}, "rules": ["STATE-4", "DER-1", "REL-6"], "class": "derivation-stronger", "why": "At the join the joined value is the value of the input taken under that input's conditions, and the derivation probes each case [DER-1]: the case `cursor <= 3` and the case `cursor >= 5` each contradict `cursor == 4` under the guard, so the strengthened invariant is derived without a retained disequality."}
{"id": "ent5-neg-offset-delivery-derived-only", "target": {"kind": "accept"}, "rules": ["STATE-4", "DER-1", "REL-6"], "class": "derivation-stronger", "why": "At the join the joined value is the value of the input taken under that input's conditions, and the derivation probes each case [DER-1]: the case `cursor <= 3` and the case `cursor >= 5` each contradict `cursor == 4` under the guard, so the strengthened invariant is derived without a retained disequality."}
{"id": "ent2-neg-counted-subscript-endpoint", "target": {"kind": "accept"}, "rules": ["STATE-5", "OP-4"], "class": "relation-shape-widened", "why": "A counted loop's endpoints are values evaluated once before the loop [STATE-5]; no rule limits an endpoint to a tracked term, so the program's own obligations, each constant subscript within its array, are all that remain, and they are derived."}
{"id": "msr3-neg-a-rebind-carries-the-run-and-not-its-elements", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-10", "OP-4"], "class": "transfer-keeps-facts", "why": "A window moved, exchanged, put into a slot or taken from one is the same value, and the facts about the value follow it [STATE-3]; the length the window had when created is the length the later `place_back` and the subscript read."}
{"id": "msr3-neg-a-boundary-row-carries-no-measure-through-the-slot", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-10", "OP-4"], "class": "transfer-keeps-facts", "why": "A window moved, exchanged, put into a slot or taken from one is the same value, and the facts about the value follow it [STATE-3]; the length the window had when created is the length the later `place_back` and the subscript read."}
{"id": "call4-neg-result-field-stored-in-array-element", "target": {"kind": "accept"}, "rules": ["CALL-6", "STATE-3", "REL-6"], "class": "transfer-keeps-facts", "why": "The call's postcondition is a fact about its result value [CALL-6]; storing the result in an element and reading the element back along the same path reads that value [STATE-3], so the relation reaches the later requirement or subscript."}
{"id": "ent1-neg-generic-transitive-callee-postconditions", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["FN-2", "REL-6", "CALL-6", "OP-4"], "class": "transfer-keeps-facts", "why": "The postcondition `relay` states holds at the call's continuation whether or not the body derives it [CALL-6], so the subscript in `select` is derived from `<= 7`; the rejection is `relay`'s own return, where `clamp`'s `<= 8` does not derive `<= 7` [REL-6]. The old compiler rejects at the subscript under OP-4."}
{"id": "ent2-neg-writable-field-below-subscript-endpoint", "target": {"kind": "accept"}, "rules": ["STATE-5", "OP-4"], "class": "relation-shape-widened", "why": "A counted loop's endpoints are values evaluated once before the loop [STATE-5]; no rule limits an endpoint to a tracked term, so the program's own obligations, each constant subscript within its array, are all that remain, and they are derived."}
{"id": "ent2-neg-element-offset-readonly-field-endpoint", "target": {"kind": "accept"}, "rules": ["STATE-5", "OP-4"], "class": "relation-shape-widened", "why": "A counted loop's endpoints are values evaluated once before the loop [STATE-5]; no rule limits an endpoint to a tracked term, so the program's own obligations, each constant subscript within its array, are all that remain, and they are derived."}
{"id": "ent2-neg-requirement-names-append-slot-element", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["STATE-1", "REL-3", "REL-4", "REL-6"], "class": "renumbered", "why": "The subscript of a read in a requirement is a read whose definedness REL-4 owes in the state the requirement row of REL-3 names, and REL-6 rejects an obligation not derived there; the old compiler cites OP-4 at the same site. The verdict stays reject."}
{"id": "ent2-neg-requirement-readonly-field-unbounded-subscript", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["STATE-1", "REL-3", "REL-4", "REL-6"], "class": "renumbered", "why": "The subscript of a read in a requirement is a read whose definedness REL-4 owes in the state the requirement row of REL-3 names, and REL-6 rejects an obligation not derived there; the old compiler cites OP-4 at the same site. The verdict stays reject."}
{"id": "ent2-neg-requirement-measure-unbounded-subscript", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["STATE-1", "REL-3", "REL-4", "REL-6"], "class": "renumbered", "why": "The subscript of a read in a requirement is a read whose definedness REL-4 owes in the state the requirement row of REL-3 names, and REL-6 rejects an obligation not derived there; the old compiler cites OP-4 at the same site. The verdict stays reject."}
{"id": "ent2-neg-definition-expanded-before-bound", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["STATE-1", "REL-3", "REL-4", "REL-6"], "class": "renumbered", "why": "The subscript of a read in a requirement is a read whose definedness REL-4 owes in the state the requirement row of REL-3 names, and REL-6 rejects an obligation not derived there; the old compiler cites OP-4 at the same site. The verdict stays reject."}
{"id": "ent2-neg-requirement-place-offset-through-definition-unbounded", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["STATE-1", "REL-3", "REL-4", "REL-6"], "class": "renumbered", "why": "The subscript of a read in a requirement is a read whose definedness REL-4 owes in the state the requirement row of REL-3 names, and REL-6 rejects an obligation not derived there; the old compiler cites OP-4 at the same site. The verdict stays reject."}
{"id": "ent5-neg-header-frozen-flat", "target": {"kind": "reject", "rule": "PRF-1"}, "rules": ["PRF-1", "STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "now-redundant", "why": "No fact is frozen in a frontier: each arm's `set` gives a value equal to the parameter, so the three requirements, summed, decide the local invariant `third` by the basis alone [DER-3] and its certificate is redundant, which PRF-1 rejects; the consumer invariant is derived. The old compiler rejects the consumer at INV-1. Pair: the same program with the certificate deleted, accepted."}
{"id": "ent5-neg-header-frozen-nested", "target": {"kind": "reject", "rule": "PRF-1"}, "rules": ["PRF-1", "STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "now-redundant", "why": "No fact is frozen in a frontier: each arm's `set` gives a value equal to the parameter, so the three requirements, summed, decide the local invariant `third` by the basis alone [DER-3] and its certificate is redundant, which PRF-1 rejects; the consumer invariant is derived. The old compiler rejects the consumer at INV-1. Pair: the same program with the certificate deleted, accepted."}
{"id": "ent5-pos-header-real-boundary", "target": {"kind": "reject", "rule": "PRF-1"}, "rules": ["PRF-1", "DER-3", "OP-17", "REL-3", "REL-6", "STATE-5"], "class": "now-redundant", "why": "The certificate of `third` states three premises that sum to the target, and the three requirements decide the target by the basis alone [DER-3] once each `set` gives its variable the parameter's value [STATE-3]; PRF-1 rejects the certificate as redundant. Pair: the same program with the certificate deleted."}
{"id": "ent5-neg-header-frozen-nested-release", "target": {"kind": "reject", "rule": "PRF-1"}, "rules": ["PRF-1", "STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "now-redundant", "why": "No fact is frozen in a frontier: each arm's `set` gives a value equal to the parameter, so the three requirements, summed, decide the local invariant `third` by the basis alone [DER-3] and its certificate is redundant, which PRF-1 rejects; the consumer invariant is derived. The old compiler rejects the consumer at INV-1. Pair: the same program with the certificate deleted, accepted."}
{"id": "ent5-neg-grow-then-element-write-invariant", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-6", "STATE-3", "OP-10"], "class": "renumbered", "why": "The range postcondition or type invariant is an instance owed at the return [REL-3] and not derived after the write or the capacity replacement [STATE-3], which REL-6 rejects; the old compiler cites RANGE-3, which the map merges into DER-1, a rule that rejects nothing. The verdict stays reject."}
{"id": "ent5-neg-grow-rebound-reference-origin", "target": {"kind": "accept"}, "rules": ["STATE-3", "REF-2", "OP-10", "OP-17"], "class": "transfer-keeps-facts", "why": "The Bool `fits` is the value of a comparison read before the grow, and a fact about a value is not removed by a later write [STATE-3]; on its true edge `selected^.len < n` with the length's type range gives n >= 1, so `n - 1` is derived and nothing reads the invalidated reference after the grow."}
{"id": "ent5-neg-grow-nested-old-capacity-range", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-6", "STATE-3", "OP-10"], "class": "renumbered", "why": "The range postcondition or type invariant is an instance owed at the return [REL-3] and not derived after the write or the capacity replacement [STATE-3], which REL-6 rejects; the old compiler cites RANGE-3, which the map merges into DER-1, a rule that rejects nothing. The verdict stays reject."}
{"id": "ent5-neg-grow-capacity-dependent-range", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-6", "STATE-3", "OP-10"], "class": "renumbered", "why": "The range postcondition or type invariant is an instance owed at the return [REL-3] and not derived after the write or the capacity replacement [STATE-3], which REL-6 rejects; the old compiler cites RANGE-3, which the map merges into DER-1, a rule that rejects nothing. The verdict stays reject."}
{"id": "call4-neg-indexed-writable-set-result", "target": {"kind": "accept"}, "rules": ["CALL-6", "STATE-3", "REL-6"], "class": "transfer-keeps-facts", "why": "The call's postcondition is a fact about its result value [CALL-6]; storing the result in an element and reading the element back along the same path reads that value [STATE-3], so the relation reaches the later requirement or subscript."}
{"id": "ent2-neg-placement-indexed-writable-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-placement-range-writable-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-placement-page-writable-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-placement-segment-writable-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-placement-entries-writable-payload-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-placement-moved-owned-integer-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "OP-17", "REL-6"], "class": "transfer-keeps-facts", "why": "A write below a subscript gives the root a new version whose read along the same path is the written value [STATE-3]; the writable field read back through a fresh reference is that value, so the addition's domain is derived. The old rule's restriction to readonly fields below a subscript is gone."}
{"id": "ent2-neg-indexed-writable-goal-datum", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "OP-17"], "class": "transfer-keeps-facts", "why": "The comparison states a relation about the value read from the subscripted writable place [STATE-2], and a read of the same version along the same path through a reference is that value [STATE-3], so the guard's relation reaches the addition and its domain is derived."}
{"id": "ent2-neg-indexed-aggregate-goal-datum", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "OP-17"], "class": "transfer-keeps-facts", "why": "The comparison states a relation about the value read from the subscripted writable place [STATE-2], and a read of the same version along the same path through a reference is that value [STATE-3], so the guard's relation reaches the addition and its domain is derived."}
{"id": "ent2-neg-range-alias-rebound-before-read", "target": {"kind": "accept"}, "rules": ["STATE-3", "REF-4", "OP-4"], "class": "transfer-keeps-facts", "why": "`q` holds the value of `r` when it is read, so its length is the length `r` has [STATE-3]; the rebinding of `q` gives a new version and changes no value read before it, so the requirement on `r` derives the read through `q` before the rebinding."}
{"id": "ent6-neg-field-image-element-field", "target": {"kind": "accept"}, "rules": ["STATE-3", "REL-6"], "class": "transfer-keeps-facts", "why": "The commit to the element's field gives `cells` a new version whose read along the same path is the stored value [STATE-3]; the value read back is `value + extra`, bounded by the requirement, so the postcondition is derived."}
{"id": "msr3-neg-entry-bare-type-invariant", "target": {"kind": "reject", "rule": "REL-5", "span": {"start": 82, "end": 93}}, "rules": ["MSR-3", "REL-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (TYPE-11 -> REL-3); the construct or declaration is refused by its own admission condition, which no fact decides. The rejection the manifest cites as MSR-3 is REL-5's, condition 2: the entry former reads a referent with two versions [MSR-3], which only a postcondition gives, and a type invariant reads its binder at one version; the former is the smallest node whose condition fails, the span the target keeps. MSR-3 states the two versions and rejects nothing."}
{"id": "msr3-neg-entry-ordinary-type-invariant", "target": {"kind": "reject", "rule": "REL-5", "span": {"start": 82, "end": 99}}, "rules": ["MSR-3", "REL-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (TYPE-11 -> REL-3); the construct or declaration is refused by its own admission condition, which no fact decides. The rejection the manifest cites as MSR-3 is REL-5's, condition 2: the entry former reads a referent with two versions [MSR-3], which only a postcondition gives, and a type invariant reads its binder at one version; the former is the smallest node whose condition fails, the span the target keeps. MSR-3 states the two versions and rejects nothing."}
{"id": "msr3-neg-entry-range-type-invariant", "target": {"kind": "reject", "rule": "REL-5", "span": {"start": 125, "end": 133}}, "rules": ["MSR-3", "REL-3", "REL-1", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (TYPE-11 -> REL-3; RANGE-1 -> REL-1); the construct or declaration is refused by its own admission condition, which no fact decides. The rejection the manifest cites as MSR-3 is REL-5's, condition 2: the entry former reads a referent with two versions [MSR-3], which only a postcondition gives, and a type invariant reads its binder at one version; the former is the smallest node whose condition fails, the span the target keeps. MSR-3 states the two versions and rejects nothing."}
```

The new-case lines (15) that the draft compiler did not reach:

```jsonl
{"id": "state3-pos-a-write-under-another-outer-subscript-keeps-the-fact", "target": {"kind": "run", "exit": 0}, "rules": ["STATE-3", "OWN-7", "OP-17", "REL-3"], "class": "new-case", "why": "Item 216: the write at rows[a][k] gives rows a new version, and the read of rows[b][l] along a path disjoint from the written place is the old version's read [STATE-3]; k < l holds the two inner subscripts apart whatever a and b are [OWN-7], so the read after the write is the value read before it and the fact stays. Control: state3-neg-a-write-at-an-equal-inner-subscript-reaches-the-fact."}
{"id": "state3-pos-a-swap-of-two-boxed-windows-carries-the-length-bound", "target": {"kind": "run", "exit": 0}, "rules": ["OP-11", "STATE-3", "REL-6", "OP-17"], "class": "new-case", "why": "Item 309, the program of Halo-wf's research/experiments/halo-coroutines/witnesses/length_transport/probe.wf at main (commit c0f3dc4), copied unchanged: swap exchanges the two places' values [OP-11], so active holds the value saved held and the requirement about that value's length derives the postcondition [STATE-3, REL-6]. Today's compiler keeps the fact on the name saved. Control: state3-neg-a-swap-carries-only-the-length-bound-it-was-given."}
{"id": "call6-pos-a-returned-call-is-the-callee-s-value", "target": {"kind": "run", "exit": 0}, "rules": ["CALL-6", "STATE-1", "REL-6"], "class": "new-case", "why": "Conclusion section 5: a returned call is the value of the call, which carries the callee's postcondition [CALL-6], so `return bounded(n: n)` derives `r <= 5`. Today a returned call gives no datum. Control: call6-neg-a-returned-call-carries-only-the-callee-s-bound."}
{"id": "msr3-pos-a-rebound-parameter-keeps-its-entry-value", "target": {"kind": "run", "exit": 0}, "rules": ["MSR-3", "STATE-3", "REL-6"], "class": "new-case", "why": "Conclusion section 6: a relation reads a parameter at its version at entry [MSR-3], so rebinding x in the body leaves `r == x + 1` about the entry value, and the body's return is that value plus one. Control: msr3-neg-a-parameter-value-written-back-loses-its-entry-image, which returns a value that is not the entry value and stays rejected."}
{"id": "state3-pos-a-result-held-in-a-field-keeps-its-routed-fact", "target": {"kind": "run", "exit": 0}, "rules": ["STATE-3", "CALL-6", "REL-6"], "class": "new-case", "why": "Conclusion section 5: a Result held in a field is the value the call returned, and its routed postcondition holds of that value [CALL-6]; the read of the field along the same path is that value [STATE-3], so the payload bound reaches the next call's requirement on the Ok arm. Control: state3-neg-a-result-written-into-the-field-carries-no-routed-fact."}
{"id": "state3-pos-a-result-held-in-an-element-keeps-its-routed-fact", "target": {"kind": "run", "exit": 0}, "rules": ["STATE-3", "CALL-6", "REL-6"], "class": "new-case", "why": "Conclusion section 5: a Result placed in an element of a window is the value the call returned, and its routed postcondition holds of that value [CALL-6]; the read of the element along the same path is that value [STATE-3], so the payload bound reaches the next call's requirement on the Ok arm. Control: state3-neg-a-result-written-into-the-element-carries-no-routed-fact."}
{"id": "ent5-pos-header-frozen-flat-certificate-deleted", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "new-case", "why": "The program of ent5-neg-header-frozen-flat with the redundant certificate deleted, which PRF-1 rejects there [DER-3]: each arm's `set` gives a value equal to the parameter, the requirements decide the local invariant by the basis alone, and the consumer invariant is derived at the header [STATE-5]."}
{"id": "ent5-pos-header-frozen-nested-certificate-deleted", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "new-case", "why": "The program of ent5-neg-header-frozen-nested with the redundant certificate deleted, which PRF-1 rejects there [DER-3]: each arm's `set` gives a value equal to the parameter, the requirements decide the local invariant by the basis alone, and the consumer invariant is derived at the header [STATE-5]."}
{"id": "ent5-pos-header-frozen-nested-release-certificate-deleted", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "new-case", "why": "The program of ent5-neg-header-frozen-nested-release with the redundant certificate deleted, which PRF-1 rejects there [DER-3]: each arm's `set` gives a value equal to the parameter, the requirements decide the local invariant by the basis alone, and the consumer invariant is derived at the header [STATE-5]."}
{"id": "ent5-pos-header-real-boundary-certificate-deleted", "target": {"kind": "accept"}, "rules": ["STATE-2", "STATE-3", "STATE-5", "REL-6"], "class": "new-case", "why": "The program of ent5-pos-header-real-boundary with the redundant certificate deleted, which PRF-1 rejects there [DER-3]: each arm's `set` gives a value equal to the parameter, the requirements decide the local invariant by the basis alone, and the consumer invariant is derived at the header [STATE-5]."}
{"id": "msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted", "target": {"kind": "run", "exit": 0}, "rules": ["PRF-1", "DER-3", "OP-17", "REL-6"], "class": "new-case", "why": "The program of msr4-pos-shift-quotient-digit-stored-as-byte with the certificate `use 10 times remainder_bound` deleted, which PRF-1 rejects there as redundant [DER-3]: `scaled == 10 * remainder` is a result fact of the `*` row [OP-17], so total_bound is derived by the basis alone."}
{"id": "rel2-pos-cancelling-products-fold-exactly", "target": {"kind": "run", "exit": 0}, "rules": ["REL-2", "DER-1", "REL-6", "STATE-1"], "class": "new-case", "why": "The side of the requirement folds exactly to 5 although a partial sum of it is 2^127; a constant expression folds to one mathematical integer with no bound on its size [REL-2], so the requirement is x <= 5 and the body's addition is derived. Control: rel2-neg-a-folded-bound-is-no-stronger-than-it-states. Source: the case msr5-neg-cancelling-products-leave-i128 of the unmerged branch claude/clause-i128-overflow, whose amendment rejects such a clause at MSR-5; the draft has no such rule."}
{"id": "rel2-pos-an-ensures-side-beyond-i128-is-exact", "target": {"kind": "run", "exit": 0}, "rules": ["REL-2", "DER-1", "REL-6", "STATE-1"], "class": "new-case", "why": "The ensures side equals x exactly although a partial sum is 2^127 [REL-2], so the postcondition is derived at the return [REL-6]. Source: msr5-neg-ensures-side-leaves-i128 of the unmerged branch claude/clause-i128-overflow."}
{"id": "rel2-pos-a-side-below-the-i128-minimum-is-exact", "target": {"kind": "run", "exit": 0}, "rules": ["REL-2", "DER-1", "REL-6", "STATE-1"], "class": "new-case", "why": "The side folds exactly to -2^127 - 1 [REL-2]; x <= that contradicts the type of x, so the entry state is contradictory and the instance uninhabited [STATE-1]. Source: msr5-neg-side-folds-below-i128-minimum of the unmerged branch claude/clause-i128-overflow."}
{"id": "rel2-pos-a-strict-bound-below-the-i128-minimum-is-exact", "target": {"kind": "run", "exit": 0}, "rules": ["REL-2", "DER-1", "REL-6", "STATE-1"], "class": "new-case", "why": "x < -2^127 is a comparison of mathematical values [REL-1, REL-2] and contradicts the type of x, so the instance is uninhabited [STATE-1]. Source: msr5-neg-strict-bound-below-i128-minimum of the unmerged branch claude/clause-i128-overflow."}
```

The controls of the new accept cases are in `t1.jsonl` and are reached today: `state3-neg-*` (four),
`state4-neg-an-arms-value-is-no-fact-at-the-join`, `call6-neg-a-returned-call-carries-only-the-callee-s-bound`,
`rel2-neg-a-folded-bound-is-no-stronger-than-it-states`, and `state6-neg-*`. The accepting pairs
`state4-pos-the-addition-inside-the-arm` and the five `rel2-pos-*` cases that the draft compiler reaches (the
branch's four accept cases and the coefficient case, `rel2-pos-a-coefficient-beyond-i128-is-exact`) are in the
ledger as well; the other four `rel2-pos-*` cases are the ready lines above.

### The witnesses the item collected

| Witness | Cases | Target and ground |
| --- | --- | --- |
| #226, immutable data at a join | `state4-neg-an-arms-value-is-no-fact-at-the-join`, `state4-pos-the-addition-inside-the-arm` | the program of `CHAPTERS-1-2.md`, "Data that one arm computes, at the join (#226)", rejects at [OP-17] (the owner's item wants it rejected, and [STATE-4] gives the same); the pair moves the addition into the arm. Both are in the ledger |
| #309, an exchange keeps the length | `state3-pos-a-swap-of-two-boxed-windows-carries-the-length-bound` (ready), `state3-neg-a-swap-carries-only-the-length-bound-it-was-given` (ledger) | the original `research/experiments/halo-coroutines/witnesses/length_transport/probe.wf` of Halo-wf at `main`, commit `c0f3dc4`, copied unchanged (31 lines, exit 0); the control lowers its requirement to 255 and rejects at [REL-6]. The redundancy rule's judgment of the test `if saved.inner.len < saved.inner.cap` in its loop is C8's: if [OP-5] rejects it, that is a finding about the program, which is not edited |
| #216, a write under another outer subscript | `state3-pos-a-write-under-another-outer-subscript-keeps-the-fact` (ready), `state3-neg-a-write-at-an-equal-inner-subscript-reaches-the-fact` (ledger) | the item's program text is in neither the repository nor the engine's records, so the cases are written from its description: write `rows^[a][k]`, the fact over `rows^[b][l]`, `k < l` keeps the fact, `k <= l` does not |
| PR #481, clause constants beyond `i128` | the nine `rel2-pos-*` cases and `rel2-neg-a-folded-bound-is-no-stronger-than-it-states` | the item says 8 `msr5-*` cases; the branch `claude/clause-i128-overflow` adds 9 (5 reject, 4 accept) beside `inv1-neg-strict-below-i128-minimum`, `inv1-pos-strict-above-i128-minimum` and `range1-neg-term-product-leaves-i128`. [REL-2] folds a constant expression "exactly, with no bound on its size", so all nine are accepted; the five rejects of the branch are the cases whose accept target is a ready line or reached |

The ids of the nine are new and differ from the branch's, which is based on the active specification v0.150 and amends
INV-1, MSR-5 and RANGE-1 against the draft's REL-2; if that branch merged, its cases and the draft would disagree
about these programs, and its three `inv1-*` and `range1-*` cases would be judged by T3 and T2 (section 6).

### The examples of the conclusion's section 5

The conclusion's section 6 lists seven forms that go from reject to accept because a value no longer loses its facts
when it moves. Each has cases that pin it; a control is a case that stays rejected because its program uses the fact
after a write to a place that overlaps its support, or reads a value that has no fact. A line marked (ready, C4) is a
ready line of a `C4` row of section 4, which #796 moves into the ledger.

| Example | Accept side | Control that stays rejected |
| --- | --- | --- |
| `swap` | `state3-pos-a-swap-of-two-boxed-windows-carries-the-length-bound` (ready, C4) | `state3-neg-a-swap-carries-only-the-length-bound-it-was-given` (ledger) |
| a window put into a slot or taken from one | `msr3-neg-a-rebind-carries-the-run-and-not-its-elements` and `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot` (ready, C4) | `msr3-neg-replaced-owned-descendant-measure` (ledger) |
| a call's result that is not bound on a `let` | `call4-neg-result-field-stored-in-array-element` and `call4-neg-indexed-writable-set-result` (ready, C4) | `call4-neg-set-result-rhs-writes-page-index` (ledger); the accepted sibling `call4-pos-set-result-rhs-writes-reference-index-capture` is in the ledger |
| `return` of a call | `call6-pos-a-returned-call-is-the-callee-s-value` (ready, C4); `fn9-neg-return-call-result` is T3's | `call6-neg-a-returned-call-carries-only-the-callee-s-bound` (ledger) |
| a `Result` in a field or an element | `state3-pos-a-result-held-in-a-field-keeps-its-routed-fact` and `state3-pos-a-result-held-in-an-element-keeps-its-routed-fact` (ready, C4); added because no case of the manifest holds a `Result` in a field or an element (a search of every case source for a `Result<` field, element or `Box` content finds only `type7-neg-propagate-box-holder`, which ERR-3 rejects for another reason) | `state3-neg-a-result-written-into-the-field-carries-no-routed-fact` and `state3-neg-a-result-written-into-the-element-carries-no-routed-fact` (ledger; each rejects at the call whose requirement reads the payload, and the target pins that span) |
| a writable field under a subscript | the six `ent2-neg-placement-*` cases and the two `ent2-neg-indexed-*-goal-datum` cases (ready, C4), and item 216's `state3-pos-a-write-under-another-outer-subscript-keeps-the-fact` (ready, C4) | `ent5-neg-readonly-field-callee-writes-base` and `ent5-neg-readonly-field-row-writes-field` (ledger); `ent5-neg-readonly-field-field-subscript-alias-write`, `-loop-write` and `-join-write` (read unchanged), whose accepted siblings are the three `-sibling-write` cases; `state3-neg-a-write-at-an-equal-inner-subscript-reaches-the-fact` (ledger) |
| a rebound parameter's entry value | `msr3-pos-a-rebound-parameter-keeps-its-entry-value` (ready, C4); `fn9-neg-formal-subscript-offset-rebound` is T3's | `msr3-neg-a-parameter-value-written-back-loses-its-entry-image` (ledger) |

## 5. The draft's new rules and the cases that cite them

The overlay of the manifest and the ledgers (cases with one destination keep their citations, ledger entries give
theirs; the ready lines are not in it) gives, for the rules new in the draft that the family's cases reach, the number of accept or run cases and of
reject cases that cite the rule, all families counted, then the number among them from `t1.jsonl`:

| Rule | Accept or run | Reject | From `t1.jsonl` (accept, reject) | Where the rest is |
| --- | --- | --- | --- | --- |
| STATE-1, STATE-2 | 92, 155 | 60, 97 | many | the merged ENT rules' cases |
| STATE-3 | 2 | 6 | 2, 6 | new cases `state3-*` and `state6-*`; the `state3-*` accept lines are ready |
| STATE-4 | 1 | 1 | 1, 1 | `state4-*` |
| STATE-5 | 17 | 15 | 17, 15 | the header invariant cases |
| STATE-6 | 1 | 1 | 1, 1 | `state6-*` (new) |
| DER-1 | 94 | 113 | 25, 12 | the merged ENT-3, ENT-4, RANGE-3 cases |
| DER-2 | 0 | 0 | 0, 0 | the ceiling cases are T2's (the draft's two ceilings, 4096 atoms and 256 instances) |
| DER-3 | 0 | 0 | 0, 0 | the redundancy basis is C8's: the ready lines of class `now-redundant` cite it, with their pairs |
| INV-2 | 0 | 0 | 0, 0 | the invariants a type carries are T3's |
| GIVE-2 | 1 | 1 | 1, 1 | `give2-pos-two-deliveries-agree-in-mode-and-type` (new) and `x-match-give1-wrong-type` |
| CALL-6 | 42 | 22 | 17, 11 | the ledger |
| REL-4 | 0 | 0 | 0, 0 | the five ready `renumbered` lines cite it, with the accepted twins `ent2-pos-requirement-*` |
| REL-1, REL-2, REL-3, REL-5, REL-6 | many | many | many | the ledger; REL-2's constants by the `rel2-*` cases |
| PRF-1 | 20 | 22 | 2, 0 | the ready lines and their pairs; PRF-2 is T3's |

The table's counts are the output of the script of section 8. DER-2, DER-3 (except through the ready lines) and
INV-2 have no case that this item's cases could be judged by, and each is handed to the item named.

## 6. Hand-offs to other T items

Cases of other families that this item's rules decide differently, or that must be checked against them, with the
receiving item. This item writes no entry for any of them.

| Cases | To | Why |
| --- | --- | --- |
| `ent5-neg-integer-else-fact-after-write`, `-arm-fact-after-join`, `-exclusion-referent-write`, `-exclusion-call-write`, `-exclusion-loop-head`, `-exclusion-same-field`, `-exclusion-whole-struct` (first rule GRAM-12) | T8 | judged again under [STATE-3] and [STATE-4]: each reads, after a write or at a join where one input holds the value 0, a value that has no fact, so each stays a rejection at [REL-6], as T8's entries say. No difference |
| `fn9-neg-return-call-result`, `fn9-neg-return-subscript-element` | T3 | a returned call or read is a value ([CALL-6], [STATE-3]); read from the docs only, candidate accept |
| `fn9-neg-formal-subscript-offset-rebound`, `fn9-neg-range-formal-subscript-offset-rebound` | T3 | a parameter rebound in the body keeps its entry value for a relation ([MSR-3]); candidate accept |
| `inv1-neg-static-capacity-is-not-initialized-length`, `inv1-neg-unpublished-element-capacity` | T3 | a window put into a slot and taken back keeps its measures ([STATE-3]) only where its length was stated in the same function; candidate, to be read |
| `ent5-pos-enum-copy-value-delivery`, `ent5-pos-enum-move-value-delivery` (first rule FN-9) | T3 | accepted today and under the draft; named for completeness |
| `inv1-neg-strict-below-i128-minimum`, `inv1-pos-strict-above-i128-minimum` and `range1-neg-term-product-leaves-i128` of the unmerged branch `claude/clause-i128-overflow` | T3 and T2 | not in the manifest; [REL-2] folds exactly, so the reject cases of the branch would be accepted under the draft |
| The cases of the lists of `T5-TARGETS.md`, section 5, that are not T1's | T2, T3, T6, T8 | as that record lists them; the T1 cases of those lists are judged here (section 4 and the ledger) |

## 7. Cases read and unchanged

The 136 cases that cite only ids with one destination and whose verdict and rule are the manifest's. Counts by prefix
and verdict, then the ids:


| Prefix | Reject | Accept | Run |
| --- | --- | --- | --- |
| blk0 | 2 | 0 | 3 |
| call2 | 1 | 0 | 0 |
| call6 | 0 | 1 | 0 |
| ent1 | 1 | 0 | 1 |
| ent2 | 3 | 7 | 1 |
| ent3 | 2 | 5 | 4 |
| ent4 | 1 | 5 | 0 |
| ent5 | 26 | 34 | 6 |
| ent6 | 0 | 4 | 4 |
| msr1 | 1 | 0 | 2 |
| msr2 | 2 | 1 | 3 |
| msr3 | 1 | 0 | 6 |
| msr6 | 0 | 0 | 2 |
| op4 | 4 | 1 | 0 |
| s7 | 0 | 0 | 2 |

```text
ent1-pos-instantiation-judged-at-value run
ent1-neg-instantiation-judged-at-value reject
ent2-neg-no-fact-across-call reject
ent2-neg-expired-spelling-inherits-nothing reject
ent3-pos-s1-branch-fact accept
ent3-neg-bool-origin-written-through-reference reject
ent3-neg-bool-origin-band-member-written reject
ent3-pos-bool-origin-other-reference-write accept
ent3-pos-s5-set-commit-image accept
ent3-pos-s6-allocation-length-fact accept
ent3-pos-bor-guard-decomposition run
ent3-pos-band-check-decomposition run
ent4-pos-transitivity-discharges accept
ent4-pos-disequality-strengthens accept
ent4-pos-offset-boundaries accept
ent4-pos-offset-mathematical-minimum accept
ent4-neg-nonstrict-bound-underivable reject
ent4-pos-contradictory-state-discharges accept
ent5-pos-element-write-preserves-length accept
ent5-pos-join-keeps-common-bound accept
ent5-pos-project-middle-before-set run
ent5-pos-close-before-set-strengthening run
ent5-neg-join-takes-weakest-bound reject
ent5-neg-kill-on-write reject
ent5-neg-loop-rule-drops-preloop-fact reject
ent5-pos-return-does-not-kill-loop-head-fact accept
s7-pos-unsigned-remainder-bound-run run
ent3-pos-s7-measure-operand accept
s7-pos-signed-remainder-ranges-run run
call2-neg-a-result-carries-only-the-contract reject
msr1-pos-subscript-obligation-against-len run
msr2-pos-sibling-field-write-keeps-the-measure run
msr2-pos-element-write-keeps-the-measure run
msr2-neg-descriptor-write-kills-the-measure reject
msr6-pos-const-generic-as-a-value run
msr6-pos-const-generic-in-a-clause-and-an-endpoint run
call6-pos-a-row-relation-establishes-at-a-caller accept
msr2-pos-an-element-write-kills-no-measure-of-the-run run
msr1-pos-a-measure-over-a-subscripted-place-is-a-term run
msr1-neg-a-subscript-inside-a-measure-place-owes-its-obligation reject
msr2-neg-an-element-store-kills-the-element-s-own-length reject
blk0-neg-a-row-does-not-discharge-its-caller-s-obligations reject
blk0-neg-the-refusing-formation-row-discharges-nothing-either reject
blk0-pos-a-row-s-published-state-is-what-its-caller-holds run
blk0-pos-the-none-arm-knows-the-store-was-not-advanced run
blk0-pos-the-some-arm-publishes-the-store-s-own-advance run
msr3-pos-a-set-target-carries-the-value-s-measures run
msr3-pos-a-construct-carries-a-measure-two-levels-down run
msr3-pos-an-element-position-keeps-the-value-put-into-it run
msr3-neg-one-element-position-is-not-another reject
msr3-neg-a-two-payload-enum-has-no-payload-place run
ent2-pos-a-run-capacity-survives-a-root-replace run
msr3-pos-construct-carries-integer-fields run
msr3-pos-rebind-carries-integer-fields run
ent5-pos-join-measure-identities accept
ent5-neg-join-missing-predecessor-bound reject
ent5-neg-else-free-guard-fallthrough reject
op4-neg-joined-zero-on-empty-view reject
ent5-pos-partition-closure-before-join accept
ent5-pos-else-free-return-bound accept
ent5-pos-nested-statement-joins accept
ent5-neg-nested-weaker-bound reject
ent5-neg-field-index-replacement reject
ent5-pos-field-write-survivors accept
ent5-pos-recheck-replacement accept
ent5-neg-wrapped-index-replacement reject
msr2-pos-remeasure-after-descriptor-replace accept
op4-pos-nested-affine-index accept
op4-neg-counted-past-array-end reject
op4-neg-reverse-counted-past-end reject
op4-neg-nested-affine-past-end reject
ent5-pos-returned-scalar-run-measure-1 accept
ent5-pos-indexed-write-kill-1 accept
ent5-pos-indexed-sibling-write accept
ent5-pos-replacement-length-after-join accept
ent5-pos-replacement-length-unrelated-binding-1 accept
ent5-pos-replacement-length-unrelated-binding-2 accept
ent5-neg-indexed-measure-stale-positive reject
ent5-pos-indexed-measure-stable-controls accept
ent3-pos-readonly-field-let-copy run
ent5-neg-readonly-field-element-replaced reject
ent5-neg-readonly-field-element-swapped reject
ent5-neg-readonly-field-window-shift reject
ent5-pos-readonly-field-sibling-and-distinct-writes run
ent5-neg-readonly-field-assigned-in-declaring-module reject
ent3-pos-struct-equality-fields run
ent5-pos-grow-filled-origin accept
ent5-pos-grow-exact-reference-origin accept
ent5-pos-rebound-reference-origin-control accept
ent5-pos-grow-nested-filled-range accept
ent2-pos-placement-written-reference accept
ent2-pos-placement-indexed-readonly-field accept
ent2-pos-indexed-readonly-aggregate-goal-datum accept
ent2-pos-saved-measure-reference-copy accept
ent6-pos-field-image-sum-stored run
ent6-pos-field-image-nested-field run
ent6-pos-field-image-join-same-image accept
ent6-pos-field-image-narrow-unsigned run
ent6-pos-field-image-signed run
ent5-pos-field-image-survives-sibling-commit run
ent5-pos-field-image-survives-read-only-call run
ent5-pos-field-image-survives-sibling-call run
ent6-pos-field-image-by-value-parameter accept
ent6-pos-field-image-local-join-bounded accept
ent5-pos-field-image-reference-variable-read accept
ent5-pos-field-image-local-read-only-call accept
ent5-pos-field-image-local-loop-without-write accept
ent6-pos-field-image-match-binder accept
ent5-pos-disjoint-bound-range-call accept
ent5-pos-disjoint-inline-range-call accept
ent5-pos-disjoint-symbolic-index-write accept
ent5-neg-overlapping-symbolic-index-write reject
ent5-neg-disjoint-index-rebound-before-write reject
ent5-neg-disjoint-range-endpoint-rebound-before-write reject
ent5-neg-disjoint-write-only-one-join-arm reject
ent5-pos-disjoint-nested-symbolic-index-write accept
ent5-pos-disjoint-literal-symbolic-index-write accept
ent5-pos-disjoint-field-index-write accept
ent5-neg-overlapping-field-index-write reject
ent2-pos-readonly-field-field-subscript accept
ent2-pos-readonly-field-parent-slot-subscript accept
ent2-pos-readonly-field-deref-subscript accept
ent5-neg-readonly-field-field-subscript-write reject
ent5-neg-readonly-field-field-subscript-root-write reject
ent5-pos-readonly-field-field-subscript-sibling-write accept
ent2-neg-readonly-field-distinct-field-subscripts reject
ent5-neg-readonly-field-deref-subscript-write reject
ent5-neg-readonly-field-deref-subscript-holder-rebound reject
ent5-pos-readonly-field-field-subscript-alias-scope accept
ent5-neg-readonly-field-field-subscript-alias-write reject
ent5-neg-readonly-field-field-subscript-loop-write reject
ent5-neg-readonly-field-field-subscript-join-write reject
ent5-pos-readonly-field-field-subscript-alias-sibling-write accept
ent5-pos-readonly-field-field-subscript-loop-sibling-write accept
ent5-pos-readonly-field-field-subscript-join-sibling-write accept
ent5-neg-loop-head-literal-index-write reject
```

## 8. Reproduction

The counts of this record are the output of the script below. Save it outside the repository, for example as
`/tmp/t1_record.py`, and run it from the repository root with `python3 -I /tmp/t1_record.py .`. It loads the
helper functions of `.github/check-spec-next.py`, reads `tests/conformance/manifest.jsonl`, every ledger file and the
`jsonl` and `text` fences of this record, and prints, in this order: the sizes of the three places and the counts of
`t1.jsonl`; whether the places are disjoint and complete, whether every ready line still owes a ledger entry and no
read-unchanged case does; the three places by verdict; and, for each rule new in the draft, the accept/run and reject
counts of section 5 (all ledgers, then `t1.jsonl`). A case without an entry is owed here when it cites an id with
several destinations or rejects at an id the map moved, which is `ledger_errors`'s own test without the rule check
that `python3 .github/check-spec-next.py` applies to the whole manifest.

```python
import importlib.util, json, re, sys
from pathlib import Path

root = Path(sys.argv[1])
spec = importlib.util.spec_from_file_location("csn", root / ".github/check-spec-next.py")
csn = importlib.util.module_from_spec(spec)
spec.loader.exec_module(csn)
routes = csn.destinations(csn.read_map(root)[0])
cases, _ = csn.load_manifest(root / "tests/conformance/manifest.jsonl")
manifest = {c["id"]: c for c in cases}
family = {i for i, c in manifest.items() if (c.get("rules") or ["-"])[0].split("-")[0] in ("ENT", "MSR", "CALL", "GIVE")}
entries = {i: e for i, (_, e) in csn.read_ledger(root)[0].items()}  # every ledger file
t1 = [json.loads(l) for l in (root / "tests/conformance/next/ledger/t1.jsonl").read_text().splitlines() if l.strip()]
record = (root / "research/investigations/spec-redesign/T1-TARGETS.md").read_text()
fence = "`" * 3
fences = re.findall(fence + r"(\w+)\n(.*?)" + fence, record, re.S)
ready = {json.loads(l)["id"] for k, b in fences if k == "jsonl" for l in b.splitlines() if l.strip()}
quiet = {l.split()[0] for k, b in fences if k == "text" for l in b.splitlines() if re.fullmatch(r"\S+ (reject|accept|run)", l)}

def owed(i):  # no entry yet: owed when it cites an id with several destinations or rejects at an id the map moved
    mapped, ambiguous = csn.mapped_rules(manifest[i].get("rules") or [], routes)
    want = manifest[i]["expect"]
    return bool(ambiguous) or (want["kind"] == "reject" and want.get("rule") not in mapped)

places = {"ledger": {e["id"] for e in t1 if e["id"] in manifest} & family, "ready": ready & family, "quiet": quiet & family}
print("family", len(family), {k: len(v) for k, v in places.items()}, "t1.jsonl", len(t1),
      "new-case", sum(e["class"] == "new-case" for e in t1), "ready lines", len(ready))
print("disjoint:", sum(map(len, places.values())) == len(set().union(*places.values())),
      "complete:", set().union(*places.values()) == family,
      "ready are owed:", all(owed(i) for i in places["ready"]), "quiet are not owed:", not any(owed(i) for i in places["quiet"]))
for kind in ("reject", "accept", "run"):
    print(kind, {k: sum(manifest[i]["expect"]["kind"] == kind for i in v) for k, v in places.items()})
cited = {i: csn.mapped_rules(c.get("rules") or [], routes)[0] for i, c in manifest.items()
         if not csn.mapped_rules(c.get("rules") or [], routes)[1]}
cited.update({i: e["rules"] for i, e in entries.items() if "rules" in e})  # the overlay of section 5
verdict = {i: (manifest[i]["expect"] if i in manifest else entries[i]["target"])["kind"] for i in cited}
for rule in ("STATE-1", "STATE-2", "STATE-3", "STATE-4", "STATE-5", "STATE-6", "DER-1", "DER-2", "DER-3", "INV-2",
             "GIVE-2", "CALL-6", "REL-4", "PRF-1"):
    for name, ids in (("all", set(cited)), ("t1.jsonl", {e["id"] for e in t1})):
        hit = [i for i in ids if rule in cited.get(i, [])]
        print(rule, name, "accept/run", sum(verdict[i] != "reject" for i in hit), "reject", sum(verdict[i] == "reject" for i in hit))
```

Its output on the commit this record is committed with:

```text
family 488 {'ledger': 317, 'ready': 35, 'quiet': 136} t1.jsonl 333 new-case 16 ready lines 50
disjoint: True complete: True ready are owed: True quiet are not owed: True
reject {'ledger': 151, 'ready': 33, 'quiet': 44}
accept {'ledger': 97, 'ready': 1, 'quiet': 58}
run {'ledger': 69, 'ready': 1, 'quiet': 34}
STATE-1 all accept/run 92 reject 60
STATE-1 t1.jsonl accept/run 60 reject 28
STATE-2 all accept/run 155 reject 97
STATE-2 t1.jsonl accept/run 67 reject 35
STATE-3 all accept/run 2 reject 6
STATE-3 t1.jsonl accept/run 2 reject 6
STATE-4 all accept/run 1 reject 1
STATE-4 t1.jsonl accept/run 1 reject 1
STATE-5 all accept/run 17 reject 15
STATE-5 t1.jsonl accept/run 17 reject 15
STATE-6 all accept/run 1 reject 1
STATE-6 t1.jsonl accept/run 1 reject 1
DER-1 all accept/run 94 reject 113
DER-1 t1.jsonl accept/run 25 reject 12
DER-2 all accept/run 0 reject 0
DER-2 t1.jsonl accept/run 0 reject 0
DER-3 all accept/run 0 reject 0
DER-3 t1.jsonl accept/run 0 reject 0
INV-2 all accept/run 0 reject 0
INV-2 t1.jsonl accept/run 0 reject 0
GIVE-2 all accept/run 1 reject 1
GIVE-2 t1.jsonl accept/run 1 reject 1
CALL-6 all accept/run 42 reject 22
CALL-6 t1.jsonl accept/run 17 reject 11
REL-4 all accept/run 0 reject 0
REL-4 t1.jsonl accept/run 0 reject 0
PRF-1 all accept/run 20 reject 22
PRF-1 t1.jsonl accept/run 2 reject 0
```

`python3 .github/check-spec-next.py` validates the form of every ledger entry (the ready lines were validated by
appending them to `t1.jsonl` in a scratch copy and running it), and the ledger test judges each entry's target under
the draft's rules. The mechanism counts of section 3 count the ledger's rejecting `renumbered` entries by the
mechanism sentence of their `why`.

## 9. What this record does not settle

- Whether C3 and C4 accept the 21 reject-to-accept existing cases and the 6 new accept cases of the transfer
  examples (section 4): they are readings of the draft text until #796 answers C4's sources by C3's derivation.
- Which `if` tests of the accept cases [OP-5] rejects under the new derivation (section 3).
- Whether `ent1-neg-generic-transitive-callee-postconditions` is reported at the subscript or at `relay`'s return: both
  are semantic-stage rejections, and [DIAG-4] orders them; its target is [REL-6].
