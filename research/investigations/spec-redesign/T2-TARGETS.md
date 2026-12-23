# RANGE cases (T2): targets, the lines the draft compiler does not reach, and hand-offs

Item 482 (T2) gave the cases whose first cited rule is a RANGE rule their target
verdicts under `spec/next/`: the relation language of chapter 10 ([REL-1] to
[REL-6], [MSR-3]), the state of chapter 11 ([STATE-3] to [STATE-5]), the one
derivation with its two ceilings ([DER-1], [DER-2], [DER-3]), the certificate
rules ([PRF-1], [PRF-2], [PAR-3]) and the operation table's domains ([OP-17],
[OP-18]). It serves the checker blocks C2 (state), C3 (derivation), C4 (fact
sources), C5 (relation language), C6 (certificates), C8 (redundancy) and C12
(diagnostics), and the T items that take the hand-off lists of section 8. It
states what each line rests on; it is not an implemented capability and no
specification rule is stated here. It is deleted with `spec/next/` at the
switch (item 480, C13), like `T5-TARGETS.md`.

Line numbers are those of `spec/next/kernel-spec.md` at the commit this record
is committed with ([REL-5] at 1560, [REL-6] at 1571, [STATE-3] at 1592,
[STATE-4] at 1626, [STATE-5] at 1637, [DER-1] at 1648, [DER-2] at 1660,
[DER-3] at 1666, [PRF-2] at 1693, [PAR-3] at 1736, [OP-17] at 1072) and of the
active `spec/kernel-spec.md` (RANGE-3's ceilings at 4825).

## 1. What this item's ledger file holds

The owner assigned each case to the family of its first cited rule (questions
`case-ownership`, option 1). 227 cases of `tests/conformance/manifest.jsonl`
cite a RANGE rule first (RANGE-1 120, RANGE-2 79, RANGE-3 18,
RANGE-4 5, RANGE-5 5): 128 reject, 79 accept and 20 run
cases. 373 cases cite a RANGE rule somewhere; the other 146 have
another family's rule first and are handed off in section 8. None of the 227
cites a SNAP or HOLD rule (0 found by a script over the manifest).

203 of the 227 owed a ledger entry before this item: 147 cite an id with
several destinations (RANGE-1 splits by the part of the old rule), and the other
56 map without ambiguity but reject at an id that the rule map renames
(RANGE-3 to [DER-1], RANGE-4 to [PRF-2], RANGE-5 to [PAR-3], OP-2 to [OP-17]), so
the case's reject rule is not among its mapped rules. The other 24 map
without ambiguity and keep their verdict, so `spec/next/README.md` gives them
no entry (section 1.1).

The 227 cases divide into four sets, which total 230: three ids are in two.
`range2-neg-free-empty-requirement` has the ledger entry the draft front end
reaches and the ready line of group G. For
`range5-neg-nested-access-outer-element` and
`range5-neg-order-changed-old-inverse` the ledger entry of each holds the
rejection the draft compiler reaches, since the draft front end still judges
`apart` by the active rules, and its ready line (section 5, group F) holds the
acceptance the redesigned rules give; the ledger holds only targets the draft
compiler reaches (decision the-ledger-holds-only-targets-the-draft-reaches), so
the line waits until the new checker's permission is wired into the front end
and then replaces the entry. Every other id is in exactly one set:

| Set | Cases | Where |
| --- | --- | --- |
| entry in `tests/conformance/next/ledger/t2.jsonl`, reached by the draft compiler | 128 | the ledger |
| ready line in section 5, a target the draft compiler does not reach | 77 | this record |
| pending line in section 6, no target yet | 1 | this record |
| not owed, unchanged | 24 | neither |

`t2.jsonl` also holds 9 new cases whose verdict the draft compiler
reaches, and section 5 holds 8 new cases whose verdict it does not:
137 entries in the file and 85 ready lines in all. A
one-off script over the manifest, `t2.jsonl` and this record (not kept) checked
the partition before groups F and G were added: an id was in at most one of the three
places, and the 227 family ids were all in exactly one set.

Every entry's target is reached by the draft compiler: the test
`the_ledger_reaches_its_target_under_the_draft_rules` runs each entry's source
under the draft rules and prints `entry <id> ok`; it reaches a target when the
target rule is among the destinations of the rule the compiler cites, so a
target that the draft compiler cites under the old id only is not reached
unless the map sends that id to it. The owner's rule (question words of the
item, as item 485 applied it) puts a target that today's compiler does not
reach, which the test would fail, in section 5 as a ready line and not in the
file. Fast run 47822921655 (the ledger test on commit
`e3ed6e22ac79bee665d94ceca25cb84d11f15c41`, which held every candidate) reported
99 of 1374 entries failing, among them the 81 ready lines of section 5; the 18
others were calibration entries of the atom ceiling that are not in the file
(section 4).

### 1.1 The not owed cases

`range2-pos-fill-contents`, `range3-pos-second-round-instance`, `range5-pos-unaccessed-reference-argument`, `range2-pos-fill-segments`, `range2-pos-place-back-value`, `range2-pos-take-back-prefix`, `range2-pos-match-deref-scalar-read`, `range2-pos-match-deref-struct-read`, `range2-pos-match-borrow-scalar-read`, `range2-pos-match-borrow-struct-read`, `range2-pos-match-deref-field-read`, `range3-pos-reads-apart-at-two-positions`, `range3-pos-sibling-field-write-keeps-fact`, `continue-pos-range-edge`, `range2-pos-unexposed-binding-survives-atomic`, `range2-neg-joined-value-bypassed-join-index`, `range2-neg-replaced-binding-written-through-reference-index`, `range2-pos-replaced-binding-written-through-reference`, `range2-pos-joined-reference-write-keeps-unrelated-facts`, `range2-pos-joined-reference-call-keeps-unrelated-facts`, `range2-neg-joined-reference-index-past-one-member`, `range2-neg-joined-reference-index-write-past-one-member`, `range2-pos-joined-reference-index-inside-every-member`, `range2-pos-joined-value-bypassed-join-in-range`.

All 24 are accept or run cases whose cited ids each have one
destination (RANGE-2 retires and sends nothing, RANGE-3 goes to [DER-1],
RANGE-5 to [PAR-3]), or reject cases at [OP-4], which the map keeps. Their
verdicts stay. The accept and run cases among them are in the redundancy list of section 3.

### The conclusion's section 6 kinds

| Conclusion section 6 kind | Class used here | Cases |
| --- | --- | --- |
| reject to accept: a relation shape the old rules refused | `relation-shape-widened` | 6 ready lines, one of which stays a rejection (section 4) |
| reject to accept: the one derivation proves what the old steps did not, an obligation with 'or' | `derivation-stronger`, and `relation-shape-widened` for the 'or' | `range2-neg-ordinary-variable-product`, `range2-neg-ordinary-signed-division`; `range2-neg-ordinary-disjunction` |
| reject to accept: a value neither moved nor written no longer loses its facts | `transfer-keeps-facts` | `range2-neg-exposed-binding-atomic` |
| accept to reject: a test that is now provable (kind 1, the redundancy rule) | `now-redundant` | none (section 3) |
| accept to reject: over the ceiling (kind 2) | `over-ceiling` | the ceiling cases of section 4; no N exists |
| accept to reject: the eight items left behind (kind 3, which must be zero) | none | none (section 3) |
| accept to reject: `std::snapshot` or a `held` clause (kind 4) | none | none (section 1) |
| rule ids change | `renumbered` | 128 entries and 65 ready lines |

## 2. How the targets were found

The target of a case is its manifest verdict read under the draft, case by
case, in three steps.

1. The rule map (`spec/next/rules/10.tsv`, `11.tsv`) sends each cited id to its
   destinations: RANGE-1 to [REL-1], [REL-2], [REL-3], [REL-4], [REL-5], [MSR-3]
   and [STATE-3] by the part of the old rule; RANGE-2 retires (no function takes
   part or not in a range judgment, so there is no 'trigger'); RANGE-3 to
   [DER-1]; RANGE-4 to [PRF-2]; RANGE-5 to [PAR-3]; OP-2 to [OP-17]. A case that
   cites such an id gets `rules`, the destinations of the parts it exercises.
2. A case that rejects keeps its verdict when the draft judges the program as
   the manifest does, and the rule it cites is the draft rule that owns the
   failing judgment. [DER-1] and [DER-2] reject nothing themselves ("Rejection:
   none"), so a failed range obligation is rejected by the rule whose place
   owes the instance: [REL-6] for the instances of the place table (a call's
   requirement, an exit's postcondition, a loop header's invariants, a
   written invariant), [REL-5] for a relation that is not formed, [OP-17] for
   an operation's domain, [OP-4] for a subscript's bounds, [PAR-3] for a
   separation certificate, [PRF-2] for a named step's lookup or arity.
3. A case whose program the draft judges differently is a verdict change:
   section 4 gives the rule the program meets, the conclusion section 6 kind,
   and the compiler-independent reading.

The draft compiler is the active compiler with the draft's destination map, so
it cites the old ids. A target is therefore reached only where the map sends
the old id to it: RANGE-1 reaches [REL-5] but not [REL-6], and RANGE-3 reaches
only [DER-1], a rule that rejects nothing. The 58 rejects at [REL-6] that cite
RANGE-3 today, the 6 at [REL-5] (five cite MSR-3, one RANGE-3), and the verdict
changes are in section 5 for this reason, not because their target is uncertain. The
reached outcomes of fast run 47822921655 for the ready lines of section 5:

| Target | Reached by the draft compiler | Lines |
| --- | --- | --- |
| reject REL-6 | reject RANGE-3 | 62 |
| accept | reject RANGE-1 | 5 |
| reject REL-5 | reject MSR-3 | 5 |
| accept | reject OP-2 | 2 |
| accept | reject RANGE-3 | 2 |
| reject REL-6 | reject RANGE-1 | 2 |
| accept | reject FN-8 | 1 |
| reject REL-5 | reject RANGE-3 | 1 |
| reject REL-6 | accept | 1 |

## 3. Kinds 1, 3 and 4

**Kind 1 (a test or certificate that is now provable).** The family's accept
and run cases hold 42 cases with an `if`, `value_if` or `else if`
condition and 3 with a written `use` step, found by a script over the
sources. An [OP-5] rejection needs the condition decided by the basis [DER-3]
(the theory step alone, with no instance, definition, join probe or split), a
certificate [PRF-1] needs its target decided by the same basis. Each condition
was read against the facts in its state: a length of a slice parameter that no
requirement fixes (`0_u64 < cells^.len`, `e < out^.len`, `at < targets^.len`), a
call result or a value the program loads from storage (`got != 7_u64`, `x != y`,
`first != 0_u64`), a loop-carried value, or one of two ordered comparisons
(`d1 <= d2` then `d2 <= d1`), of which the second is not decided by the first.
None is decided by the basis. The result is none, with the list below as the
evidence; it rests on reading, since C8 does not exist, and it is not a claim
that C8 will not find one: C8 runs over the list at its merge (section 9).
Item 485's prototype, which shadows [OP-5] with the bounds alone over the whole
corpus (`T5-TARGETS.md`, section 3), lists eight accept cases that would be
rejected as decided and none of them has a RANGE rule first (`T5-TARGETS.md`,
section 5).

The conditions of the new ceiling cases (`rel6-pos-instances-at-the-ceiling` and
its three siblings: `if cells^[k] > 5_u64` after a requirement `cells^[k] == 0_u64`
for every k) are decided only by forming the fact's instance at k, which the
basis excludes, so they are not redundant by [DER-3]; this is the rule's own
remark that a derivation made stronger decides no further redundancy.

Cases with a condition: `range2-pos-fill-contents`, `range3-pos-ordinary-loop-invariant`, `range4-pos-written-instances`, `range5-pos-scatter-through-left-inverse`, `range5-pos-level-cascade`, `range5-pos-children-fresh-values`, `range3-pos-second-round-instance`, `range5-pos-stored-inverse-field`, `range5-pos-shared-store-across-variants`, `range2-pos-fill-segments`, `range3-pos-postcondition-producer`, `range3-pos-routed-postcondition`, `range3-pos-result-list-postcondition`, `range2-pos-reference-postcondition`, `range2-pos-match-deref-scalar-read`, `range2-pos-match-deref-struct-read`, `range2-pos-match-borrow-scalar-read`, `range2-pos-match-borrow-struct-read`, `range2-pos-match-deref-field-read`, `range1-pos-generic-instance`, `range1-pos-aggregate-entry-value`, `range1-pos-aggregate-filled-bool`, `range3-pos-ok-routed-postcondition`, `range4-pos-generic-use`, `range1-pos-generic-unformed-postcondition`, `range3-pos-reads-apart-at-two-positions`, `range3-pos-sibling-field-write-keeps-fact`, `range5-pos-paged-certified-scatter`, `range5-pos-slots-window-scatter`, `range5-pos-scatter-through-slots-reference`, `range5-pos-scatter-through-paged-reference`, `range3-pos-ordinary-conjunction`, `range1-pos-equality-nongeneric`, `range2-pos-boxed-header-inline-subscript`, `range2-pos-boxed-dispatch-loop`, `range1-pos-variant-bool-operand`, `range2-pos-callee-length-unchanged-keeps-loop-bound`, `range2-pos-joined-reference-write-keeps-unrelated-facts`, `range2-pos-joined-reference-call-keeps-unrelated-facts`, `range2-pos-joined-reference-index-inside-every-member`, `range2-pos-joined-value-bypassed-join-in-range`, `range2-pos-call-nested-segment-slice-keeps-sibling-field`.

Cases with a `use`: `range4-pos-written-instances`, `range4-pos-generic-use`, `range4-pos-use-in-local-invariant`.

**Kind 3 (left behind among the eight items).** None. The three examples that
concern this family are accepted by the new rules and have an accept case: a
term constant beyond i128 (#213, `rel2-pos-term-product-beyond-i128` and
`rel2-pos-term-product-leaves-i128`), a constant factor folded in parentheses
(#218, `rel2-pos-constant-factor-from-a-folded-product`) and a guard that reads
a struct's integer field (#148, `rel6-pos-guard-reads-a-struct-field`). The
text of the eight is in the conclusion block of item 352, which exceeds what
the query tool can read, so the count rests on these three cases and on
`T5-TARGETS.md`, section 2, which places items 1, 2, 3, 4 and 6 in the
operation table.

**Kind 4 (`std::snapshot`, a `held` clause).** None: no case of the family
cites SNAP or HOLD.

## 4. Verdicts that change

8 cases change from reject to accept, one more case stays a rejection under another rule and for
another reason, and one case is owed with no target (section 6). Each reads the
draft's text; none is run, since C2 to C5 do not exist.

| Case | Today | Target | Class | Ground |
| --- | --- | --- | --- | --- |
| `range1-neg-function-signature`, `range1-neg-signature-postcondition` | reject RANGE-1 | accept | `relation-shape-widened` | `contract_block` takes a range clause in every function signature [REL-1] and the place table has no row that excludes an interface member's signature [REL-3] |
| `range1-neg-postcondition-consumed-parameter` | reject RANGE-1 | accept | `relation-shape-widened` | a parameter passed by value is read as the value its caller passed, the places below it included [MSR-3]; the returned `move cells` is that value [STATE-3] |
| `range1-neg-equality-bool-disequality` | reject RANGE-1 | accept | `relation-shape-widened` | `!=` between two values of a non-integer equality type is the negation of the value equality [REL-1] |
| `range2-neg-ordinary-disjunction` | reject FN-8 | accept | `relation-shape-widened` | a disjunctive requirement is one relation [REL-1]: the range fact says every element differs from 2, so the read `xs^[0]` gets `x != 2`, and the derivation finds `x < 2` or `x > 2` negated contradictory with it [DER-1 step 3]. This is the section 5 example `range2-neg-ordinary-disjunction` of the conclusion. Pair: `rel6-neg-disjunction-not-derived` (the fact is `!= 3`, so the requirement is not derived, [REL-6]) |
| `range2-neg-ordinary-variable-product` | reject OP-2 | accept | `derivation-stronger` | the fact `xs^[k] == 2` is instanced at the read `xs^[0]` [DER-1 step 1], so both operands are 2 and the `*` row's domain holds at the corner products [OP-17, OP-18] |
| `range2-neg-ordinary-signed-division` | reject OP-2 | accept | `derivation-stronger` | as above with 1; the signed `/` row's domain is a relation over those values [OP-17] |
| `range2-neg-exposed-binding-atomic` | reject RANGE-3 | accept | `transfer-keeps-facts` | the walk forgot an exposed binding at an atomic statement; a write removes no fact and the atomic statement writes only the shared object it holds [STATE-3], so `n == 0` holds at the call and the instance over `0..n` is vacuous |
| `range1-neg-payload-binder-written-clause` | reject RANGE-1 | reject REL-6 | `relation-shape-widened` | the payload binder's referent is a read [STATE-3, REL-2], so the clause is formed [REL-5]; the invariant is owed at the loop's base input and no fact bounds the payload [REL-6] |

The remaining cases of the old RANGE-1 rejections stay rejections at [REL-5]
(`range1-neg-call-in-term`, `-define-nonlinear-*-index`, `-equality-float-struct`,
`-index-below-element`, `-noninteger-field`, `-three-binders`,
`-vacuous-*`): each fails a condition of [REL-5], so the formation rule rejects.

The four cases that item 485 handed to this item as 'reject to accept by the
shadow' (`T5-TARGETS.md`, section 5) were read against the draft text.
`range2-neg-ordinary-signed-division` is the first row above. The other three,
`range1-neg-payload-binder-referent-unproved`,
`range1-neg-per-conclusion-payloads-unproved` and
`range3-neg-variant-not-guard-owed`, stay rejections at [REL-6]: this item did
not run the prototype, and reading each program against the draft, the failing
obligation is the caller's call to `follow` or `walk`, whose requirement has a
conclusion for a Branch element, or for a Next at the last step, that no fact of
the caller states, so the instance is not derived at the call [REL-6].

**Ceilings.** There is no N. The owner's answer `limit-outcome` of item 450
(`research/investigations/derivation-ceiling/DESIGN.md`, 'What the owner
chose') keeps the two structural ceilings of the problem [DER-2]: 4096 atoms and
256 instances of one fact. A required obligation over a ceiling rejects under
its own rule, [REL-6] for an instance of the place table, with the disposition
over a ceiling. The target of each ceiling case is counted from [DER-2]'s and
[DER-1] step 1's text over the case's source, as the rows below say; the active
compiler, which counts the same ceilings under the active text (RANGE-3,
`spec/kernel-spec.md` line 4825), is not the source of any target. It served
only to see that a case lies near its ceiling, and its rejects cite RANGE-3,
which the draft maps to [DER-1], so every reject of a ceiling is a ready line
of section 5.

**The atoms pair.** `rel6-pos-atoms-within-the-ceiling` and
`rel6-neg-atoms-past-the-ceiling` are one program at array lengths 300 and 4097:
a function whose array `targets[0]` is filled with `value` calls a function that
requires `targets^[k][N-1] == expected`. The owed read of the last element
selects the fill fact, whose one instance has a conclusion for each element
([DER-1] step 1), each conclusion comparing the filled element of the call's
result with the value's element. [DER-2]'s text does not fix what an atom is:
[REL-1] says an atom is a comparison, [DER-2] counts a problem 'after step 2
adds every definition', [DER-1] puts the range of each value's type into the
problem, and the design and the active compiler count values. The pair holds
under every reading, by bounds that do not depend on which is taken:

- Narrowest reading (an atom is a comparison; type ranges and definitions are
  not counted): one atom for each element, the conclusion. The reject's problem
  holds at least 4097 atoms, over the ceiling whichever wider reading is taken,
  so the requirement owed at the call rejects at [REL-6] with the disposition
  over a ceiling.
- Widest reading (every read an atom, every value's type range two comparisons,
  definitions counted): for each element three reads (the call result's element,
  the value's element, and the element of the copy of the argument's value that
  the active rules define and the draft's [CALL-6] does not need), two range
  comparisons for each of the three `u8` values (6), the conclusion (1) and the
  copy's definition (1): 11, bounded by 12. The rest of the problem (the owed
  binder, the window's length, the expected value, the facts' literals) is at
  most 100. The accept's problem holds at most 12 * 300 + 100 = 3700 atoms,
  inside the ceiling; the instance is formed and the requirement derived.

The two lengths are not neighbours for this reason. A pair exactly at 4096 and
4097 needs the text to name what an atom is, and C3 writes it then (an
observation of this item).

The active compiler is not the source of a target. It was used only to see that
it agrees with the two targets: a grid of lengths of this one source in fast
runs 47828550288, 47828962686 and 47830945419 showed that it accepts every
length up to 1363 (300 included) and rejects every length from 1364 on, with
RANGE-3; the reject side rests on the bounds above. The grids are not kept.


| Pair | Accept | Reject | Where |
| --- | --- | --- | --- |
| 4096 atoms of one problem | `rel6-pos-atoms-within-the-ceiling` (an array of 300 elements, at most 3700 atoms under the widest reading) | `rel6-neg-atoms-past-the-ceiling` (4097 elements, at least 4097 under the narrowest) | accept in the ledger, reject in group D |
| 4096 atoms, an aggregate equality over a range of 10^9 elements | `range3-pos-vacuous-aggregate-expansion` (the empty range forms no instance, though the array has 4097 elements; not owed) | `range3-neg-aggregate-atom-ceiling` (at least 10^9 atoms under every reading) | group D |
| 256 instances of one fact | `rel6-pos-instances-at-the-ceiling` (255 guarded reads of `cells^[j]` for j = 0 to 254 and the owed binder: 256 values) | `rel6-neg-instances-past-the-ceiling` (256 guarded reads and the owed binder: 257) | accept in the ledger, reject in group D |
| 256 instances over two rounds | `rel6-pos-instances-of-two-rounds-at-the-ceiling` (127 guarded reads and the owed binder: 128 tuples of `known` in the first round, as many more in the second through `cells^[next^[k]]`: 256) | `rel6-neg-instances-of-two-rounds-past-the-ceiling` (128 guarded reads: 129 and 129, 258) | accept in the ledger, reject in group D |

## 5. Ledger lines the draft compiler does not reach

A ready line is written as the ledger would hold it. It moves into
`tests/conformance/next/ledger/t2.jsonl` when the block named in its last
column of the table below merges, and the case moves with it: the new cases'
sources are already in `tests/conformance/next/cases/`. The ledger test is not
changed. Ground of every line: the line's `why`.

| Group | Lines | Block that moves them | What the block does |
| --- | --- | --- | --- |
| A, reject at [REL-6] | 58 | C5 (the place table's owed instances), on C3's derivation | cites [REL-6] for an owed instance that the derivation does not derive, in place of RANGE-3 |
| B, reject at [REL-5] | 6 | C5 (formation: condition 2's entry former and condition 7's selected exit) | cites [REL-5] in place of MSR-3 or RANGE-3 |
| C, verdict changes | 9 | C5 for the shapes (signature, consumed parameter, Bool `!=`, payload referent), C3 for the derivation, C2 for the facts that a write no longer removes | admits what the old rules refused |
| D, over a ceiling | 4 | C3 (the ceilings of [DER-2]) with C12 (the disposition over a ceiling) | rejects at [REL-6] naming the ceiling |
| E, new cases | 5 | C5 for #213's exact folding of constant expressions and #148's guard read, C3 for #218's constant factor | |
| F, a certificate the new rules hold | 1 | the wiring of C9 (the overlap permission) into the draft front end | judges [PAR-3]'s obligation over complete paths [OWN-7]; its ledger entry is replaced, not added |
| G, a rejection's rule | 1 | item 1664 (the new checker deciding a function that states a range fact) | cites [REL-6] for the requirement of `free_empty`'s record in place of OP-14; its ledger entry is replaced, not added |

### Group A: reject at [REL-6] (58)

```jsonl
{"id": "continue-neg-range-edge", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range1-neg-payload-binder-referent-unproved", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "STATE-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others."}
{"id": "range1-neg-per-conclusion-payloads-unproved", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others."}
{"id": "range2-neg-break-state", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-3", "REL-6", "STATE-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; INV-1 splits among REL-3, REL-6, STATE-5 and others."}
{"id": "range2-neg-call-formal-row-not-narrowed", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "EFF-2", "EFF-5", "FN-4", "FN-5", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; EFF-2 splits among EFF-2, GRAM-13 and SCOPE-3."}
{"id": "range2-neg-call-last-covers-successive-removals", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-2", "MSR-3", "DER-1", "EFF-5", "WIN-2", "OP-10", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; FN-9 splits among REL-1, REL-6, REL-5, MSR-3 and others."}
{"id": "range2-neg-call-page-forgets-logical-elements", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-2", "REL-4", "DER-1", "EFF-5", "OWN-7", "REF-4", "TYPE-12", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; REF-4 splits between REF-4 and TYPE-12."}
{"id": "range2-neg-call-slice-keeps-range-index-barrier", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "DER-1", "EFF-5", "OWN-7", "REF-4", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; REF-4 splits between REF-4 and TYPE-12."}
{"id": "range2-neg-call-writes-element-length", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-2", "DER-1", "EFF-5", "OP-10", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; MSR-2 retires."}
{"id": "range2-neg-call-writes-observed-field", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "EFF-5", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-call-writes-whole-element", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "EFF-5", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-copy-is-not-its-source", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-1", "TYPE-12", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; OWN-1 splits among OWN-1, TYPE-12, OWN-16, OWN-17 and FN-2."}
{"id": "range2-neg-exposed-binding-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REF-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-fill-overwritten", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OP-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-header-forgets-later-writes", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-header-forgets-variants", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-joined-element-reference-written-field", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REF-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-binder-copy", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-1", "TYPE-12", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; OWN-1 splits among OWN-1, TYPE-12, OWN-16, OWN-17 and FN-2."}
{"id": "range2-neg-match-borrow-scalar-call", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-borrow-scalar-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-borrow-struct-call", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-borrow-struct-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-deep-field-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-field-call", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-field-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-scalar-call", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-scalar-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-struct-call", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-match-deref-struct-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-13", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-operation-ishr-unnarrowed", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "OP-17", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; ENT-3.S7 -> OP-17."}
{"id": "range2-neg-place-back-value", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OP-10", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range2-neg-take-back-transfer-mutated", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "OP-10", "SET-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-bool-tag", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-bool-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-enum-tag", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-filled-enum", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-filled-struct", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "MSR-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-float-struct", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "OP-16", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-aggregate-noncopy", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-backedge-unproved", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-bound-written-through-reference", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range3-neg-call-without-fact", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-callee-entry-relation", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range3-neg-copy-does-not-see-later-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "OWN-1", "TYPE-12", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; OWN-1 splits among OWN-1, TYPE-12, OWN-16, OWN-17 and FN-2."}
{"id": "range3-neg-entry-unproved", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-generic-instance-postcondition", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1."}
{"id": "range3-neg-grouping-not-fresh", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-overlapping-field-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range3-neg-postcondition-at-propagated-exit", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-1", "REL-6", "MSR-3", "REL-5", "ERR-3"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1; FN-9 splits among REL-1, REL-6, REL-5, MSR-3 and others."}
{"id": "range3-neg-postcondition-at-return", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-reads-apart-in-one-arm", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-result-list-other-ordinal", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-3", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; CALL-4 -> REL-3 (the result binders are roots)."}
{"id": "range3-neg-routed-fact-in-other-arm", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1."}
{"id": "range3-neg-routed-postcondition-at-return", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-1", "REL-6", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1; FN-9 splits among REL-1, REL-6, REL-5, MSR-3 and others."}
{"id": "range3-neg-strided-reads", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-3 -> DER-1."}
{"id": "range3-neg-unrelated-formal-index-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "EFF-2", "FN-4", "FN-5", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; EFF-2 splits among EFF-2, GRAM-13 and SCOPE-3."}
{"id": "range3-neg-unrelated-formal-range-write", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-2", "DER-1", "EFF-2", "FN-4", "FN-5", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-2 retires: no function takes part or not; RANGE-3 -> DER-1; EFF-2 splits among EFF-2, GRAM-13 and SCOPE-3."}
{"id": "range3-neg-variant-not-guard-owed", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "DER-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-6. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv); RANGE-3 -> DER-1; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others."}
```

### Group B: reject at [REL-5] (6)

```jsonl
{"id": "range1-neg-entry-loop-invariant", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-1", "REL-3", "REL-4", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv)."}
{"id": "range1-neg-entry-own-postcondition", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-1", "REL-3", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv)."}
{"id": "range1-neg-entry-own-requirement", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-1", "REL-3", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv)."}
{"id": "range1-neg-entry-readonly-parameter", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-1", "REL-3", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv)."}
{"id": "range1-neg-entry-requirement-written-parameter", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-1", "REL-3", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-1 splits by line part across REL-1 to REL-5, MSR-3 and STATE-3 (spec/next/rules/10.tsv)."}
{"id": "range3-neg-postcondition-no-selected-exit", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["DER-1", "REL-1", "REL-6", "MSR-3", "REL-5"], "class": "renumbered", "why": "Only the cited rule ids change (conclusion section 6, the rule numbers a rejection cites change); the verdict stays a rejection and the manifest's reason holds under the draft: the rejection is at REL-5. Rule map: RANGE-3 -> DER-1; FN-9 splits among REL-1, REL-6, REL-5, MSR-3 and others."}
```

### Group C: verdict changes (9)

```jsonl
{"id": "range1-neg-equality-bool-disequality", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-3"], "class": "relation-shape-widened", "why": "`!=` between two values of an equality type that are not integers is the negation of REL-1's value equality, so it is admitted in every place; the old range relation admitted noninteger equality types only with `==`. Conclusion section 6: a reject-to-accept change, a relation shape the old rules refused."}
{"id": "range1-neg-function-signature", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-3"], "class": "relation-shape-widened", "why": "A range clause is admitted in every place of the place table, a function formal's contract included (RANGE-1 lines 2-4 merge into REL-3, and contract_block's requires_clause takes a range_clause in every function signature [REL-1]); the old refusal in an interface member's signature has no row. Conclusion section 6: a reject-to-accept change, a contract shape the old rules refused."}
{"id": "range1-neg-payload-binder-written-clause", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-4", "STATE-3", "REL-6"], "class": "relation-shape-widened", "why": "A payload binder's referent is a read like another: the referent of a payload binder that a selection binds through a reference is the scrutinee's read followed by the arm's payload step [STATE-3], and a read may begin at a binding live before the loop [REL-2, REL-3]. The old refusal of the referent in a written range clause (RANGE-1) has no row, so the clause is formed [REL-5]. The invariant `jump_to^ < n` is then owed at the loop's base input [REL-3], where no fact bounds the payload, so the derivation does not derive it and REL-6 rejects. The verdict stays a rejection; the cited rule and the reason change. Conclusion section 6: a relation shape the old rules refused is admitted."}
{"id": "range1-neg-postcondition-consumed-parameter", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-3", "MSR-3"], "class": "relation-shape-widened", "why": "A parameter passed by value is read as the value its caller passed, the places below it included [MSR-3], so `cells.inner[k]` in a postcondition names the value the caller passed; the returned `move cells` is that value [STATE-3], and the clause is derived at the exit [REL-6]. The old refusal of a written place through a consumed parameter has no row. Conclusion section 6: a reject-to-accept change, a contract shape the old rules refused."}
{"id": "range1-neg-signature-postcondition", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-3"], "class": "relation-shape-widened", "why": "As range1-neg-function-signature: ensures_clause takes a range_clause in every function signature [REL-1], and the postcondition row of REL-3 has no exception for an interface member. Conclusion section 6: a reject-to-accept change, a contract shape the old rules refused."}
{"id": "range2-neg-exposed-binding-atomic", "target": {"kind": "accept"}, "rules": ["REL-3", "REL-6", "DER-1"], "class": "transfer-keeps-facts", "why": "No place is a location that exposure turns on: `n` holds the value 0 on every path, the reference formed to it is never written through, and an atomic statement writes only the shared object it holds [STATE-3], so n == 0 holds at the call and the instance of `small` over 0..n is vacuous and derived [REL-6]. The old walk forgot exposed bindings at an atomic statement. Conclusion section 6: a reject-to-accept change, a value that is neither moved nor written no longer loses its facts."}
{"id": "range2-neg-ordinary-disjunction", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-6", "DER-1"], "class": "relation-shape-widened", "why": "A disjunctive requirement is one relation of the one language (REL-1: a truth row `bor` combines relations to any depth). The range fact makes every element differ from 2, so at the read xs^[0] the instance gives x != 2, and DER-1 step 3 finds `x < 2` or `x > 2` negated (x >= 2 and x <= 2) contradictory with it, so the requirement is derived at the call (REL-6). Conclusion section 6: a reject-to-accept change, an obligation with 'or'."}
{"id": "range2-neg-ordinary-signed-division", "target": {"kind": "accept"}, "rules": ["OP-17", "REL-3", "DER-1"], "class": "derivation-stronger", "why": "The fact xs^[k] == 1 is instanced at the read xs^[0] (DER-1 step 1), so x == 1 and y == 1; the signed `/` row's domain (b != 0, and a != m or b != -1 [OP-17]) is a relation over those values and the derivation derives it, where the old walk handed over only a domain without a disjunction. Conclusion section 6: a reject-to-accept change, the one derivation proves what the old steps did not."}
{"id": "range2-neg-ordinary-variable-product", "target": {"kind": "accept"}, "rules": ["OP-17", "REL-3", "DER-1"], "class": "derivation-stronger", "why": "The fact xs^[k] == 2 is instanced at the read xs^[0] (DER-1 step 1), so x == 2 and y == 2, and the `*` row's domain is derived when the four products of the operands' intervals [OP-18] lie in the type's range [OP-17], with no 'range term' shape to meet. Conclusion section 6: a reject-to-accept change, the one derivation proves what the old steps did not."}
```

### Group D: over a ceiling (4)

```jsonl
{"id": "range3-neg-aggregate-atom-ceiling", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "DER-1", "REL-6"], "class": "over-ceiling", "why": "The owed obligation is the callee requirement's instance at the call [REL-3, REL-6], an aggregate equality of 10^9 elements whose projections form more than 4096 atoms, so its problem is over the atoms' ceiling [DER-2]. An outcome over a ceiling is not proved: a required obligation over a ceiling rejects under its own rule, REL-6, with the disposition over a ceiling [DER-2, DIAG-1]. Conclusion section 6, kind 2 (over the ceiling): there is no N; the ceilings are DER-2's 4096 atoms and 256 instances of one fact (research/investigations/derivation-ceiling/DESIGN.md, 'What the owner chose')."}
{"id": "rel6-neg-atoms-past-the-ceiling", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-2", "REL-6"], "class": "new-case", "why": "The control of rel6-pos-atoms-within-the-ceiling: the array has 4097 elements, so the one instance of the filled fact that the owed read selects has 4097 conclusions, and under the narrowest reading of 'atom' (an atom is a comparison [REL-1], type ranges and definitions not counted) each conclusion is one atom, so the problem holds at least 4097 atoms after step 2, and more under every wider reading. The outcome is over a ceiling [DER-2], which is not proved, and the requirement owed at the call rejects under its own rule, REL-6, with the disposition over a ceiling [DER-2, DIAG-1]. The active compiler rejects it at RANGE-3, which the draft maps to DER-1 and not to REL-6."}
{"id": "rel6-neg-instances-of-two-rounds-past-the-ceiling", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-2", "REL-6"], "class": "new-case", "why": "The control of rel6-pos-instances-of-two-rounds-at-the-ceiling: 128 guarded reads give 258 tuples across the two rounds, past the ceiling, so the obligation is over a ceiling and REL-6 rejects."}
{"id": "rel6-neg-instances-past-the-ceiling", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["DER-2", "REL-6"], "class": "new-case", "why": "The control of rel6-pos-instances-at-the-ceiling: 256 guarded reads and the owed read select 257 values, one past the ceiling, so the obligation is over a ceiling, which is not proved, and REL-6 rejects with the disposition over a ceiling [DER-2, DIAG-1]."}
```

### Group E: new cases (5)

```jsonl
{"id": "rel2-neg-constant-factor-past-the-bound", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-2", "REL-3", "REL-6"], "class": "new-case", "why": "The control of rel2-pos-constant-factor-from-a-folded-product: the held bound is 11 instead of 10, six times which is 66, so the requirement is not derived at the call and REL-6 rejects."}
{"id": "rel2-neg-term-product-beyond-i128", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-2", "REL-3", "REL-6"], "class": "new-case", "why": "The control of rel2-pos-term-product-beyond-i128: the same bound read the other way, result >= (2^64-1)(2^63-1), which no u64 result meets, so the postcondition is not derived at the return and REL-6 rejects. Main saturates the bound to 2^63-1 and accepts it."}
{"id": "rel2-pos-term-product-beyond-i128", "target": {"kind": "accept"}, "rules": ["REL-2", "REL-3", "REL-6"], "class": "new-case", "why": "Conclusion section 5 and item 213: a constant expression folds to one mathematical integer exactly, with no bound on its size [REL-2]. The bound (2^64-1)*((2^64-1)*1) - (2^64-1)*(2^63*1) is (2^64-1)(2^63-1), about 1.7e38, although the intermediate product leaves i128, and every u64 result is at most that bound, so the postcondition is derived at the return [REL-6]. Main saturates the bound to 2^63-1 and rejects it."}
{"id": "rel6-neg-guard-reads-a-struct-field-digit-zero", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-1", "REL-3", "REL-6"], "class": "new-case", "why": "The control of rel6-pos-guard-reads-a-struct-field: the same postcondition, the body stores the digit 0, so the conclusion fails wherever the guard holds, the instance is not derived at the exit and REL-6 rejects."}
{"id": "rel6-pos-guard-reads-a-struct-field", "target": {"kind": "accept"}, "rules": ["REL-1", "REL-3", "REL-6"], "class": "new-case", "why": "Item 148: a guard reads the struct's integer field count through the written reference, a read like any other [REL-2], so the postcondition `forall leading(k in 0..1) when 0 < decimal^.count: 1 <= decimal^.digits[k]` is formed and derived at the exit, where the body stores the digit 1 [REL-6]. The active rule refuses the guard at decimal^.count."}
```

### Group F: certificates the new rules hold (2)

Each case's ledger entry stays until the wiring, with the reached rejection and a
[PAR-3] obligation pair that records the two checkers' verdicts; this line then
replaces it.

```jsonl
{"id": "range5-neg-nested-access-outer-element", "target": {"kind": "accept"}, "rules": ["PAR-3", "OWN-7", "REL-1", "REL-3", "REL-2"], "class": "derivation-stronger", "why": "Two iterations write rows^[0].entries[i] and rows^[0].entries[j]: complete paths that differ in their last subscript [OWN-7], so the places are disjoint wherever i != j, and the one derivation proves PAR-3's obligation with no step, so the certificate holds. The active rule records only the outermost element, rows^[0], which both iterations reach, and rejects. Conclusion section 6: a reject-to-accept change, the one derivation proves what the old steps did not."}
{"id": "range5-neg-order-changed-old-inverse", "target": {"kind": "accept"}, "rules": ["PAR-3", "PAR-4"], "class": "derivation-stronger", "why": "Every iteration writes the one constant 0 to `normal_y`, a mark [PAR-4], so two iterations that name one target are a pair of accumulating accesses of one cell, which PAR-3 admits beside disjoint ones; the inverse the changed `order` no longer has is not needed. par3-neg-order-changed-distinct-values, whose iterations write their own numbers, keeps the case's point. Conclusion section 6: a reject-to-accept change; accumulation by values is the redesign's own rule."}
```

### Group G: an empty window's requirement (1)

The case's ledger entry stays, with the reached rejection and an obligation pair
that records the two checkers' rules, until the new checker decides a function
that states a range fact; this line then replaces it.

```jsonl
{"id": "range2-neg-free-empty-requirement", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-6", "PRE-1", "OP-17"], "class": "renumbered", "why": "free_empty's domain is the requirement of its record, that the window's length is zero [OP-17, PRE-1]; the capacity fact says nothing of the length, so the call's instance is not derived and the rejection is REL-6's."}
```

## 6. Pending lines (no target yet)

This case is not in the ledger and is owed. A target is written when the named
text exists; both candidates are given.

| Case | Today | Candidate targets | Waits for |
| --- | --- | --- | --- |
| `range4-neg-own-loop-invariant` | reject RANGE-4 | reject PRF-2 as today (the name is found by neither lookup, because [PRF-2]'s lexical lookup finds the invariants of the loops that enclose the step, and the certified loop's own invariant is not one); or the lexical lookup finds the loop's own invariant, `done(i)` then reads the loop's own binder `k` before the loop and the relation is not derived (reject [PRF-1] or [REL-6]) | chapter 11 states whether 'each loop whose header encloses the step' includes the loop whose header holds the step; the sentence can be read both ways (observation of this item) |

## 7. The #211 red line

Item 211 ('the range proof no longer uses an old value that a reference write
changed') found two programs whose proof read a value a write through a reference
had changed (`research/investigations/range-walk-references/DESIGN.md`). The
cases that pin the fix must still be rejected by the checker that implements the
draft: the new design has one place concept, a whole assignment writes the same
place and there is no 'new storage' ([STATE-3]), a join passes the version of
the input taken ([STATE-4]) and a loop header gives each root one header version
([STATE-5]). Every case below keeps a reject target; the rule is the old rule's
renumbering (OP-2 to [OP-17]).

| Case | Today | Target | Where | Ground |
| --- | --- | --- | --- | --- |
| `range2-neg-replaced-binding-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-replaced-array-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-replaced-enum-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-replaced-in-one-arm-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-replaced-binding-written-through-copied-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-replaced-binding-written-through-reference-index` | reject OP-4 | reject OP-4 (unchanged, not owed) | not owed (unchanged) | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-rebound-reference-copy-written-struct` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-loop-rebound-reference-copy-written-struct` | reject OP-2 | reject OP-17 | ledger | [STATE-5]: a root has one header version for every iteration, a value of its own along a path that a step of the loop may write [STATE-5] |
| `range2-neg-loop-replaced-nested-binding-read-after-loop` | reject OP-2 | reject OP-17 | ledger | [STATE-5]: a root has one header version for every iteration, a value of its own along a path that a step of the loop may write [STATE-5] |
| `range2-neg-updated-binding-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-updated-affine-binding-written-through-reference` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a write, a whole assignment included, writes one place and gives its root a new version; no new storage exists, and the earlier value of the binding is not read back [STATE-3] |
| `range2-neg-revived-binding-keeps-moved-value` | reject OP-2 | reject OP-17 | ledger | [STATE-3]: a place given a value after a move holds that value; a consumed place is read nowhere [STATE-3] |
| `range2-neg-joined-reference-written-struct` | reject OP-2 | reject OP-17 | ledger | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-rejoined-reference-written-struct` | reject OP-2 | reject OP-17 | ledger | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-joined-reference-match-payload-written` | reject OP-2 | reject OP-17 | ledger | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-joined-reference-call-writes-struct` | reject OP-2 | reject OP-17 | ledger | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-joined-element-reference-written-field` | reject RANGE-3 | reject REL-6 | ready line (group A) | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-joined-reference-index-past-one-member` | reject OP-4 | reject OP-4 (unchanged, not owed) | not owed (unchanged) | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |
| `range2-neg-joined-reference-index-write-past-one-member` | reject OP-4 | reject OP-4 (unchanged, not owed) | not owed (unchanged) | [STATE-3], [STATE-4]: a write through a reference whose value is several paths gives each target root a new version under the condition that selects that target [STATE-3], and a join passes the version of the input taken [STATE-4] |

Each is a red line for the blocks that implement the state (C2) and the facts
that enter it (C4): a program that these blocks accept for one of the reject
cases above is a soundness defect, and the case is the witness. The positive
controls of the same item (`range2-pos-replaced-binding-written-through-reference`,
`range2-pos-joined-reference-write-keeps-unrelated-facts`,
`range2-pos-joined-reference-call-keeps-unrelated-facts`,
`range2-pos-joined-reference-index-inside-every-member`) keep their accept
verdict and are not owed.

## 8. Hand-off to the other T items

The 8 cases of the background's list: the manifest documents of
`ent2-neg-placement-indexed-writable-field`, `ent2-neg-placement-range-writable-field`, `ent2-neg-placement-page-writable-field`, `ent2-neg-placement-segment-writable-field`, `ent2-neg-placement-entries-writable-payload-field`, `ent2-neg-placement-moved-owned-integer-field`, `ent2-neg-indexed-writable-goal-datum`, `ent2-neg-indexed-aggregate-goal-datum`
say 'no RANGE-2 trigger', and their first rule is ENT-2, so they are T1's.
Under the draft there is no 'participation': a writable integer field under a
subscript is a value of the state ([STATE-3]) and the later read of it is the
value written, so the `OP-2` rejection each case pins is predicted to become an
accept. This item does not judge them (item 481, T1); it lists them as the
background asks.

The 146 cases that cite a RANGE rule but have another family's rule first
are listed by the T item that owns the family (question `case-ownership`,
option 1). The 'RANGE ids cited' column says which rule ids the case's new
`rules` must map: RANGE-1 splits by part (section 2), RANGE-2 retires, RANGE-3 to
[DER-1], RANGE-4 to [PRF-2], RANGE-5 to [PAR-3].

The 4096-expression-node pair of [REL-2] ('a relation is formed over at most 4096
expression nodes once its definitions are substituted'), whose old ceiling is
INV-1's and MSR-5's 4096 scheduled nodes (`spec/kernel-spec.md` line 4635), is
T3's (contracts and invariants): its accept holds 4096 nodes, its reject 4097,
and the reject's target is [REL-5] condition 1. It is listed here and not
written, because its source is a relation of that shape, not a RANGE case.

### T1 (ENT, MSR, CALL, GIVE): 7

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `ent5-neg-grow-capacity-dependent-range` | ENT-5 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `ent5-neg-grow-nested-old-capacity-range` | ENT-5 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `ent5-neg-grow-then-element-write-invariant` | ENT-5 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `ent5-pos-grow-nested-filled-range` | ENT-5 | RANGE-2, RANGE-3 | accept |
| `ent5-pos-grow-paged-snowghost-invariant` | ENT-5 | RANGE-2, RANGE-3 | accept |
| `ent5-pos-grow-slots-filled-invariant` | ENT-5 | RANGE-2, RANGE-3 | accept |
| `msr3-neg-entry-range-type-invariant` | MSR-3 | RANGE-1 | reject MSR-3 |

### T3 (FN, INV, PRF, HOLD): 10

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `fn9-neg-range-routed-whole-result` | FN-9 | RANGE-1 | reject FN-9 |
| `range2-pos-recursive-zero-fill` | FN-9 | RANGE-2, RANGE-3 | run |
| `range3-neg-written-err-propagated-route` | FN-9 | RANGE-3 | reject RANGE-3 |
| `range3-pos-enum-second-field-forward` | FN-9 | RANGE-1, RANGE-3 | run |
| `range3-pos-written-err-propagated-route` | FN-9 | RANGE-3 | run |
| `inv1-neg-false-target-with-range-fact` | INV-1 | RANGE-3 | reject PRF-1 |
| `inv1-neg-header-invariant-moving-index-write` | INV-1 | RANGE-3 | reject RANGE-3 |
| `inv1-pos-backedge-from-range-fact` | INV-1 | RANGE-3 | accept |
| `inv1-pos-header-invariant-keeps-element-fact` | INV-1 | RANGE-3 | run |
| `prf1-neg-redundant-range-use` | PRF-1 | RANGE-4 | reject PRF-1 |

### T4 (TYPE, STOR, PROV, WIN, LIV, CONST): 32

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `range2-pos-module-boxed-dispatch-backedge` | TYPE-11 | RANGE-1, RANGE-2, RANGE-3 | run |
| `range3-neg-atomic-range-alias-conditional` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-atomic-range-alias-helper-write` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-atomic-range-alias-intermediate` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-atomic-range-alias-intermediate-reference-handles` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-atomic-range-alias-partial-partition` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `type11-neg-range-atomic-alias-break-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-continue-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-fallthrough-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-give-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-propagate-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-rebound-target` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-alias-return-distinct` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-atomic-leaving-edge` | TYPE-11 | RANGE-3 | reject TYPE-11 |
| `type11-neg-range-construction` | TYPE-11 | RANGE-2, RANGE-3 | reject TYPE-11 |
| `type11-neg-range-writer-exit` | TYPE-11 | RANGE-2, RANGE-3 | reject RANGE-3 |
| `type11-pos-range-atomic-alias-break-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-conditional-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-continue-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-give-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-helper-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-mixed-types` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-propagate-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-readonly` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-reset-reference-handles` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-atomic-alias-return-reset` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-construction` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-implicit-caller` | TYPE-11 | RANGE-2, RANGE-3 | accept |
| `type11-pos-range-result-ordinal` | TYPE-11 | RANGE-3 | accept |
| `type11-pos-range-shared-new` | TYPE-11 | RANGE-3 | accept |
| `type11-pos-recursive-range-invariant-producer` | TYPE-11 | RANGE-2, RANGE-3 | accept |

### T5 (OP, SET): 6

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `op2-pos-exact-add-from-range-fact` | OP-2 | RANGE-3 | accept |
| `op4-neg-range-fact-one-too-weak` | OP-4 | RANGE-3 | reject OP-4 |
| `op4-neg-read-outside-fact-range` | OP-4 | RANGE-3 | reject OP-4 |
| `op4-neg-write-breaks-range-fact` | OP-4 | RANGE-2, RANGE-3 | reject OP-4 |
| `op4-pos-stored-position-from-range-fact` | OP-4 | RANGE-1, RANGE-3 | accept |
| `op4-pos-subscript-from-range-requirement` | OP-4 | RANGE-1, RANGE-3 | accept |

### T6 (OWN, REF, EFF, ERR): 29

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `eff5-neg-contract-bool-guard-alias` | EFF-5 | RANGE-1, RANGE-2, RANGE-3 | reject EFF-5 |
| `eff5-neg-contract-bound-index-alias` | EFF-5 | RANGE-1, RANGE-2, RANGE-3 | reject EFF-5 |
| `eff5-neg-contract-computed-index-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-definition-measure-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-exit-position-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-literal-index-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-nested-index-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-range-entry-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-range-invariant-alias` | EFF-5 | RANGE-1, RANGE-3 | reject EFF-5 |
| `eff5-neg-contract-range-reference-alias` | EFF-5 | RANGE-1, RANGE-3 | reject EFF-5 |
| `eff5-neg-contract-result-index-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-unchanged-alias` | EFF-5 | RANGE-1, RANGE-3 | reject EFF-5 |
| `eff5-neg-contract-value-index-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-window-last-alias` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-zero-weight-range-invariant` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-neg-contract-zero-weight-range-read` | EFF-5 | RANGE-1 | reject EFF-5 |
| `eff5-pos-contract-bool-guard-separate` | EFF-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `eff5-pos-contract-bound-index-separate` | EFF-5 | RANGE-1, RANGE-3 | accept |
| `eff5-pos-contract-computed-index-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-definition-measure-beside-element` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-exit-position-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-literal-index-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-nested-index-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-range-entry-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-range-invariant-separate` | EFF-5 | RANGE-1, RANGE-3 | accept |
| `eff5-pos-contract-range-reference-separate` | EFF-5 | RANGE-1, RANGE-3 | accept |
| `eff5-pos-contract-result-index-separate` | EFF-5 | RANGE-1 | accept |
| `eff5-pos-contract-unchanged-separate` | EFF-5 | RANGE-1, RANGE-3 | accept |
| `eff5-pos-contract-value-index-separate` | EFF-5 | RANGE-1 | accept |

### T7 (PAR, SHARE, WAIT): 7

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `share1-neg-frozen-range-type-invariant` | SHARE-1 | RANGE-3 | reject RANGE-3 |
| `share1-neg-frozen-range-wrong-value` | SHARE-1 | RANGE-3 | reject RANGE-3 |
| `share1-pos-frozen-range-read` | SHARE-1 | RANGE-3 | run |
| `share2-pos-binding-named-only-in-inactive-apart-use` | SHARE-2 | RANGE-1, RANGE-4, RANGE-5 | run |
| `share2-pos-binding-named-only-in-inactive-range-invariant` | SHARE-2 | RANGE-1, RANGE-3 | run |
| `share2-pos-binding-named-only-in-inactive-range-use` | SHARE-2 | RANGE-1, RANGE-4 | run |
| `share2-pos-binding-named-only-in-range-invariant` | SHARE-2 | RANGE-1, RANGE-3 | run |

### T8 (GRAM, FORM, MOD, PROG, DIAG, PRE, SNAP, SCOPE): 55

| Case | First rule | RANGE ids cited | Today |
| --- | --- | --- | --- |
| `range3-neg-integer-selection-after-write` | GRAM-12 | RANGE-1, RANGE-2, RANGE-3 | reject INV-1 |
| `range3-pos-integer-selection-gaps` | GRAM-12 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range1-neg-unchanged-entry-rooted` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-guard` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-loop-invariant` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-measure` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-ordinary-relation` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-readonly-parameter` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-requirement` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-result-rooted` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-type-invariant` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-unchanged-whole-window` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-variant-integer-operand` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-neg-variant-undeclared` | GRAM-5 | RANGE-1 | reject RANGE-1 |
| `range1-pos-bool-guard-projection` | GRAM-5 | RANGE-1, RANGE-2 | accept |
| `range2-neg-bool-guard-binding-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-bool-guard-element-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-bool-guard-field-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-bool-guard-loop-header` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-bool-guard-undefined-index` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-bool-guard-undefined-payload` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-1 |
| `range2-neg-bool-guard-writer-call` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-helper-frame-new-element` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-neg-helper-frame-uncovered-element` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject FN-8 |
| `range2-pos-bool-guard-binding` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-bool-guard-implicit-else` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-bool-guard-payload` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-bool-guard-then` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-helper-append-affine-frame` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-helper-append-boundary` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-helper-append-frame` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-helper-reserve-boundary` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range2-pos-helper-reserve-entry-frame` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range3-neg-helper-length-only` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-alias-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-box-content-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-copied-window` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-field-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-helper-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-paged-page-call` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-paged-page-element-write` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-replaced-window` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-routed-written-element` | GRAM-5 | RANGE-1, RANGE-3 | reject RANGE-3 |
| `range3-neg-unchanged-written-element` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-variant-caller-unproved` | GRAM-5 | RANGE-1, RANGE-3 | reject RANGE-3 |
| `range3-neg-variant-not-postcondition` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-variant-postcondition-unestablished` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | reject RANGE-3 |
| `range3-neg-variant-wrong-variant` | GRAM-5 | RANGE-1, RANGE-3 | reject INV-1 |
| `range3-pos-unchanged-beyond-entry-domain` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range3-pos-unchanged-routed-postcondition` | GRAM-5 | RANGE-1, RANGE-3 | accept |
| `range3-pos-variant-final-stop` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range3-pos-variant-not-guard` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range3-pos-variant-not-postcondition` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `range3-pos-variant-postcondition-fieldless` | GRAM-5 | RANGE-1, RANGE-2, RANGE-3 | accept |
| `gram9-neg-range-binder-call` | GRAM-9 | RANGE-1 | reject |

## 9. What each block owes when it merges

#796 answered the fact sources (C4, #471) by the one derivation (C3, #470) and let the new checker decide, under
the draft's rules, each function whose records it answers. It does not reach the line of the row of C2 state and C4
fact sources: on commit c055500a0 (fast run 48028590890) the draft's rules reject `range2-neg-exposed-binding-atomic`
at [RANGE-3], `xs^[k] < 4_u64` missing at the return, the active verdict a function with a range clause keeps; the
line waits for C6, which forms the instances of a range fact.

| Block | Owes |
| --- | --- |
| C2 state, C4 fact sources | the ledger lines of group C that depend on the facts a write no longer removes (`range2-neg-exposed-binding-atomic`); each case of section 7 still rejects, with the compiler's own diagnostic naming [OP-17] or [OP-4] |
| C3 derivation | the lines of groups A and D that need a derivation to reach the same verdict; `range2-neg-ordinary-*`, and #213's exact arithmetic (`rel2-pos-term-product-beyond-i128`, `rel2-neg-term-product-beyond-i128`; today's compiler saturates the bound to 2^63-1 and accepts the second); the ceilings of [DER-2] at both bounds of each pair of section 4 |
| C5 relation language | groups A, B, C and E: the cited rule, the shapes, the formation conditions of [REL-5], #148's guard read and #218's constant factor |
| C6 certificates, C7 invariants | `range4-neg-own-loop-invariant` (section 6), [PRF-2]'s lookups over the cases of `range4-*` |
| C8 redundancy | a run over the 42 and 3 cases of section 3; any decided condition or certificate there is an accept to reject with class `now-redundant` and a pair that keeps the accept |
| C12 diagnostics | the disposition 'over a ceiling' of group D |

## 10. What this record does not settle

- Whether a case of group C is accepted by the checker: they rest on the draft's
  text, which C2 to C5 first test.
- The reading of [PRF-2]'s lexical lookup (section 6).
- The prototype's own bounds-alone rule for [OP-5] against the draft's wider
  text (`T5-TARGETS.md`, section 6) bears on kind 1 only as far as a condition
  is decided by the derivation and not by the basis.
- Item 213 on main: the active compiler accepts `rel2-neg-term-product-beyond-i128`
  (a postcondition no `u64` result meets) and rejects
  `rel2-pos-term-product-beyond-i128`. That is a defect of main, a soundness
  defect in the first direction, and it is not fixed here (PR 477 holds the
  fix, unmerged).
