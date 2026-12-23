# Operations and assignment (T5): targets, the lines the draft compiler cannot reach, and hand-offs

Item 485 (T5) gave the cases whose first cited rule is in the OP or SET family
their target verdicts under `spec/next/`: chapter 8's operation table
([OP-17]), the interval of a value ([OP-18]) and the redundant-condition rule
([OP-5]). This record serves the checker blocks C3 (the one derivation), C4
(fact sources, which include the table's result facts) and C8 (the redundancy
rule), and the T items that take the hand-off list in section 5. It states
what each line rests on; it is not an implemented capability and no
specification rule is stated here. It is deleted with `spec/next/` at the
switch (item 480, C13), like `S4-HANDOFFS.md`.

Line numbers are those of `spec/next/kernel-spec.md` at the commit this record
is committed with ([OP-17] at 1073, [OP-18] at 1199, [OP-5] at 1244) and of the
active `spec/kernel-spec.md` ([ENT-3.S7] at 4037).

## 1. What this item's ledger file holds

The owner assigned each case to the family of its first cited rule (questions
`case-ownership`, option 1). 337 cases of `tests/conformance/manifest.jsonl`
cite an OP or SET rule first: 163 reject, 78 accept and 96 run cases. None of
them cites a SNAP or HOLD rule. 210 of the 337 owed a ledger entry before this
item (177 cite an id with several destinations, 33 reject at an id the rule
map merges into [OP-17], so the case's reject rule is not among its mapped
rules); the other 127 map without ambiguity and keep their verdict, so
`spec/next/README.md` gives them no entry.

`tests/conformance/next/ledger/t5.jsonl` holds, as of this record:

| Class | Entries | What |
| --- | --- | --- |
| `renumbered` | 205 | the owed cases whose verdict is unchanged: the `rules` the case exercises, and for the 33 rejects the target at [OP-17] |
| `new-case` | 24 | the new cases of section 2 whose verdict the draft compiler reaches (the accept cases the compiler reaches, the reject controls, and the accept programs of section 4's repaired and undecided cases) |

Every entry's target is reached by the draft compiler: the test
`the_ledger_reaches_its_target_under_the_draft_rules` runs each entry's source
under the draft rules and prints `entry <id> ok`. Since #796 the file also holds
the eight ready lines of section 4 that its new checker reaches; the 15
entries it did not reach at first are back (section 7). The owner's rule (question
words of the item) puts a target that today's compiler does not reach, which
the test would fail, in section 4 as a ready ledger line and not in the file.

Cases of this family still owed after this item, each with a reason in section
4: `op2-neg-runtime-division-product-domain`,
`op2-neg-branch-runtime-quotient-images`, `op5-pos-redundant-comparison-transport`
and `op5-pos-redundant-comparison-not-l0`; the case
`op5-pos-redundant-explicit-use-needed` has a ready line and no entry.

### The section 6 kinds

| Conclusion section 6 kind | Class used here | Cases |
| --- | --- | --- |
| reject to accept: facts of a table row that the old table did not publish, or a stronger derivation | `new-case` for the cases new to this family; `derivation-stronger` for `op2-neg-runtime-division-product-domain` and `op2-neg-branch-runtime-quotient-images` if chapter 11 accepts them | section 4's ready and pending lines |
| accept to reject: a test that is now provable (kind 1, the redundancy rule) | `now-redundant` | `op5-pos-redundant-explicit-use-needed` |
| accept to reject: over the ceiling N (kind 2) | none | there is no N (`research/investigations/derivation-ceiling/DESIGN.md`, "What the owner chose") |
| accept to reject: the eight items left behind (kind 3, which must be zero) | none | no case of this family needs it; the five items that belong to the table (1, 2, 3, 4, 6) are accepted by the new rows (section 2) |
| accept to reject: `std::snapshot` or a `held` clause (kind 4) | none | none of the 337 cites SNAP or HOLD |
| rule ids change | `renumbered` | the 205 entries |

## 2. The operation table against the old S7, row by row

Old rows are [ENT-3.S7] of the active specification (4050-4083), new rows
[OP-17]'s Result facts. A "when G" clause (a condition over operand values) is
judged by the derivation where the fact is read, where S7's condition read the
operands' intervals at the binding; the new text says so at 1182. Only the
cells that change are listed; a row not listed has equal result bounds and
relations.

| Row | Old S7 | New [OP-17] | New cases |
| --- | --- | --- | --- |
| `+`, `-` | hull and offset pair | exact `r == a + b`, `r == a - b` | none: [ENT-6]'s current-value image already states the equality for an exact `+` or `-` binding (4425), so no verdict moves |
| `*` | hull; none | hull; with a constant operand c, `r == c * x`; the domain is the corner products over [OP-18] intervals | `op17-pos-constant-product-is-exact` and `op17-neg-constant-product-wrong-multiple`; `op17-pos-interval-product` (item 2) and its control `op17-neg-interval-product-one-below`; `op18-pos-interval-from-a-sum-premise` and `op18-neg-interval-too-wide-for-the-product` |
| `*sat` | hull clamped; none | adds `a <= r` for `b >= 1`, `b <= r` for `a >= 1` | `op17-pos-saturating-product-not-below-operand` (item 195) and `op17-neg-saturating-product-multiplier-may-be-zero` |
| `/` | hull; `r <= a` when a0, b0 >= 0 | adds the unsigned family (the values of `*` at (r, b) and (b, r) at most a; for each j, `r <= j` when `a - (j + 1) * b <= -1`; `k * r <= a <= k * r + k - 1` for a constant k); the `r <= a` clause is "when a >= 0 and b >= 0" | `op17-pos-quotient-bound-by-divisor` and its control `op17-neg-quotient-bound-by-divisor-one-too-tight` (item 4); `op17-pos-quotient-bound-from-a-later-guard` and its control `op17-neg-quotient-bound-guard-too-weak` |
| `%` | bounds; `r <= a`, `r < b` | adds `r == a - k * q` for an unsigned type and a constant divisor | `op17-pos-remainder-by-constant-rebuilds-its-operand` and `op17-neg-remainder-by-constant-wrong-multiple` |
| `ineg` | hull; none | `r == -a` | `op17-pos-negation-mirrors-its-operand` and `op17-neg-negation-sums-to-one` |
| `inot` | hull; none | `r == M + m - a` | `op17-pos-bitwise-not-mirrors-its-operand` and `op17-neg-bitwise-not-off-by-one` |
| `ishl`, `ishr` | hull; `r <= a` when a0 >= 0 | `ishr` unsigned is `/` at (a, P), P the `ishl` at (1, b) | `op17-pos-power-of-two-shift` (item 3) and its control `op17-neg-power-of-two-shift-other-amount` |
| `ior`, `iand` | bounds from the operand intervals at the binding; `r <= x` for each operand with x0 >= 0 | the same bounds; the operand relations are "when a >= 0" clauses | `op17-pos-or-operand-intervals` (item 1) and its control `op17-neg-or-operand-intervals-one-below` |
| `reinterpret` | interval; offset `[0, 0]` in range | adds `r == a + 2^K` (negative operand, unsigned destination) and `r == a - 2^K` | `op17-pos-reinterpret-wraps-by-a-constant` and `op17-neg-reinterpret-wrong-offset` |
| `cvt` (integer and float) | float constants decode in [MSR-4] | the domain over a constant operand is the predicate's value (item 6) | `op17-pos-float-constant-decoding` (item 6) and its control `op17-neg-float-constant-not-integral` |
| `swap` ([OP-11]) | a name-keyed fact stays on the name | the values exchange; facts follow values | `op11-pos-swap-carries-the-length-bound` (Halo `exchange`) and `op11-neg-swap-leaves-no-bound-on-the-other` |
| [OP-5] | decided only through origins and closed L0 | decided when the derivation derives the relation the edge publishes (1251) | `op5-pos-redundant-explicit-use-needed-test-deleted`, `op5-pos-redundant-same-value-test-deleted` and `op5-pos-different-masks-test-undecided` |

Examples of the redesign's conclusion (section 5) and of its section 4 that
are not a new case of this family, or that a case pins, with the reason:

- `free_empty` on a window proved empty: the shapes the row admits are the
  type property table's ([TYPE-12], T4); the manifest's `op14-pos-*` and
  `op14-neg-*` cases already pin the row's domain.
- `x != 2` proves `2x != 4`: the obligation case is
  `op17-pos-disequality-scales-through-a-product` (section 4); as an [OP-5]
  question it waits for chapter 11 (section 4, pending).
- `return value + 1_u64`: the value of a return is [FN-9]'s and [ENT-3.S7]'s
  returned-value image, T3.
- The eight items of the conclusion's section 4 that the table owns: item 1
  `op17-pos-or-operand-intervals`, item 2 `op17-pos-interval-product`, item 3
  `op17-pos-power-of-two-shift`, item 4 `op17-pos-quotient-bound-by-divisor`,
  item 6 `op17-pos-float-constant-decoding`; items 5, 7 and 8 are the
  derivation's (C3), not the table's.

Section 4's table names which of these cases the draft compiler cannot reach.

## 3. How the candidates were found

The prototype that measured the one derivation (commit
`8aa3225c51a78aa1c9bfd14d452c88326f2f5747`, tag `derivation-ceiling-prototype-v2`,
branch `e1-v2`; `research/investigations/derivation-ceiling/RESULTS.md`, "The
instrument") shadows each obligation of ordinary entailment and each [OP-5]
condition with the owner's rule: obligations by probes repeated until nothing
changes, conditions by the bounds alone (`forced-cases`, `redundancy-basis`).
Its tag is not confirmed on origin, so the run named the commit directly: the
derived commit `559ff776499af010817529a8d8a954ef83f10fd1`, the prototype plus
a change of `e1_analyze.py` that lists, per conformance case, the records the
shadow proves and ordinary entailment does not, and the conditions the two
decide differently. It ran as `conformance::adapter::e1_full` in the fast
workflow (run 47801360433); a commit of this branch could not run it, because
the instrument is not on this branch.

What a hit is: the prototype implements the owner's join rule and the chosen
rule on today's range walk; it does not implement [OP-17]'s new rows. A case
it lists is a candidate; a case it does not list is not thereby unchanged,
since the new rows and the draft's [OP-5] text decide more than the prototype
(sections 2 and 4 read each candidate against them).

| Quantity | Count |
| --- | --- |
| conformance cases with at least one shadow record | 2,027 |
| of them citing an OP or SET rule anywhere | 985 |
| of them with an OP or SET rule first (this family) | 245 of the 337; the other 92 have no record |
| cases listed with a differing handoff verdict or condition | 98 |
| of them in this family | 12 |
| of them handed off to other families | 86, of which 42 are in section 5 |

The 12 cases of this family: `inv1-neg-proof-names-redundant-after-l0-header`
(its listed records are the redundant certificates PRF-1 rejects: unchanged),
`op2-pos-exact-add-from-range-fact`, `op4-pos-stored-position-from-range-fact`
and `op4-pos-subscript-from-range-requirement` (accepted today by the range walk:
unchanged), and the eight of section 4 that carry a condition
(`op10-neg-place-back-full-window`, `op2-neg-break-removes-exhaustion-bound`,
`op4-pos-segment-place-measure-and-element`,
`op5-neg-redundant-origin-transport`, `op5-neg-redundant-refuted-domain-guard`,
`op5-pos-redundant-comparison-not-l0`, `op5-pos-redundant-explicit-use-needed`,
`op5-pos-redundant-uninhabited`). The two `op2-neg-*` quotient cases and
`op5-pos-redundant-comparison-transport` are not listed: the prototype has no
row for the `/` row's product fact, and decides the comparison undecided, so
they rest on a reading of the draft in section 4.

## 4. Ledger lines the draft compiler does not reach

A ready line is written as the ledger would hold it. It moves into
`tests/conformance/next/ledger/t5.jsonl` when the block named in its last
column merges, and the case moves with it: the new cases' sources are already
in `tests/conformance/next/cases/`. The ledger test is not changed.

### Ready lines

The eight lines of C3 and C4 that stood here (`op11-pos-swap-carries-the-length-bound`
and the seven `op17-pos-*` new accept cases) moved into `t5.jsonl` in #796,
which answers C4's sources by C3's one derivation and lets the new checker
decide the functions whose records it answers under the draft's rules; its
temporary ready-line walk reached each of them (fast run 48026192807, commit
fa5dc1339). The line of `op5-pos-redundant-explicit-use-needed` is a target the
draft compiler cannot reach because it accepts the case, as the manifest does
(run 47798420000 printed `entry op5-pos-redundant-explicit-use-needed ok` for
the target accept this line replaces).

Ground of every derivation-class line: the owner's 2026-12-06 rule (obligations
by the full derivation; conditions by the bounds alone), and [OP-17]'s row for
the table-class lines. The first column names the block whose merge makes the
draft compiler reach the line.

```jsonl
{"id": "op5-pos-redundant-explicit-use-needed", "target": {"kind": "reject", "rule": "OP-5"}, "rules": ["OP-5", "PRF-1", "OP-17"], "class": "now-redundant", "why": "The condition abc <= capabc needs three weighted premises, which AUTO's two-premise family did not reach and the one derivation does: the bounds alone decide it true (prototype run 47801360433, condition decided-true, reference decided-true), so OP-5 rejects it as decided, and deleting the test removes no fact a later obligation could use (OP-5 line 1252). Ground: the owner's 2026-12-06 rule (conditions by the bounds alone). Pair: op5-pos-redundant-explicit-use-needed-test-deleted."}
```

| Line | Block that moves it | Section 6 kind |
| --- | --- | --- |
| `op5-pos-redundant-explicit-use-needed` | C8 (redundancy), on C3's derivation | accept to reject: now redundant |

### A bare float comparison in a contract

REL-2 admits a float comparison's result in a relation only as the operand of
a variant atom or as a side of a value equality, and the draft's rules refuse
a bare one at REL-5. `op6-pos-nearest-rounding` and
`op6-neg-float-range-without-integrality` have that target in `t5.jsonl`. The
lines below are the two cases with `is True` written; each keeps its case's
point and former verdict. The active grammar has no `is` in these clauses, so
the draft front end reaches them at the switch (C13, #480).

```jsonl
{"id": "op6-neg-float-range-without-integrality-is-true", "target": {"kind": "reject", "rule": "OP-17"}, "rules": ["OP-17", "REL-6", "REL-1", "REL-2"], "class": "new-case", "why": "op6-neg-float-range-without-integrality with its bare float comparisons written with `is True` [REL-1, REL-2]. A float's range from zero through four does not prove that it is an integer, so the conversion's domain is not derived."}
{"id": "op6-pos-nearest-rounding-is-true", "target": {"kind": "run", "exit": 0}, "rules": ["OP-17", "OP-3", "FN-2", "REL-6", "REL-1", "REL-2", "REL-3"], "class": "new-case", "why": "op6-pos-nearest-rounding with its bare float comparison written with `is True` [REL-1, REL-2]. The branch on the saved comparison gives that it is True, and the requirement tests the result of the same row at the same operands [STATE-3]."}
```

### A subscript inside the entry former

MSR-3 reads a subscript inside `entry(...)` at the version its own spelling
selects, so a result, which has no entry version, may be one. The active
rules refuse the form, so the draft front end reaches it at the switch (C13,
#480); the Lean model evaluates it in `Fixtures/RelationCorners.lean`.

```jsonl
{"id": "msr3-pos-result-subscripts-an-entry-read", "target": {"kind": "accept"}, "rules": ["MSR-3", "REL-4", "REL-6"], "class": "new-case", "why": "The former reads `values` at entry and its subscript is the result at the exit [MSR-3]. The first postcondition's fact and the array's length bound it, so the read is defined [REL-4] and its value lies in its type's range."}
```

The pairs `op17-pos-quotient-bound-from-a-later-guard` and
`op17-pos-reinterpret-wraps-by-a-constant` are in the ledger with their controls
(`op17-neg-quotient-bound-guard-too-weak` and `op17-neg-reinterpret-wrong-offset`),
each rejecting at [REL-6].

Cases whose pair program keeps an accept after the repair: for
`op5-pos-redundant-explicit-use-needed` the pair is
`op5-pos-redundant-explicit-use-needed-test-deleted`; the other accept
cases of [OP-5] (`op5-pos-redundant-no-origin`, `-call-unknown`, `-join-unknown`,
`-loop-carried-flag`, `-generic-instance`) are unchanged and keep the
rule's accept coverage.

### Pending lines (no target yet)

These cases are not in the ledger and are owed. A target is written when the
named text exists; both candidate targets are given.

| Case | Today | Candidate targets | Waits for |
| --- | --- | --- | --- |
| `op2-neg-runtime-division-product-domain`, `op2-neg-branch-runtime-quotient-images` | reject at OP-2 | accept, since the `/` row (unsigned) publishes that the value of `*` at (r, b) is at most a, which bounds `quotient * divisor` above before the multiplication, and a row's own result facts are not used for its domain (1173); the lower bound `0 <= q * d` needs a sign rule for a product that [OP-17] does not state; otherwise reject at [OP-17] as today | chapter 11's theory step (C3) |
| `op5-pos-redundant-comparison-transport` | accept | the owner's bounds-alone rule leaves `m <= n` undecided (accept); the draft's [OP-5] text with [OP-17]'s one value per row at equal operands (1168) decides it true (reject, now-redundant; the pair is `op5-pos-redundant-same-value-test-deleted`) | chapter 11 states which question [OP-5] asks (the draft's 1251 is wider than `redundancy-basis`) |
| `op5-pos-redundant-comparison-not-l0` | accept | reject; both rules fire, the redundant certificate [PRF-1] at the invariant `total` and the decided test [OP-5], and the case cites one | chapter 13's order of rejections |
| `op4-pos-segment-place-measure-and-element` | run, exit 0 | the prototype decides `slot < borrowed^.len` true because the borrow's length equals the segment's; the draft's [REF-4] states no such fact for `&s[i]`, so the test stays admitted (run); its second flagged condition is decided in both truths, a contradictory state of the prototype's walk, which [OP-5] admits | T6's [REF-4] reading |

The disagreements between the prototype and the draft text, where the
entries of this ledger follow the text: `op5-neg-redundant-origin-transport`
(`iand(2, 1)` of a range reference's constant length: [OP-17]'s hull of
constant operands and [OP-18] decide `== 0`, while the prototype's bounds leave
it undecided) and `op5-neg-redundant-refuted-domain-guard` (a `+defined` atom over constant operands has
its predicate's value, 1175; the prototype's bounds leave it undecided). Both
entries reject at [OP-5], as today.

`op10-neg-place-back-full-window` and `op2-neg-break-removes-exhaustion-bound`
carry a decided condition after the operation that is already rejected at its
call requirement or its [OP-17] domain; the case's rule stays the first.
`op5-pos-redundant-uninhabited`'s condition is decided in both truths in a
contradictory state, which [OP-5] admits (1250): unchanged.

## 5. Hand-off to the other T items

Cases of other families that the prototype lists, other than the 44 that show
no change (33 accept cases that ordinary entailment alone refuses and the
range walk accepts; 11 `prf1-neg-*` cases whose listed record is the redundant
certificate they pin). Each is a candidate to be read against the new rule of
its own family: the prototype's shadow proves a record the case pins as
unproved, or decides a condition. The record's rule says which table row or
chapter is involved: `Op2` and `Op4` are the domain and bounds obligations of
[OP-17]'s rows and [OP-4], `Op6` a conversion's domain, `Fn8` a call
requirement, `Inv1` an invariant. This item does not judge them: none has a
`derivation-ceiling` target of its own.

### Reject to accept (declared reject; the shadow proves the pinned record): 27

| Item | Cases | Record |
| --- | --- | --- |
| T1 (ENT) | `ent1-neg-generic-transitive-callee-postconditions`, `ent2-neg-range-alias-rebound-before-read` | `Op4` |
| T1 (ENT) | `ent2-neg-indexed-writable-goal-datum`, `ent2-neg-placement-entries-writable-payload-field`, `ent2-neg-placement-indexed-writable-field`, `ent2-neg-placement-moved-owned-integer-field`, `ent2-neg-placement-range-writable-field`, `ent2-neg-placement-segment-writable-field`, `ent3-neg-s4-scaled-requirement-chain`, `ent5-neg-grow-rebound-reference-origin` | `Op2` |
| T1 (ENT) | `ent5-neg-header-frozen-flat`, `ent5-neg-header-frozen-nested`, `ent5-neg-header-frozen-nested-release`, `ent5-neg-offset-delivery-derived-only`, `ent5-neg-offset-derived-only` | `Inv1` |
| T1 (MSR) | `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot` | `Fn8`, `Op4` |
| T2 (RANGE) | `range2-neg-ordinary-signed-division` | `Op2` |
| T2 (RANGE) | `range1-neg-payload-binder-referent-unproved`, `range1-neg-per-conclusion-payloads-unproved` | `Fn8` |
| T2 (RANGE) | `range3-neg-variant-not-guard-owed` | `Inv1` |
| T8 (GRAM) | `range3-neg-variant-caller-unproved` | `Inv1` |
| T3 (FN, INV) | `fn8-neg-guard-through-rebound-local-holder`, `fn8-neg-old-holder-guard-through-original-target` | `Fn8` |
| T3 (FN, INV) | `inv1-neg-l0-join-missing`, `inv1-neg-l0-scaled`, `inv1-neg-l0-three-term` | `Inv1` |
| T3 (FN) | `range3-neg-written-err-propagated-route` | `Op6` |

### Accept to reject ([OP-5] decided by the bounds; declared accept or run): 8

`mod10-pos-library-module-with-bodies`, `mod6-pos-grow-vector-boundary` (T8, one
condition each), `ref4-pos-range-reference-and-reslice` (T6, five),
`view2-pos-a-view-over-a-run` (T6), `type9-pos-runtime-box-swap` (T4),
`win2-pos-paged-append-preserves-references` (T4),
`x-buffer-borrowed-columns-run` (T8, two), `x-integ-traffic-light-state-machine`
(T6). Each of these cases has an accepted twin to keep when it flips, or its
accept coverage moves to a paired new case, as section 4 does.

### Reject to accept ([OP-5] decided today, undecided by the bounds): 4

`fn9-neg-enum-halo-wrong-arm` (the reference decides it true: the draft's text
keeps the rejection), `fn9-neg-formal-subscript-place-unbounded`,
`fn9-neg-forwarded-route-place-context`,
`fn9-neg-routed-formal-subscript-selected-return` (the reference does not
decide them either); T3, except `fn9-neg-forwarded-route-place-context` (T1).

### Extra decided condition in a case that stays rejected: 3

`ent5-neg-disjoint-range-endpoint-rebound-before-write`,
`ent6-neg-field-image-discarded-judgment` (T1),
`range2-neg-bool-guard-binding-write` (T8): rejected for their own rule, and
an [OP-5] rejection would add to it; the T item checks which rule the case
cites first.

The lists have 27, 8, 4 and 3 cases: 42 in all, matching section 3's count.

## 6. What this record does not settle

- The [OP-5] question: the owner chose the bounds alone, the draft's text says
  the derivation (1251). `op5-pos-redundant-comparison-transport` and the four
  `fn9-neg-*` cases of section 5 depend on the difference.
- Whether the quotient-product domain's lower bound is derivable: chapter 11.
- The prototype's `e1_analyze.py` change is on the derived commit only; it
  lives nowhere on this branch, and the numbers of section 3 are what that run
  printed.

## 7. The family under the new checker (#796)

The temporary test of #796 (`tmp_w796_six_families_against_the_overlay`, deleted before its merge) checked every
manifest case whose first cited rule is in OP or SET under the draft's rules, the new checker deciding each function whose
records it answers, and compared the verdict with the case's target in the overlay: its ledger entry's, else the
manifest's, a rejection compared by its rule through the rule map. It ran on commit c055500a0 (fast run
48028597470); the later commits of #796 change the new checker's payloads and no verdict, and it gave the same counts
and the same differing cases on 0c264c192, the merge of main's certificate judging (fast run 48034852435).

| Family | Cases | Differ |
| --- | --- | --- |
| OP | 300 | 22 |
| SET | 37 | 0 |

No difference accepts what its target rejects.

- Back in `t5.jsonl`, once the new checker derived the fact each missed (13), the two `free_empty` cases with
  the target REL-6, since the window's requirement is its record's [OP-17, PRE-1]:
  `x-arith-iadd-wrap-overflow-to-negative`, `x-arith-wrapping-overflow-observed`, `x-arith-isub-wrap-min-roundtrip-runs`,
  `op1-pos-infix-rows-run`, `op1-pos-integer-width-sign-run`, `op8-pos-integer-width-edges-run`,
  `op10-pos-insert-remove-append-split`, `op14-neg-free-empty-nonempty-window`,
  `prov6-neg-an-empty-run-release-needs-a-proof`, `op6-pos-exact-domain-proofs`, `op6-pos-generic-conversions`,
  `op6-pos-checked-integer-evidence` and `op6-pos-nearest-rounding`.
- Back in `t5.jsonl`, since the new checker relates a value equality to its parts: `op16-pos-requires-struct`.
- With no ledger entry, its target the manifest's run: `op2-pos-ineg-modes`, which the new checker rejects at [OP-17],
  `cvt.defined::<i16, u8>(difference)` not derived. The interval of the converted value was not narrow enough
  for the narrower type.
- Not the new checker's (7): `share-neg-map-entries-past-the-set`, `share-neg-map-subscript-offset-not-a-key`,
  `share-neg-map-entries-place-not-borrowed`, `share-neg-map-moved-key-set-offset`,
  `share-neg-map-reference-key-set-offset`, `share-neg-map-key-set-holder-offset` and `share-pos-map-entry-swapped`
  call `shared_map_new`, which the draft's rules do not resolve [OP-1]; they are T7's hand-off to this item
  (`T7-TARGETS.md`), and their verdict waits for it.
