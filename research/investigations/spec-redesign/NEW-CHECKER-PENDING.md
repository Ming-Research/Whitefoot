# Ledger lines the new checker does not reach yet

Item 796 put the new checker's answers behind the draft's rules: under
`RuleSet::Draft` a function whose records the new checker answers takes its
verdict from them (`compiler/src/semantic/check/draft_acceptance.rs`). The
ledger entries below, 84 at first and 79 now, then missed their target in the ledger test
(`conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules`),
each because the new checker does not derive a fact the active checker gives;
none because it accepts what its target rejects. The owner chose to merge #796
with these lines moved here, each with what the new checker gives and the fact
it does not derive, and to bring them back in a work of their own
(`i1_questions` of #796, question `ledger-misses-from-the-new-checker`,
option 2). Until then their manifest cases have no ledger entry and are counted
as owed by `.github/check-spec-next.py` where their rules need one.

The work that gives a missing fact moves each line it makes the ledger test
reach back into the ledger file the table names, whole and as written, in the
same change, and deletes its row here; the file is deleted when it is empty, at
the switch (item 480, C13) at the latest. The fact named for each group is read
from the payload of the rejection, the atom the new checker did not derive; it
is not confirmed by a fix.

The payloads are those the temporary ledger walk of #796 printed on commit
fa5dc1339 (fast run 48026192807); the same 84 entries missed on d62b80c7a
(fast run 48024379502). The entries were judged again on the code after
cb9863770, which let the draft-only goal of a requirement's reads at a call
decide no verdict: commit ddd639dd0 put the 85 lines back into their ledger
files, and each of the 84 entries missed its target there as `ledger/<id>`
(fast runs 48041717819 and 48041832575), at the rule and source span it was
rejected at on fa5dc1339 in the same request (fast runs 48041729937 and
48041826327). The removed entry `share-pos-map-callee-key-and-set` passed on
both, and stays here with its replacement. The next commit moved all 85 lines
back here. They were judged a third time on commit 50dade8b6, after main's
revised join (07a60c36d) and the clause "when G:" whose conclusion is a
disjunction formed as a case split: each of the 84 missed again at the same
rule and source span (fast run 48047525202), and the next commit moved them
back here. They were judged a fourth time on commit 80b6e022a, which is
5a3f15cee with the 85 lines back, after the fact sources stopped asking
whether a whole state is contradictory before they publish: 81 missed again
at the same rule and source span (fast run 48118630365), and
`ent6-pos-field-image-call-result`, `type11-neg-received-value-keeps-debt` and
`type11-pos-call-result-sealed-at-receiver` reached their targets, so their
lines are back in `t1.jsonl` and `t3.jsonl` and their rows are gone from here.
The three reach their targets on aa40dddf0 too, the commit before that change
with only their lines back (fast run 48119944058), so the change of the
contradiction questions did not bring them; what did was merged between
50dade8b6 and 226cc71ea, main's invariant walk by a guess, since two of them are
type invariants' cases. They were judged a fifth time on commit 0c7c9f03d,
which is 6b3557697 with the 82 lines back, after a range's `len` stopped
being renewed by a write through the range [REF-4, OWN-7]: 79 missed again
with the message the fourth judgment printed (fast run 48140916108), and
`call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths` and
`own6-pos-a-helper-re-lends-its-view-destination` reached their targets, so
their lines are back in `t1.jsonl` and `t6.jsonl` and their rows are gone
from here. Neither reaches its target on 9d4e5c46f, the commit before that
change with only their two lines back (fast run 48143352947), so the change brought
them: the conversion `cvt.defined::<u64, u8>(seen)` each missed reads a
range's length after a call writes through the range. They were judged a
sixth time on commit 4888b992d, which is 8f6bf8f55 with the 80 lines back,
after the merges of main at c7c0c1d50 and 9659a5b33 changed the active
checker's walk and the IR's analysis phase the new checker reads: each of the 79 missed again at the rule and
with the target its row gives (fast run 50503258307), and
`share-pos-map-callee-key-and-set` passed, as before. They were judged a
seventh time on commit df705b06d, which is 531bf8e95 with the 80 lines back
(fast run 50793939597): 74 missed with the rule their row gives, and the five
lines of "A received value's type invariant" reached their targets, by work
merged since the sixth judgment. Item 891's
[record](../new-checker-fact-sources/README.md) gives the cause of each group
as a witness or the code shows it; there, the group "A container's length
after a call through a reference into it" is MSR-1's `len <= cap` not entering
at a relation's read of the length, not a length left untied to its container.

## What the new checker does not derive

### A written reference's length across a host call (25)

The length of a reference the function writes, at its exit, after a host or library call that writes the referent's elements: the call's row and contract leave the run's length unchanged, which the new checker does not carry across the call, so `next <= destination^.len` (or the call's `end <= source^.len`) is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |

### A container's length after a call through a reference into it (13)

A container's length after a call through a reference into it (a page, a slot, a ring slot, a range, a boxed or run element): the callee's `ensures` over the referent's length is not tied to the container the reference selects, so `place_back`'s `window^.len < window^.cap` is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |

### A window's length after a library call (6)

A window's length after a library call that writes it (`place_back`, `take_back`, `split_off`, `free_empty`, a child reborrow): the prelude function's postcondition over the length is not applied at the call.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `op14-neg-free-empty-nonempty-window` | `t5.jsonl` | Reject("OP-14") | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage == 0_u64` |
| `prov6-neg-an-empty-run-release-needs-a-proof` | `t5.jsonl` | Reject("OP-14") | reject [REL-6] UndischargedRelation: `a value a parameter held at entry == 0_u64` |

### A measure fixed by a type or moved with its value (3)

A measure fixed by a parameter's type: the capacity of a `Slots<u8, 4>` held at entry, or a length moved with its value, is not the type's constant or the moved value's, so the postcondition or requirement over it is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |

### A boolean's origin (5)

A boolean's origin: a `Bool` a comparison or a `bor` computed, passed to a requirement that names it, is not related to the comparison it holds, so `requires value;` or a disjunctive requirement is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `ent4-pos-origin-affine-child` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `bnot(a part of a value the program computes == 0_u32)` |
| `ent4-pos-origin-boolean` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a part of a value the program computes == 0_u32` |
| `ent4-pos-origin-nested` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `band(a part of a value the program computes == 0_u32, a relation that always holds)` |
| `fn8-pos-disjunctive-guard-through-exact-alias` | `t3.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `bor(i < a value a parameter held at entry, i == 0_u64)` |
| `fn8-pos-opaque-guard-survives-holder-rebinding` | `t3.jsonl` | Accept | reject [REL-6] UndischargedRelation: `bor(a^ == 1_u64, a^ == 3_u64)` |

### A value equality over a struct (1)

A value equality over a struct [OP-16]: the requirement `left == right` over two struct parameters is not derived from the caller's equal arguments.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `op16-pos-requires-struct` | `t5.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `a value a parameter held at entry == a value a parameter held at entry` |

### A variant or payload fact across a join or a routed result (8)

A variant or payload fact of a value joined from branches or taken from a callee's routed result: the join gives the value the branch takes with no variant fact, or the payload's bound from the callee's routed `ensures` is not carried, so a routed postcondition, a payload's requirement, an operation on a payload field, or REL-5's selection of no exit is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `ent5-pos-enum-copy-value-delivery` | `t3.jsonl` | Run(6) | reject [REL-6] UndischargedRelation: `the value the branch taken gives <= 7_u64` |
| `ent5-pos-enum-move-value-delivery` | `t3.jsonl` | Run(7) | reject [OP-17] UnprovedObligation: `cvt.defined::<u64, u8>(value)` |
| `fn9-neg-result-empty-forward` | `t3.jsonl` | Reject("REL-5") | reject [REL-6] UndischargedRelation: `the value the branch taken gives == 0_i32` |
| `fn9-pos-result-conditional-joins` | `t3.jsonl` | Accept | reject [REL-6] UndischargedRelation: `payload <= 9_i32` |
| `fn9-pos-result-value-transport` | `t3.jsonl` | Run(27) | reject [OP-17] UnprovedObligation: `shifted *defined 10_i32` |
| `fn9-pos-routed-ok-struct-payload-match` | `t3.jsonl` | Run(24) | reject [OP-17] UnprovedObligation: `width *defined 4_u32` |
| `fn9-pos-routed-ok-struct-payload-propagate` | `t3.jsonl` | Run(24) | reject [OP-17] UnprovedObligation: `columns *defined 4_u32` |
| `op6-pos-checked-integer-evidence` | `t5.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `the value the branch taken gives <= 7_u8` |

### A conversion's domain (4)

A conversion's domain [OP-17]: the interval of a shifted value converted to a narrower integer, a float conversion's row, or a conversion between type parameters is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `op1-pos-integer-width-sign-run` | `t5.jsonl` | Run(42) | reject [OP-17] UnprovedObligation: `cvt.defined::<i64, u8>(shifted)` |
| `op6-pos-exact-domain-proofs` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<u32, f32>(a value the program computes)` |
| `op6-pos-generic-conversions` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<a numeric type parameter, a numeric type parameter>(a value the program computes)` |
| `op6-pos-nearest-rounding` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<f64, f32>(the result of an operation the program applies)` |

### A wrapping, shifting or rotating row's result (5)

A wrapping, shifting or rotating row's result on known operands: `hi +wrap 1_i32` and the results of shifts and rotations are given no exact value or interval, so the exact `+` or `-` that reads them is not derived [OP-17].

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `op1-pos-infix-rows-run` | `t5.jsonl` | Run(64) | reject [OP-17] UnprovedObligation: `wrapped -defined low` |
| `op8-pos-integer-width-edges-run` | `t5.jsonl` | Run(35) | reject [OP-17] UnprovedObligation: `shifted8 +defined rotated8` |
| `x-arith-iadd-wrap-overflow-to-negative` | `t5.jsonl` | Run(42) | reject [OP-17] UnprovedObligation: `w +defined hi` |
| `x-arith-isub-wrap-min-roundtrip-runs` | `t5.jsonl` | Run(42) | reject [OP-17] UnprovedObligation: `back -defined 2147483605_i32` |
| `x-arith-wrapping-overflow-observed` | `t5.jsonl` | Run(42) | reject [OP-17] UnprovedObligation: `w +defined hi` |

### A product of a quotient by its divisor (3)

A product of a quotient or a shift by the power of two it divided by: `(total / 2^s) * 2^s <= total` is not derived from the rows' facts.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `msr4-pos-narrow-shift-quotient-product-bound` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `product <= total` |
| `msr4-pos-shift-quotient-product-bound` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `product <= total` |
| `op17-pos-power-of-two-shift` | `t5.jsonl` | Accept | reject [REL-6] UndischargedRelation: `product <= total` |

### A received value's type invariant (5)

A type invariant [INV-2] of a value received from a call or a payload binder, which the invariants' block (C7, #474) gives: the sealed field's length or bound is not a fact where the value is received.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |

### A loop header's bound (1)

A loop header's value: the bound of a counted loop's binder against the length a callee's key and set give is not derived at the write.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |

The removed entry `share-pos-map-callee-key-and-set` of `t7.jsonl` names
`share-pos-map-callee-key-and-set-one-object` as its replacement, so it moved
with it and moves back with it.

## The lines

Each line as its ledger file held it, by file.

`t1.jsonl`:

```jsonl
{"id": "ent4-pos-origin-affine-child", "target": {"kind": "accept"}, "rules": ["DER-1", "OP-17", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "ent4-pos-origin-boolean", "target": {"kind": "accept"}, "rules": ["DER-1", "STATE-2", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "ent4-pos-origin-nested", "target": {"kind": "accept"}, "rules": ["DER-1", "STATE-2", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "msr4-pos-narrow-shift-quotient-product-bound", "target": {"kind": "accept"}, "rules": ["OP-17", "STATE-2", "REL-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
{"id": "msr4-pos-shift-quotient-product-bound", "target": {"kind": "accept"}, "rules": ["OP-17", "STATE-2", "REL-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
```

`t3.jsonl`:

```jsonl
{"id": "ent5-pos-enum-copy-value-delivery", "target": {"kind": "run", "exit": 6}, "rules": ["REL-6", "OP-17", "GIVE-1"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; ENT-5 becomes OP-17; GIVE-1 splits among GIVE-1, GIVE-2; the case exercises REL-6, OP-17, GIVE-1."}
{"id": "ent5-pos-enum-move-value-delivery", "target": {"kind": "run", "exit": 7}, "rules": ["REL-6", "OP-17", "GIVE-1", "OWN-13"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; ENT-5 becomes OP-17; GIVE-1 splits among GIVE-1, GIVE-2; the case exercises REL-6, OP-17, GIVE-1, OWN-13."}
{"id": "fn8-pos-disjunctive-guard-through-exact-alias", "target": {"kind": "run", "exit": 0}, "rules": ["REL-6", "STATE-1", "REF-1"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; ENT-2 becomes STATE-1; the case exercises REL-6, STATE-1, REF-1."}
{"id": "fn8-pos-opaque-guard-survives-holder-rebinding", "target": {"kind": "accept"}, "rules": ["REL-6", "STATE-1", "OP-17", "REF-1"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; ENT-2 becomes STATE-1; ENT-5 becomes OP-17; the case exercises REL-6, STATE-1, OP-17, REF-1."}
{"id": "fn9-neg-result-empty-forward", "target": {"kind": "reject", "rule": "REL-5"}, "rules": ["REL-5", "OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; ENT-5 becomes OP-17; the case exercises REL-5, OP-17."}
{"id": "fn9-pos-result-conditional-joins", "target": {"kind": "accept"}, "rules": ["REL-6", "OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; ENT-5 becomes OP-17; MSR-2 retires; the case exercises REL-6, OP-17."}
{"id": "fn9-pos-result-value-transport", "target": {"exit": 27, "kind": "run"}, "rules": ["REL-6", "REL-3", "OP-17", "ERR-3", "GIVE-1"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; CALL-4 splits among REL-3, REL-5; ENT-5 becomes OP-17; GIVE-1 splits among GIVE-1, GIVE-2; the case exercises REL-6, REL-3, OP-17, ERR-3, GIVE-1."}
{"id": "fn9-pos-routed-ok-struct-payload-match", "target": {"kind": "run", "exit": 24}, "rules": ["REL-6", "REL-3", "OP-17", "MSR-3"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; CALL-4 splits among REL-3, REL-5; ENT-5 becomes OP-17; the case exercises REL-6, REL-3, OP-17, MSR-3."}
{"id": "fn9-pos-routed-ok-struct-payload-propagate", "target": {"kind": "run", "exit": 24}, "rules": ["REL-6", "OP-17", "ERR-3"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; ENT-5 becomes OP-17; the case exercises REL-6, OP-17, ERR-3."}
```

`t4.jsonl`:

```jsonl
```

`t5.jsonl`:

```jsonl
{"id": "op1-pos-infix-rows-run", "target": {"exit": 64, "kind": "run"}, "rules": ["OP-17", "OP-7"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; OP-2 becomes OP-17; the case exercises OP-17, OP-7."}
{"id": "op1-pos-integer-width-sign-run", "target": {"exit": 42, "kind": "run"}, "rules": ["OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; OP-2 becomes OP-17; the case exercises OP-17."}
{"id": "op14-neg-free-empty-nonempty-window", "target": {"kind": "reject", "rule": "OP-14"}, "rules": ["OP-14", "PROV-6"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: PROV-6 splits among PROV-6, TYPE-12, OWN-13, STOR-3 and others; the case exercises OP-14, PROV-6."}
{"id": "op16-pos-requires-struct", "target": {"exit": 0, "kind": "run"}, "rules": ["OP-16", "REL-6", "STATE-2", "OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; ENT-3 becomes STATE-2; ENT-6 becomes OP-17; the case exercises OP-16, REL-6, STATE-2, OP-17."}
{"id": "op17-pos-power-of-two-shift", "target": {"kind": "accept"}, "rules": ["OP-17", "REL-6"], "class": "new-case", "why": "Conclusion section 4 item 3: the ishl row at one and the amount is the value the unsigned ishr row divides by. Today ENT-6 states it as the power atom and accepts."}
{"id": "op6-pos-checked-integer-evidence", "target": {"kind": "run", "exit": 0}, "rules": ["OP-17", "STATE-2", "REL-6", "GIVE-1", "OP-4"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-6 becomes OP-17; ENT-3 becomes STATE-2; ENT-5 becomes OP-17; FN-9 splits among REL-1, REL-6, REL-2, REL-3 and others; GIVE-1 splits among GIVE-1, GIVE-2; the case exercises OP-17, STATE-2, REL-6, GIVE-1, OP-4."}
{"id": "op6-pos-exact-domain-proofs", "target": {"kind": "run", "exit": 0}, "rules": ["OP-17", "STATE-2", "REL-6", "CONST-2"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-6 becomes OP-17; ENT-3 becomes STATE-2; ENT-6 becomes OP-17; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; the case exercises OP-17, STATE-2, REL-6, CONST-2."}
{"id": "op6-pos-generic-conversions", "target": {"kind": "run", "exit": 0}, "rules": ["OP-17", "FN-2", "FN-4", "REL-6", "REL-3", "TYPE-5", "FORM-5", "STATE-1"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-6 becomes OP-17; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; ENT-2 becomes STATE-1; ENT-6 becomes OP-17; the case exercises OP-17, FN-2, FN-4, REL-6, REL-3, TYPE-5, FORM-5, STATE-1."}
{"id": "op6-pos-nearest-rounding", "target": {"kind": "run", "exit": 0}, "rules": ["OP-17", "OP-3", "FN-2", "REL-6", "REL-3"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-6 becomes OP-17; OP-8 becomes OP-17; FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; the case exercises OP-17, OP-3, FN-2, REL-6, REL-3."}
{"id": "op8-pos-integer-width-edges-run", "target": {"exit": 35, "kind": "run"}, "rules": ["OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; OP-8 becomes OP-17; the case exercises OP-17."}
{"id": "prov6-neg-an-empty-run-release-needs-a-proof", "target": {"kind": "reject", "rule": "OP-14"}, "rules": ["OP-14", "PROV-6", "OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: PROV-6 splits among PROV-6, TYPE-12, OWN-13, STOR-3 and others; ENT-6 becomes OP-17; the case exercises OP-14, PROV-6, OP-17."}
{"id": "x-arith-iadd-wrap-overflow-to-negative", "target": {"exit": 42, "kind": "run"}, "rules": ["OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; the case exercises OP-17."}
{"id": "x-arith-isub-wrap-min-roundtrip-runs", "target": {"exit": 42, "kind": "run"}, "rules": ["OP-17", "OP-7"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; the case exercises OP-17, OP-7."}
{"id": "x-arith-wrapping-overflow-observed", "target": {"exit": 42, "kind": "run"}, "rules": ["OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; the case exercises OP-17."}
```

`t6.jsonl`:

```jsonl
```

`t7.jsonl`:

```jsonl
```

`t8.jsonl`:

```jsonl
```
