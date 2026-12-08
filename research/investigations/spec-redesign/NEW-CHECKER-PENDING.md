# Ledger lines the new checker does not reach yet

Item 796 put the new checker's answers behind the draft's rules: under
`RuleSet::Draft` a function whose records the new checker answers takes its
verdict from them (`compiler/src/semantic/check/draft_acceptance.rs`). The 84
ledger entries below then missed their target in the ledger test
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
back here.

## What the new checker does not derive

### A written reference's length across a host call (25)

The length of a reference the function writes, at its exit, after a host or library call that writes the referent's elements: the call's row and contract leave the run's length unchanged, which the new checker does not carry across the call, so `next <= destination^.len` (or the call's `end <= source^.len`) is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `syscreate-run-below-subdirectory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syscreate-run-existing-directory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syscreate-run-existing-file-kept` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syscreate-run-links` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syscreate-run-names` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syscreate-run-new-file` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `syshostpath-run-absolute-from-file` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `read <= a value a call or a write left in storage` |
| `syshostpath-run-data-directory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `read <= a value a call or a write left in storage` |
| `syshostpath-run-linked-components` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `read <= a value a call or a write left in storage` |
| `syshostpath-run-missing-directory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysreplace-run-open-handles` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysreplace-run-remove-twice` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysreplace-run-rename-missing` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysreplace-run-rename-replaces` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysreplace-run-sync-directory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `systcp-connection-two-halves` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `endpoint <= a value a call or a write left in storage` |
| `sysubdir-run-create` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysubdir-run-dot-names` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysubdir-run-existing` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysubdir-run-file-error` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |
| `sysubdir-run-move-into-directory` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end_2 <= a value a call or a write left in storage` |
| `sysubdir-run-move-missing` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end_2 <= a value a call or a write left in storage` |
| `sysubdir-run-move-open-handles` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end_2 <= a value a call or a write left in storage` |
| `sysubdir-run-move-replaces` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end_2 <= a value a call or a write left in storage` |
| `sysubdir-run-namespace` | `t8.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `end <= a value a call or a write left in storage` |

### A container's length after a call through a reference into it (13)

A container's length after a call through a reference into it (a page, a slot, a ring slot, a range, a boxed or run element): the callee's `ensures` over the referent's length is not tied to the container the reference selects, so `place_back`'s `window^.len < window^.cap` is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `ref2-neg-page-reference-after-user-without-length-ensures` | `t6.jsonl` | Reject("REF-2") | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-neg-slot-reference-after-result-list-without-length-relation` | `t6.jsonl` | Reject("REF-2") | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-neg-slot-reference-after-user-without-length-ensures` | `t6.jsonl` | Reject("REF-2") | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-pos-box-held-page-reference-after-user-length-ensures` | `t6.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-pos-page-reference-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-pos-page-reference-element-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-pos-page-reference-symbolic-index-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-pos-range-reference-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-pos-ring-slot-reference-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-pos-run-element-page-reference-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < a value a parameter held at entry` |
| `ref2-pos-slot-reference-after-result-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-pos-slot-reference-after-result-list-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |
| `ref2-pos-slot-reference-after-user-length-ensures` | `t6.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 8` |

### A window's length after a library call (7)

A window's length after a library call that writes it (`place_back`, `take_back`, `split_off`, `free_empty`, a child reborrow): the prelude function's postcondition over the length is not applied at the call.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `ent2-pos-borrowed-page-length-after-append` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage == 1_u64` |
| `msr3-pos-entry-written-reference-ensures` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage < the integer 4` |
| `op10-pos-insert-remove-append-split` | `t5.jsonl` | Accept | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage + a value a call or a write left in storage <= the integer 4 + 1_u64` |
| `op14-neg-free-empty-nonempty-window` | `t5.jsonl` | Reject("OP-14") | reject [REL-6] UndischargedRelation: `a value a call or a write left in storage == 0_u64` |
| `prov6-neg-an-empty-run-release-needs-a-proof` | `t5.jsonl` | Reject("OP-14") | reject [REL-6] UndischargedRelation: `a value a parameter held at entry == 0_u64` |
| `type11-neg-received-value-keeps-debt` | `t3.jsonl` | Reject("OP-4") | reject [REL-6] UndischargedRelation: `0_u64 < a part of a value the program computes` |
| `x-child-reborrow-run` | `t6.jsonl` | Run(0) | reject [OP-4] UnprovedObligation: `1_u64 < a value a call or a write left in storage` |

### A measure fixed by a type or moved with its value (3)

A measure fixed by a parameter's type: the capacity of a `Slots<u8, 4>` held at entry, or a length moved with its value, is not the type's constant or the moved value's, so the postcondition or requirement over it is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `call4-pos-result-field-measure-reaches-the-caller` | `t1.jsonl` | Run(7) | reject [REL-6] UndischargedRelation: `the integer 4 == a value a parameter held at entry` |
| `msr5-pos-measures-through-owned-transfers` | `t1.jsonl` | Accept | reject [REL-6] UndischargedRelation: `the integer 4 == a value a parameter held at entry` |
| `msr5-pos-two-measure-clause` | `t1.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `a part of a value the program computes <= a part of a value the program computes` |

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

### A variant or payload fact across a join or a routed result (9)

A variant or payload fact of a value joined from branches or taken from a callee's routed result: the join gives the value the branch takes with no variant fact, or the payload's bound from the callee's routed `ensures` is not carried, so a routed postcondition, a payload's requirement, an operation on a payload field, or REL-5's selection of no exit is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `ent5-pos-enum-copy-value-delivery` | `t3.jsonl` | Run(6) | reject [REL-6] UndischargedRelation: `the value the branch taken gives <= 7_u64` |
| `ent5-pos-enum-move-value-delivery` | `t3.jsonl` | Run(7) | reject [OP-17] UnprovedObligation: `cvt.defined::<u64, u8>(value)` |
| `ent6-pos-field-image-call-result` | `t1.jsonl` | Accept | reject [OP-17] UnprovedObligation: `e.value -defined w` |
| `fn9-neg-result-empty-forward` | `t3.jsonl` | Reject("REL-5") | reject [REL-6] UndischargedRelation: `the value the branch taken gives == 0_i32` |
| `fn9-pos-result-conditional-joins` | `t3.jsonl` | Accept | reject [REL-6] UndischargedRelation: `payload <= 9_i32` |
| `fn9-pos-result-value-transport` | `t3.jsonl` | Run(27) | reject [OP-17] UnprovedObligation: `shifted *defined 10_i32` |
| `fn9-pos-routed-ok-struct-payload-match` | `t3.jsonl` | Run(24) | reject [OP-17] UnprovedObligation: `width *defined 4_u32` |
| `fn9-pos-routed-ok-struct-payload-propagate` | `t3.jsonl` | Run(24) | reject [OP-17] UnprovedObligation: `columns *defined 4_u32` |
| `op6-pos-checked-integer-evidence` | `t5.jsonl` | Run(0) | reject [REL-6] UndischargedRelation: `the value the branch taken gives <= 7_u8` |

### A conversion's domain (6)

A conversion's domain [OP-17]: the interval of a count or a shifted value converted to a narrower integer, a float conversion's row, or a conversion between type parameters is not derived.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths` | `t1.jsonl` | Run(2) | reject [OP-17] UnprovedObligation: `cvt.defined::<u64, u8>(seen)` |
| `op1-pos-integer-width-sign-run` | `t5.jsonl` | Run(42) | reject [OP-17] UnprovedObligation: `cvt.defined::<i64, u8>(shifted)` |
| `op6-pos-exact-domain-proofs` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<u32, f32>(a value the program computes)` |
| `op6-pos-generic-conversions` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<a numeric type parameter, a numeric type parameter>(a value the program computes)` |
| `op6-pos-nearest-rounding` | `t5.jsonl` | Run(0) | reject [OP-17] UnprovedObligation: `cvt.defined::<f64, f32>(the result of an operation the program applies)` |
| `own6-pos-a-helper-re-lends-its-view-destination` | `t6.jsonl` | Run(2) | reject [OP-17] UnprovedObligation: `cvt.defined::<u64, u8>(seen)` |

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

### A received value's type invariant (6)

A type invariant [INV-2] of a value received from a call or a payload binder, which the invariants' block (C7, #474) gives: the sealed field's length or bound is not a fact where the value is received.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `type11-neg-enum-payload-argument` | `t4.jsonl` | Reject("REL-6") | reject [OP-4] UnprovedObligation: `at < a value a parameter held at entry` |
| `type11-pos-call-result-sealed-at-receiver` | `t3.jsonl` | Accept | reject [OP-4] UnprovedObligation: `0_u64 < a part of a value the program computes` |
| `type11-pos-enum-payload-field-argument` | `t4.jsonl` | Run(7) | reject [OP-17] UnprovedObligation: `h -defined l` |
| `type11-pos-enum-payload-interface-member` | `t4.jsonl` | Run(12) | reject [OP-4] UnprovedObligation: `at < a value a parameter held at entry` |
| `type11-pos-enum-payload-option-argument` | `t4.jsonl` | Run(7) | reject [OP-4] UnprovedObligation: `at < a value a parameter held at entry` |
| `type11-pos-payload-binder-sealed` | `t3.jsonl` | Accept | reject [OP-4] UnprovedObligation: `0_u64 < a value a parameter held at entry` |

### A loop header's bound (1)

A loop header's value: the bound of a counted loop's binder against the length a callee's key and set give is not derived at the write.

| Case | Ledger file | Target | Under the draft's rules now |
| --- | --- | --- | --- |
| `share-pos-map-callee-key-and-set-one-object` | `t7.jsonl` | Run(13) | reject [OP-4] UnprovedObligation: `i < the value a loop iteration starts with` |

The removed entry `share-pos-map-callee-key-and-set` of `t7.jsonl` names
`share-pos-map-callee-key-and-set-one-object` as its replacement, so it moved
with it and moves back with it.

## The lines

Each line as its ledger file held it, by file.

`t1.jsonl`:

```jsonl
{"id": "call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths", "target": {"exit": 2, "kind": "run"}, "rules": ["REF-4", "SET-1"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (REF-4 -> REF-4)."}
{"id": "call4-pos-result-field-measure-reaches-the-caller", "target": {"exit": 7, "kind": "run"}, "rules": ["REL-3", "REL-1", "REL-6", "MSR-3"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (CALL-4 -> REL-3; FN-9 -> REL-1, REL-6, REL-3)."}
{"id": "ent2-pos-borrowed-page-length-after-append", "target": {"kind": "accept"}, "rules": ["STATE-1", "STATE-2", "REF-4", "TYPE-12", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (REF-4 -> REF-4, TYPE-12; FN-8 -> REL-6)."}
{"id": "ent4-pos-origin-affine-child", "target": {"kind": "accept"}, "rules": ["DER-1", "OP-17", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "ent4-pos-origin-boolean", "target": {"kind": "accept"}, "rules": ["DER-1", "STATE-2", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "ent4-pos-origin-nested", "target": {"kind": "accept"}, "rules": ["DER-1", "STATE-2", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
{"id": "ent6-pos-field-image-call-result", "target": {"kind": "accept"}, "rules": ["OP-17", "REL-3", "STATE-2"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (TYPE-11 -> REL-3)."}
{"id": "msr3-pos-entry-written-reference-ensures", "target": {"kind": "accept"}, "rules": ["MSR-3", "FN-3", "REL-1", "REL-6", "CALL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
{"id": "msr4-pos-narrow-shift-quotient-product-bound", "target": {"kind": "accept"}, "rules": ["OP-17", "STATE-2", "REL-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
{"id": "msr4-pos-shift-quotient-product-bound", "target": {"kind": "accept"}, "rules": ["OP-17", "STATE-2", "REL-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
{"id": "msr5-pos-measures-through-owned-transfers", "target": {"kind": "accept"}, "rules": ["REL-2", "REL-1", "REL-6", "SET-1", "MSR-3", "OP-17"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-9 -> REL-1, REL-6)."}
{"id": "msr5-pos-two-measure-clause", "target": {"exit": 0, "kind": "run"}, "rules": ["REL-2", "GRAM-5", "REL-6", "STATE-1", "OP-4"], "class": "renumbered", "why": "Only the cited rule ids change and the verdict stays (FN-8 -> REL-6)."}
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
{"id": "type11-neg-received-value-keeps-debt", "target": {"kind": "reject", "rule": "OP-4"}, "rules": ["OP-4", "INV-2", "REL-3", "STATE-3", "STATE-2"], "class": "new-case", "why": "PR #484 (item #147)'s case type11-neg-received-value-keeps-debt, redone on the redesigned rules: Taking the last value back through a reference to the slot window leaves a debt at the Stack [TYPE-11.S3], which a move into another binding takes along, so no instance is established at that binding [TYPE-11.S7] and its subscript at 0 is unproved [OP-4]. Target reject at OP-4: a subscript of the body is not derived to select an existing slot [OP-4]."}
{"id": "type11-pos-call-result-sealed-at-receiver", "target": {"kind": "accept"}, "rules": ["INV-2", "REL-3", "STATE-3", "STATE-2", "SET-1", "OP-4"], "class": "new-case", "why": "PR #484 (item #147)'s case type11-pos-call-result-sealed-at-receiver, redone on the redesigned rules: A call's result of the struct carries no debt, so the instance is established at the `let` binding, at the destructuring binder and at the `set` target that receive it, and each subscripts its slot window at 0 with no read of the length [TYPE-11.S3, TYPE-11.S7]. Target accept: every instance the place table owes for a value whose type carries an invariant, and every read a relation forms, is derived where it is owed [REL-3, REL-6, INV-2]."}
{"id": "type11-pos-payload-binder-sealed", "target": {"kind": "accept"}, "rules": ["INV-2", "REL-3", "STATE-3", "STATE-2", "ERR-3", "OP-4"], "class": "new-case", "why": "PR #484 (item #147)'s case type11-pos-payload-binder-sealed, redone on the redesigned rules: A by-value `match` binder of an Option parameter's payload and of a matched call result's payload, and the `Ok` binder of `propagate`, each hold a value that took no debt [TYPE-11.S3], so the instance is established at the binder and each subscripts its slot window at 0 with no read of the length [TYPE-11.S7, ERR-3, OP-4]. Target accept: every instance the place table owes for a value whose type carries an invariant, and every read a relation forms, is derived where it is owed [REL-3, REL-6, INV-2]."}
```

`t4.jsonl`:

```jsonl
{"id": "type11-neg-enum-payload-argument", "target": {"kind": "reject", "rule": "REL-6"}, "rules": ["REL-3", "REL-6"], "class": "renumbered", "why": "Section 6, rule ids change: only the cited rule ids change, the verdict stays: TYPE-11 splits among REL-5, REL-3, REL-6, CALL-6; FN-8 splits among REL-6, REL-5, REL-1, REL-3, REL-2, STATE-2 and 2 others; the case exercises REL-3, REL-6. The manifest rejects at FN-8; the rejection is now at REL-6: an instance that a row of the place table owes is not derived where it is owed [REL-3, REL-6]."}
{"id": "type11-pos-enum-payload-field-argument", "target": {"exit": 7, "kind": "run"}, "rules": ["REL-3", "REL-6", "OP-17", "OWN-13"], "class": "renumbered", "why": "Section 6, rule ids change: only the cited rule ids change, the verdict stays: TYPE-11 splits among REL-5, REL-3, REL-6, CALL-6; FN-8 splits among REL-6, REL-5, REL-1, REL-3, REL-2, STATE-2 and 2 others; ENT-5 becomes OP-17; the case exercises REL-3, REL-6, OP-17, OWN-13."}
{"id": "type11-pos-enum-payload-interface-member", "target": {"exit": 12, "kind": "run"}, "rules": ["REL-3", "REL-6", "FN-4", "REL-5"], "class": "renumbered", "why": "Section 6, rule ids change: only the cited rule ids change, the verdict stays: TYPE-11 splits among REL-5, REL-3, REL-6, CALL-6; FN-8 splits among REL-6, REL-5, REL-1, REL-3, REL-2, STATE-2 and 2 others; FN-9 splits among REL-1, REL-6, REL-2, REL-3, REL-5, MSR-3 and 2 others; the case exercises REL-3, REL-6, FN-4, REL-5."}
{"id": "type11-pos-enum-payload-option-argument", "target": {"exit": 7, "kind": "run"}, "rules": ["REL-3", "REL-6", "REL-5", "OP-17", "OP-4"], "class": "renumbered", "why": "Section 6, rule ids change: only the cited rule ids change, the verdict stays: TYPE-11 splits among REL-5, REL-3, REL-6, CALL-6; FN-8 splits among REL-6, REL-5, REL-1, REL-3, REL-2, STATE-2 and 2 others; FN-9 splits among REL-1, REL-6, REL-2, REL-3, REL-5, MSR-3 and 2 others; ENT-5 becomes OP-17; the case exercises REL-3, REL-6, REL-5, OP-17, OP-4."}
```

`t5.jsonl`:

```jsonl
{"id": "op1-pos-infix-rows-run", "target": {"exit": 64, "kind": "run"}, "rules": ["OP-17", "OP-7"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; OP-2 becomes OP-17; the case exercises OP-17, OP-7."}
{"id": "op1-pos-integer-width-sign-run", "target": {"exit": 42, "kind": "run"}, "rules": ["OP-17"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: OP-1 splits among OP-17, OP-7; OP-2 becomes OP-17; the case exercises OP-17."}
{"id": "op10-pos-insert-remove-append-split", "target": {"kind": "accept"}, "rules": ["OP-10", "PRE-1", "REL-6"], "class": "renumbered", "why": "Only the cited rule ids change, the verdict stays: FN-8 splits among REL-6, REL-5, REL-1, REL-3 and others; the case exercises OP-10, PRE-1, REL-6."}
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
{"id":"x-child-reborrow-run","target":{"exit":0,"kind":"run"},"rules":["REF-1","REF-2","TYPE-7","OWN-7","EFF-2","EFF-5","SET-1","OP-4","OP-9","STOR-3"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). EFF-2 stays: EFF-2 keeps the two-direction exactness of a row and its attribution; STOR-3 stays: STOR-3 keeps the derived release and its edges."}
{"id":"own6-pos-a-helper-re-lends-its-view-destination","target":{"exit":2,"kind":"run"},"rules":["REF-4","EFF-5","SET-1"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 stays: REF-4 keeps the formation obligation and the refusal of a base with no range kind."}
{"id":"systcp-connection-two-halves","target":{"kind":"accept"},"rules":["EFF-5","OWN-7","PAR-1","PRE-2","HOST-3"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). PRE-2 becomes PRE-2, HOST-3: PRE-2 keeps the host module records; a host function is an ordinary callable boundary under HOST-3."}
{"id":"ref2-pos-slot-reference-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","OP-10","REL-1","REL-6","CALL-6","EFF-5","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-slot-reference-after-result-length-ensures","target":{"kind":"accept"},"rules":["REF-2","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-slot-reference-after-result-list-length-ensures","target":{"kind":"accept"},"rules":["REF-2","OP-10","REL-1","REL-6","REL-3","CALL-6","GRAM-4","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance; CALL-4 becomes REL-3: the result vocabulary is the result binders as roots of REL-3."}
{"id":"ref2-neg-slot-reference-after-result-list-without-length-relation","target":{"kind":"reject","rule":"REF-2"},"rules":["REF-2","OP-10","REL-1","REL-6","REL-3","CALL-6","GRAM-4"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance; CALL-4 becomes REL-3: the result vocabulary is the result binders as roots of REL-3."}
{"id":"ref2-neg-slot-reference-after-user-without-length-ensures","target":{"kind":"reject","rule":"REF-2"},"rules":["REF-2","OP-10","REL-1","REL-6","EFF-5"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-range-reference-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","REF-4","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 stays: REF-4 keeps the formation obligation and the refusal of a base with no range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-ring-slot-reference-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","OP-10","WIN-1","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-page-reference-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-page-reference-symbolic-index-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-box-held-page-reference-after-user-length-ensures","target":{"kind":"run","exit":0},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-neg-page-reference-after-user-without-length-ensures","target":{"kind":"reject","rule":"REF-2"},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","EFF-5"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-run-element-page-reference-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
{"id":"ref2-pos-page-reference-element-after-user-length-ensures","target":{"kind":"accept"},"rules":["REF-2","REF-4","TYPE-12","OP-10","REL-1","REL-6","CALL-6","OP-17"],"class":"renumbered","why":"The verdict is unchanged and only cited ids change (conclusion section 6: a rejection's cited id changes at dedup, merge or rename). REF-4 becomes REF-4, TYPE-12: REF-4 keeps the formation obligation and the refusal of a base with no range kind; the base's reference-origin cell of the type property table decides its range kind; FN-9 becomes REL-1, REL-6: an ensures clause states one relation; a body owes it at its exits and a caller derives it at a call, REL-6's instance."}
```

`t7.jsonl`:

```jsonl
{"id":"share-pos-map-callee-key-and-set-one-object","target":{"kind":"run","exit":13},"rules":["SHARE-1","EXEC-2","PRE-1","SHARE-2","OP-4","REL-3","REL-6","EFF-2","STATE-2"],"class":"new-case","why":"One-object form of share-pos-map-callee-key-and-set (the stopped one-object branch's source of the case, with a new id): A callee receiving the map state's reference selects both m^[k] and &m^[ks^]. Rule map: SHARE-1 -> SHARE-1 (the state, read-only share and frozen object), EXEC-2 (creation, share and end of handles are the machine's), PRE-1 (the map and key-set function semantics are appendix A's); INV-1 -> REL-3, REL-6; EFF-2 -> EFF-2."}
{"id":"share-pos-map-callee-key-and-set","removed":true,"replaced_by":["share-pos-map-callee-key-and-set-one-object"],"class":"tightened","why":"The old source is no longer a case of the redesigned language: it makes its map with `shared_map_new`. Its one-object form, share-pos-map-callee-key-and-set-one-object, keeps the case's point. Outside the four accept-to-reject classes of conclusion section 6; the ground is the chapter 12 row of section 5 (atomic statements, one statement one shared object; #111, #477), the SHARE-1 and SHARE-2 rows of spec/next/rules/12.tsv (the map-making function joins the map semantics; one target) and the map as a placed value made by `map_new` in the one-object design (C10)."}
```

`t8.jsonl`:

```jsonl
{"id": "syscreate-run-below-subdirectory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syscreate-run-existing-directory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syscreate-run-existing-file-kept", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syscreate-run-links", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syscreate-run-names", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syscreate-run-new-file", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syshostpath-run-absolute-from-file", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syshostpath-run-data-directory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syshostpath-run-linked-components", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "syshostpath-run-missing-directory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysreplace-run-open-handles", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysreplace-run-remove-twice", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysreplace-run-rename-missing", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysreplace-run-rename-replaces", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysreplace-run-sync-directory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-create", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-dot-names", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-existing", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-file-error", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-move-into-directory", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-move-missing", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-move-open-handles", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-move-replaces", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
{"id": "sysubdir-run-namespace", "target": {"exit": 0, "kind": "run"}, "rules": ["PRE-2"], "class": "renumbered", "why": "Section 6 class: rule ids change. Verdict unchanged (run). PRE-2 -> PRE-2: the graph rows of the six host modules."}
```
