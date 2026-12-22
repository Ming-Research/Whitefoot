# The new checker's missing fact sources (item 891)

Which facts the new checker does not derive for the 79 lines of
[`NEW-CHECKER-PENDING.md`](../spec-redesign/NEW-CHECKER-PENDING.md), which draft
rule gives each, and whether ten reports written against the active checker
(O367, O370, O371, O381, O385, O412, O422, O423, O427, O428) still hold under
the draft's rules. The verdicts below are measurements of 2026-12-21; the
causes are confirmed only where a witness or a line of code is named beside
them, and are otherwise marked inferred.

## Method

Each judgment ran `ledger/<id>` in the fast workflow on a scratch commit that
is on no branch: the pending lines put back into their ledger files, and each
probe of [`probes/`](probes) as a `new-case` entry of a temporary ledger file
whose target is the verdict the draft's rules give by our reading. A probe's
verdict is the draft front end's [decision
`draft-shared-state-rules-run-beside-the-active-ones`]: the new checker's where
it answers every record of the function, the active checker's otherwise, so an
accepted probe shows what the draft front end gives, not which checker gave it.
A rejection citing an active rule (`FN-8`, `RANGE-3`) is the active verdict
kept.

| Commit | On | Runs |
| --- | --- | --- |
| `df705b06d` | `531bf8e95` with the 80 lines back and the first probes | 50793939597, 50793942956 |
| `34069ca80` | `fb7be6dce` with corrected probes and every T3 and T4 ready line | 50794999526, 50795006439 |

No file under `compiler/`, `lib/` or `tests/conformance/` differs between
`531bf8e95` and `c42821c81` (`git diff --stat`), so both judgments hold for that
head.

## The 79 lines

74 miss at the rule and site the record gives; the five lines of the group "a
received value's type invariant" (`type11-neg-enum-payload-argument`,
`type11-pos-enum-payload-field-argument`,
`type11-pos-enum-payload-interface-member`,
`type11-pos-enum-payload-option-argument`, `type11-pos-payload-binder-sealed`)
reach their targets, and the removed `share-pos-map-callee-key-and-set` has no
target. The misses have eight causes.

| Cause | Draft rule | Evidence | Lines |
| --- | --- | --- | --- |
| A. A run's length, a range reference's captured extent, is kept as a value at a storage path, so a write of the run's elements renews it: the exemption covers only a path ending in a range step and a length (`state/compare.rs` `range_length`), not a range parameter's root or a page reference, and a page reference's length shares the path `[Page(k), Length]` with a direct read of the page's length, which a write must renew (`op4-neg-paged-page-place-stale-length`). A cursor a loop rebinds through itself has no length at all: its holder names no place (`state/table.rs` `holder_targets` on a cycle), so `prefix_measure` in `sources/obligations.rs` finds no value, the bound record is unformed and the active verdict is kept (inferred from code) | REF-4 (the one measure `len` of a formed reference equals `hi - lo`), MSR-1 (a run's length is no place), OWN-7 (a page step's captured extent) | witness `range-length-across-call` rejected at its postcondition; `x-child-reborrow-run` rejected at `out^[1_u64]` after `write_byte(out: out)` | 24 `t8` host runs, `systcp-connection-two-halves`, `x-child-reborrow-run`, `ent2-pos-borrowed-page-length-after-append` (27) |
| B. MSR-1's `len <= cap` enters only at a program read of the length (`sources/measures.rs` `measure_facts`, reached from an analysis `Read`), never at a relation's read of it | STATE-2, row "a read of a measure" | `take-place-back-no-read` rejected, `take-place-back-with-read` (one added `let seen = window^.len;`) accepted | the 13 `ref2-*` lines, `msr3-pos-entry-written-reference-ensures`, `op10-pos-insert-remove-append-split` (15) |
| C. A measure the type fixes is its constant only where the state reads it from a root (`state/table.rs` `leaf`), not below a value (`sub_of`), so `cap` of a `Slots<u8, 4>` is 4 at one site and a value of its own at another | STATE-2, row "a read of a measure": a constant measure equals its const argument | code; the payload `the integer 4 == a value a parameter held at entry` | `call4-pos-result-field-measure-reaches-the-caller`, `msr5-pos-measures-through-owned-transfers`, `msr5-pos-two-measure-clause` (3, the last also needs B) |
| D. A key-set selection's length: the entries view `&m^[ks^]` is not given `len == ks^.len`, and the loop header renews it (inferred from the payload and `sources/measures.rs` `borrow`, which gives only range formations a length) | TYPE-12 `Entries<V>`, `len exact`; the appendix's map paragraph: a reference formed by subscripting a map with a `KeySet` place `ks` "names at each index the entry under `ks`'s key at that index, and its `len` is `ks`'s" | payload `i < the value a loop iteration starts with` | `share-pos-map-callee-key-and-set-one-object` (1) |
| E. Operation rows at constant operands: no row publishes its value where every operand's interval is one value, so `2147483647_i32 +wrap 1_i32`, shifts and rotations have no exact result; a conversion's domain atom over constants and a conversion between type parameters are not judged | OP-17: "When every operand's interval is one value, the hull of an integer result is the row's value at those values"; "When every operand is constant, a domain atom has its predicate's value"; a conversion with type-parameter endpoints is judged at every admitted pair | code (`sources/operations.rs` `integer_facts` has no such case; `operations.rs` conversion cells give `None` for generic endpoints) | the five wrap, shift and rotate lines, `op1-pos-integer-width-sign-run`, `op6-pos-exact-domain-proofs`, `op6-pos-nearest-rounding`, `op6-pos-generic-conversions` (9) |
| F. A shift's quotient: the unsigned right shift publishes its `/` facts on a value of its own, `quotient`, not on its result, and `*(r, P)` is not `*(quotient, P)` (inferred from `operations.rs` `right_shift_facts`) | OP-17: the shift's result is the value of `/` at the operand and the power, with that row's facts | payload `product <= total` | `msr4-pos-narrow-shift-quotient-product-bound`, `msr4-pos-shift-quotient-product-bound`, `op17-pos-power-of-two-shift` (3) |
| G (fixed, see below). Truth values: a Bool a comparison, a truth row or a value equality computed is not opened by its combination where a requirement names it, and the relation formation numbers `True` 0 (the draft's declaration order) while the IR, the state and the derivation number it 1 (`relation/form.rs` `true_tag`, `sources/branches.rs` line 50, `derive/problem.rs` `constant_of`) | DER-1 step 4, "a truth row's combination" is an open item; REL-1's value equality | `bool-requirement-true-literal` rejected (both literals reject today: the goal's tag atom is not the literal's) | the three `ent4-pos-origin-*`, `fn8-pos-disjunctive-guard-through-exact-alias`, `fn8-pos-opaque-guard-survives-holder-rebinding`, `op16-pos-requires-struct` (6) |
| H. Variants across joins and routed results: a constructed variant's tag is no fact, a join whose remaining inputs each hold another variant still selects an exit (`sources/contracts.rs` `may_hold` reads only a construction), a checked integer conversion's `Ok` edge does not publish `z == a`, and a payload bound a routed postcondition gives does not reach an operation's interval (each inferred from code) | STATE-3, STATE-4, REL-5, OP-17's `cvt.checked` row | payloads of the record | `ent5-pos-enum-copy-value-delivery`, `ent5-pos-enum-move-value-delivery`, `fn9-neg-result-empty-forward`, `fn9-pos-result-conditional-joins`, `fn9-pos-result-value-transport`, `fn9-pos-routed-ok-struct-payload-match`, `fn9-pos-routed-ok-struct-payload-propagate`, `op6-pos-checked-integer-evidence` (8) |

The two lines `op14-neg-free-empty-nonempty-window` and
`prov6-neg-an-empty-run-release-needs-a-proof` are rejections at the right
site: the new checker cites REL-6, the target OP-14. The draft states the
domain twice: the appendix's `free_empty` record requires `window.len ==
0_u64`, owed at a call by REL-6, which is the rule
`op10-neg-place-back-full-window`'s target cites for `place_back`; and OP-14's
own text says "that its length is zero is the row's domain [OP-17]". Which
rule cites it is the draft's choice.

## The reports

| Report | Under the draft's rules | Probes |
| --- | --- | --- |
| O367, a write through a descending cursor | Reproduced: a range cursor narrowed in a loop loses its length at a write of an element's field (OP-4 at the read back), while the same write through a cursor formed without a loop, and two reads through the loop's cursor with no write, are accepted. Cause A. The second point, two cursors in two subtrees, was not probed. It needs what the new checker lacks: a place for a cursor a loop rebinds through itself. Such a holder names no place (`state/table.rs` `holder_targets` on a cycle), so a write through it is unresolved and the loop's writes are unknown (`find_loop_writes`); the active checker's loop summaries (a containing prefix with an unknown tail) have no counterpart in the new state. It belongs with O371, references whose targets the state does not know as one place | `cursor-field-write-keeps-length` rejected; `cursor-straight-field-write`, `cursor-read-twice-no-write` accepted |
| O370, a rebound reference and its target | Not reproduced: the guard through the rebound holder proves the call through the target, and the reverse; the ready lines `fn8-neg-guard-through-rebound-local-holder` and `fn8-neg-old-holder-guard-through-original-target` reach their accept targets; `fn8-neg-guard-before-holder-rebinding`, `fn8-neg-guard-on-one-target-of-joined-holder` and `inv1-pos-header-invariant-through-rebound-reference` (the `walk` the report names) keep theirs. The disjunctive form, ready line `fn8-neg-disjunctive-guard-through-rebound-alias`, was rejected by cause G and reaches its target since that is fixed | `rebind-guard-target-call-holder` accepted |
| O371, a reference that names one of two windows | Reproduced: the new checker resolves a call's reference argument only when it names one place (`state/table.rs` `window` returns none for two), so the record is unanswered and the active rejection (`FN-8`) stands; one full window is still refused | `joined-slots-place-back` rejected at FN-8; `joined-slots-one-full` rejected |
| O381, a ring moved into a box | The draft gives no fact through `box_new`, which has no postcondition [STATE-3: a call's result is a value of its own], so the rejection is the draft's; `box_ring_new` publishes the boxed ring's empty length | `boxed-ring-length-zero` rejected; `box-ring-new-length-zero`, `unboxed-ring-length-zero` accepted |
| O385, call arguments resolved by a function-wide inventory | The new checker reads each argument's paths at the call (`state/accesses.rs` `argument_rows` and `state/table.rs` `window` follow `path_targets`, the holder's content at that point), and its parallel permission reads the same state's accesses; only the IR's list of roots a call may write falls back to every published origin where the flow shows none (`analysis_form/roots.rs` `current_roots`). What remains is O371's: a reference with several targets is renewed with no condition at a write and gives no value at a read | code |
| O412, an effect row naming one segment | Not reproduced: `writes(s[k])` and `writes(values.inner[item])` are admitted, and a fact about another segment survives the call | `segment-row-one-segment`, `boxed-segment-row-one-segment` accepted |
| O422, a field's bound written back | Not reproduced: an element's field (`ent6-neg-field-image-element-field`, accept), an integer reference `p^` and a box's content field keep a requirement's bound through the write back; a write of another element at an unproved index refutes it | `reference-integer-bound-write-back`, `box-content-field-bound` accepted; `element-field-bound-other-write` rejected |
| O423, a field difference or product | Not reproduced: `span.end - span.start` under a requirement, through a reference, under a guard and under a type invariant, and `stride * header^.height` under two bounds, are accepted; a write of the field and a write through a local reference to it refute the difference | the six `field-*` probes as their targets |
| O427, the input of a checked float conversion | The draft's verdict: OP-17's `cvt.checked` row publishes `z == a` only between integer types, and `op6-neg-checked-float-domain-evidence` keeps its reject target; using the payload, or branching on `cvt.defined`, is accepted | `float-checked-payload`, `float-defined-guard` accepted |
| O428, an Option result forwarded with a routed range clause | Not reproduced: the forward is accepted (a range clause keeps the active verdict) and a producer without the promise is refused | `option-routed-range-forward` accepted; `option-routed-range-forward-unpromised` rejected at RANGE-3 |

## The ready lines

Of the 182 lines of `T3-READY-LINES.jsonl` and `T4-READY-LINES.jsonl`, 16 with a
target reach it and 10 have none: `call4-pos-indexed-writable-set-result`,
`call4-pos-result-field-stored-in-array-element`,
`fn10-neg-reference-requires`, `fn10-neg-release-requires`,
`fn8-neg-guard-through-rebound-local-holder`,
`fn8-neg-old-holder-guard-through-original-target`,
`fn8-neg-requires-non-bool-check`, `fn9-neg-return-call-result`,
`fn9-neg-return-subscript-element`,
`rel1-neg-requirement-bool-disequality-unproved`,
`rel1-pos-requirement-struct-disequality`,
`type11-neg-measure-read-keeps-debt`, `type11-pos-box-content`,
`type11-pos-nested-inner-outer`, `type11-pos-received-value-sealed` and
`const2-neg-enum-const-with-a-window-payload` reach theirs.

Eighteen with a reject target are accepted by the draft front end: six
`prf1-pos-*` lines whose PRF-1 target is the redundancy judgment, eleven
`type11-neg-*` lines whose functions keep the active verdict, and
`ent5-neg-loop-head-sibling-element-measure`, whose target reasons from ENT-5
that a loop's write of `rows^[1_u64]` overlaps `rows^[2_u64].len` at the
header, while STATE-5 takes "each subscript standing for any of its values",
and the constant 1 has the one value 1.

## Truth values and exact coefficients (item 1653)

The six lines of cause G and `fn8-neg-disjunctive-guard-through-rebound-alias`
are back in the ledger, and `Limit::BeyondI128` is gone. A computed truth value
is defined by what it states (`compiler/src/semantic/kernel/truth.rs`), `True`
is variant 0 in the formation, the state and the derivation alike, a value
equality over a struct, an enum or an array is its parts, and a relation's
numbers are exact (`compiler/src/semantic/kernel/number.rs`).

The probes asked what the six lines ask, one reason at a time, and for a merged
coefficient beyond `i128`. The targets were our reading of the draft's rules;
the names ending in `-neg` or `-false` were controls. The equality and the
coefficient probes are now cases, `op16-pos-` and
`op16-neg-requires-a-nested-struct-equality`, and `rel2-pos-` and
`rel2-neg-a-merged-coefficient-beyond-i128-is-exact`; the others are the tests
of `compiler/src/semantic/tests/kernel_derive/truths.rs`.

Measured on 2026-12-22 as `ledger/<id>` on scratch commits that are on no
branch, each the branch at 323e37cb2 or 377ccdce7 with the probes as ledger
entries.

| Commit | Change to the new checker | Run | Result |
| --- | --- | --- | --- |
| `3d4fa5e86` | none | 51048325116 | the controls `guard-false`, `xor-neg`, `eq-nested-neg` and a `False()` argument reject; every accept target is rejected at REL-6 (`wide` was misspelled there and stopped at FORM-2) |
| `e228ee328` | an edge's variant fact names the tag value a relation reads, the numbers left as they are | 51049088087 | `False()` and `guard-false` are accepted, `True()` and `guard-true` rejected: the two numberings are opposite |
| `51fd2aaef` | the same with `True` numbered 0 on both sides, and a tag of a comparison, domain query or truth row defined by its relation | 51049095862 | every truth value probe, five of the six lines and the three `ent4-neg-origin-*` controls reach their targets; `eq-nested` and `op16-pos-requires-struct` do not |

So the cause of the five lines was that the problem of an obligation named one
tag by two atoms with no relation between them, and that no definition related
a tag to the comparison it holds; the opposite numbering was harmless only while
the atoms stayed apart. The `wide` pair passed on `e228ee328`, where the formation
stopped at `Limit::BeyondI128` and the function kept the active verdict; the
stop itself was the failure of
`driver::tests::relation_formation::a_merged_coefficient_beyond_i128_is_formed`
(run 51049084917).
