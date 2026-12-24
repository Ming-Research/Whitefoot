# The new checker's missing fact sources (item 891)

Which facts the new checker does not derive for the 79 ledger lines that were
out of the ledger because it did not reach their targets, which draft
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
| A. A run's length, a range reference's captured extent, is kept as a value at a storage path, so a write of the run's elements renews it: the exemption covers only a path ending in a range step and a length (`state/compare.rs` `range_length`), not a range parameter's root or a page reference, and a page reference's length shares the path `[Page(k), Length]` with a direct read of the page's length, which a write must renew (`op4-neg-paged-page-place-stale-length`). A cursor a loop rebinds through itself has no length at all: its holder named no place before #1655, so `prefix_measure` in `sources/obligations.rs` finds no value, the bound record is unformed and the active verdict is kept (inferred from code) | REF-4 (the one measure `len` of a formed reference equals `hi - lo`), MSR-1 (a run's length is no place), OWN-7 (a page step's captured extent) | witness `range-length-across-call` rejected at its postcondition; `x-child-reborrow-run` rejected at `out^[1_u64]` after `write_byte(out: out)` | 24 `t8` host runs, `systcp-connection-two-halves`, `x-child-reborrow-run`, `ent2-pos-borrowed-page-length-after-append` (27) |
| B. MSR-1's `len <= cap` enters only at a program read of the length (`sources/measures.rs` `measure_facts`, reached from an analysis `Read`), never at a relation's read of it | STATE-2, row "a read of a measure" | `take-place-back-no-read` rejected, `take-place-back-with-read` (one added `let seen = window^.len;`) accepted | the 13 `ref2-*` lines, `msr3-pos-entry-written-reference-ensures`, `op10-pos-insert-remove-append-split` (15) |
| C. A measure the type fixes is its constant only where the state reads it from a root (`state/table.rs` `leaf`), not below a value (`sub_of`), so `cap` of a `Slots<u8, 4>` is 4 at one site and a value of its own at another | STATE-2, row "a read of a measure": a constant measure equals its const argument | code; the payload `the integer 4 == a value a parameter held at entry` | `call4-pos-result-field-measure-reaches-the-caller`, `msr5-pos-measures-through-owned-transfers`, `msr5-pos-two-measure-clause` (3, the last also needs B) |
| D. A key-set selection's length: the entries view `&m^[ks^]` is not given `len == ks^.len`, and the loop header renews it (inferred from the payload and `sources/measures.rs` `borrow`, which gives only range formations a length) | TYPE-12 `Entries<V>`, `len exact`; the appendix's map paragraph: a reference formed by subscripting a map with a `KeySet` place `ks` "names at each index the entry under `ks`'s key at that index, and its `len` is `ks`'s" | payload `i < the value a loop iteration starts with` | `share-pos-map-callee-key-and-set-one-object` (1) |
| E. Operation rows at constant operands: no row publishes its value where every operand's interval is one value, so `2147483647_i32 +wrap 1_i32`, shifts and rotations have no exact result; a conversion's domain atom over constants and a conversion between type parameters are not judged | OP-17: "When every operand's interval is one value, the hull of an integer result is the row's value at those values"; "When every operand is constant, a domain atom has its predicate's value"; a conversion with type-parameter endpoints is judged at every admitted pair | code (`sources/operations.rs` `integer_facts` has no such case; `operations.rs` conversion cells give `None` for generic endpoints) | the five wrap, shift and rotate lines, `op1-pos-integer-width-sign-run`, `op6-pos-exact-domain-proofs`, `op6-pos-nearest-rounding`, `op6-pos-generic-conversions` (9) |
| F. A shift's quotient: the unsigned right shift publishes its `/` facts on a value of its own, `quotient`, not on its result, and `*(r, P)` is not `*(quotient, P)` (inferred from `operations.rs` `right_shift_facts`) | OP-17: the shift's result is the value of `/` at the operand and the power, with that row's facts | payload `product <= total` | `msr4-pos-narrow-shift-quotient-product-bound`, `msr4-pos-shift-quotient-product-bound`, `op17-pos-power-of-two-shift` (3) |
| G (fixed, see below). Truth values: a Bool a comparison, a truth row or a value equality computed is not opened by its combination where a requirement names it, and the relation formation numbers `True` 0 (the draft's declaration order) while the IR, the state and the derivation number it 1 (`relation/form.rs` `true_tag`, `sources/branches.rs` line 50, `derive/problem.rs` `constant_of`) | DER-1 step 4, "a truth row's combination" is an open item; REL-1's value equality | `bool-requirement-true-literal` rejected (both literals reject today: the goal's tag atom is not the literal's) | the three `ent4-pos-origin-*`, `fn8-pos-disjunctive-guard-through-exact-alias`, `fn8-pos-opaque-guard-survives-holder-rebinding`, `op16-pos-requires-struct` (6) |
| H. Variants across joins and routed results: a constructed variant's tag is no fact, a join whose remaining inputs each hold another variant still selects an exit (`sources/contracts.rs` `may_hold` reads only a construction), a checked integer conversion's `Ok` edge does not publish `z == a`, and a payload bound a routed postcondition gives does not reach an operation's interval (confirmed by item 1654, section "Cause H", and `z == a` by item 1652, the last section; item 1653 made a constructed variant's tag a constant) | STATE-3, STATE-4, REL-5, OP-17's `cvt.checked` row | payloads of the record | `ent5-pos-enum-copy-value-delivery`, `ent5-pos-enum-move-value-delivery`, `fn9-neg-result-empty-forward`, `fn9-pos-result-conditional-joins`, `fn9-pos-result-value-transport`, `fn9-pos-routed-ok-struct-payload-match`, `fn9-pos-routed-ok-struct-payload-propagate`, `op6-pos-checked-integer-evidence` (8) |

The two lines `op14-neg-free-empty-nonempty-window` and
`prov6-neg-an-empty-run-release-needs-a-proof` were rejections at the right
site under another rule than their target's: the new checker cites REL-6, and
the target cited OP-14, since the draft stated the domain twice. Item 1715
states it once, as the requirement of `free_empty`'s record [OP-17, PRE-1],
so the targets are REL-6 and both lines are in `t5.jsonl`.

## The reports

| Report | Under the draft's rules | Probes |
| --- | --- | --- |
| O367, a write through a descending cursor | Reproduced: a range cursor narrowed in a loop loses its length at a write of an element's field (OP-4 at the read back), while the same write through a cursor formed without a loop, and two reads through the loop's cursor with no write, are accepted. Cause A. The second point, two cursors in two subtrees, was not probed then. #1655 describes each cursor a loop rebinds by the places it may name at the header, a known prefix with unknown steps below it where it descends (`state/targets.rs` `describe_headers`), so a write through one cursor keeps a fact read through another in a separate field (`state5-pos-loop-cursors-in-separate-fields-keep-a-fact`), and two cursors in one subtree lose it (`state5-neg-loop-cursors-in-one-subtree-lose-a-fact`) | `cursor-field-write-keeps-length` rejected; `cursor-straight-field-write`, `cursor-read-twice-no-write` accepted |
| O370, a rebound reference and its target | Not reproduced: the guard through the rebound holder proves the call through the target, and the reverse; the ready lines `fn8-neg-guard-through-rebound-local-holder` and `fn8-neg-old-holder-guard-through-original-target` reach their accept targets; `fn8-neg-guard-before-holder-rebinding`, `fn8-neg-guard-on-one-target-of-joined-holder` and `inv1-pos-header-invariant-through-rebound-reference` (the `walk` the report names) keep theirs. The disjunctive form, ready line `fn8-neg-disjunctive-guard-through-rebound-alias`, was rejected by cause G and reaches its target since that is fixed | `rebind-guard-target-call-holder` accepted |
| O371, a reference that names one of two windows | Reproduced at the time of the probes: the new checker resolved a call's reference argument only when it named one place, so the record was unanswered and the active rejection (`FN-8`) stood. Since #1655 a write or read through the reference is decided for the window each branch names (`state/targets.rs` `fold`), and `state3-pos-write-through-joined-reference-keeps-each-window` is accepted; one full window is still refused | `joined-slots-place-back` rejected at FN-8; `joined-slots-one-full` rejected |
| O381, a ring moved into a box | The draft gives no fact through `box_new`, which has no postcondition [STATE-3: a call's result is a value of its own], so the rejection is the draft's; `box_ring_new` publishes the boxed ring's empty length | `boxed-ring-length-zero` rejected; `box-ring-new-length-zero`, `unboxed-ring-length-zero` accepted |
| O385, call arguments resolved by a function-wide inventory | The new checker reads each argument's paths at the call (`state/accesses.rs` `row_accesses` resolves the reference's value at that point to its places, through `argument_naming` and `named_node`), and its parallel permission reads the same state's accesses; only the IR's list of roots a call may write falls back to every published origin where the flow shows none (`analysis_form/roots.rs` `current_roots`). A reference with several targets is O371's, answered by #1655 | code |
| O412, an effect row naming one segment | Not reproduced: `writes(s[k])` and `writes(values.inner[item])` are admitted, and a fact about another segment survives the call | `segment-row-one-segment`, `boxed-segment-row-one-segment` accepted |
| O422, a field's bound written back | Not reproduced: an element's field (`ent6-neg-field-image-element-field`, accept), an integer reference `p^` and a box's content field keep a requirement's bound through the write back; a write of another element at an unproved index refutes it | `reference-integer-bound-write-back`, `box-content-field-bound` accepted; `element-field-bound-other-write` rejected |
| O423, a field difference or product | Not reproduced: `span.end - span.start` under a requirement, through a reference, under a guard and under a type invariant, and `stride * header^.height` under two bounds, are accepted; a write of the field and a write through a local reference to it refute the difference | the six `field-*` probes as their targets |
| O427, the input of a checked float conversion | The draft's verdict: OP-17's `cvt.checked` row publishes `z == a` only between integer types, and `op6-neg-checked-float-domain-evidence` keeps its reject target; using the payload, or branching on `cvt.defined`, is accepted | `float-checked-payload`, `float-defined-guard` accepted |
| O428, an Option result forwarded with a routed range clause | Not reproduced: the forward is accepted (a range clause keeps the active verdict) and a producer without the promise is refused | `option-routed-range-forward` accepted; `option-routed-range-forward-unpromised` rejected at RANGE-3 |

## The ready lines

Of the 182 lines of `tests/conformance/next/ready/t3.jsonl` and `tests/conformance/next/ready/t4.jsonl`, 16 with a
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

Eighteen with a reject target were accepted by the draft front end: six
`prf1-pos-*` lines whose PRF-1 target is the redundancy judgment, eleven
`type11-neg-*` lines whose functions keep the active verdict, and
`ent5-neg-loop-head-sibling-element-measure`. The new checker did not answer
the subscript of that case's requirement `rows^[2_u64].len >= 1_u64`, so
`probe` kept the active verdict. With the same fact given by an `if` instead,
the new checker decided `probe` and rejected the inner read at OP-4
(run 51118687017): its loop header already keeps no fact of a place written at
another constant subscript, as STATE-5 states and decision
`head-kill-without-facts` chose.

The new checker now answers the subscripts a function's own requirements read,
each in the entry state after the earlier requirements, and that line is in the
ledger with those whose target is REL-6 at a relation's subscript (item 1656).
It also answers those a loop header invariant reads, at each input of the
header before the invariant, those a local invariant reads, at its point, and
those a certificate's comparison step reads, with the certificate, and a read
through a page selector has a value (item 1669). A function whose
postcondition reads a subscript still keeps the active verdict, since the walk
forms no goal for that bound.

Answering an invariant's subscript made the new checker decide
`ent5-pos-grow-loop-filled-measure`, a counted loop that grows a cell each
iteration, and reject it (run 51180242529): the growth row writes the whole
cell, so by the text STATE-5 then had the header knew neither the cell's length nor
its elements. The owner's decision `growth-keeps-filled-facts` keeps both, and
refused proving them again in the loop. The checker's header therefore treats
a growth as writing the capacity alone, as the state after the row does, while
any other write of the loop renews what it writes; the row's effects, which
decide reference validity and parallel permission, stay the whole cell. The
draft now says so in general (item 1771): STATE-3 defines the places a step
changes, for a call of an operation table row those its Result cells do not
give unchanged, and STATE-5 and the state after the step both read that
definition. So a ring's front rows keep the capacity at a header too, and
`split_off` keeps its source's elements below the index in straight-line code.

## Cause H: variants and routed bounds through joins (item 1654)

Runs: 51052994307 (before, `8622c553f`), 51052995691 (prototype, `69af5a03d`),
51054009387 (part counts before, `450a8c423`), 51054015405 and 51054013697
(prototype with the `join-*` probes, the whole ledger walk, the corpus walks
and the `semantic::` tests), 51057048005 (count of places before, `e51e74122`),
51057049254 and 51057051259 (second prototype, `3075d03de`: the counts, and the
same walks without the probes).

One join is within the draft. REL-6 owes a routed postcondition "in the state
where it holds that variant", so in that state each input's routed relation
holds under that input's condition alone. DER-1 step 2 takes a joined value as
the input's "under that input's conditions", and step 4 makes a join near
through "a value that its inputs' facts name", which serves only if the case of
an input holds that input's facts. The new checker on main reads it so. With
the prototype the seven lines of this cause reach their targets, and the whole
ledger walk passes (run 51057051259).

A type invariant one variant's payload carries is published in the same
form, its relation under that variant, and an exit's goal of it assumes what
holds of the value under the variant, so each input of a joined value gives it
(#1669). An invariant through two payload steps, a subscript or a range of its
own stays a clause and gets no such relations. The draft front end takes these
verdicts from the active checker, so no ledger case can tell the two apart: a
joined enum whose payload carries an invariant, with and without a written
`ensures` of it, is accepted with the relations given there (run 51058719667)
and without them (run 51058716245), and one with a broken payload is rejected
as FN-9 in both. The kernel test
`a_joined_values_payload_keeps_its_types_invariant` shows the difference.

Through two joins there are two situations:

- Both inputs of the second join stay possible (`join-both-joined`,
  `join-constructed-both`). A join "is probed and never split", so the second
  join is not decided and neither is the first. The draft rejects these.
- One input of the second join is refuted (`join-sequential-joins`,
  `join-inner-join-checked`). Step 4 adds the case left, and the first join's
  cases are tried with it. The bound of an input there depends on both joins,
  one decided and one being tried. No sentence of DER-1 or STATE-4 says whether
  a case being tried holds such a fact: step 4 has an instance assert its
  conclusions where "the literals entail" its premises and tries a case with
  the theory step alone. The checker asserts a fact under several joins only
  once all its conditions are entailed (`derive/problem.rs` `fact`), and so
  rejects. That is its reading and not the draft's word. The Lean model does not
  settle it either: no map from the state's facts to its `Problem` is written
  yet (`LEAN-L9.md`).

For an integer the first join's recorded bound serves [STATE-4]; a payload was
no place STATE-4 bounded when these ran. The verdicts, on the prototype for the draft's rules:

| Probe | Active checker | Draft's rules |
| --- | --- | --- |
| `join-sequential-joins`: a joined call result is one input of a second join | accept | reject REL-6 |
| `join-both-joined`: both inputs of the second join are joined call results | accept | reject REL-6 |
| `join-constructed-both`: the same with constructed variants | accept | reject REL-6 |
| `join-inner-join-checked`: a joined checked conversion is an input | accept | reject REL-6 |
| `join-product-of-joined-payload`: one join, the product of two payload fields | accept | reject OP-17 |
| `join-constructed-sequential`: constructed variants, one input joined | accept | accept |
| `join-sequential-through-match`: a match between the joins states the bound as an invariant | accept | accept |
| `join-product-invariant`: an invariant states each field's bound before the product | accept | accept |
| `join-integers-both`: `join-both-joined` with integers in place of the enum | reject FN-9 | accept |

The product is rejected because an operation's domain by intervals reads facts
"with no branch split" [OP-18], and no join bound of the payload is recorded.
Since item 1754 STATE-4 bounds the integers and lengths in a joined value, those
in an enum's payload under its variant, so the programs the table shows rejected
by the draft's rules through two joins and the product are accepted. The question
above on a fact under two joins no longer decides them
(`research/investigations/payload-bounds-at-joins/RESULTS.md`).
On these commits `join-inner-join-checked` also lacks the `z == a` that a
checked integer conversion's `Ok` edge did not publish then, the part of row H
item 1652 took; that item's run 51051664706 rejects it with that fact.

Three lookups walked every path through a chain of joins that each take the
two values before. The counts at 12 and 24 joins, by the tests in
`semantic::tests::kernel_state`:

| Lookup | 12 joins | 24 joins | Test |
| --- | --- | --- | --- |
| a part of a joined value (`sub_of`) | 465 | 150049 | `a_part_of_a_chain_of_joins_resolves_each_joined_value_once` |
| a joined reference's measure (`measure_of_reference`) | 951 | 300143 | `a_measure_of_a_chain_of_joined_references_resolves_each_reference_once` |
| the places a joined reference names (`holder_targets`) | 1162 | 375122 | `the_places_of_a_chain_of_joined_references_resolve_each_reference_once` |

The counter is one for all three, so a row counts what its program resolves in
total. The first two rows were counted before `holder_targets` was. #1655 has
since replaced `holder_targets` by a walk that resolves each reference once
(`state/targets.rs` `head`), which the counter now counts. With each result of
one lookup kept, all three grow at most five times when the chain doubles.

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

## Causes E and F and the checked conversion (item 1652)

Item 1652 takes the 9 lines of cause E, the 3 of cause F and
`op6-pos-checked-integer-evidence` of cause H. Prototypes on no branch
confirmed each cause by removing it, and the compiler now does what the third
one did. The verdicts are measurements of
2026-12-22 on `720b34b06`.

| Commit | Holds | Run | Result |
| --- | --- | --- | --- |
| `2524f4f8f` | the 13 lines back and 30 probes, no change of the compiler | 51045083625 | the 13 miss as the pending record says |
| `e95a3b1b5` | the first prototype | 51045090759, 51045087684 | 11 of the 13 reach their targets; one unit test fails, a fault of the prototype |
| `733f43971` | the second prototype, 36 probes | 51047603709 | the whole ledger walk passes, the 13 lines and the 36 probes among them; `--lib semantic::` 2337 of 2337; the corpus recordings of the new checker 36 of 36 |
| `684f4e23d` | the third prototype, 39 probes and three unit tests, after review | 51050608550 | the whole ledger walk passes (2412 entries); `--lib semantic::` 2340 of 2340; the corpus recordings 36 of 36 |

The probes are 39 of the `op17-*` cases of `tests/conformance/next/cases/`,
each with a control beside it.

What the runs showed beyond the causes above:

- A hull is not the row's value at single operands: `ictz(0_u8)` publishes
  `[0, 8]` and `ipopcount(255_u8)` `[1, 8]`, so the value replaces the hull
  wherever the hull is wider than one value. Keying on "no hull published"
  left `op8-pos-integer-width-edges-run` rejected.
- A saturating row's value is the clamped result and a `defined` row's result
  is a truth value: `every_published_row_fact_holds_at_the_values_the_row_computes`
  refused the first prototype, which gave a `defined` row an integer value.
- A fact "where the result holds `Ok`", published at the checked step, does
  not pass a join: a join's choice is probed, and a probe asserts no
  conditional fact [DER-1 step 4]. The facts of the `Ok` edge given to each
  input of the joined value under that input's condition do, at the match's
  edge and at the exit alike. Integer checked rows have the same gap at an
  exit, joined or not.
- An `else if` chain of checked results is one join and reaches its bound at
  the exit. A joined result bound to a name and given into a second join does
  not (`7bdeacd5b`, run 51051664706): a probe of the outer join asserts no
  fact that depends on the inner one. No ledger line needs it. Where the
  conditions of both joins are known at the use, the bound is reached
  (`op17-pos-checked-nested-join-known-arms`) if the inner join lies on every
  way to that point. One inside an arm of the outer join is rejected (`7797e901b`,
  run 51055293109), as nothing excludes that the inner join was bypassed
  where the outer took that arm (`derive/problem.rs` `bypasses`).
- A struct constant's field had no value, since the read of a named constant
  followed subscripts only.
- Two rows still had no exact value in the second prototype: a signed `%`,
  whose hull at `-7` and `3` is `[-2, 0]`, and `ishr.wrap` by an amount of the
  width or more. A test that only checks published facts for truth cannot
  show a missing one; the third prototype also tests that single operand
  values leave each result one value.
- The cells of all admitted pairs together suffice for a conversion's atom and
  do not equal it, so they may not refute it: `200_u32` converted to a
  `D: Int` is unproved, not refuted.
- Joins that share inputs have exponentially many paths. Each checked result
  below a second join gives its facts once: a chain of 6 to 30 joins gives the
  exit 3 facts each time. `State::sub` walked such paths too, with no memory.
- Those facts hold wherever the row at those operands is `Ok`, so they read no
  interval of the step: a later step of the same row at the same operands has
  the same value, and a bound read inside a branch need not hold there
  (`op17-neg-checked-nested-join-interval`). A constant operand is one value
  at every step and keeps its facts.
