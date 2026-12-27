# Which contract forms and constants the draft's rules can judge (item 1946)

The question: which forms that `spec/next/` admits still stop at the active
checker when a program is judged under `RuleSet::Draft`, and whether one
general change removes the stops.

## Forms on main

Main at 96b61c460, run 51507146182. Each program is a `main` with the smallest
function that writes the form.

| Form | Verdict under the draft's rules |
| --- | --- |
| an element of a named constant in a requirement, a `define` or a type invariant | FN-8 |
| the same in a postcondition | FN-9 |
| the same in a local or a loop header invariant | INV-1 |
| the same, or a field of a named constant, in a range clause or as its end | RANGE-1 |
| a field of a named constant outside a range clause | decided by the new checker |
| `source^[i] == 1_u64` in a requirement, a postcondition, a local invariant | FN-8, FN-9, INV-1 |
| a range clause in the contract of an interface's member | RANGE-1 |
| a constant with a `Bool` field, and a `Bool` constant | CONST-2 |
| a range step on an integer or a struct in a relation | TYPE-5 |
| a range step on an array in a relation | REL-5 |
| a `use` step whose subscript has no proved bound | PRF-1 |

On item 1103's branch a constant of a generic struct with an invariant, or of
a struct whose invariant relates sums, stops as unsupported, whether its
values satisfy the invariant or not (run 51507146156).

The same forms again on 2026-12-25, with main at c012c30e5 and item 1855's
branch at 21d47537e merged (runs 51875169792 and 51875892055): every row that
was run again gave the verdict above. The range clause of an interface's
member was run only as a requirement. Further forms of those runs:

| Form | Verdict under the draft's rules |
| --- | --- |
| `ensures r <= iand(a^[i].len, 1_u64)` | FN-9 |
| `define low = iand(i, table[0_u64])` with a constant `table` | FN-8 |
| a local invariant that reads `b.inner` after `let c = move b`, alone or before `table[1_u64]` | INV-1, for the form and not for the move |
| `invariant k: n * x <= n * x` with a const generic `n` | INV-1 |
| a constant of a source enum | CONST-2 |
| a constant of a generic struct with an invariant, or of one whose invariant relates a sum | unsupported, `UnjudgedConstantInvariant` |
| a constant whose values fail a plain comparison | TYPE-11 |

One of the 150 ready lines reached its target,
`const2-neg-enum-const-with-a-window-payload`. Its refusal is the one every
enum constant gets, whatever its payload, so it does not show the payload's.

## The trial

Based on item 1855's branch at 77427d51d. For a requirement, a postcondition
and a `define`, an active refusal by FN-8, FN-9, INV-1, PRF-1, MSR-3, OP-1,
TYPE-5 or ENT-2 of a clause the new formation formed was treated as the
unimplemented stop that hands the clause to the new checker. Range clauses,
local and header invariants, type invariants and interface members were left
alone. Run 51510029794.

- `requires n <= table[1_u64]` was decided: a call that satisfies it was
  accepted, a call that does not was rejected at REL-6, and `table[4_u64]` of
  four elements was rejected at REL-6 in the requirement.
- `requires source^[i] == 1_u64` with `i` bounded was accepted, and without a
  bound rejected at REL-6.
- 39 of the 125 ready lines of items 483 and 484 (now
  `tests/conformance/next/ready/t3.jsonl` and `t4.jsonl`) that named a verdict
  and had a case file gave their target. The base was not run over them then;
  run 51875892055 shows that the merged base reaches only the last.

| Ready line | Target reached |
| --- | --- |
| `eff5-neg-ordinary-element-contract-alias` | reject EFF-5 |
| `eff5-neg-ordinary-element-selector-alias` | reject EFF-5 |
| `eff5-pos-ordinary-element-contract-separate` | accept |
| `eff5-pos-ordinary-element-selector-separate` | accept |
| `ent2-pos-placement-entries-writable-payload-field` | accept |
| `ent5-neg-element-array-replacement-kills` | reject OP-17 |
| `ent5-neg-element-consumed-owner-reset` | reject OP-17 |
| `ent5-neg-element-holder-reassignment-kills` | reject OP-17 |
| `ent5-neg-element-loop-continuing-selector-kills` | reject OP-17 |
| `ent5-neg-element-offset-reassignment-kills` | reject OP-17 |
| `ent5-neg-element-projected-callee-write-kills` | reject OP-17 |
| `ent5-neg-element-same-write-kills` | reject OP-17 |
| `ent5-neg-element-struct-replacement-kills` | reject OP-17 |
| `ent5-neg-element-unproved-alias-write-kills` | reject OP-17 |
| `ent5-neg-element-unproved-index-write-kills` | reject OP-17 |
| `ent5-pos-element-copy-retains-old-value` | accept |
| `ent5-pos-element-sibling-and-distinct-writes` | accept |
| `fn8-pos-element-aggregate-definition-selector` | accept |
| `fn8-pos-element-computed-definition-selector` | accept |
| `fn8-pos-element-projected-named-const-selector` | accept |
| `fn8-pos-element-read-offset-subscripted` | accept |
| `fn8-pos-element-requirement-call-substitution` | accept |
| `fn8-pos-ordinary-element-offsets` | accept |
| `fn9-neg-affine-composite-unit-coefficient` | accept |
| `fn9-neg-affine-parameter-coefficient` | accept |
| `fn9-neg-affine-two-parameter-terms` | accept |
| `fn9-neg-scaled-result-field-relation` | accept |
| `fn9-pos-element-exit-publication-two-indices` | accept |
| `fn9-pos-element-projected-selector-publication` | accept |
| `fn9-pos-element-projected-selector-writeback` | accept |
| `fn9-pos-element-selector-index-actual` | accept |
| `fn9-pos-element-selector-reassigned` | accept |
| `fn9-pos-owned-result-element` | accept |
| `fn9-pos-routed-element-forwarded-error-exclusion` | accept |
| `rel1-neg-a-swapped-struct-equality-postcondition` | reject REL-6 |
| `rel1-pos-a-struct-equality-postcondition` | accept |
| `type11-pos-option-payload-field` | accept |
| `rel2-pos-an-element-field-in-an-ensures` | accept |
| `const2-neg-enum-const-with-a-window-payload` | reject CONST-2 |

## Functions the new checker leaves to the active one

Functions of the standard library, Firn, Halo and Snowghost at the pinned
commits, runs 51507146182 and 51510029794. A function without a run (a
bodyless one, or one settled from a receipt) is not counted.

| Reason | Functions |
| --- | --- |
| It calls a function given as a parameter, whose contract the new checker does not read | 41: 40 in the standard library, among them those of `hash_map`, `ordered_map` and `priority_queue` that take one, and `prepare_inner` in Firn and Halo |
| A `use` step in a form the draft's grammar drops, a decimal multiple or a bare name | 13: 2 in the standard library, 11 in Snowghost |
| A counted loop with `apart` | 3, in Snowghost |

The two standard library functions of the second row also call a function
parameter, and are counted in both rows.

The three rows are everything: no function was left for another reason. The
second row goes when the switch rewrites the steps (item 480), and the third is
item 1945's. The first is gone: item 1955 has the new checker read the contract
a function parameter states (`../formal-contracts/README.md`).

## What item 1946 changed

A clause the draft's formation forms and the active one refuses or stops at is
now the new checker's alone, in every place a clause stands. Before it is
judged, what it reads is judged as the active formation judges a read: that a
field is accessible, a binding not moved and a reference valid. Where the new
checker does not decide the function, the clause stops as unsupported. The
constants of a type with invariants are judged by the same walk, and enum
constants are admitted.

Of the 150 ready lines, 86 reached their targets and are in the ledger, and so
is `prf1-neg-a-multiplied-comparison-of-bools`, which item 1974 added while this
work ran. With main at bb8c0cbf0 merged (b88f3f75e, run 51893680458) the ledger
test judged 4568 entries with a target, of which none failed and none stopped
as unsupported, and listed that line as the only one of 65 reached.
No function of the
standard library stops or is rejected, once three host functions' effect rows
are in the draft's order [EFF-1]
(`draft_rules::tests::library::the_standard_library_is_accepted`).

## Forms the draft's formation could not form

Each stopped as unsupported, never as a rejection. Item 1955 removed the three
limits, and with them the kind of failure that named one
(`../formal-contracts/README.md`).

| Limit | Witness | Why | Conformance cases that reach it |
| --- | --- | --- | --- |
| `EqualityParts` | `requires forall wrong(k in 0_u64..marks^.len) when rows^[k] == row: marks^[k] == 0_u64;` over `Array<u32, 5000>`, and `ensures forall same(k in 0_u64..result.len): result[k] == value` at `Array<u8, n>` | an equality of values is the list of their parts' equalities. A guard of more parts than a problem holds atoms has no form, and an array whose length is a const the instance does not fix has no list. A conclusion of too many parts does form: it is cut past the ceiling [DER-2] | `range1-pos-aggregate-symbolic-array`, at its symbolic instances, whose verdict is the concrete ones' |
| `RangePayloadDisequality` | `requires forall unlike(k in 0_u64..a^.len): a^[k] != b^[k];` over `Slots<Option<u32>, 4>` | each conclusion holds where the reads it depends on are defined [REL-4], and the payload reads inside the equality are not among them, while the formation's payload reads carry their own condition | none |
| `SymbolicFactor` | `requires n * x <= 100_u64;` with a const generic `n`, at the function's symbolic instance | an affine sum has integer coefficients, and `n` is none until an instance fixes it | none |

The comparison of the two formations over every conformance case, the draft's
own included, lists each relation that stops at a limit: the two relations of
that one case and no other (run 51883175084, commit 2148876e0).

## What waits for other work

**The deletion of the active checker (item 480).**

- The kinds of goal that have no record in the active checker keep none
  (decision `draft-only-obligations-come-from-one-table`).
- The judgment of what a clause reads runs only for a clause the active
  formation does not form, since that formation judges the reads of its own
  clauses. With it gone the judgment must run for every clause, a member's
  requirements included, and the validity of a reference must come from the new
  checker (decision `loop-reference-places-computed-in-the-state`).
- 13 functions whose `use` steps are written as a decimal multiple or a bare
  name, forms the draft's grammar drops.
- The ready lines that wait for the draft's grammar, names, citations and
  spans, each saying which in `waits`.

**Item 1955** took over a call through a function given as a parameter, a
binding [FN-4] where either contract has a form only the draft forms or the
formal's has a range clause, the seven ready lines that waited for them, and
the three limits above. All of these are done (`../formal-contracts/README.md`).

**Item 2126** took over a range clause that states a domain query, or that
applies an operation other than a product to an element, such as `imin(a^[k],
high) <= 4_u64`, a binding's two contracts included. Both are done: every
relation a contract may state is judged in a range clause
(`range_relations::every_admitted_form_is_judged`).

## A read of an enum constant by its name

The draft gives an identifier in a constant's value a type whose parts are
listed as none [CONST-2], so an enum constant cannot be named inside another
constant's value, and stays refused there.
