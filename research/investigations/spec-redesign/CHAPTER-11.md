# Chapter 11 of the redesigned specification: what it hands on

Item 464 (S8) wrote chapter 11, proof, in `spec/next/kernel-spec.md`, its rows
in `spec/next/rules/11.tsv` and the rows of `08.tsv` and `10.tsv` it moved,
and the `pending` lines of its rules in `proof/Whitefoot/coverage.txt`. This
note serves the works that build on it: T1 (#481), T2 (#482), T3 (#483),
T5 (#485) and T8 (#488) for verdicts, C2 (#469) to C8 (#475) and C12 (#479)
for the checker, S2 (#458) for the grammar, and L8 (#496) to L11 (#499) for
the model. It is a design record, not an implemented capability, and it is
deleted with `spec/next/` at the switch (C13, #480).

## The owner's answers this chapter follows

Item 450 put the join rule's choices to the owner, who answered them on
2026-12-06 with the recommended options; the rule measured is section
"Version 2" of `research/investigations/derivation-ceiling/DESIGN.md`. Item
464 put seven questions, and the owner took the first option of each. Items
470, 783 and 787 put one question each on the join rule, the owner took the
first option of each, and item 787 wrote them into STATE-4.

| Question | The owner's answer | Where it is written |
| --- | --- | --- |
| 450 `join-split` | no combined case split of the arms of a join | STATE-4, "A join splits no case"; DER-1 step 4, a join's choice is probed and never split |
| 450 `limit-outcome` | what is out of reach is unproved and names the join; no ceiling N; an obligation's own problem keeps 4,096 atoms and 256 instances of one fact | DER-1's outcome open; DER-2 |
| 450 `invariant-meaning` | a local invariant adds a fact and cuts nothing | STATE-2's local invariant row |
| 450 `join-reach` | a join's bound is computed over nearby facts only; an obligation reads everything | STATE-4's supremum over the facts connected to the form, another join's bound read where it names a connected value and followed no further, with the type ranges of the connected values (#787); DER-1's problem |
| 450 `forced-cases` | obligations probe until nothing changes; a branch condition is asked with the bounds alone | DER-1 step 4; OP-5 by DER-3 |
| 450 `redundancy-basis` | redundancy is asked with the bounds alone, fixed apart from the derivation | DER-3; OP-5 |
| 450 `join-remedies` | remedies (a) to (f), no free first split, the wide-`match` transition rule | STATE-4: arm forms (a), nearness in DER-1 step 4 (b), a state form that a join's movement leaves no higher carried to later joins at its constant and a raised one bounded, the bound carried only where it keeps the constant (c, as #783 `carry-rule` replaced it), interval forms (d), a form both state and transition is a state form (f); (e) counts the arms a split multiplies, and with no split it has nothing to count; a transition form only for an input value that names x0 |
| 470 `arm-form-scope` | an arm form comes from a fact a remaining input holds that the fork's state does not hold | STATE-4's arm forms (#787) |
| 783 `carry-rule` | a state form whose margin, the join's recorded movement bounds of its places, is at most 0 is not bounded and is carried to later joins whose fork the join dominates; any other is bounded once | STATE-4's state forms and the paragraph on margins (#787) |
| 787 `equal-bound` | a state form's bound at its constant plus its margin is recorded as a fact and not carried | STATE-4's paragraph on margins |
| 787 `kept-own-values` | a state form whose margin is at most 0 and whose values are all the join's joined values is also recorded at its constant plus its margin, with no theory call | STATE-4's paragraph on margins |
| 787 `far-kept-form` | a kept form naming a value no join joins stays unrecorded, though after three keeping joins a later join then loses it (`q_reread_far_k3`) | STATE-4's paragraph on margins |
| 1845 `join-relations-for-equal-variables` | each place that held a value at the fork gets the value's relations, the other old values replaced by the first place that held them or kept | STATE-4's state forms |
| 1845 `checked-product-in-two-arms` | no bound of what a checked result's `Ok` holds is recorded at a join; the program matches in each arm | no sentence: STATE-4 is unchanged |
| 464 `write-versions` | a write gives its root a new version read by cases, and removes nothing | STATE-3, second to fourth bullets; OWN-7's last paragraph; WIN-2; REF-2's paragraph on summarized paths |
| 464 `fold-by-value` | a product folds to a multiplication on the same two values | PRF-1, the multiplied step, by STATE-3's first bullet |
| 464 `type-invariant-use` | `use NAME(value, bound values...)`, NAME looked up among the first value's type's invariants | PRF-2, second bullet |
| 464 `generic-type-invariants` | a type with type parameters may declare type invariants, formed as a generic function's relations are | REL-5 condition 4; REL-3's bullet on generic forming; INV-2, fourth bullet |
| 464 `certificate-redundancy-basis` | a certificate is redundant by the same basis as a branch condition | DER-3; PRF-1's redundancy bullet; PAR-3 |
| 464 `certificate-step-forms` | three step forms: a comparison, a named instance, a comparison times a named unsigned value | PRF-1; PRF-2; chapter 4's `proof_use` |
| 464 `invariant-positions` | carried through parts until a nominal type repeats or a third bound variable would be needed | INV-2, third bullet |

## Section 5 of 352: the chapter's six examples

Section 5 of item 352's conclusion lists, for each chapter, examples its new
text must give. The engine's copy of that conclusion cannot be read through
a query: every read of the block, `substr` included, fails with "string or
blob too big". The rows below are therefore quoted from a fork of item 352's
run 20, the round that wrote the conclusion, which was asked for them word
for word and quoted the last version it handed in. The conclusion is written
in Chinese; the rows are translated here into English, the language of the
repository's artifacts, line for line, under the section's heading "5. How
the new specification is organized":

| Chapter | Today | The new writing |
| --- | --- | --- |
| 11 | `range2-neg-ordinary-disjunction`: every element differs from 2, so `x < 2` or `x > 2`, but "or" is not a shape that can be handed over, so it is rejected | one relation language and one derivation, with no "can it be handed over" |
| 11 | Halo's `exchange`: after a `swap` of two stacks, `ensures active^.inner.len >= 256` cannot be proved, because the fact is recorded on the name `saved^.inner.len` | after the `swap`, `active` holds the value `saved` held, and the `requires` speaks of the length of that very value |
| 11 | the revision of 2026-10-23 made `return value + 1_u64;` prove the same as a `let` followed by a `return`; returning a call is still `evaluates to no term` (L1547) | what is returned is the value of that evaluation, and a call's result is a value too, so the revision is not needed |
| 11 | of ENT-2's 11 term classes, 6 all speak of "a value some evaluation gave, which no longer changes", each with a name and identity rules of its own | one class only: the value |
| 11 | `2x != 4` cannot be proved from `x != 2`: atomic facts have only shapes whose coefficient is one (L3743); whether a function has a range clause also changes verdicts elsewhere (L4773) | one derivation, which solves equalities over the integers, used for every obligation |
| 11 | `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot`: a window put in by `place_back` and taken out again by `take_back` "has no measures" | what is taken out is the very value that was put in |

The line numbers are the conclusion's own, into `spec/kernel-spec.md` as it
then stood; that file has changed since, and they no longer point there.

How chapter 11 gives each row, in the rows' order:

| Row | What the draft gives, and by which rules | Goes to |
| --- | --- | --- |
| `range2-neg-ordinary-disjunction` | The requirement `bor(below, above)` is a relation (REL-1) owed at the call (REL-6). `x` is one value with the read `xs^[0_u64]` (STATE-3), so DER-1 step 1 instantiates the range requirement at 0, which the branch fact `0_u64 < xs^.len` (STATE-2) puts in range; the instance `x != 2` and the goal's negation, `x >= 2` and `x <= 2`, are contradictory in every branch of the disequality's split. Rejected today at FN-8, accepted in the draft | T2 (#482) |
| Halo's `exchange` | `swap` writes each place with the other's old value (STATE-3), and a measure is a read along the place's path (OP-15), so after it `active^.inner.len` is the value `saved^.inner.len` had, and the requirement about that value derives the postcondition at the exit (REL-6, DER-1); this is #309 | T1 (#481) |
| returning a call | the result of a call is a value of its own, or for a call of an operation table row the value the row's Result value cell gives (STATE-3), the callee's postconditions are facts about it at the call's continuation (CALL-6), and the exit reads the body's values there (REL-3's postcondition row), so `return f(x: x);` proves what `let y = f(x: x); return y;` proves, as `return value + 1_u64;` does by one operation row (STATE-3, OP-17) | T3 (#483) |
| ENT-2's term classes | a place's value is the read of its root's version along its path, and STATE-3's first bullet is the one rule for when two values are one; the rule map sends ENT-2 to STATE-1 and ENT-3.S5 to STATE-3 | T1 (#481) |
| `x != 2` and `2x != 4` | DER-1 step 3 solves the negation `2 * x - 4 == 0` over the integers to `x == 2`, at which the two sides of `x - 2 != 0` agree, so the problem is contradictory; one derivation proves every obligation (DER-1's first sentence), so no range clause elsewhere in a function changes a verdict | T1 (#481) |
| `msr3-neg-a-boundary-row-carries-no-measure-through-the-slot` | `place_back` writes the window with the row's content (OP-17, its window rows), so the new version's read at the old length is `first`'s value (STATE-3); `take_back`'s result is the read of that version at `len(w) - 1`, the same value; `box_slots_new`'s postconditions (CALL-6) give its `inner.len` 0 and `inner.cap` 8, so the second `place_back`'s domain is derived (DER-1). The test `seen == 3_u8` reads a written version that its basis does not open, so it is not redundant (DER-3). Rejected today at FN-8, run with exit 0 in the draft | T1 (#481) |

## The material collected into this chapter

| Item | Judgment | Example and where it goes |
| --- | --- | --- |
| #309 facts kept across an exchange | taken: an exchange writes each place with the other's old value (STATE-3), and a measure is a read along the place's path (OP-15), so `active.len` after `swap(&active, &saved)` is the value `saved.len` had, with every fact about it | Halo's `exchange`; T1 |
| #216 a write under another outer subscript keeps facts | taken: the write of `rows^[a][k]` gives `rows` a new version; DER-1 step 2 opens the read of `rows^[b][l]` by its cases (STATE-3), and the case at the written place needs `k == l`, which `k < l` contradicts, so the read is the old version's and its facts hold | `rows^[a][k] = 0_u64;` and then a goal over `rows^[b][l]` that held before the write, with `k < l`; T1 |
| #215 one target projection | taken: there is no projection; a requirement at a call is derived by DER-1 from every fact of the state | `requires i + 1_u32 <= b;` at a call whose state proves it only through a chain of constant-offset relations; T3 |
| #226 immutable data at a join | taken: a root keeps its version, and a value is one, only where every remaining input, one whose end the basis does not find contradictory, passes it (STATE-4, STATE-3's first bullet) | the witness program; T1 |
| #147 type invariants stored in fields and containers | taken: a type carries the invariants of its parts, a container's elements as one range fact over the subscript (INV-2), owed and given where REL-3's type invariant row says; DER-1 step 1 instantiates it at each read | a struct with a field of a type with an invariant, and a window of such elements, whose stored values keep the invariant when read; T3 |
| #335 `use` of a type invariant; generic invariants | taken: `use left_before(tree, at);` names the invariant `left_before` of the type of `tree` at `at` (PRF-2), and a type with type parameters may declare invariants (REL-5 condition 4) | Snowghost's witness on the Whitefoot branch `claude/arena-invariant-witness`; T3 |
| #259, its sixth wording | already written by S4: every formation's length is `hi - lo` (REF-4), and STATE-2's formation row makes it a fact | no verdict changes |
| #259, its seventh wording | taken: rebinding a reference invalidates no fact, since facts are about values (STATE-3) and validity is no fact of the state (REF-2) | no verdict changes |

## The map's ambiguous ids

ENT-5, ENT-6 and MSR-4 retire in part and their other lines merge into OP-17,
so the check counts them as ambiguous too (`spec/next/README.md`): a case that
cites one names OP-17 only where it exercises an operation row. RANGE-3 is
split by its counted lines: the owed sites to REL-3, the derivation to DER-1,
the fixed steps and the two ceilings to DER-2, and the rejection of a fact not
established to REL-6.

Chapter 11 split DIAG-2 lines 22 to 24 between CALL-6 and STATE-5, and
INV-1's header lines between STATE-5 and STATE-2, so DIAG-2, INV-1, FN-8,
FN-9, TYPE-11 and RANGE-1 each have several destinations, and a case that
cites one needs a ledger entry whose `rules` names the ids it exercises
(`spec/next/README.md`). By the case's kind:

| The case shows | Its new id |
| --- | --- |
| a fact entering from a source: a branch, a selection's arm, a function's entry, a measure, a formation, a constant, a local invariant | STATE-2 |
| a value kept or replaced across a copy, a write, an exchange or a call's written row | STATE-3 |
| what a join keeps or bounds | STATE-4 |
| what a loop header keeps, its counted binder, the batch of its invariants and when they enter | STATE-5 |
| what a reference parameter's referent holds at entry | STATE-6 |
| an obligation derived, refuted or left open | DER-1 |
| a problem over a ceiling | DER-2, cited by the obligation's own rule |
| a redundant branch condition or certificate | OP-5 or PRF-1, judged by DER-3 |
| a postcondition at a call, a recursive component, a contradictory contract | CALL-6 |
| a certificate's steps, their fold and their count | PRF-1 |
| a named instance in a certificate | PRF-2 |
| the bounds, value or relation an operation's result has | OP-17 |
| where an instance is owed or assumed | REL-3 |
| a fact not derived where it is owed | REL-6 |
| an invariant a part carries | INV-2 |

## The grammar for S2

`proof_use` is now `"use" (IDENT "(" atom_list ")" | (IDENT "times")? "("
affine_expr compare_op affine_expr ")") ";"`, and `use_premise` is gone. A
decimal multiplicity, a bare name and a multiplied name no longer parse, so
GRAM-1's pattern predicate `"[0-9]+"` is left only to the `const` production
of CONST-1 in chapter 6. The construct table's
`proof_use` row cites PRF-1 and PRF-2.

## Sources that use the retired step forms

Chapter 11 retires a decimal multiplicity (`use 2 times (...)`), a bare name
premise (`use length_lo;`) and a multiplied name (`use n times name(...)`).
Item 2146 changed every source that only happened to write one to a form both
rule sets accept: the compute programs, the language tour, nine conformance
cases and two compiler tests. A multiple the active rules do not derive in one
step is written there as local invariants, each at most double the one before
it. The compiler keeps the sources below until the switch, because
the retired step is what they ask about. This command finds them, outside the
conformance cases, the archived and the frozen records:

```sh
git grep -nP '\buse ([0-9]+ times|[a-z_][a-z0-9_]*;|[a-z_0-9]+ times [a-z_][a-z0-9_]*)' -- \
  lib tests/programs docs compiler spec/next
```

| Place | Writes | Why it stays, and what becomes of it at the switch |
| --- | --- | --- |
| `compiler/src/driver/draft_rules/tests/contract_subscript_corners.rs` 455, 462 | `use 2 times (0_u64 <= {read});`, `use low;` | the draft's refusal of both forms [GRAM-4] is the point; at the switch the two rows go |
| `compiler/src/driver/draft_rules/tests/nested_invariants.rs` 100 | `use low;` | the same refusal is the point |
| `compiler/src/driver/draft_rules/tests/nested_subscripts.rs` 232 | `use low;` | the active rules' judgment of a named premise; the row goes, since the comparison step it would become is the row above it |
| `compiler/src/driver/draft_rules/tests/relation_subscripts.rs` 116 | `use 2 times (p < k);` | it asks that the draft refuses the retired step |
| `compiler/src/driver/pinned_repairs/kind_coverage.rs` 1909 | `use 3 times pair_bound;` | the repair of the active rejection of a factor of one, which goes with the decimal |
| `compiler/src/driver/pinned_repairs/selector_scope.rs` 70, 97 | `use 3 times first;`, `use 3 times (a <= b);` | the active rejection of a header invariant named after its loop, and its repair, which keeps the multiplier; PRF-2 now gives that rejection of a range invariant |
| `compiler/src/driver/tests.rs` 1829 | `use missing;` | a name that resolves to nothing; at the switch `use missing(value);`, reject PRF-2 |
| `compiler/src/resolution/tests.rs` 1136 | `use 3 times {spelling};` | goes: no step names a scalar invariant |
| `compiler/src/resolution/tests.rs` 1577, 1581, 1644, 1737, 1750 | `use ceiling;`, `use repeated;`, `use same;`, `use stable;` | goes: no step names a scalar invariant, and PRF-2 gives a range invariant's scope |
| `compiler/src/semantic/kernel/certificate/recording.rs` 81 | `use 2 times (..);` | the comment goes with the variant it describes |
| `compiler/src/semantic/tests/kernel_certificate.rs` 990 | `use 2 times (p < k);` | stays while the recording keeps the variant, then goes with it |
| `compiler/src/semantic/tests/kernel_derive/redundancy.rs` 479 | `use 2 times (value <= limit);` | it asks that a certificate with a retired step is not posed; goes with the variant |
| `compiler/src/semantic/tests/kernel_permission.rs` 2261 | `use 3 times (first + second <= first_limit + second_limit);` | it needs a certificate the walk does not judge, which the retired step is; goes with the variant |
| `compiler/src/semantic/tests/permission/spawns.rs` 238 | `use 0 times (` | the zero multiplier is the point; goes with the decimal |
| `compiler/src/semantic/tests/range_ordinary.rs` 217 | `use 2 times valid(i);` | goes with the active checker; GRAM-4 refuses a multiplied name |
| `compiler/src/semantic/tests/source_proofs.rs` 153, 938 to 940, 1201, 1211, 1250, 1319, 1498, 1509, 1568, 1569, 1613, 1656, 1668, 1702 | decimal multiplicities and bare names | they go with the active checker's proof walk, whose tests these are |
| `compiler/src/syntax/parser/finalize/tests/canonical.rs` 641, 643 | `use 2 times (left <= right);`, `use earlier;` | the active grammar's layout of these forms; at the switch `use (left <= right);` and `use earlier(left);` |
| `compiler/src/syntax/parser/tests.rs` 715, 722, 891 | `use limit;`, `use 2 times (0_i32 <= 0_i32);`, `use 2 times (left <= right);`, `use prior_order;` | the active grammar's productions; at the switch `use prefix(first);`, `use two times (0_i32 <= 0_i32);`, `use (left <= right);` and `use prior_order(left);` |

Left as they are: `docs/articles/proofs-by-hand.md` 256, whose article names
the compiler revision its programs were checked with, and the prose matches in
`compiler/src/semantic/entailment/state.rs` and
`compiler/src/semantic/check/acceptance.rs`. `histogram.wf`, `prefix.wf` and
`stencil.wf` multiply by a named value, a form that stays.

The same pattern finds 29 conformance case sources, listed here with why they
stay:

- `gram4-neg-multiplied-use-relation-bare` and `gram4-neg-typed-multiplicity`
  reject at GRAM-4 already, and `prf1-neg-explicit-factor-one` and
  `prf1-neg-literal-factor-zero` test the spelling of a decimal factor.
- `inv1-neg-expired-operation-proof-name`, `inv1-neg-forward-proof-name`,
  `inv1-neg-header-name-after-loop`, `inv1-neg-operation-is-not-a-proof-name`,
  `inv1-neg-proof-names-redundant-after-l0-header` and
  `inv1-pos-scaled-operation-and-mode-proof-names` ask what a step's bare name
  finds.
- `op5-neg-redundant-explicit-use-published` and
  `op5-pos-redundant-comparison-not-l0` need a certificate the active rules do
  not find redundant, which their weighted names give.
- The other `prf1-*` cases ask about the active certificate itself: named and
  weighted steps, a repeated step, or a redundant one. They are
  `prf1-neg-certificate-redundant-after-l0-exhaustion`,
  `prf1-neg-certificate-redundant-after-l0-header`,
  `prf1-neg-certified-image-after-replacement`,
  `prf1-neg-duplicate-named-and-relation`, `prf1-neg-duplicate-scaled-use`,
  `prf1-neg-duplicate-use`, `prf1-neg-mismatched-coefficient-vector`,
  `prf1-neg-redundant-mixed-bound`, `prf1-pos-active-scaled-header-reference`,
  `prf1-pos-binder-multiplicity`, `prf1-pos-chained-weighted-certificates`,
  `prf1-pos-explicit-factor`, `prf1-pos-mixed-named-and-relation`,
  `prf1-pos-multiplied-relation-use`,
  `prf1-pos-scaled-certificate-after-exhaustion`,
  `prf1-pos-three-weighted-premises` and `prf1-pos-write-after-certificate`.

Each of them but the two `gram4-neg-*` has a line in
`tests/conformance/next/`, and `T3-TARGETS.md` (section 9) says what it asks
and what replaces it. In `tests/conformance/next/cases/` only
`gram4-neg-a-multiplied-name` and `gram4-neg-a-step-of-a-bare-name` write one,
to reject it.

## For C12

INV-2 carries an invariant no deeper than a repeated nominal type or a third
bound variable. A requirement that is a type invariant over a value taken from
a deeper position, such as the second node of a linked list, is unproved at
the call; the repair names the position the value came from and says that it
carries no invariant [DIAG-5], as the owner was told in the answer to
`invariant-positions`.

## The design tree at the switch

The decisions the switch must rewrite or remove for this chapter are listed
with the others in `SKELETON.md`, under the C13 list.
