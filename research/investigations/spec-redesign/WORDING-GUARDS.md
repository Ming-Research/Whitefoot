# The sentences of the draft that stated an open reading, and what guards each

Item 1770. This record serves whoever changes one of these sentences of `spec/next/kernel-spec.md`, or the checker or
the Lean model where they judge it: each row names the case, compiler test or Lean fixture that fails under the other
reading. It states no rule. It is deleted with `spec/next/` at the switch (item 480, C13), like `T7-TARGETS.md`.

`cases/` is `tests/conformance/next/cases/`, a ledger entry is in `tests/conformance/next/ledger/`, `Fixtures/` is
`proof/Fixtures/` and a test's path is under `compiler/src/`.

| Sentence | Reading | The other reading | Guard |
| --- | --- | --- | --- |
| TYPE-12, a property given by parts | a type met again among its own parts adds no condition, so a recursive list has drop where its other parts do | the property of a type that contains itself rests on itself and fails | `a_type_met_again_among_its_parts_adds_no_condition` and `a_state_holding_its_own_handle_has_the_drop_its_other_parts_give` (`semantic/kernel/property/tests.rs`) |
| EFF-1, a read entry after a write entry | rejected, at the complete row, before the entry's root and before a repeated path | the order is stated and no rejection names it | the ledger entry `eff1-neg-wrong-order-row`; the `eff1Check` guards of `Fixtures/Calls.lean`; `draft_rules_judge_an_entrys_order_before_its_repetition` (`driver/draft_rules/tests/effect_order.rs`) |
| MOD-8, the stages completed before any module's verdict | every stage before the semantic one, over the whole unit | the first module in order that any stage rejects | the guard of `semanticInFirst` with `formsInSecond` in `Fixtures/Select.lean` |
| MSR-3, a subscript inside `entry(...)` | read at the version its own spelling selects | read at entry with the place around it | `cases/msr3-pos-result-subscripts-an-entry-read.wf`; the `curFr` guards of `Fixtures/RelationCorners.lean` |
| REL-4, the first read not derived to be defined | reads from left to right, each after the reads of its prefixes and then of its subscripts | the order is open | the guard on `Rel.reads` of `a[i[0]] < b` in `Fixtures/RelationCorners.lean` |
| REL-2, 4096 expression nodes | each end of a range, each guard and each conclusion of a range clause is counted on its own | the clause is counted whole, or a range's ends are not counted | `each_part_of_a_range_clause_is_counted_on_its_own` and `a_long_chain_of_doubling_definitions_is_refused_at_the_limit` (`driver/draft_rules/tests/node_limit.rs`); the guards at 4096 and 4097 nodes of `Fixtures/Relations.lean` |
| PRF-2, the loops whose invariants a step may name | each loop whose body encloses the step | a loop's own header encloses its certificate, so the certificate may name its invariants | the ledger entry `range4-neg-own-loop-invariant` |
| CONST-2, the literal of a const | a literal of the const's exact type | only a named const has to have that type | the manifest's `const2-neg-literal-of-another-type` and `const2-neg-name-of-another-type` |
| TYPE-9, the type a rejection names | the type itself, and otherwise its first refused part, depth first in declared order | the first refused type argument, or any refused part | `the_first_refused_field_is_reported`, `a_part_below_an_earlier_field_is_reported_before_a_later_field` and `a_refused_type_is_reported_before_its_parts` (`driver/draft_rules/tests/misplaced_types.rs`); the `reported` guards of `Fixtures/Types.lean` |
| DER-2, an atom | a distinct integer value the problem names, an exclusion adding its expression and each distinct member | an exclusion adds its members alone, or an atom is a comparison | `a_problem_over_4096_atoms_is_over_the_atoms_ceiling` (`semantic/kernel/derive/tests.rs`); the `atomCount` guards of `Fixtures/DerivationTesting.lean` |
| DER-1, the order of steps 1 and 2 | definitions are opened before the first round of instances and again after each round | the first round reads the problem before any definition is opened | the `oneEach` guards of `Fixtures/DerivationStatementChecks.lean`: the range fact's instance is at a read that only the opened definition names |
| DER-1, a fact's condition | the input taken at each join the fact depends on, and the fact holds where the literals entail it | a condition is any relation, or it is split as a choice | the guards on well-formed conditions in `Fixtures/Derivation.lean`; `a_join_s_choice_is_probed_and_never_split` and `a_rule_fires_only_on_entailed_premises` (`semantic/kernel/derive/tests.rs`) |
| DER-1, the negation of a range clause | each bound variable a fresh integer within its range, every guard holding, and some conclusion false while its reads are defined | the range is left out of the negation | the `innerRange` guard of `Fixtures/Derivation.lean` |

## Left as it was

FORM-5 and FORM-7 do not both state which literals may be negative. FORM-5 gives an integer's shape and says that
"which signs and values are legal for TYPE is [FORM-7]'s", and FORM-7 says that "a leading `-` is legal for a signed
T", so `-1_u8` is rejected at FORM-7 alone.
