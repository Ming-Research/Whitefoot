# Chapter 10 of the redesigned specification: what it hands on

Item 463 (S7) wrote chapter 10, relations and contracts, in
`spec/next/kernel-spec.md` and its rows in `spec/next/rules/10.tsv` and
`retired.tsv`. This note serves the works that build on it: T3 (#483) and T2
(#482) for verdicts, C5 (#472) for the checker, and S2 (#458) for the grammar
and the construct table. It is a design record, not an implemented
capability, and it is deleted with `spec/next/` at the switch (C13).

## The owner's questions this chapter follows

Three choices in the chapter were put to the owner in item 463, and the
owner took the first option of each:

| Question | The owner's answer | Where it is written |
| --- | --- | --- |
| `i128-bound` | constants fold exactly over the mathematical integers, with no bound | REL-2, first bullet |
| `own-entry-value` | a parameter passed by value is read in a postcondition as the value its caller passed, the places below it included | MSR-3, second bullet |
| `boolean-combination-spelling` | the four truth rows applied directly to relations, nested, in every place | REL-1's grammar and text |

## The exclusions, each with a destination

The twelve lines of `spec/kernel-spec.md` that say `in this version`, and the
exclusions of the same kind in the rules this chapter absorbs that the phrase
does not mark, each with where its content goes in the redesigned
specification:

| Active line | Rule | Exclusion | Destination |
| --- | --- | --- | --- |
| 1036 | OP-1 | the mode words are a closed set | chapter 3: table data of the lexical rules, not an exclusion (S2) |
| 1766 | ERR-4 | overlap permissions are no source obligations | chapter 12: a permission the implementation tries over a ceiling is not granted, the program stays sequential (S9) |
| 2054 | DIAG-1 | two reserved sets are disjoint | chapter 3 or 13: a fact about two sets, not an exclusion (S2, S10) |
| 3616 | SNAP-3 | snapshot memory is not charged | retired with SNAP-3 |
| 3785 | MSR-1 | the measure table | the measures column of the type property table (S3) |
| 3981 | ENT-3 | truth rows and non-integer `==` give no L0 comparison origin | gone: REL-1 admits every truth row and value equality in every place, and the L0 projection leaves the specification |
| 4029 | ENT-3.S5 | no commit image beyond the listed rows | gone with values: a write gives the place's root a new version (STATE-3, S8) |
| 4094 | ENT-3.S9 | deeper const shapes establish nothing | gone with values: a const's value is a value (STATE-2, S8) |
| 4188 | ENT-4 | no `bxor` or Boolean-equivalence introduction | gone: `bxor` is a truth row of REL-1, and the one derivation reads the combination (DER-1) |
| 4289 | ENT-5 | an enum held in a field, an element, a borrowed selection or a multi-result call adds no conditional transport | gone with values (STATE-3, S8) |
| 4542 | MSR-4 | the numeric relation families | retired with MSR-4 |
| 4630 | INV-1 | runtime forms are not affine atoms | REL-2's positive list of values |
| 4609 | INV-1 | `!=` in an invariant | gone: REL-1 admits every comparison in every place; the certificate premise's own form is PRF-1's |
| 4611 | INV-1 | disequality and every other truth-valued root are outside the invariant surface | gone: REL-1 |
| 1534 | FN-9 | the complete admitted side shapes | gone: REL-2's affine expressions |
| 1536 | FN-9 | no exact operation, subscript, connective or projection is a relation datum | gone: REL-2's values and reads, REL-1's truth rows |
| 1547 | FN-9 | a returned call evaluates to no term | gone with values: a call's result is a value (STATE-3, CALL-6) |
| 1606 | CALL-4 | a payload step, a subscript and a step below a type parameter supply no datum | gone: REL-2's reads take every step; a type parameter's value is an integer at the symbolic instance (REL-3) |
| 4773 | RANGE-1 | no range clause in a function formal's contract | gone: REL-3 rows hold for every function, formals included; REL-6 states what a binding owes |
| 4781 | RANGE-1 | `unchanged` only as a range postcondition's conclusion | REL-5 condition 2: wherever a referent has two versions (MSR-3) |
| 4790 | RANGE-1 | `*` only by a literal or named const | REL-2: `*` with a constant-expression factor |
| 3925 | MSR-3 | a measure term is no element offset | gone with values: a slot holds a value, and a read takes a subscript by any value (REL-2) |

## The material collected into this chapter

| Item | Judgment | Example and where it goes |
| --- | --- | --- |
| #345 postconditions as wide as requirements | taken: one grammar, and FN-9's side shapes are gone | `ensures destination^.len == entry(destination)^.len + entry(source)^.len;` for a function that moves `source`'s elements into `destination` (#352 section 5); T3 |
| #149 element bounds in contracts | taken: any read, element reads included, is a value of a relation; outside a range clause its domain is owed where REL-3 says | `requires i < values^.len; requires values^[i] <= 10_u64;` admitted, the second's subscript proved from the first at the callee's entry; T3, with PR #540's cases |
| #148 integer fields in range facts | taken: a read takes field steps, accessible under MOD-5 | `ensures forall leading(k in 0_u64..1_u64) when 0_u64 < decimal^.count: 1_u8 <= decimal^.digits[k];` formed; T2 |
| #218 multiplication factors | taken: `*` needs one constant-expression factor, folded exactly | `(2_u64 * 3_u64) * (source^[k] * 1_u64) <= 60_u64` formed; T2 |
| #215 one target projection | taken: the chapter has no projection; a requirement holds at entry as the whole relation and is derived by chapter 11 | `requires i + 1_u32 <= b;` at a call whose state proves it only through a chain of constant-offset relations; T3 |
| #213 one rule for constant arithmetic | taken as REL-2's exact folding with no bound, the owner's answer to `i128-bound` | a bound written `(2^64-1)*((2^64-1)*1) - (2^64-1)*(2^63*1)` with literal constants is judged by its mathematical value, and PR #477's and PR #481's cases are judged so too; T2 and T3 |
| HOLD-1 | not taken: retired, as recommended in #352 | the `hold-*` cases; T3 |

## The map's ambiguous ids

FN-8, FN-9, TYPE-11, INV-1, RANGE-1, CALL-4 and OP-5 each have several
destinations now, so every case that cites one of them needs a ledger entry
whose `rules` names the ids it exercises (`spec/next/README.md`). The
spec-next check (`.github/check-spec-next.py`) prints how many cases cite such
an id.

OP-5 is among them because today it types a contract predicate as a
branch condition is typed. In chapter 10 a contract's predicate is a relation,
which has no value mode or type (REL-2), so chapter 8's OP-5 judges only
branch conditions. Its lines 1-4, which judge both together, stay OP-5's;
line 5, the erasure of contract predicates and invariant relations, goes to
REL-2; and a case such as `op5-neg-unused-formal-formation-3`, whose
`requires value;` reads an integer as a predicate, exercises REL-5.

By the case's kind:

| The case shows | Its new id |
| --- | --- |
| a relation that is not formed: a form, a read, a route, a type invariant's declaration, an impossible conclusion, an unselected postcondition, an empty block, a contract predicate that is no relation | REL-5 |
| an instance not derived where it is owed: a requirement at a call, a postcondition at an exit, a type invariant at a site, an invariant at an input or point, a read's definedness | REL-6 |
| an accepted relation of some shape | REL-1 or REL-2 for the form, REL-3 for the place |
| what an entry or exit version reads | MSR-3 |
| the fact a derived instance gives | STATE-2 (chapter 11) |

## The grammar split with chapter 4

Chapter 10 defines `contract_block`, `contract_define`, `requires_clause`,
`ensures_clause`, `result_route`, `type_invariant`, `header_invariant`,
`invariant_stmt`, `relation` (in place of `clause_expr` and
`range_relation`), `truth_call`, `truth_row`, `clause_op`, `range_clause`,
`range_binder`, `affine_expr`, `affine_term`, `affine_factor` and
`affine_add_op`. `held_clause` is gone.

It only references `atom`, `call`, `compare_op`, `place` and `pbase` (with
the entry former, whose meaning MSR-3 gives), `fieldbind` and `proof_use`,
and the terminals `IDENT`, `TYPEID` and `OPNAME`. Its `clause_op` takes the
six comparisons through `compare_op`, so FORM-2's spacing of a `<` or `>`
that `compare_op` selects holds in a relation too.

Chapter 4 owes three things for this to be a strong LL(2) grammar with one
derivation for each relation:

- the four spellings `band`, `bor`, `bxor` and `bnot` become terminals of
  their own;
- `callee` admits none of them, so that a `call` in `affine_factor` never
  begins with a truth row and `bor(below, above)` has only the `truth_call`
  derivation; executable code applies the four rows through an expression
  production of chapter 4's own, whose operands are atoms;
- `range_binder`'s endpoints are affine expressions followed by the `..`
  token.

## The construct table's obligation cells

Chapter 10's rules name no construct, so these rows of the construct table
cite REL-6 in their obligations column:

| Construct | Owes under REL-6 |
| --- | --- |
| a call | each requirement of the callee, in the state before transfer |
| a binding of a function-kind argument | the formal's contract against the actual's (FN-4) |
| a return and a propagated error edge | each postcondition its route selects; the type invariants of results and written reference parameters |
| a construction of a type with type invariants | each of those invariants over the constructed value |
| a loop header | its invariants at the base and each next-header input |
| a local invariant | its relation at its point |
| an edge leaving an atomic block | the type invariants of the shared object's state |

Function entry gives requirements as facts: STATE-2, chapter 11.

## The positions a type invariant reaches

Chapter 10 kept today's restriction that a type invariant reaches a variant
field of an own parameter or result only when it has no bound variables.
Chapter 11 replaced it by the owner's answer to item 464's question
`invariant-positions`: a type carries the invariants of its parts, through
fields, payloads under their variant, Box contents and container elements,
until a nominal type repeats or a third bound variable would be needed
(INV-2), and REL-3's type invariant row owes and gives each of them.

## The design tree at the switch

The decisions the switch must rewrite or remove for this chapter are listed
with the others in `SKELETON.md`, under the C13 list.
