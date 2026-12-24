# Part L5 of the Lean model: the proofs of the operation table's statements

This record is no longer appended to and its tables are not updated: new
work writes `LEAN-L5/<item>.md` beside it. `proof/Whitefoot/theorems.txt`,
which it names, is removed; `proof/Whitefoot/open/` and `lake exe theorems`
say which statements are proved (#1802).

Item 493 (L5) models chapter 8 of `spec/next/kernel-spec.md`, the operation
table, in the library `Whitefoot` in `proof/`: each row as a function of part
L1's values (`Whitefoot/OpRows.lean`, `OpRowsFloat.lean`, `OpWindows.lean`,
`OpTable.lean`), its Result facts read as part L7's relations
(`OpFacts.lean`, `OpMeaning.lean`), and the judgments of operations,
subscripts, conditions, measures and window operations (`OpJudgments.lean`).
Its statements are in `Whitefoot/OpStatements.lean` and
`Whitefoot/OpProof/Groups.lean`, 36 rows of part L5 in
`Whitefoot/theorems.txt`. Item 493 proved eight of the original statements.
Item 507 split the remaining proofs into pieces that could be written at
the same time, the owner's choice (its question `split`, option 1). This
note records the statement corrections, the sample checks and how the
proofs were split and joined. The note is deleted with `spec/next/` at the
switch (C13).

## Domain failures

`TableDomainFailure` (#1257), proved in
`Whitefoot/OpProof/DomainFailure.lean`, identifies exactly when
`tableOperation` gives `domainFailureText` for the spelling it was passed.
The spelling must resolve to an operation, the written type arguments must
resolve, and the operation must give no value and report a false Domain
[OP-17]. Each other error adds fewer characters to that same spelling.

`divisionDomainFailure` specializes this equivalence to `/` with no type
arguments. The operands must be in-range integers of one type, and the
divisor must be zero or the operands must be the signed minimum and -1.
`divDomain_unsigned` gives the zero criterion for unsigned integers.
`signedMin_domainFails` and `not_onlyZeroForSigned` refute that criterion
for `i64`. [Part L2](LEAN-L2.md#reading-an-infix-operand-through-a-reference)
connects the operand to the machine's store.

## The input of an exchange's judgment

`judgeOp11` (#1471) reads two things: whether the operands' type is a copy type
at its written bound, and each possible pair of the two targets with OWN-7's
verdict on it. `exchangeOf` (`Whitefoot/ExchangeOf.lean`) makes the pairs from
the locations chapter 7 resolves, and `exchangeCopy` (`Whitefoot/Chapter6.lean`)
gives the copy answer from the source. The judgment had read equal and disjoint
targets as given answers, which no program supplied. The equality allowance
across index steps is in OWN-7's verdict on the pair (`exchangeVerdict`), so
chapter 8 has no walk of its own for it. [Part L4](LEAN-L4.md#the-targets-of-an-exchange-1471) has the
comparison with its argument premise and the verdict at every exchange of a
program.

## Two statements restated

Two statements as item 493 wrote them did not hold, each refuted by an
instance in `proof/Fixtures/OpCounterexamples.lean` that meets every
hypothesis and fails the conclusion. Both now carry what the rule they
formalize states. The rules, the model's definitions and the manual are
unchanged.

- `CornerHullExact` formalizes OP-17's "Each corner hull is exact for its
  expression, which is monotone in each operand while the others are fixed".
  Its premise `MonotoneOnParts` asked of each single pair of operand lists
  that one value be at most the other, which `Int.le_total` gives of every
  expression, so the premise excluded nothing: -(a * a) on [-1, 1] has the
  corner hull [-1, -1], which misses the value 0
  (`cornerHullExactAsFirstWritten_fails`). It now asks that, for each operand
  k, each part P of k and each operand values drawn from the parts, the
  expression with operand k set to x is nondecreasing in x over all of P or
  nonincreasing over all of P; the direction may depend on the other
  operands, as a * b's does on b's sign. It also takes the parts to be
  nonempty, as OP-17's "the hull is taken over the nonempty parts" says.
  -(a * a) fails the new premise (`negSquare_not_monotone`), and a + b on
  [0, 3] and [1, 2] meets every premise (`sum2_premises`).
- `IntervalSound` formalizes OP-18's interval. Its premises tied `refutes` to
  the facts only through monotonicity and the two literals just outside the
  type's range. A `refutes` that refutes every nonempty list meets them, and
  `intervalOf` then gives [255, 0] at u8, whose lower end is not the greatest
  c OP-18 asks for (`intervalSoundAsFirstWritten_fails`). The range is among
  the facts [STATE-2], so at a point whose facts are not contradictory a bound
  at the range's ends, v <= M and m <= v, is not refuted; the statement now
  takes both as premises. The counterexample refutes v <= 255
  (`refutesNonempty_refutes_end`); a `refutes` that bounds r to [3, 10] meets
  every premise (`refutesOutside_premises`), and there the interval is
  [3, 10] (`refutesOutside_interval`).

## The Result facts at sample operands

`ResultFactsSound` speaks of every fact of 65 rows, and no fixture evaluated a
published fact before item 507: `Fixtures/IntVectors.lean` checks the rows'
values against `BitVec`, and `Fixtures/OpJudgmentCases.lean` counts facts.
`Fixtures/OpFactTesting.lean` evaluates every fact a row publishes for
integer operands, as `ResultFact.Holds` reads it, at sample operands: every
family whose rows take integer operands at all eight integer types, and
`cvt`, `cvt.checked`, `cvt.wrap` and `reinterpret` between any two integer
types. Each operand takes a few intervals within its type (its range, its
ends, small ones of either sign; for a shift amount, amounts below K, at
K - 1, at K and above), with each interval's ends and up to two of
`IntVectors.samples` inside it as values; a family is evaluated at j from 0
to K + 1. A fact that does not hold fails the build, and a planted wrong fact
is shown to fail it. So does a family that selects no row at any type, and a
row of `exactRows` or `intOtherRows` that is never selected, never has a
value, or publishes facts none of which is evaluated, so that a family or row
the sweep does not reach cannot pass unseen.

It leaves two things to the proofs. The hull's ends being values the
expression takes is `CornerHullExact`, which item 856 proves in general; at
many sample intervals the type's range or the Domain limits an end, so
sampled ends would not be the expression's. The facts about float values,
which only the reinterpretation and conversion rows into a float type could
publish and none does, are covered by item 858's proof of the third group.

## The pieces of the proofs

Each piece was an item and proved its statements in its own file under
`proof/Whitefoot/OpProof/`, which item 507 created with only its header and
imported in `proof/Whitefoot.lean`. For a piece being written in parallel,
its theorem could appear as a premise (`CornerHullExact →
ResultFactsSoundExact`). The theorem table groups statements by piece, with
each row marked `proved` when its theorem has the listed statement as its
type. Item 855 joined the remaining implications after all eight pieces
merged. The graph records the dependencies between the work items.

```mermaid
graph LR
  B[856 Hull] --> C[857 FactsExact]
  B --> D[858 FactsOther]
  B --> Z[855 Compose]
  C --> Z
  D --> Z
  E[863 Values] --> Z
  F[859 Rounding] --> Z
  G[860 Accumulate] --> Z
  H[861 WindowFacts] --> Z
  I[862 Windows] --> Z
```

| Item | File | Proves | May take as premises | A route |
| --- | --- | --- | --- | --- |
| 856 | `Hull.lean` | `CornerHullExact`, `SingletonHullIsValue`, `IntervalSound`, `GenericConversionJudgmentSound`, `DecidedTestRemovalKeepsFacts` | none | `CornerHullExact`: from operand values in the parts, move one operand at a time to the end of its part on the side its direction selects, which stays in the parts and gives a corner whose value bounds the expression's, and each corner is in the parts since each part is nonempty; the hull is the least and greatest corner value. `IntervalSound`: `searchMax`'s invariant, p holding at lo and failing above hi, with `t.bits + 2` halvings covering the range, and the two new premises putting the greatest and least c inside it. The other three unfold `cornerHull`, `genericConv`/`genericConvOpen` and `judgeOp5` |
| 857 | `FactsExact.lean` | `ResultFactsSoundExact`, as `CornerHullExact → ResultFactsSoundExact` (`resultFactsSoundExact_of_cornerHullExact`) | `CornerHullExact` | row by row as `rowAdd_facts_sound` does: decode with `ScalarRow.eval_some` and `int2?_some`, `sint1?_some` or `intShift?_some`, then each fact. Each hull is `CornerHullExact` at its expression with the monotone direction proved per part: a * b, the truncating quotient with b split, abs(a) with a split, floor(a / 2^s), a * 2^s. The facts that name a row (`r * b <= a`, `ishr`'s `ishl` and `/`) and the checked rows' domain atoms need the value of a `row` term, which `Common.lean` does not give and `FactsExact.lean` does (`evalInt_row2`, `holds_defined`, `holds_bare1`); `/`'s facts are proved once under any substitution (`divFacts_subst_holds`) for `/`, `%` and `ishr` |
| 858 | `FactsOther.lean` | `ResultFactsSoundIntOther` from `CornerHullExact`, and `ResultFactsSoundRest` outright | `CornerHullExact` | `rowAddWrap_facts_sound` is the pattern of the wrap rows: where the hull lies in T's range the value is not wrapped (`wrap_of_mem`). The saturating rows read `clampTo`; `imulhi`'s hull is floor(a * b / 2^K)'s; the bit rows' bounds hold for nonnegative operands through `bitwiseK`, `popcountK`, `clzK`, `ctzK` and `bitlen`. Of the third group's rows only `reinterpret` between integer types (`reinterpretFacts`), `cvt` into an integer type (`factEqOperand`) and `cvt.checked` between integer types publish facts; the float and Boolean rows publish none. Item 858's title names only the integer rows; it proves the third group too |
| 863 | `Values.lean` | `ResultsInResultType` | none | Proved with no premise. `ResultsInResultType` as first written did not hold at an inventory without the prelude's `Bool` and was restated over a program's inventory ("Fixes to the shared statements"). Row by row (`Values.RowResultsTyped`), one lemma per shape of row: `wrap_mem` for the wrap and bit rows, whose value is `ofTwos`, a wrap; `clampTo`; the exact rows' values under their Domain; each float row's encoding below 2^width, which for a rounded result rests on the rounding's bound (`Values.floorLog_below`, `Values.roundBinary_m_lt`, `Values.roundBits_lt`: `roundBits` encodes below 2^width at any positive numerator and denominator), which item 859 may import; the conversions through `Values.cvtValue_isValueOf`. |
| 859 | `Rounding.lean` | `RoundIsRounding`, `IntToFloatDerivedDomainSound`, `FloatConversionOutsideDomainFinite` | none | `RoundIsRounding` is the longest of L5; `IsRounding` is at `Float.lean`:431. The other two unfold `cvtDomain` and `exactBits?` by `convClass` |
| 860 | `Accumulate.lean` | the five `AccumulationIdentity…` statements, `AccumulationIdentityLaws` | none | `Family.ofRow` ties the combination to `row.eval` (`OpTable.lean`:178-185); `wrap_add_wrap` and `wrap_mul_wrap` give the wrap rows' associativity, and the bit rows go through `bitwiseK` (`Numeric.lean`:206) by induction on the bits |
| 861 | `WindowFacts.lean` | `WindowRowFactsSound`, proved; `Layouts.HeadsFollowShapes` and `Layouts.ReadsBack` of the machine's layout | none | each row's facts from the view its layout reads back after the row stores it (`stored_view`): the stored view keeps the length at most the capacity, the head zero or below the capacity and, outside a ring, at 0. The machine's layout reads back what it stores (`machine_readsBack`): the measures are read as written, and the slots `View.slots` lays out from the head are read back as the elements, exactly the length's number of them filled, since the rotation by the head is one to one (`viewCore_slots`, `count_rot`). A measure is the view's by `WindowLayout.measure`'s definition, so `LayoutMeasuresAgree` is not needed, nor `SubscriptInBoundsSelectsFilled`, which no fact reads |
| 862 | `Windows.lean` | `PagedReplacementCopiesBounded`, `PageLengthBound`, `SubscriptInBoundsSelectsFilled`, `WindowMeasuresBounded`, `EntryOffsetsInjective`, `LayoutMeasuresAgree`, `ClearReleasesInOrder`, `FreeEmptyReleasesNoElement` | none | unfolding `pagedGrowthCopies`, `pageLength`, `WindowLayout.view` and the two rows; for the entries of a key set, that an entry's place holds its whole key and a valid set holds no key twice |
| 855 | `Compose.lean` | `ResultFactsSoundExact`, `ResultFactsSoundIntOther` and `ResultFactsSound`. This completed the original 35 L5 rows | none | Apply the two integer-group implications to `cornerHullExact` and combine their results with `resultFactsSoundRest` by `rowFactsSound_of_groups`, then add the facts at operands of one value by `Singles.lean`'s `singleFacts_sound` |

`ResultFactsSound` is proved from three statements of
`Whitefoot/OpProof/Groups.lean`, each `ResultFactsSound` restricted to one
list of rows, which together hold every row of `scalarRows`
(`scalarRows_grouped`): `ResultFactsSoundExact`, the exact integer rows with
their domain queries and checked rows; `ResultFactsSoundIntOther`, the
wrapping, saturating, bitwise, rotating, counting and ordering rows; and
`ResultFactsSoundRest`, the rows of `OpRowsFloat.lean`.
`rowFactsSound_of_groups` proves that the three give the soundness of each row's
own facts (`ScalarRow.facts`). `ResultFactsSound` is about all a step publishes
(`ScalarRow.stepFacts`): the row's own facts and, where each operand's interval
is one value, the row's integer result there (`ScalarRow.singleFacts`).
`Singles.lean` proves the second part of every row at once, from `row.eval`.

## What the pieces share

`proof/Whitefoot/OpProof/Common.lean` holds the lemmas the pieces read, and
`Groups.lean` builds on it:

- `RowFactsSound`, `ResultFactsSound` at one row, and the row a family
  selects (`Op.select?_some`: a row of `scalarRows` whose operations name the
  family and whose Operand types cell admits the operand types);
- the operands a row decodes: `ScalarRow.eval_some` (a value only where the
  row decodes its operands and its Domain holds), `int1?_some`,
  `int2?_some`, `sint1?_some`, `intShift?_some`, the operand types that come
  with them (`OperandsTyped.one`, `.int1`, `.int2`, `.shift`), and the integer
  type a step's facts read (`FactCtx.intTy?_of_tys`, `atIntTy_of`);
- an integer type's range (`IntTy.lo_of_signed`, `IntTy.lo_le_zero`,
  `inRange_iff`, ...), and the values that stay in it: `min_mem`, `max_mem`,
  `clampTo_mem`, `fdivNat_mem` and `mulhi_mem`;
- what a relation means in an application's environment: `Term.arith`
  gives the value of a term of integer literals, names, `+`, `-` and `*`,
  and `evalVal_arith` that L7's evaluation gives that value;
  `relHolds_le`, `relHolds_eq`, `relHolds_and`, and `relHolds_le_of` and
  `relHolds_eq_of`, after which `simp` with `envInt_appEnv_r`,
  `envInt_appEnv2_a` and `envInt_appEnv2_b` computes both sides;
- the interval facts a hull publishes (`itvFacts_holds`, `hullFacts_holds`,
  `hullWhen_holds`);
- wrap_T: `wrap_mem`, `wrap_of_mem`, `wrap_emod`, `wrap_congr`,
  `wrap_add_wrap` and `wrap_mul_wrap` with their right-hand forms;
- monotonicity: `MonotoneOnParts.of_le` for an expression nondecreasing in
  each operand, `monotoneOnParts_add`, `monotoneOnParts_one` and
  `monotoneOnParts_two` for one monotone over each part (`MonoOn`, with
  `monoOn_mul_left` and its companions for `*`, abs and the shifts), operand
  values drawn from their parts (`inParts1`, `inParts2`), nonempty parts
  (`parts2_nonempty`, `splitSigned_nonempty`, `shiftItv_nonempty`), and the
  bound a hull gives (`hull1_mem`, `hull2_mem`);
- the prelude's enums without payload fields at a program's inventory
  (`hasType_tag`, `hasType_bool`);
- two rows' facts as the pattern: `rowAdd_facts_sound`, with no premise, and
  `rowAddWrap_facts_sound`, with `CornerHullExact` as its premise. Item 858
  started with `+wrap` done.

### Fixes to the shared statements

The shared files are `OpStatements.lean`, `OpFacts.lean`, `OpJudgments.lean`,
`OpProof/Groups.lean`, `OpProof/Common.lean`,
`Fixtures/OpCounterexamples.lean` and `Fixtures/OpFactTesting.lean`. A piece
that finds a shared statement or definition wrong commits the counterexample
to `Fixtures/OpCounterexamples.lean`, makes the smallest fix in its own work,
adds the fix to this list, and reports it to the owner in a question; the
other pieces take it when they merge main. A statement that misstates its
rule is fixed here; a rule that is itself wrong is amended on main as an
ordinary specification amendment.

- `CornerHullExact` and `IntervalSound`, restated by item 507 ("Two
  statements restated").
- `AccumulationIdentityBool` and `AccumulationIdentityLaws`, restated by item
  860. Both quantified over every inventory, while a value has the type
  `Bool` only where the inventory holds the prelude's declaration of `Bool`
  (`HasType.enum_`) and `band`'s row admits `Bool` operands at any inventory
  (`admitsBool`). At the inventory that declares nothing, no value has the
  type `Bool`, so `band`'s identity `true` is none, though `Family.ofRow`
  gives `band` a family there (`accumulationIdentityBoolAsFirstWritten_fails`,
  `accumulationIdentityLawsAsFirstWritten_fails`). Both now speak of a
  program's inventory, the prelude's and the host modules' declarations fixed
  (`Inventory.of`), as part L3's statements do; the owner chose this over
  keeping every inventory with a premise that it declares `Bool` as the
  prelude does (question `bool-inventory` of item 860). The four integer
  statements are unchanged: an integer's type does not read the inventory
  (`HasType.int`). The rule PAR-4 is unchanged.
- `ResultsInResultType`, restated by item 863. It quantified over every
  inventory, for the same reason: a `Bool` or a `Result` value has a type
  only where the inventory holds the prelude's declaration
  (`HasType.enum_`), and the rows that give one, the comparisons, the domain
  queries and the checked rows, admit their operand types at any inventory.
  `<` on two `u8` at the inventory that declares nothing gives `True()`,
  which has no type there (`resultsInResultTypeAsFirstWritten_fails`). It
  now speaks of a program's inventory (`Inventory.of own`), as part L3's
  statements and the two accumulation statements do; the owner chose this
  over a premise that the inventory declares the prelude's enums, and over
  rows that admit their operand types only where it does (question
  `restate` of item 863). `lt_u8_typed_at_program` gives the same `<` at a
  program's inventory, where every premise holds and `True()` is typed.
- `WindowRowFactsSound`, restated by item 861, the owner's choice (its
  question `statement-fix`, option 1). As item 493 wrote it, it asked of an
  application only that the row give a value, and a row's `eval` does not
  read its Operand types cell: `place_front` at a `Slots` window gives a
  value, and its fact `0 <= head(w')` has none
  (`windowRowFactsSoundAsFirstWritten_fails`). Asked only of an application
  its row admits, it still failed at a layout that keeps the length and the
  capacity in one word, which stores a window it cannot read back: after
  `take_back`, `len(w')` has no value (`windowRowFactsSoundAdmitted_fails`).
  It now takes the application admitted by the row's Operand types cell and a
  layout that reads back each window it stores (`Layouts.ReadsBack`). The
  first counterexample is not admitted (`front_not_admitted`), the second's
  layout does not read back (`oneWordLays_not_readsBack`), the machine's
  layout meets both layout premises (`machine_headsFollowShapes`,
  `machine_readsBack`), and `place_back` at the first counterexample's window
  meets every premise (`back_premises`).

## Checking a piece

A piece checks its proofs by naming the check `proof` in `run_tests`, which
runs the Lean stages of `proof/` on its commit and lists each Lean error's
file, line and column (item 780); it writes no temporary workflow. Every
theorem uses only Lean's three standard axioms, which the build of
`StandardAxioms` checks. When a piece's proofs push the stages
`proof-build` or `proof-build-cached` (or `proof-build-cached-wide`, held to
the row of `proof-build`, when the module count or time estimate exceeds a
third) over their budgets in `.github/time-budgets.txt`, it brings the
measured times to the owner in a question proposing the raise.
