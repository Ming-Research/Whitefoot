# Part L10 of the Lean model: the certificates of chapter 11

Item 498 (L10) models the certificates of chapter 11 of
`spec/next/kernel-spec.md`: PRF-1 and PRF-2, 17 counted lines, in four files
of the library `Whitefoot` (`proof/Whitefoot/CertSetting.lean`,
`NamedStep.lean`, `Certificate.lean` and `CertStatements.lean`), with one
step type and one setting field added to part L7's files. This note records
how the part meets the other parts, the readings it makes where the text
leaves a choice, which conformance cases its probes transcribe, and how large
it came out. It serves item 512, which proves the part's open statements,
item 762, which runs the cases in the model, and the parts that
fill its interface. It is a design record and a measurement on the day it
names; it is deleted with `spec/next/` at the switch (C13).

## How the part meets the other parts

Everything PRF-1 and PRF-2 state themselves is computed in part L10:

- the three forms of a step (`ProofUse` in `Relation.lean`) and what each
  states: a comparison is itself, a named step its instance, a scaled step
  `n * e <= 0` or `n * e == 0` (`ProofUse.unfolded`);
- the lookup of a multiplicity's name among the live bindings and the named
  consts, with its type, at the invariant's place (`multiplicityType`, over
  part L7's `PlaceCtx`);
- DER-1's writing of a comparison as `e <= 0`, `e == 0` or `e != 0` on L7's
  terms (`Cmp.written`), which the test for a repeated step
  (`Stated.writtenKey`, `repeatedStep`), a scaled step's term and its
  relation read;
- the fold of each product of the multiplicity with a value of `e`, matched
  in either order (`foldValue`, `scaleTerm`);
- the count of 4096 steps, redundancy, and the order of failures
  (`judgeProofSteps`, over a `StepJudge`: the steps' formation and their
  derivation and fold at an entering state, `StepJudge.at` for a local
  invariant; `checkCertificate` is it at a local invariant's place);
- PRF-2's two lookups, their counts and the instance (`lexicalLookup`,
  `typeLookup`, `lookupNamed`, `rangeInstance`);
- the one rejection of an obligation that carries a certificate
  (`rejectCertificate`; `certificateRejection` and `invariantRejection` for a
  local invariant's site, part L12's `Judges.certificate` for a separation
  certificate), and the derivation that judges a local invariant's
  certificate (`certified`).

What other rules define comes through `CertSetting`, over part L7's
`Derivation`, and through `Scope`, what a point gives a certificate:

| Field | What it is | Rule | Part that fills it |
| --- | --- | --- | --- |
| `CertSetting.basis` | whether the basis decides a relation in a state | DER-3 | L9's `Der.basis`, at the problem L8 forms |
| `outcome` | the disposition and residual of an obligation's outcome, which a rejection's payload carries | DIAG-1, DER-1 | L9's `Der.derive`, at the problem L8 forms, as DIAG-1 reads it |
| `products` | the applications of the exact multiplication row on every path to the point with their domain derived: operands and result | STATE-3, OP-17 | L8, L5 |
| `same` | whether two values are one value in the state | STATE-3 | L8 |
| `declared` | the invariants a type declares, after substitution, in declaration order | REL-3 | L3 |
| `Scope.ctx` | the local invariant's place: parameters, live bindings, consts in scope, with their types | REL-3, LIV-1 | L6, L4 |
| `Scope.requires` | the function's range requirements, with its block's definitions substituted | FN-1, REL-3 | L6 |
| `Scope.headers` | the header invariants of each loop whose header encloses the step, innermost first | REL-3 | L6, L8 |
| `RelSetting.unsigned` | whether a type is an unsigned integer type | TYPE-1 | L3 |

`declared` is a field of `CertSetting`, not of `RelSetting`, because
`RelSetting` comes before `Relation.lean` and cannot name `TypeInvariant`.
It is not `RelSetting.carries`: PRF-2's type lookup reads what the first
value's type declares, and a carried invariant [INV-2] is named through its
part as the first value, whose type declares it. Part L11, merged while this
work was under way, fills `carries` with lifted invariants (`Lifted`) for
REL-3's type sites; the lookup reads none of them.

### Hand-offs

- **Part L9 and DER-1's writing.** Part L9 merged while this work was under
  way. It runs the derivation on its own problems, affine expressions over
  atoms (`Der.Problem`), and imports no other part; the map from L7's
  relations and a state to such a problem needs part L8 and is not on main
  (LEAN-L9.md, "What the other parts hand to this one"). L9 writes DER-1's
  comparison sentence as `Der.ofCmp`, over its affine expressions, whose
  terms are merged. L10's `Cmp.written` writes the same sentence over L7's
  terms, unmerged, and carries the same mark (`-- spec DER-1
  e3fdffabe5db6fec`), so a change to the sentence fails the coverage check at
  both copies. Until the map lands, the repeat test is narrower and the fold
  stricter than L9's writing (the readings below). When it lands, the repeat
  key, a scaled step's term (`FormedStep.scaled`), `scaleTerm` and
  `scaledRel` move to L9's writing together, `Cmp.written` and its mark are
  deleted, and `StepRelHoldsWhereWritten` and `FoldKeepsMeaning` are restated
  over the new form with the same meaning. `CertSetting.basis` and `outcome`
  are L9's `Der.basis` and `Der.derive` at the problem that map forms.
- **Parts L8 and L9 and the derivation.** Part L7's `Derivation.derives`
  answers every obligation. In this part a derivation `D` is asked only
  obligations with no certificate: each step, as `.holds .localInvariant 0
  s none`, and the target with the steps' relations, as `.entails rels
  target`. `certified C sc` is the derivation that answers an obligation
  with a certificate, and its soundness, `CertifiedTargetHolds`, has as
  hypotheses `BareSound` (D sound for obligations with no certificate),
  `FoldSound` (the setting's products and identities hold) and `ValuesTyped`
  (a multiplicity of an unsigned type has a value of at least 0, and a term
  of an integer type has an integer value), none of which holds an
  obligation with a certificate. L8 and L9 owe the three.
- **Part L12 and separation certificates.** Part L12 merged first, with a
  judge over abstract places (`Judges Q`) and no relation setting or state;
  so the order of PRF-1's checks and the one rejection are written over what
  both kinds of certificate have: a `StepJudge` (the steps' formation,
  derivation and fold at the entering state), whether the basis decides the
  target, and the owing place's rejection given the steps' relations
  (`judgeProofSteps`, `rejectCertificate`). A local invariant reaches them through
  `checkCertificate` and `certificateRejection`, which read the setting's
  `basis` and ask `D` for `.entails rels target`. This work wires L12's
  `Judges.certificate` to `rejectCertificate`:
  - L12's judges carry `steps : CertifiedLoop Q → StepJudge`, each certified
    loop's own judgment at the names live at that loop and its state after
    its endpoints are evaluated (`StepJudge.at` that place and state, parts
    L8 and L9); it is keyed by the loop, since two loops' locations may be
    the same text;
  - `separateWith` takes the steps' relations, not their text, and
    `CertifiedLoop.steps` is a `List ProofUse`;
  - its basis decides the obligation when no pair is left overlapping under
    `Judges.basis`, and its place's rejection is PAR-3's first pair left
    overlapping under `separateWith` with the steps' relations;
  - a PRF-1 or PRF-2 rejection keeps its rule, with the payload its
    Rejection line gives as text (`PrfRejection.describe`): the step, the
    condition with what it names, PRF-2's name, the lookups that found it
    and the number of values, and for a derivation its goal, disposition
    and residual.

  L12 keeps no copy of PRF-1's redundancy. Because `separateWith` now takes
  relations that nothing checks, L12's premise `SeparationSound` is restated
  in this work: an obligation proved with steps' relations counts only at
  the site of a certified loop (`V o n = .certified l`) and only for the
  relations `judgeProofSteps (J.steps l) b l.steps` gives, which is all
  `Judges.certificate` passes to `separateWith`. Quantified over every list
  of relations, as it was, it was met by no sound derivation, since false
  premises prove any obligation. A filling whose `steps l` is `StepJudge.at`
  the loop's state gives only relations that hold there under this part's
  hypotheses (`StepsHoldInEnteringState`), so a derivation sound with
  premises that hold meets it. `SeparationSound` therefore takes the views,
  and `CertificateGivesDisjointness` gains the hypothesis `V o n =
  .certified l`, which ties the site its places are read at to the loop
  whose certificate holds. The L12 statements stay open.
- **Part L2.** `ProofUse` is the tree chapter 4's `proof_use` production
  yields; which token sequences derive it is L2's. L2 merged first, reading a
  local invariant's certificate off its node as the text of each step; this
  work reads each `proof_use` node as a `ProofUse` instead (`RelRead.proofUse`,
  used by `RelRead.localInvariant`): a name applied to atoms, a comparison by
  its `compare_op`, or a multiplicity, `times` and a comparison.
  `Fixtures/RelRead.lean` reads one step of each kind off the front end's
  tree.

## Readings the model makes

- **PRF-2's failures are formation failures.** PRF-1 orders "each step's
  formation ... and its multiplicity, in source order" before the
  certificate's redundancy. A named step's lookups are judged with its
  formation, in source order, so a PRF-2 failure at a step comes before
  redundancy, the count and a repeated step, and after a formation failure at
  an earlier step. T3's ready line for
  `inv1-neg-loop-range-invariant-name-before-loop` reads the same: the
  failure "rejects at the step [PRF-2], before any judgment of the
  certificate".
- **A repeated step compares written terms.** Two steps repeat when DER-1's
  writing of their comparisons, or of their instances' comparisons, is the
  same term once formed (`Term.norm`), compared structurally: `x <= y` and
  `y >= x` are both `x - y <= 0` and repeat, while `x + 0 < y` and `x < y`
  do not, nor do `x + y <= z` and `y + x <= z`. L9's `Der.ofCmp` writes a
  comparison as an affine expression whose terms are merged and sorted, under
  which each of these pairs is one comparison, so this test accepts more than
  L9's writing does.
- **A scaled step folds the written term, unmerged.** Its `e` is
  `Cmp.written`'s term, and `scaleTerm` folds each value it meets:
  `n times (x + y <= x + z)` asks for `n * x`, so in a state that holds only
  `n * y` and `n * z` the step fails at `x`. Under L9's writing `e` is
  `y - z`, `x` is no value of it, and the step holds, so this fold rejects
  more than L9's writing does. A probe pins each of the two readings. Both
  change together when the map lands (the L9 hand-off above): comparing
  those forms changes the repeat key, a scaled step's term, `scaleTerm` and
  `scaledRel`, not `Stated.writtenKey` alone.
- **A scaled `!=` fails the multiplicity group.** PRF-1 lists the scaled
  step's comparison among `<`, `<=`, `==`, `>=` and `>` in the bullet that
  gives its multiplicity, so a scaled `!=`, and a scaled comparison of sides
  that are not integers, fail there, in the semantic stage.
- **A constant of `e` scales to `c * n`.** `n` is distributed over `e`'s
  sums and differences. A constant term `c` of `e` becomes `c * n`, which is
  linear; a product with a constant factor keeps the factor and scales its
  other factor; and every other value `w` becomes the result of an
  application its product with `n` folds to. A value with no matching
  application fails (`scaleTerm`).
- **A count over 4096 fails at the 4097th step.** Its node is the first step
  beyond the count.
- **The stages.** The lookup of a multiplicity's name is in the resolution
  stage and every other PRF-1 condition in the semantic stage; a formation
  failure keeps the stage REL-5 gives it. PRF-1's order ranks failures within
  a stage: DIAG-4 ranks "a rejection of an earlier stage" over "every
  rejection of a later one, whatever their source positions", so of the
  steps' formation failures L10 reports the first of the earliest stage
  (`formSteps`, `firstOfEarliestStage`). A multiplicity that names nothing
  therefore comes before an earlier step's semantic failure, and before its
  own comparison's semantic failure. Within one stage the failures of
  formation and multiplicity come "in source order", which PRF-1 states and
  DIAG-4 requires of the resolution stage, ordered by event key: a scaled
  step's multiplicity is written before its comparison, so in either stage
  its failure comes first, a name found nowhere before a root the place does
  not admit, and a signed multiplicity before a product with no constant
  factor (`formStep`). At a local
  invariant, a certificate's resolution failure comes before a read's
  definedness the site owes first [REL-6] (`obligationsRejection`). Which of
  two failures in one relation REL-5 reports is part L7's `relFailure`, which
  takes the first in its walk of the relation.
- **A type's relation invariant is asserted where its reads are defined.**
  PRF-2's instance "asserts each conclusion where ... every read the
  conclusion depends on is defined", and a type's relation invariant has no
  range and no guard, so its instance is a clause with no bound variable
  whose one conclusion is the relation (`NamedFact.instanceAt?`), as a range
  fact's is: `ordered(prs[i])` holds where `prs[i]` is not defined. A
  comparison step and a named step over the same relation therefore state
  different things and do not repeat, as a comparison and a range fact's
  instance never did.

## The transcribed cases

`proof/Fixtures/Certificates.lean` transcribes the certificate of each
conformance case whose T3 line cites PRF-1 or PRF-2, and of each PRF-first
case that writes the draft's step forms, over a toy derivation and setting.
Its target is the T3 ledger's (`tests/conformance/next/ledger/t3.jsonl`), the
ready line's (`T3-READY-LINES.jsonl`), or, for a case with no T3 line, the
verdict of the PRF sentence named. Group (i) cases are decided by PRF-1's
and PRF-2's own conditions. Group (ii) cases rest on the derivation (DER-1,
DER-3): the toy's derived relations, basis and products are taken from what
the T3 line says the state holds, so they check the order and wiring of the
checks, and the derivation's part is item 762's, which runs the cases in the
model end to end.

| Case | Target | Group | Sentence |
| --- | --- | --- | --- |
| `prf1-neg-duplicate-comparison-step` | ledger: reject PRF-1 | i | no two steps state one comparison |
| `prf1-neg-duplicate-step-two-multiplicities` | ledger: reject PRF-1 | i | "whatever their multiplicities" |
| `prf1-neg-signed-multiplicity` | no T3 line: reject PRF-1 | i | a multiplicity of an unsigned integer type |
| `prf1-pos-full-use-capacity-nonredundant`, count | ready line: accept | i | at most 4096 steps |
| `inv1-neg-arena-invariant-step-names-no-first-value` | ready line: reject PRF-2 | i | neither lookup finds the name |
| `inv1-neg-loop-range-invariant-name-after-loop` | ready line: reject PRF-2 | i | the lexical lookup reads enclosing headers |
| `inv1-neg-loop-range-invariant-name-before-loop` | ready line: reject PRF-2 | i | the lexical lookup reads enclosing headers |
| `inv1-pos-concrete-arena-invariant-written-instance`, lookup | ready line: accept | i | the type lookup, first value |
| `inv1-pos-generic-arena-invariant-written-instance`, lookup | ready line: accept | i | the type lookup, first value |
| `prf1-pos-term-multiplicity` | no T3 line: run | ii | the fold of `n*p` and `n*k` |
| `prf1-pos-term-multiplicity-shared-product` | no T3 line: run | ii | the fold to an application held |
| `prf1-pos-derived-multiplicity` | no T3 line: run | ii | a live binding as multiplicity, the fold |
| `prf1-pos-binder-multiplicity-comparison-step` | ledger: run | ii | the fold, either order |
| `prf1-neg-unfolded-nonlinear-sum` | no T3 line: reject PRF-1 | ii | a product that folds to no result fails |
| `prf1-pos-full-use-capacity-nonredundant`, accept | ready line: accept | ii | only the target enters |
| `inv1-pos-concrete-arena-invariant-written-instance`, rest | ready line: accept | ii | the instance is derived as a comparison is |
| `inv1-pos-generic-arena-invariant-written-instance`, rest | ready line: accept | ii | the instance is derived as a comparison is |
| `prf1-neg-mismatched-multiplicities-redundant` | ledger: reject PRF-1 | ii | redundancy |
| `prf1-neg-redundant-mixed-bound-comparison-steps` | ledger: reject PRF-1 | ii | redundancy |
| `prf1-neg-certificate-redundant-after-exhaustion` | ledger: reject PRF-1 | ii | redundancy |
| `prf1-neg-certificate-redundant-after-header-bound` | ledger: reject PRF-1 | ii | redundancy |
| `prf1-neg-box-content-field-factor` | ledger: reject PRF-1 | ii | redundancy |
| `prf1-pos-proof-to-postcondition` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-pos-explicit-affine-proof` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-pos-one-proof-many-consumers` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-neg-fact-killed-by-write` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-pos-reprove-replacement-image` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-pos-measure-named-field-factor` | ready line: reject PRF-1 | ii | redundancy |
| `prf1-pos-full-use-capacity` | ready line: reject PRF-1 | ii | redundancy before the count |
| `prf1-neg-redundant-use-block` | no T3 line: reject PRF-1 | ii | redundancy |
| `prf1-neg-redundant-counted-bound` | no T3 line: reject PRF-1 | ii | redundancy |
| `prf1-neg-redundant-pair-bound` | no T3 line: reject PRF-1 | ii | redundancy |
| `prf1-neg-redundant-range-use` | no T3 line: reject PRF-1 | ii | redundancy, after a lexical lookup |
| `prf1-neg-step-over-replaced-image` | ledger: reject PRF-1 | ii | a step not derived |
| `prf1-neg-unproved-premise` | ledger: reject PRF-1 | ii | a step not derived |
| `prf1-neg-inexact-combination` | ready line: reject REL-6 | ii | a target not derived is the place's rejection |
| `prf1-neg-wrapped-index-certificate` | ready line: reject REL-6 | ii | a target not derived is the place's rejection |
| `inv1-neg-false-target-with-range-fact` | ready line: reject REL-6 | ii | a target not derived is the place's rejection |
| `prf1-pos-integer-tightening-midpoint` | ledger: run | ii | the target derived with the steps |
| `prf1-neg-fact-killed-by-write-needs-certificate` | ledger: reject OP-17 | ii | the certificate holds; OP-17 rejects a later operation |

The cases citing PRF-1 that write no certificate (the `-without-certificate`
accepts and runs, `prf1-pos-scaled-invariant-after-exhaustion`,
`-in-header-body` and `prf1-pos-write-after-scaled-invariant`) give L10
nothing to judge, and `prf1-neg-explicit-factor-one` and
`prf1-neg-literal-factor-zero` reject at chapter 4's `proof_use` [GRAM-4],
part L2's. Nine PRF-first manifest cases that write only the draft's step
forms have no T3 line: `prf1-neg-redundant-use-block`,
`-redundant-counted-bound`, `-redundant-pair-bound`, `-redundant-range-use`,
`-signed-multiplicity`, `-unfolded-nonlinear-sum`,
`prf1-pos-term-multiplicity`, `-term-multiplicity-shared-product` and
`-derived-multiplicity`.

## Density

Measured on 2026-12-07 over the part as this work's head has it, counted as
LEAN-L1.md counts: a Lean line is neither blank nor only comment, doc
comments included in the comments, and a specification line is a counted line
of a block as `Coverage.lean` cuts it. The same count gives 886 for the
library at eb2fa8316, LEAN-L1.md's figure.

| Quantity | Value |
| --- | --- |
| Lean lines of part L10's definitions (`CertSetting`, `NamedStep`, `Certificate`) | 421 |
| Lean lines of its statements and proofs (`CertStatements`) | 146 |
| Lean lines added to part L7's files (`ProofUse`, `RelSetting.unsigned`) | 5 |
| Lean lines added to part L12's `Permission.lean` by the wiring (net) | 2 |
| Lean lines added to part L12's `Concurrency.lean` by the restated `SeparationSound` (net) | 4 |
| counted lines of PRF-1 and PRF-2 | 17, none `Rejection: none.` |
| Lean lines of definitions per counted line | 24.8 (33.4 with statements and proofs) |
| statements of part L10 | 7, of which 2 proved |
| fixture lines (`Fixtures/Certificates.lean`, `Fixtures/CertificatesTesting.lean`) | 495 + 103 |

Per counted line the definitions are above chapter 10's 17.3 (LEAN-L7.md):
PRF-1's lines are long, its multiplicity bullet alone carries the fold, the
multiplicity's lookup and DER-1's writing, and the payload's text and the
ranking of failures by stage are written here for want of part L14.
