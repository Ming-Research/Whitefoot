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
- DER-1's writing of a comparison as `e <= 0`, `e == 0` or `e != 0`
  (`Cmp.written`), which both the test for a repeated step
  (`Stated.writtenKey`, `repeatedStep`) and the scaled relation read;
- the fold of each product of the multiplicity with a value of `e`, matched
  in either order (`foldValue`, `scaleTerm`);
- the count of 4096 steps, redundancy, and the order of failures
  (`checkCertificate`);
- PRF-2's two lookups, their counts and the instance (`lexicalLookup`,
  `typeLookup`, `lookupNamed`, `rangeInstance`);
- the one rejection of an obligation that carries a certificate
  (`certificateRejection`, and `invariantRejection` for a local invariant's
  site), and the derivation that judges such an obligation (`certified`).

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
part as the first value.

### Hand-offs

- **Part L9 and DER-1's writing.** Part L9 merged while this work was under
  way. It runs the derivation on its own problems, affine expressions over
  atoms (`Der.Problem`), and imports no other part; the map from L7's
  relations and a state to such a problem needs part L8 and is not on main
  (LEAN-L9.md, "What the other parts hand to this one"). L9 marks DER-1's
  writing of a comparison with `Der.ofCmp`, over its affine expressions.
  L10's `Cmp.written` is the same writing over L7's terms, unmarked, which
  both of PRF-1's uses read; the map joins the two, and the uses then read
  `Der.ofCmp` through it. Until then the repeated-step test compares written
  terms, a narrower test than equal affine expressions (the readings below).
  `CertSetting.basis` and `outcome` are L9's `Der.basis` and `Der.derive` at
  the problem that map forms.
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
- **Part L12 and separation certificates.** The check is written over a
  `TargetJudge`: what a target is, whether the basis decides it, whether it
  is derived with the steps' relations, and what it says of a frame. A local
  invariant's judge is `TargetJudge.ofInvariant`. Part L12 (item 500) has
  not merged; whichever of L10 and L12 merges second fills a `TargetJudge`
  for a separation obligation and wires L12's separation check and its
  redundancy to `checkCertificate`, and PAR-3's rejection to
  `certificateRejection`, so that L12 keeps no second copy of PRF-1.
- **Part L2.** `ProofUse` is the tree chapter 4's `proof_use` production
  yields; which token sequences derive it is L2's, and the map from L2's node
  to this tree is written by whichever of L2 and L10 merges second.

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
  which each of these pairs is one comparison; comparing those forms instead
  changes `Stated.writtenKey` alone.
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
  failure keeps the stage REL-5 gives it. DIAG-4's ranking of a resolution
  failure over an earlier semantic one belongs to the diagnostics part, not
  to L10, which reports the first failure in PRF-1's order with its stage.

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
| Lean lines of part L10's definitions (`CertSetting`, `NamedStep`, `Certificate`) | 350 |
| Lean lines of its statements and proofs (`CertStatements`) | 146 |
| Lean lines added to part L7's files (`ProofUse`, `RelSetting.unsigned`) | 5 |
| counted lines of PRF-1 and PRF-2 | 17, none `Rejection: none.` |
| Lean lines of definitions per counted line | 20.6 (29.2 with statements and proofs) |
| statements of part L10 | 7, of which 2 proved |
| fixture lines (`Fixtures/Certificates.lean`) | 471 |

Per counted line the definitions fall near chapter 10's 17.3 (LEAN-L7.md):
PRF-1's lines are long, and its multiplicity bullet alone carries the fold,
the multiplicity's lookup and DER-1's writing.
