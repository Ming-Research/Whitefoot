# C6: the new checker's certificates beside the active checker and their targets

Item 473. This record serves the works that give the new checker's fact sources (#471) to the derivation (#796), bring
loop and type invariant facts (#474), named steps' instances (#807), the overlap permission's check of a separation
certificate's steps (#476's block, merged, does not yet hand them to this check), the switch to the new specification
(#523), and the target works of the T items (#483 among them). It is removed when the switch's comparison of every
obligation takes its rows over.

## How the table was made

The corpus test `driver::tests::kernel_corpus::every_certificate_is_judged_beside_the_old_checker_and_its_target` checks
every source of `tests/conformance/cases` and `tests/conformance/next/cases` that writes a `use` step or an `apart`
certificate (118 cases) with the recordings on, and judges each local invariant's certificate with the new checker
(`compiler/src/semantic/kernel/certificate.rs`) on the facts the stand-in gives
(`compiler/src/semantic/kernel/stand_in.rs`: each requirement at entry, each comparison branch's arm and each exact `+`
or `-` row's result; #471's fact sources are not yet given to the derivation, which #796 does). A certificate whose
function the active checker refuses before its analysis phase has no state, and is judged as far as it needs none: its
steps' formation, multiplicities and names' lookups (`certificate::form`), shown "(with no state)". A case that writes a
step and records no certificate has one row that says why: the active checker refused the case before it judged a
certificate, or its steps are a separation certificate's, which this work does not record.

The test prints one row per certificate. A passing test's output is not shown, so the rows below come from the fast
workflow's run 48002185410 on the commit `2e216a270`, which is the branch's `9985e6bc1` with one line that stops the test
after it prints; after `9985e6bc1` the work changed only this record, and main's merge changed only `proof/`. Its 123
rows are those of the earlier runs 47999203915 on `4abb4fa1a`'s code and 47996122624 on `899b13f89`'s, all six columns
compared by script; its 80 certificate rows are those of run
47991855750, compared by script on case, function, invariant, active verdict and new verdict, and the 43 rows of cases
that record no certificate are new since that run. The test reads its target from the
ledger (`tests/conformance/next/ledger/`) alone, since a formal test never reads `research/`; where the ledger has none,
the target below is the ready line's, from the record named beside it (`T1-TARGETS.md`, `T2-TARGETS.md`,
`T7-TARGETS.md`, `T3-READY-LINES.jsonl`, `T4-READY-LINES.jsonl`), and a ready line that removes a case is shown with
its replacement.

## What it found

The table has 123 rows: 80 certificates, and 43 cases that write a step and record none.

Of the 80 certificates, 36 agree with their target, 21 do not, and 23 have no target yet. 34 write a step in a
spelling the draft's grammar refuses (a decimal multiplicity, a bare name or a multiplied name) and are not posed; 46
are posed, of which 41 are judged, 4 are not judged (two named steps whose instance waits for range facts in the
state, and two whose range requirement the new formation does not form), and 1 forms but is not reached. Each
mismatch has one cause:

| Cause | Certificates |
| --- | --- |
| the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection | 11 |
| fact source not yet given to the derivation (#796): the `/` row's result facts | 2 |
| same rule, another condition: the target's redundancy needs the match's exhausted-arm facts (#796) or the loop header's bound (#474) | 2 |
| a named step not judged: its instance waits for range facts in the derivation's problem (#796) and for the instance (#807) | 2 |
| fact source not yet given to the derivation (#796, #474), a guess not yet checked | 1 |
| not judged: the range requirement does not form | 1 |
| not reached: the target's condition, redundancy, needs a state the active checker never builds for the function | 1 |
| target shown wrong by PRF-1, DER-3 and STATE-2 | 1 |

Of the 43 cases that record no certificate:

| Why | Cases |
| --- | --- |
| a separation certificate, which the overlap permission (#476) judges, and leaves unjudged where it has steps: 15 the active checker accepts and 16 it refuses first, one of them, `opaque-instant-neg-destructuring-let`, at its target's TYPE-2 | 31 |
| a case #483 wrote in the draft's spelling, which the active front end refuses at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523): 3 targets reject PRF-2, the lookups this work implements, and 2 accept, whose instances wait for #807 and type invariants for #474 | 5 |
| a step in a retired spelling the active front end refuses at its name [INV-1]: 2 removed by their ready lines, which agree, and 2 whose target is no grammar rejection | 4 |
| a step both grammars refuse [GRAM-4], with no target | 3 |

No mismatch is a defect of the certificate checker. One defect it found is fixed: a named step whose range fact the
new formation did not form was rejected as a name neither lookup finds [PRF-2]; it is now the checker's gap, and
`semantic::tests::kernel_certificate::an_unknown_name_rejects_before_redundancy` pins it.

Two cases agree in their rule and differ in the condition: `prf1-neg-certificate-redundant-after-exhaustion` and
`prf1-neg-certificate-redundant-after-header-bound` are redundant by their targets, and the new checker, which lacks
the match's exhausted-arm facts (#796) and the header's bound (#474), finds a step not derived instead.

The 11 cases whose target is no grammar rejection for a source whose step the draft's grammar refuses (11
certificates in 9 cases, and 2 cases that record none) keep an old verdict for a source that no longer parses: the draft's `proof_use` derives no
decimal multiplicity and no bare name, so each case rejects at GRAM-4 before the rule its target cites.
`T3-TARGETS.md` (section 9) records this for the t5 and t8 ledger entries; the ready lines of
`msr4-pos-shift-quotient-digit-stored-as-byte` (`T1-TARGETS.md`, reject PRF-1) and
`inv1-neg-expired-operation-proof-name` (`T4-READY-LINES.jsonl`, reject PRF-2) are in the same position. Each wants
its step respelled in the draft's form or its target moved to GRAM-4, which is the target works' choice.

## The target the rules show wrong

`share2-pos-binding-named-only-in-use-step-one-object` (ledger `t7.jsonl`) has the target `run`. Its three
requirements are facts at the function's entry [STATE-2], and their sum denies the negation of `combined` in the basis
[DER-3], so its certificate, which has steps, is redundant and rejects [PRF-1]. The ledger holds only a target the
draft front end reaches (decision `the-ledger-holds-only-targets-the-draft-reaches`), and that front end still judges
certificates with the active checker, which accepts the case, so the corrected line waits here:

```
{"id":"share2-pos-binding-named-only-in-use-step-one-object","target":{"kind":"reject","rule":"PRF-1"},"rules":["SHARE-2","REL-3","REL-6","PRF-1","DER-3","STATE-2","OP-17","MSR-1"],"class":"new-case","why":"One-object form of share2-pos-binding-named-only-in-use-step (the stopped one-object branch's source of the case, with a new id): An atomic binding over a key-set state appears only in one relation-form use premise, never in its invariant target or executable statements. Its three requirements are facts at the function's entry [STATE-2], and their sum denies the negation of `combined` with no instance, definition, probe or case [DER-3], so the certificate, which has steps, is redundant and rejects [PRF-1]. Rule map: INV-1 -> REL-3, REL-6."}
```

The case then no longer shows its point, a binding named only in a step; a source whose certificate is not redundant
would.

## What waits for other works

- Separation certificates are the overlap permission's (`compiler/src/semantic/kernel/permission/apart.rs`, merged
  with #476). It judges a certificate without steps by the one derivation alone, and reports one with steps as "not
  judged: the certificate has proof steps": it does not yet hand PAR-3's pair obligation and the steps to
  `certificate::form` and `certificate::judge`, which the owner's answer to `apart-scope` gave to #476 and which #476
  merged without. That hand-off waits for an item of its own. The 31 cases that write one are the rows whose cause
  names #476.
- A named step's instance waits for #807. A named step whose lookups pass is judged through the certificate's
  redundancy and its count of steps, then stops as unsupported: its instance is derived as a comparison is [PRF-1],
  which needs the range fact or type invariant it names to be a fact the derivation reads: a function's range
  requirements are facts #471's sources form, which reach the derivation with #796, and loop range invariants and type
  invariants wait for #474. #807 builds the instance in the derivation's clause form, with the definedness of each read
  REL-4 owes, and owes two conditions:
  - the instance is derived where the written value lies inside the fact's range and its reads are defined;
  - a target that no read of its problem selects at the written values is open without `use NAME(w)` and derived
    with it.
- The five cases #483 wrote in the draft's spelling that the active front end refuses at a step's name
  (`inv1-neg-arena-invariant-step-names-no-first-value`, `inv1-neg-loop-range-invariant-name-after-loop`,
  `inv1-neg-loop-range-invariant-name-before-loop`, `inv1-pos-concrete-arena-invariant-written-instance`,
  `inv1-pos-generic-arena-invariant-written-instance`) record no certificate, because the refusal comes at name
  resolution, before the checker reaches the invariant. The new checker's lookups judge them when it reads the draft's
  source (#523); until then the lookups are pinned on steps built from recorded data
  (`an_unknown_name_rejects_before_redundancy`, `the_type_lookup_reads_the_first_value_s_type`).
- REL-6's first atom not derived is the residual's first part, spelled from the target's parts, which the place that
  owes the target gives (`certificate::Target::parts`). The stand-in, the only producer today, has no source walk and
  describes each part of a conjunction in words between marks; when #796 replaces it, each part is spelled with the
  checker's one renderer of relations (`sources::payloads::spell_relation`), as decision
  `payloads-spell-constructs-as-written` asks.
- A named const multiplicity's products fold to no multiplication yet: the state classes a read of a named const as a
  read of its storage, not as the integer it declares [CONST-2], so neither the fold nor the `*` row's domain sees the
  integer.
- A certificate whose function the active checker refuses before its analysis phase is judged by its formation alone;
  its redundancy, count, repeats, derivation and fold wait for the switch, when the new checker builds that
  function's state.

## The rows

| Case | Function | Invariant | Active checker | Target | New checker | Cause |
| --- | --- | --- | --- | --- | --- | --- |
| `ent5-neg-header-frozen-flat` | `probe` | `third` | rejects INV-1 | reject PRF-1 (T1-TARGETS.md) | rejects PRF-1: the certificate is redundant | agrees |
| `ent5-neg-header-frozen-nested` | `probe` | `third` | rejects INV-1 | reject PRF-1 (T1-TARGETS.md) | rejects PRF-1: the certificate is redundant | agrees |
| `ent5-neg-header-frozen-nested-release` | `probe` | `third` | rejects INV-1 | reject PRF-1 (T1-TARGETS.md) | rejects PRF-1: the certificate is redundant | agrees |
| `ent5-pos-header-real-boundary` | `probe` | `third` | accepts | reject PRF-1 (T1-TARGETS.md) | rejects PRF-1: the certificate is redundant | agrees |
| `fn8-neg-grow-vector-free-after-push` | `fill` | `room` | rejects FN-8 | none | not posed: the draft grammar refuses a BareName step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `gram4-neg-bare-relation-premise` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: the active grammar refuses the step [GRAM-4], and the draft's `proof_use` derives no comparison without parentheses either |
| `gram4-neg-multiplied-use-relation-bare` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: both grammars refuse the step [GRAM-4] |
| `gram4-neg-typed-multiplicity` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: both grammars refuse the step [GRAM-4] |
| `inv1-neg-arena-invariant-step-names-no-first-value` | - | - | rejects INV-1 | reject PRF-2 (T3-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523) |
| `inv1-neg-expired-operation-proof-name` | - | - | rejects INV-1 | reject PRF-2 (T4-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection; T3 and T4 disagree on the case (`T4-TARGETS.md`) |
| `inv1-neg-false-target-with-range-fact` | `probe` | `bounded` | rejects PRF-1 | reject REL-6 (T3-READY-LINES.jsonl) | not judged: a named step's instance needs its range fact or type invariant as a fact of the state, and the new state holds neither yet | named step not judged: its instance waits for range facts in the derivation's problem (#796) and for the instance itself (#807) |
| `inv1-neg-forward-proof-name` | - | - | rejects INV-1 | removed (T3-READY-LINES.jsonl), replaced by `inv1-neg-loop-range-invariant-name-before-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `inv1-neg-header-name-after-loop` | - | - | rejects INV-1 | removed (T3-READY-LINES.jsonl), replaced by `inv1-neg-loop-range-invariant-name-after-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `inv1-neg-loop-range-invariant-name-after-loop` | - | - | rejects INV-1 | reject PRF-2 (T3-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); then its PRF-2 lookups |
| `inv1-neg-loop-range-invariant-name-before-loop` | - | - | rejects INV-1 | reject PRF-2 (T3-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); then its PRF-2 lookups |
| `inv1-neg-operation-is-not-a-proof-name` | - | - | rejects INV-1 | reject REL-6 | not recorded: the active checker refuses the case before it judges a certificate | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection (`T3-TARGETS.md`, section 9) |
| `inv1-neg-proof-names-redundant-after-l0-header` | `scaled_bound` | `scaled_bound` | rejects PRF-1 | reject PRF-1 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `inv1-neg-proof-names-redundant-after-l0-header` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | reject PRF-1 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `inv1-pos-concrete-arena-invariant-written-instance` | - | - | rejects INV-1 | accept (T3-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); its instance waits for #807 and the type invariant for #474 |
| `inv1-pos-generic-arena-invariant-written-instance` | - | - | rejects INV-1 | accept (T3-READY-LINES.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); its instance waits for #807 and the type invariant for #474 |
| `inv1-pos-scaled-operation-and-mode-proof-names` | `inv1_scaled_proof_names` | `scaled_bound` | accepts | run | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `inv1-pos-scaled-operation-and-mode-proof-names` | `inv1_scaled_proof_names` | `tripled_bound` | accepts | run | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `mod6-pos-grow-vector-boundary` | `fill` | `room` | accepts | run | not posed: the draft grammar refuses a BareName step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `msr4-neg-shift-quotient-amount-replaced` | `shift_right_digits` | `total_bound` | rejects OP-6 | reject OP-17 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `msr4-neg-shift-quotient-multiplier-not-one` | `shift_right_digits` | `total_bound` | rejects OP-6 | reject OP-17 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `msr4-neg-shift-quotient-other-amount` | `shift_right_digits` | `total_bound` | rejects OP-6 | reject OP-17 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `msr4-neg-wrapping-shift-quotient-bound` | `shift_right_digits` | `total_bound` | rejects OP-6 | reject OP-17 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `msr4-pos-shift-quotient-digit-stored-as-byte` | `shift_right_digits` | `total_bound` | accepts | reject PRF-1 (T1-TARGETS.md) | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `op4-pos-recursive-window-contract` | `bsearch` | `inside` | accepts | accept | rejects PRF-1: the step is not derived in the entering state | fact source not yet given to the derivation (#796): the step `2_u64 * half <= span` needs the result facts of the `/` row [OP-17], which the stand-in does not give |
| `op5-neg-redundant-explicit-use-published` | `choose` | `total` | rejects OP-5 | reject OP-5 | not posed: the draft grammar refuses a DecimalMultiplicity step | the draft grammar refuses the step [GRAM-4], and the target is no grammar rejection |
| `op5-pos-redundant-comparison-not-l0` | `choose` | `total` | accepts | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `opaque-instant-neg-destructuring-let` | - | - | rejects TYPE-2 | reject TYPE-2 | not recorded: the active checker refuses the case before it judges a certificate | agrees: the case rejects at TYPE-2 before any certificate; its separation certificate is the overlap permission's (#476) |
| `par2-pos-runtime-stride-range-helper` | `rows` | `bounded` | accepts | run | rejects REL-6: the target is not derived with the steps, unproved | fact source not yet given to the derivation (#796, #474), a guess not yet checked: the counted loop's facts beyond its join bounds are no facts of the new state |
| `par3-neg-certificate-over-sorted-starts` | - | - | rejects RANGE-5 | reject PAR-3 (T7-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `par3-pos-certificate-over-ordered-runs` | - | - | rejects RANGE-5 | accept (T7-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `prf1-neg-box-content-field-factor` | - | `combined` | rejects PRF-1 | reject PRF-1 | formed; not reached: no state of its function is judged | not reached: the active checker refuses the function before its analysis phase; its steps form, and the target's condition, redundancy, needs a state |
| `prf1-neg-certificate-redundant-after-exhaustion` | `scaled_after_loop` | `scaled_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | same rule, another condition; fact source not yet given to the derivation (#796): the facts the match's exhausted arms give are not in the derivation's problem, so the basis does not decide the target and a step is not derived |
| `prf1-neg-certificate-redundant-after-header-bound` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | same rule, another condition; missing invariant facts (#474): the loop header's bound is no fact of the new state |
| `prf1-neg-certificate-redundant-after-l0-exhaustion` | `scaled_after_loop` | `scaled_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certificate-redundant-after-l0-header` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certified-image-after-replacement` | `chain_then_kill` | `chained` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certified-image-after-replacement` | `chain_then_kill` | `reused` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-comparison-step` | `inner` | `fits` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step states what the earlier step use (j < n); states | agrees |
| `prf1-neg-duplicate-named-and-relation` | `duplicate_mixed` | `tripled_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a BareName step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-scaled-use` | `scale_pair` | `scaled_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-step-two-multiplicities` | `inner` | `fits` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step states what the earlier step use n times (p < k); states | agrees |
| `prf1-neg-duplicate-use` | `duplicate_premise` | `scaled_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a BareName step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-explicit-factor-one` | - | `scaled_bound` | rejects PRF-1 | reject GRAM-4 (T3-READY-LINES.jsonl) | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-fact-killed-by-write` | `replace_component` | `component_sum` | rejects OP-2 | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-fact-killed-by-write-needs-certificate` | `inner` | `fits` | rejects OP-2 | reject OP-17 | holds | agrees: the case rejects at another site, not at its certificate |
| `prf1-neg-inexact-combination` | `bounded` | `upper_bound` | rejects PRF-1 | reject REL-6 (T3-READY-LINES.jsonl) | rejects REL-6: the target is not derived with the steps, unproved | agrees |
| `prf1-neg-literal-factor-zero` | - | `scaled_bound` | rejects PRF-1 | reject GRAM-4 (T3-READY-LINES.jsonl) | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-mismatched-coefficient-vector` | `mismatched` | `total_bound` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-mismatched-multiplicities-redundant` | `mismatched` | `total_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-redundant-counted-bound` | `main` | `bounded` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-mixed-bound` | `mixed_forms` | `combined` | rejects PRF-1 | none | not posed: the draft grammar refuses a DecimalMultiplicity step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-redundant-mixed-bound-comparison-steps` | `mixed_forms` | `combined` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-redundant-pair-bound` | `pair_sum` | `pair_bound` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-range-use` | `bounded` | `fits` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-use-block` | `retain` | `upper_bound` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-signed-multiplicity` | - | `fits` | rejects PRF-1 | none | rejects PRF-1: the multiplicity's type is not an unsigned integer type (with no state) | no target yet |
| `prf1-neg-step-over-replaced-image` | `replace_then_cite` | `reused` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | agrees |
| `prf1-neg-unfolded-nonlinear-sum` | `scaled` | `fits` | rejects PRF-1 | none | rejects PRF-1: the product of the multiplicity with the step's term 2 is the result of no exact multiplication applied on every path to the step with its domain derived | no target yet |
| `prf1-neg-unproved-premise` | `increment` | `upper_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | agrees |
| `prf1-neg-wrapped-index-certificate` | `probe` | `bound` | rejects PRF-1 | reject REL-6 (T3-READY-LINES.jsonl) | rejects REL-6: the target is not derived with the steps, unproved | agrees |
| `prf1-pos-active-scaled-header-reference` | `prf1_active_scaled_header` | `tripled_bound` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-scaled-invariant-in-header-body` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-binder-multiplicity` | `probe` | `scaled` | accepts | none | not posed: the draft grammar refuses a MultipliedName step | no target yet; the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-binder-multiplicity-comparison-step` | `probe` | `scaled` | accepts | run | holds | agrees |
| `prf1-pos-chained-weighted-certificates` | `chained_bound` | `chained_total` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-chained-weighted-premises-without-certificate` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-chained-weighted-certificates` | `chained_bound` | `weighted_xy` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-chained-weighted-premises-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-derived-multiplicity` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-explicit-affine-proof` | `bounded_sum` | `component_sum` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-explicit-factor` | `scale_pair` | `scaled_bound` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-explicit-factor-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-full-use-capacity` | `combine` | `total` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-full-use-capacity-nonredundant` | `inner` | `fits` | rejects PRF-1 | accept (T3-READY-LINES.jsonl) | holds | agrees |
| `prf1-pos-integer-tightening-midpoint` | `probe` | `inside` | accepts | run | rejects PRF-1: the step is not derived in the entering state | fact source not yet given to the derivation (#796): as `op4-pos-recursive-window-contract`, the `/` row's result facts |
| `prf1-pos-measure-named-field-factor` | `combine` | `combined` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-mixed-named-and-relation` | `mixed_sum` | `combined` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-mixed-named-and-relation-without-certificate` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-multiplied-relation-use` | `scale_pair` | `scaled_bound` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-multiplied-relation-use-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-one-proof-many-consumers` | `read` | `component_sum` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-proof-to-postcondition` | `bounded` | `component_sum` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-reprove-replacement-image` | `blend` | `original_bound` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-reprove-replacement-image` | `blend` | `updated_bound` | accepts | reject PRF-1 (T3-READY-LINES.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-scaled-certificate-after-exhaustion` | `prf1_scaled_after_exhaustion` | `scaled_bound` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-scaled-invariant-after-exhaustion` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-term-multiplicity` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-term-multiplicity-shared-product` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-three-weighted-premises` | `combined_ports` | `combined` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-three-weighted-premises-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `prf1-pos-write-after-certificate` | `use_then_write` | `scaled_bound` | accepts | removed (T3-READY-LINES.jsonl), replaced by `prf1-pos-write-after-scaled-invariant` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4], and the ready line removes the case for its replacement |
| `range3-neg-backedge-unproved` | - | - | rejects RANGE-3 | reject REL-6 (T2-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range3-neg-call-without-fact` | - | - | rejects RANGE-3 | reject REL-6 (T2-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range3-neg-entry-unproved` | - | - | rejects RANGE-3 | reject REL-6 (T2-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range3-neg-grouping-not-fresh` | - | - | rejects RANGE-3 | reject REL-6 (T2-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range3-pos-second-round-instance` | - | - | accepts | none | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range4-neg-local-non-range-fact` | - | `bounded` | rejects RANGE-4 | reject PRF-2 | rejects PRF-2: `ordinary`, found by no lookup (with no state) | agrees |
| `range4-neg-local-wrong-arity` | - | `bounded` | rejects RANGE-4 | reject PRF-2 | rejects PRF-2: `valid`, found by the lexical lookup; values its instance takes: 1 (with no state) | agrees |
| `range4-neg-own-loop-invariant` | - | - | rejects RANGE-4 | none | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range4-neg-wrong-arity` | - | - | rejects RANGE-4 | reject PRF-2 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range4-pos-generic-use` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range4-pos-use-in-local-invariant` | `probe` | `bounded` | accepts | accept | not judged: a named step's instance needs its range fact or type invariant as a fact of the state, and the new state holds neither yet | named step not judged, as `inv1-neg-false-target-with-range-fact` |
| `range4-pos-written-instances` | - | - | accepts | accept | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-neg-chained-instance-not-formed` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-fact-does-not-separate` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-nested-access-outer-element` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-order-changed-old-inverse` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-parent-read-without-depth` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-unplaced-call` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-neg-wrong-variant` | - | - | rejects RANGE-5 | reject PAR-3 | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `range5-pos-children-fresh-values` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-level-cascade` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-paged-certified-scatter` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-scatter-through-left-inverse` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-scatter-through-paged-reference` | - | - | accepts | accept | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-scatter-through-slots-reference` | - | - | accepts | accept | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-shared-store-across-variants` | - | - | accepts | accept | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-slots-window-scatter` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-stored-inverse-field` | - | - | accepts | accept | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `range5-pos-unaccessed-reference-argument` | - | - | accepts | none | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `share2-pos-binding-named-only-in-inactive-apart-use` | - | - | accepts | none | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `share2-pos-binding-named-only-in-inactive-apart-use-one-object` | - | - | accepts | run | not recorded: a separation certificate, which #476 judges | separation certificate: the overlap permission's (#476) |
| `share2-pos-binding-named-only-in-inactive-range-use` | `certify` | `combined` | accepts | none | not judged: reflexive: the new formation formed no range fact for the name | not judged, as its one-object form |
| `share2-pos-binding-named-only-in-inactive-range-use-one-object` | `certify` | `combined` | accepts | run | not judged: reflexive: the new formation formed no range fact for the name | not judged: the new formation forms no relation for the range requirement `value <= value` over `T: copy`; OP-17 orders integers only, so the draft may refuse the requirement itself, which is the relation formation's question |
| `share2-pos-binding-named-only-in-use-step` | `certify` | `combined` | accepts | none | rejects PRF-1: the certificate is redundant | no target yet |
| `share2-pos-binding-named-only-in-use-step-one-object` | `certify` | `combined` | accepts | run | rejects PRF-1: the certificate is redundant | target shown wrong by PRF-1, DER-3 and STATE-2; the corrected line is above |
