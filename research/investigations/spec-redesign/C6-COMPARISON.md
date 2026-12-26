# C6: the new checker's certificates beside the active checker and their targets

Items #473 and #807. This record identifies differences for the switch to the new specification (#523), the
verdict ledger and the overlap permission's check of separation certificates with steps. It can be removed
when the comparison of every obligation covers these rows.

## How the table was made

The corpus test `driver::tests::kernel_corpus::every_certificate_is_judged_beside_the_old_checker_and_its_target`
reads the sources in `tests/conformance/cases` and `tests/conformance/next/cases` that write a `use` step or an
`apart` certificate. For each function with an analysis form, the new checker's fact sources judge its local
invariants and their certificates twice on independently built states. The comparison reads the walk's answers.
Where the active checker refuses a function before its analysis phase, only step formation, multiplicities and
name lookups can be checked. Those rejections say "with no state". A case with no recorded certificate has a
row explaining why.

The rows below come from the certificate comparison in [run 50554941067](https://github.com/Ming-Research/Whitefoot/actions/runs/50554941067/job/155992145542)
on `c4f89c69e`. The comparison, the other corpus checks and the draft ledger all passed.
The table and tally count distinct printed rows. Multiple instances with different answers appear separately.

The test reads its target from the
ledger (`tests/conformance/next/ledger/`) alone, since a formal test never reads `research/`; where the ledger has none,
the target below is the ready line's, with its file or its record named beside it (`tests/conformance/next/ready/`,
`T1-TARGETS.md`, `T2-TARGETS.md`, `T7-TARGETS.md`), and a line that removes a case is shown with
its replacement.

## What it found

The 120 cases give 127 distinct rows. Of 84 certificate rows, 40 agree with their target, 18 differ or lack
a judgment for a target, and 26 have no target. The other 43 rows have no recorded certificate.

| Walk or formation result | Certificate rows |
| --- | ---: |
| Holds | 7 |
| Rejects PRF-1 | 33 |
| Rejects PRF-2 | 2 |
| Rejects REL-6 | 3 |
| Not posed under the draft grammar | 36 |
| Range requirement not formed | 2 |
| Formed without a state and no rejection at formation | 1 |

In both `range4-pos-use-in-local-invariant` and `inv1-neg-false-target-with-range-fact`, `use valid(i);`
states the requirement at the written index. The copied element is below four, so the former holds.
The latter claims the unsigned element is below zero and the new checker refutes its target [REL-6].
That agrees with the ready line in `tests/conformance/next/ready/t3.jsonl`. PRF-1 in the active checker's column is its
own refusal. Neither case needs a change of target.

The walk also proves `par2-pos-runtime-stride-range-helper` and reports redundancy for both
`prf1-neg-certificate-redundant-after-exhaustion` and `prf1-neg-certificate-redundant-after-header-bound`,
as their targets require.

| Difference from the target | Certificate rows |
| --- | ---: |
| The grammar refuses the step before the targeted rule [GRAM-4] | 11 |
| The basis already proves the target [DER-3, PRF-1] | 5 |
| The range requirement does not form | 1 |
| Redundancy needs a state the active checker never builds | 1 |

The 43 cases with no recorded certificate fall into four groups.

| Why | Cases |
| --- | --- |
| a separation certificate, which the overlap permission (#476) judges: 15 the active checker accepts and 16 it refuses first, one of them, `opaque-instant-neg-destructuring-let`, at its target's TYPE-2 | 31 |
| a case #483 wrote in the draft's spelling, which the active front end refuses at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523): 3 targets reject PRF-2 and 2 accept | 5 |
| a step in a retired spelling the active front end refuses at its name [INV-1]: 2 removed by their ready lines, which agree, and 2 whose target is no grammar rejection | 4 |
| a step both grammars refuse [GRAM-4], with no target | 3 |

At the comparison, the 11 cases whose target is no grammar rejection for a source whose step the draft's grammar refuses (11
certificates in 9 cases, and 2 cases that record none) kept an old verdict for a source that no longer parses: the draft's `proof_use` derives no
decimal multiplicity and no bare name, so each case rejects at GRAM-4 before the rule its target cites.
Item 1944 then removed each of them for a case in the new spelling or without steps (`T3-TARGETS.md`, section 9), and the
rows below give that target; the counts above are of the comparison.

## Redundancy and the ledger

The ledger gives the draft front end's verdict on the whole case. Functions with invariants still use the
active checker's verdict there. The walk reports redundant certificates for these five rows with positive
targets. The reasons below follow from the draft rules and the case sources.

- In `op4-pos-recursive-window-contract` and `prf1-pos-integer-tightening-midpoint`, the unsigned division
  row for a constant divisor of two states `2 * half <= span` directly [OP-17]. This is separate from its
  family indexed by `j`. With `span = hi - lo`, `lo < hi` and `mid = lo + half`, assuming `mid >= hi`
  forces `span <= 0`. The basis needs no instance. The explanation for the midpoint in `t3.jsonl`
  overlooks the constant divisor fact.
- In `prf1-pos-binder-multiplicity-comparison-step`, the loop range `3_u64..4_u64` fixes `i` to three
  [OP-18]. The multiplication row gives `scaled_x = 3 * x` and `scaled_y = 3 * y` [OP-17].
  The requirement `x <= y` suffices without a fold.
- Both one-object cases that name a binding only in a step have a `combined` target equal to the sum of
  three requirements. The inactive-range case also has a separate row for the instance where
  `reflexive` does not form. The step states nothing there [REL-3, PRF-1], and whether the certificate is redundant is
  judged of the written body alone [FN-2].

`share2-pos-binding-named-only-in-use-step-one-object` (ledger `t7.jsonl`) had the target `run`. Its three
requirements are facts at the function's entry [STATE-2], and their sum denies the negation of `combined` in the basis
[DER-3], so its certificate, which has steps, is redundant and rejects [PRF-1]. Once #842 let the new checker decide
functions with local invariants under the draft's rules, the corrected line, reject PRF-1, moved into `t7.jsonl`,
with `-without-certificate` beside it; the three other redundant certificates above were corrected the same way
(`FAMILY-VERDICTS.md`).

## What waits for other works

- Separation certificates are the overlap permission's (`compiler/src/semantic/kernel/permission/apart.rs`). It
  judges each one, with or without steps, in a state that has run the fact sources: `certificate::form` and
  `certificate::judge` judge its steps, and PAR-3's obligation is posed for each pair of accesses of two iterations
  with the facts each iteration establishes up to its access [PAR-1, PAR-2]. The 31 cases that write one are the rows
  whose cause names #476; this comparison, which reads the certificates of local invariants, does not count them.
- The five cases #483 wrote in the draft's spelling that the active front end refuses at a step's name
  (`inv1-neg-arena-invariant-step-names-no-first-value`, `inv1-neg-loop-range-invariant-name-after-loop`,
  `inv1-neg-loop-range-invariant-name-before-loop`, `inv1-pos-concrete-arena-invariant-written-instance`,
  `inv1-pos-generic-arena-invariant-written-instance`) record no certificate, because the refusal comes at name
  resolution, before the checker reaches the invariant. The new checker's lookups judge them when it reads the draft's
  source (#523); until then the lookups are pinned on steps built from recorded data
  (`an_unknown_name_rejects_before_redundancy`, `the_type_lookup_reads_the_first_value_s_type`).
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
| `fn8-neg-grow-vector-free-after-push` | `fill` | `room` | rejects FN-8 | removed (ledger/t3.jsonl), replaced by `fn8-neg-grow-vector-free-after-wrapped-push` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `gram4-neg-bare-relation-premise` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: the active grammar refuses the step [GRAM-4], and the draft's `proof_use` derives no comparison without parentheses either |
| `gram4-neg-multiplied-use-relation-bare` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: both grammars refuse the step [GRAM-4] |
| `gram4-neg-typed-multiplicity` | - | - | rejects GRAM-4 | none | not recorded: the active checker refuses the case before it judges a certificate | no certificate: both grammars refuse the step [GRAM-4] |
| `inv1-neg-arena-invariant-step-names-no-first-value` | - | - | rejects INV-1 | reject PRF-2 (ledger/t3.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523) |
| `inv1-neg-expired-operation-proof-name` | - | - | rejects INV-1 | removed (ledger/t4.jsonl), replaced by `inv1-neg-loop-range-invariant-name-after-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-neg-false-target-with-range-fact` | `probe` | `bounded` | rejects PRF-1 | reject REL-6 (ledger/t3.jsonl) | rejects REL-6: the target is not derived with the steps, refuted | agrees |
| `inv1-neg-forward-proof-name` | - | - | rejects INV-1 | removed (ledger/t3.jsonl), replaced by `inv1-neg-loop-range-invariant-name-before-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-neg-header-name-after-loop` | - | - | rejects INV-1 | removed (ledger/t3.jsonl), replaced by `inv1-neg-loop-range-invariant-name-after-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-neg-loop-range-invariant-name-after-loop` | - | - | rejects INV-1 | reject PRF-2 (ledger/t3.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); then its PRF-2 lookups |
| `inv1-neg-loop-range-invariant-name-before-loop` | - | - | rejects INV-1 | reject PRF-2 (ledger/t3.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523); then its PRF-2 lookups |
| `inv1-neg-operation-is-not-a-proof-name` | - | - | rejects INV-1 | removed (ledger/t5.jsonl), replaced by `inv1-neg-loop-range-invariant-name-after-loop` | not recorded: the active checker refuses the case before it judges a certificate | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-neg-proof-names-redundant-after-l0-header` | `scaled_bound` | `scaled_bound` | rejects PRF-1 | removed (ledger/t5.jsonl), replaced by `prf1-neg-certificate-redundant-after-header-bound` and `prf1-neg-certificate-redundant-after-exhaustion` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-neg-proof-names-redundant-after-l0-header` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | removed (ledger/t5.jsonl), replaced by `prf1-neg-certificate-redundant-after-header-bound` and `prf1-neg-certificate-redundant-after-exhaustion` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-pos-concrete-arena-invariant-written-instance` | - | - | rejects INV-1 | accept (ready/t3.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523) |
| `inv1-pos-generic-arena-invariant-written-instance` | - | - | rejects INV-1 | accept (ready/t3.jsonl) | not recorded: the active checker refuses the case before it judges a certificate | the active front end refuses the draft's source at the step's name [INV-1] before it records a certificate; the new checker judges it once it reads the draft's source (#523) |
| `inv1-pos-scaled-operation-and-mode-proof-names` | `inv1_scaled_proof_names` | `scaled_bound` | accepts | removed (ledger/t5.jsonl), replaced by `inv1-pos-scaled-operation-and-mode-proof-names-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `inv1-pos-scaled-operation-and-mode-proof-names` | `inv1_scaled_proof_names` | `tripled_bound` | accepts | removed (ledger/t5.jsonl), replaced by `inv1-pos-scaled-operation-and-mode-proof-names-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `mod6-pos-grow-vector-boundary` | `fill` | `room` | accepts | removed (ledger/t8.jsonl), replaced by `mod6-pos-grow-vector-boundary-no-steps` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `msr4-neg-shift-quotient-amount-replaced` | `shift_right_digits` | `total_bound` | rejects OP-6 | removed (ledger/t1.jsonl), replaced by `msr4-neg-shift-quotient-amount-replaced-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `msr4-neg-shift-quotient-multiplier-not-one` | `shift_right_digits` | `total_bound` | rejects OP-6 | removed (ledger/t1.jsonl), replaced by `msr4-neg-shift-quotient-multiplier-not-one-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `msr4-neg-shift-quotient-other-amount` | `shift_right_digits` | `total_bound` | rejects OP-6 | removed (ledger/t1.jsonl), replaced by `msr4-neg-shift-quotient-other-amount-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `msr4-neg-wrapping-shift-quotient-bound` | `shift_right_digits` | `total_bound` | rejects OP-6 | removed (ledger/t1.jsonl), replaced by `msr4-neg-wrapping-shift-quotient-bound-without-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `msr4-pos-shift-quotient-digit-stored-as-byte` | `shift_right_digits` | `total_bound` | accepts | removed (ledger/t1.jsonl), replaced by `msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `op4-pos-recursive-window-contract` | `bsearch` | `inside` | accepts | accept | rejects PRF-1: the certificate is redundant | the constant divisor gives the basis the quotient bound [OP-17, DER-3] |
| `op5-neg-redundant-explicit-use-published` | `choose` | `total` | rejects OP-5 | removed (ledger/t5.jsonl), replaced by `op5-neg-test-after-a-needed-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `op5-pos-redundant-comparison-not-l0` | `choose` | `total` | accepts | removed (ledger/t5.jsonl), replaced by `prf1-neg-certificate-redundant-by-weighted-bounds` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `opaque-instant-neg-destructuring-let` | - | - | rejects TYPE-2 | reject TYPE-2 | not recorded: the active checker refuses the case before it judges a certificate | agrees: the case rejects at TYPE-2 before any certificate; its separation certificate is the overlap permission's (#476) |
| `par2-pos-runtime-stride-range-helper` | `rows` | `bounded` | accepts | run | holds | agrees |
| `par3-neg-certificate-over-sorted-starts` | - | - | rejects RANGE-5 | reject PAR-3 (T7-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `par3-pos-certificate-over-ordered-runs` | - | - | rejects RANGE-5 | accept (T7-TARGETS.md) | not recorded: the active checker refuses the case before it judges a certificate | separation certificate: the overlap permission's (#476); the active checker refuses the case first |
| `prf1-neg-box-content-field-factor` | - | `combined` | rejects PRF-1 | reject PRF-1 | formed; not reached: no state of its function is judged | not reached: the active checker refuses the function before its analysis phase; its steps form, and the target's condition, redundancy, needs a state |
| `prf1-neg-certificate-redundant-after-exhaustion` | `scaled_after_loop` | `scaled_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-certificate-redundant-after-header-bound` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-certificate-redundant-after-l0-exhaustion` | `scaled_after_loop` | `scaled_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-certificate-redundant-after-exhaustion` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certificate-redundant-after-l0-header` | `scaled_bound` | `tripled_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-certificate-redundant-after-header-bound` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certified-image-after-replacement` | `chain_then_kill` | `chained` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-step-over-replaced-image` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-certified-image-after-replacement` | `chain_then_kill` | `reused` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-step-over-replaced-image` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-comparison-step` | `inner` | `fits` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step states what the earlier step use (j < n); states | agrees |
| `prf1-neg-duplicate-named-and-relation` | `duplicate_mixed` | `tripled_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-duplicate-comparison-step` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-scaled-use` | `scale_pair` | `scaled_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-duplicate-step-two-multiplicities` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-duplicate-step-two-multiplicities` | `inner` | `fits` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step states what the earlier step use n times (p < k); states | agrees |
| `prf1-neg-duplicate-use` | `duplicate_premise` | `scaled_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-duplicate-comparison-step` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-explicit-factor-one` | - | `scaled_bound` | rejects PRF-1 | reject GRAM-4 (ready/t3.jsonl) | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-fact-killed-by-write` | `replace_component` | `component_sum` | rejects OP-2 | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-fact-killed-by-write-needs-certificate` | `inner` | `fits` | rejects OP-2 | reject OP-17 | holds | agrees: the case rejects at another site, not at its certificate |
| `prf1-neg-inexact-combination` | `bounded` | `upper_bound` | rejects PRF-1 | reject REL-6 (ledger/t3.jsonl) | rejects REL-6: the target is not derived with the steps, unproved | agrees |
| `prf1-neg-literal-factor-zero` | - | `scaled_bound` | rejects PRF-1 | reject GRAM-4 (ready/t3.jsonl) | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-mismatched-coefficient-vector` | `mismatched` | `total_bound` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-mismatched-multiplicities-redundant` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-mismatched-multiplicities-redundant` | `mismatched` | `total_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-redundant-counted-bound` | `main` | `bounded` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-mixed-bound` | `mixed_forms` | `combined` | rejects PRF-1 | removed (ledger/t3.jsonl), replaced by `prf1-neg-redundant-mixed-bound-comparison-steps` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-neg-redundant-mixed-bound-comparison-steps` | `mixed_forms` | `combined` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-neg-redundant-pair-bound` | `pair_sum` | `pair_bound` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-range-use` | `bounded` | `fits` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-redundant-use-block` | `retain` | `upper_bound` | rejects PRF-1 | none | rejects PRF-1: the certificate is redundant | no target yet |
| `prf1-neg-signed-multiplicity` | - | `fits` | rejects PRF-1 | none | rejects PRF-1: the multiplicity's type is not an unsigned integer type (with no state) | no target yet |
| `prf1-neg-step-over-replaced-image` | `replace_then_cite` | `reused` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | agrees |
| `prf1-neg-unfolded-nonlinear-sum` | `scaled` | `fits` | rejects PRF-1 | none | rejects PRF-1: the product of the multiplicity with the step's term 2 is the result of no exact multiplication applied on every path to the step with its domain derived | no target yet |
| `prf1-neg-unproved-premise` | `increment` | `upper_bound` | rejects PRF-1 | reject PRF-1 | rejects PRF-1: the step is not derived in the entering state | agrees |
| `prf1-neg-wrapped-index-certificate` | `probe` | `bound` | rejects PRF-1 | reject REL-6 (ledger/t3.jsonl) | rejects REL-6: the target is not derived with the steps, unproved | agrees |
| `prf1-pos-active-scaled-header-reference` | `prf1_active_scaled_header` | `tripled_bound` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-scaled-invariant-in-header-body` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-binder-multiplicity` | `probe` | `scaled` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-binder-multiplicity-comparison-step` | not posed: the draft grammar refuses a MultipliedName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-binder-multiplicity-comparison-step` | `probe` | `scaled` | accepts | run | rejects PRF-1: the certificate is redundant | the loop binder has a singleton interval [OP-18], so the basis proves the products' order [OP-17, DER-3] |
| `prf1-pos-chained-weighted-certificates` | `chained_bound` | `chained_total` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-chained-weighted-premises-without-certificate` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-chained-weighted-certificates` | `chained_bound` | `weighted_xy` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-chained-weighted-premises-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-derived-multiplicity` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-explicit-affine-proof` | `bounded_sum` | `component_sum` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-explicit-factor` | `scale_pair` | `scaled_bound` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-explicit-factor-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-full-use-capacity` | `combine` | `total` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-full-use-capacity-nonredundant` | `inner` | `fits` | rejects PRF-1 | accept (ledger/t3.jsonl) | holds | agrees |
| `prf1-pos-integer-tightening-midpoint` | `probe` | `inside` | accepts | run | rejects PRF-1: the certificate is redundant | the constant divisor gives the basis the quotient bound [OP-17, DER-3] |
| `prf1-pos-measure-named-field-factor` | `combine` | `combined` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-mixed-named-and-relation` | `mixed_sum` | `combined` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-mixed-named-and-relation-without-certificate` | not posed: the draft grammar refuses a BareName step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-multiplied-relation-use` | `scale_pair` | `scaled_bound` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-multiplied-relation-use-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-one-proof-many-consumers` | `read` | `component_sum` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-proof-to-postcondition` | `bounded` | `component_sum` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-reprove-replacement-image` | `blend` | `original_bound` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-reprove-replacement-image` | `blend` | `updated_bound` | accepts | reject PRF-1 (ledger/t3.jsonl) | rejects PRF-1: the certificate is redundant | agrees |
| `prf1-pos-scaled-certificate-after-exhaustion` | `prf1_scaled_after_exhaustion` | `scaled_bound` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-scaled-invariant-after-exhaustion` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-term-multiplicity` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-term-multiplicity-shared-product` | `inner` | `fits` | accepts | none | holds | no target yet |
| `prf1-pos-three-weighted-premises` | `combined_ports` | `combined` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-three-weighted-premises-without-certificate` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `prf1-pos-write-after-certificate` | `use_then_write` | `scaled_bound` | accepts | removed (ledger/t3.jsonl), replaced by `prf1-pos-write-after-scaled-invariant` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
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
| `range4-pos-use-in-local-invariant` | `probe` | `bounded` | accepts | accept | holds | agrees |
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
| `share2-pos-binding-named-only-in-inactive-range-use` | `certify` | `combined` | accepts | none | not judged: reflexive: the new formation formed no range fact for the name | the step is an inactive instance and states nothing there [REL-3, PRF-1]; redundancy is judged of the written body [FN-2] |
| `share2-pos-binding-named-only-in-inactive-range-use` | `certify` | `combined` | accepts | none | rejects PRF-1: the certificate is redundant | no target yet |
| `share2-pos-binding-named-only-in-inactive-range-use-one-object` | `certify` | `combined` | accepts | reject PRF-1 | not judged: reflexive: the new formation formed no range fact for the name | the step is an inactive instance and states nothing there [REL-3, PRF-1]; redundancy is judged of the written body [FN-2] |
| `share2-pos-binding-named-only-in-inactive-range-use-one-object` | `certify` | `combined` | accepts | reject PRF-1 | rejects PRF-1: the certificate is redundant | agrees: the three requirements decide the target without steps [PRF-1, DER-3, STATE-2]. `share2-pos-binding-named-only-in-inactive-range-use-one-object-without-certificate` is accepted, and `share2-pos-binding-named-only-in-needed-inactive-range-use-one-object` keeps the case's point with a certificate that is needed |
| `share2-pos-binding-named-only-in-use-step` | `certify` | `combined` | accepts | none | rejects PRF-1: the certificate is redundant | no target yet |
| `share2-pos-binding-named-only-in-use-step-one-object` | `certify` | `combined` | accepts | run | rejects PRF-1: the certificate is redundant | target shown wrong by PRF-1, DER-3 and STATE-2; the corrected line is above |
| `wait3-neg-joined-target-before-step` | - | `ready` | rejects PRF-1 | removed (ledger/t8.jsonl), replaced by `wait3-neg-joined-target-before-step-comparison-step` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
| `wait3-neg-pending-target-before-step` | - | `ready` | rejects INV-1 | removed (ledger/t8.jsonl), replaced by `wait3-neg-pending-target-before-step-comparison-step` | not posed: the draft grammar refuses a DecimalMultiplicity step | agrees: the draft grammar refuses the step [GRAM-4] |
