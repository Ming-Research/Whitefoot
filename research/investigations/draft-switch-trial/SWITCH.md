# From the comparison to a single check

The [rule-by-rule comparison](RULES.md) covers the old judgments and
their destinations, including the [six changes after the draft](RULES.md#changes-after-the-draft).
The earlier trial's patch and
failure tables in this directory describe a different build.
The reference for this index is main at `475c392c98`. Its
`spec/next/rules/` lists each old rule and line part, where its judgment
went and the reason for the change. Its `tests/conformance/next/ledger/`
and `ready/` give the grounds by case id. The new expectations are in
`tests/conformance/manifest.jsonl`.

## Cases

Of 4,059 old ids, 180 have removal entries. The ledger marks 40 as
retired capabilities, 132 as tightened and eight as now redundant. Of
the 3,879 continuing ids, the following counts compare the entire
`expect` object, including the rule, location and ordered diagnostics.

| Before | After | Count |
| --- | --- | ---: |
| Same expectation | Same expectation | 2,837 |
| Reject | Different rejection | 813 |
| Reject | Accept | 67 |
| Reject | Run | 3 |
| Accept | Reject | 62 |
| Run | Reject | 97 |

The 1,565 additions are 1,558 new cases from the ledger, five from
`ready`, `rel5-neg-an-entry-former-in-a-body` (REL-5 condition 2) and
`gram4-neg-decimal-multiplicity` (GRAM-4).
The two data-directory programs keep both the EFF-1 rejection and an
execution with the entries in order. Only that execution sets up files.

These four expectations need separate review against the rule text.

| Case | Previously recorded | Manifest | Ground |
| --- | --- | --- | --- |
| call4-neg-type-parameter-step | REL-5 in ledger | TYPE-5 | A type parameter declares no field `count`. TYPE-5 precedes REL-5 at that suffix under DIAG-4. |
| range1-neg-index-below-element | REL-5 in ledger | OP-4 | An integer has no element. OP-4 precedes REL-5 at the same subscript under DIAG-4. |
| range2-neg-ordinary-variable-product | accept in ready | OP-17 | Both operands are ordinary variables. OP-18 uses the theory step alone for their intervals. The earlier instantiation step of DER-1 would be needed to use the fact about every element. The four corner products do not fit. |
| type7-neg-range-referent-contract-borrow | TYPE-7 on main, no ledger row | REL-5 | The definition attempts a borrow. REL-2 admits no such value, independently of the type of the referent. |

## Tests of the removed code

Paths below are relative to `compiler/src/`. A destination names the
test of the surviving property. An assertion about a discarded internal
representation has no corresponding assertion in the new checker.

| Former source or family | What the switch keeps or drops |
| --- | --- |
| `semantic/tests/entailment.rs` | 68 test names continue in `flow_facts.rs` and 66 in `source_facts.rs` in that directory. They ask which goals are proved, with the condition a failure cites, through `judged.rs`. The other 56 names include checks of exact parents, origin transport, counted roots, delivery images, ordering and rejection payloads. No L0 witness or ordered parent list exists. See `kernel_derive/`, `postconditions.rs`, `aggregate_postconditions.rs` and the driver's pinned repairs for joins, reads, return facts and their diagnostics. |
| `semantic/tests/entailment/preservation.rs`, `entailment_sources.rs` | Replaying old proofs and checking ENT-3 event labels required the old ledger. STATE-3 preservation across writes is observable in `flow_facts.rs`, `range_facts.rs` and `kernel_derive/`. |
| `semantic/entailment.rs`, `entailment/` | Affine candidate order, term normalization, origin views, closure updates, the AUTO prover and retained roots were internal to the old proof system. DER-1 and DER-2 have their own theory, search and ceiling tests in `semantic/kernel/derive/` and `semantic/tests/kernel_derive/`. |
| `semantic/range_judgment.rs`, `range_judgment/`, `check/range_clauses*`, `check/range_type_invariants.rs` | The separate world, solver, walks and alias cases no longer exist. The range, call, write and invariant judgments remain in `semantic/tests/range_*.rs`, `semantic/kernel/sources/tests/` and `driver/rule_tests/range_*.rs`. |
| `semantic/tests/source_proofs.rs` | The ordered sum, explicit integer coefficients and named proof roots disappeared. `certificates.rs` checks the first unproved step and literal sums. `kernel_certificate/` and `driver/rule_tests/certificates.rs` judge PRF-1 and PRF-2. The table below follows the changed sources. |
| `semantic/tests/apart_layers.rs`, `apart_together.rs`, `permission/layers.rs` | The old layer and withholding algorithm has no reader. The independence of iterations and the facts each layer can use are exercised by `apart_alone*.rs` and `kernel_permission/{alone,layered}.rs` under `semantic/tests/`. |
| `semantic/permission*`, `loop_permission.rs`, `tests/loop_permission/table.rs`, both pairs of `split_advice*.rs` | The old report's advice and its counts of dependent reads are gone. `semantic/tests/loop_permission/accumulators.rs` checks permission on the accumulator programs. `lowering/tests/overlap_table.rs` checks execution in order when no split describes the loop. |
| `semantic/check/held.rs`, `shared_handles.rs`, `semantic/tests/held.rs`, `lowering/tests/held_placement.rs` | The grammar has no held parameters and hence no held-call placement. Shared handles and one-object statements are exercised by `kernel_permission/shared*.rs` and `driver/pinned_repairs/shared_state.rs`. |
| `backend/tests/snapshot.rs`, `backend/completion/{fork_capsule,snapshot_export}_test.c` | No export operation, target check, transport or loader remains. Their implementation and tests are together at `snapshot-export-last`. |
| `semantic/check/receipts/format.rs`, `requires.rs`, `summary_repairs.rs`, `driver/pinned_repairs/unavailable_summaries.rs` | The former receipt's affine encoding, spelling-independent clause keys and blame for withheld summaries had no counterpart. `driver/rule_tests/receipts.rs` changes the inputs to proofs and permissions. The corpus also checks reuse with different source paths. |
| `driver/draft_rules/`, `spec/draft.rs`, `semantic/active_rules.rs`, `check/judgment/` | Switching grammar in either order and comparing rule inventories need two sets. The vector, priority queue and relation-place programs remain under `driver/rule_tests/`. The grammar and library now have a single source. |
| `driver/tests/relation_formation.rs`, `property_table.rs`, `semantic/check/*shadow.rs` | There is no second representation to normalize and compare and no property decision to shadow. Formation at each site, refused shapes and limits remain under `driver/rule_tests/relation_*.rs` and `node_*.rs`. The property table is checked against the specification. |
| `driver/tests/{census_study,shortcut_study}*`, `semantic/kernel/derive/census/tests.rs` | These probes tested the studies' comparison and counting apparatus. The [comparison results](../downstream-gaps/README.md) identify the commit with the studies and both checkers. |

## Proof steps

`gram4-neg-a-step-of-a-bare-name` isolates `use low;`.
`gram4-neg-decimal-multiplicity` isolates `use 2 times (p < k);`.
Its accepted counterpart `prf1-pos-a-step-reads-a-row-within-its-array`
differs only in using the unsigned parameter `n` in place of `2`.
The driver test `a_certificate_step_s_subscript_is_decided_with_the_certificate`
keeps the subscript and redundancy checks with the grammatical steps.
For the removed invariant and certificate cases these are the replacement
ids from the reference ledger. Some targets are proved without a step.

| Former case | Replacement |
| --- | --- |
| inv1-neg-expired-operation-proof-name | inv1-neg-loop-range-invariant-name-after-loop |
| inv1-neg-forward-proof-name | inv1-neg-loop-range-invariant-name-before-loop |
| inv1-neg-header-name-after-loop | inv1-neg-loop-range-invariant-name-after-loop |
| inv1-neg-key-set-scan-stale-length | inv1-neg-key-set-scan-stale-length-one-object |
| inv1-neg-operation-is-not-a-proof-name | inv1-neg-loop-range-invariant-name-after-loop |
| inv1-neg-proof-names-redundant-after-l0-header | prf1-neg-certificate-redundant-after-header-bound, prf1-neg-certificate-redundant-after-exhaustion |
| inv1-pos-key-set-entry-length-call | inv1-pos-key-set-entry-length-call-one-object |
| inv1-pos-scaled-operation-and-mode-proof-names | inv1-pos-scaled-operation-and-mode-proof-names-without-steps |
| prf1-neg-certificate-redundant-after-l0-exhaustion | prf1-neg-certificate-redundant-after-exhaustion |
| prf1-neg-certificate-redundant-after-l0-header | prf1-neg-certificate-redundant-after-header-bound |
| prf1-neg-certified-image-after-replacement | prf1-neg-step-over-replaced-image |
| prf1-neg-duplicate-named-and-relation | prf1-neg-duplicate-comparison-step |
| prf1-neg-duplicate-scaled-use | prf1-neg-duplicate-step-two-multiplicities |
| prf1-neg-duplicate-use | prf1-neg-duplicate-comparison-step |
| prf1-neg-mismatched-coefficient-vector | prf1-neg-mismatched-multiplicities-redundant |
| prf1-neg-redundant-mixed-bound | prf1-neg-redundant-mixed-bound-comparison-steps |
| prf1-pos-active-scaled-header-reference | prf1-pos-scaled-invariant-in-header-body |
| prf1-pos-binder-multiplicity | prf1-pos-binder-multiplicity-comparison-step |
| prf1-pos-chained-weighted-certificates | prf1-pos-chained-weighted-premises-without-certificate |
| prf1-pos-explicit-factor | prf1-pos-explicit-factor-without-certificate |
| prf1-pos-mixed-named-and-relation | prf1-pos-mixed-named-and-relation-without-certificate |
| prf1-pos-multiplied-relation-use | prf1-pos-multiplied-relation-use-without-certificate |
| prf1-pos-scaled-certificate-after-exhaustion | prf1-pos-scaled-invariant-after-exhaustion |
| prf1-pos-three-weighted-premises | prf1-pos-three-weighted-premises-without-certificate |
| prf1-pos-write-after-certificate | prf1-pos-write-after-scaled-invariant |
