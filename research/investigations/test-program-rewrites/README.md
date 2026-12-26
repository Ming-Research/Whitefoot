# Test programs written for both rule sets (#2103)

The compiler's tests and the programs under `tests/` are Whitefoot source judged
by the active rules today and by the draft's rules after the switch (#480). The
draft refuses two things the active rules accept: an `if` or `value_if`
condition the checker already decides (OP-5), and an effect row out of the
draft's order (EFF-1). Sources that a test gives to the active rules were
rewritten into forms both accept. This records what was left, for #480.

## What changed

- Rows are in the draft's order: reads before writes, then parameter order,
  then the byte order of paths. The active rules accept that order.
- A tested value that was statically known now passes through a function with no
  contract, so no checker decides the condition on it. Where a test asserts the
  shape of the function holding the condition, the data is made opaque where it
  is created.
- Where a condition was needed by neither rule set, or the range it measured
  could be given an unknown end, it was removed or the end was made a parameter.

## Method and limits

Three checks were run in temporary CI workflows: the new checker's judgment of
every condition of each program the library tests and the programs under
`tests/programs` give the active rules; a trial build in which the draft's rules
judge every test; and a text scan of row order. The trial stops at a program's
first rejection, so a test listed by the trial for another cause can hide more.
The scan cannot parse rows inside replacement tables, diagnostic strings and
`format!` templates; those were read by hand.

## Left as they are

### The test's subject is the old rule or a form the draft refuses

- `semantic::tests::entailment`: `a_contradictory_state_discharges_every_obligation`,
  `derived_disequality_closure_preserves_contradiction_and_no_loop_induction`,
  `a_many_way_join_keeps_mixed_disequality_and_ignores_a_contradictory_input`,
  `a_contradictory_first_delivery_edge_cannot_launder_the_fresh_receiver` and
  `counted_roots_cover_contradictory_preheaders_and_neutral_join_predecessors`
  reach a contradictory state through a condition a consistent state decides.
  `a_run_measure_participates_only_in_body_origin_expansion` asserts a goal
  discharged in an arm that is contradictory only because a condition is decided.
- `driver::pinned_repairs::unavailable_summaries::reference_summary_must_be_unavailable_and_sufficient`,
  its `reference-summary-contradicts-a-branch.wf` program: the branch contradicts
  the summary.
- `driver::tests::decided_conditions` (four tests): they assert what the new
  checker decides.
- `semantic::tests::references::an_entry_another_entry_covers_is_refused_at_the_row`:
  it writes a covered entry before the entry covering it, which the draft's order
  refuses first.
- `semantic::tests::ordinary_effects::live_effect_categories_keep_eff1_canonical_order_and_multiplicity`,
  `driver::pinned_repairs`' `row-writes-before-reads.wf`, the draft's
  `effect_order` tests and the parser's row tests: the row's order is the subject.

### No form both rule sets accept

- `semantic::tests::range_references::direct_segment_elements_retain_borrowed_place_identity`:
  the active rules need the guard `slot >= first_run^.len` for the access through
  the reference, and the draft decides it from the requirement on the same run's
  length that the direct access needs.

### The source is a conformance case

Conformance cases and their verdicts are not changed here. These tests give the
active rules a case the draft refuses, so they need the switch's verdicts:

- `backend::tests`: `arrays::const_runs_are_immutable_globals_and_execute_through_index_and_len`,
  `arrays::whole_constant_copies_load_from_static_storage`,
  `indexed_reductions::indexed_field_family_acquisition_failure_releases_earlier_sibling_slabs`,
  `windows::chunk_summary_instances_preserve_window_abi_and_avoid_allocation`,
  `windows::range_references_cross_helpers_without_transferring_ownership`.
- `lowering`: `rewrite::tests::places_through_a_page_are_rewritten`,
  `rewrite::tests::segment_and_entry_elements_are_rewritten`,
  `tests::indexed_field_families_share_the_root_length_and_keep_distinct_projections`.
- `semantic::tests`: tests in `windows`, `owned_places`, `references`,
  `counted_ranges`, `range_references` and `loop_permission` that include a case
  with a decided condition or an unordered row.
- `driver::pinned_repairs`: the harness pairs built from
  `type9-neg-runtime-slots-content-swap.wf`.
- The walks over the cases: `driver::tests::place_questions`,
  `driver::tests::kernel_corpus`, `driver::tests::relation_formation` and
  `receipt_coverage`.

### Elsewhere

- `lib/std` rows out of the draft's order are restated by `DRAFT_PARTS` in
  `compiler/src/library.rs`, which #480 removes.
- Not judged: `driver::pinned_repairs::each_draft_repair_is_carried_out_by_its_programs`
  and `harness::a_draft_pair_judged_under_the_active_rules_fails` stop in the
  judgment on a type over INV-2's limit; both already judge by the draft.
- The new checker's own tests under `semantic/tests/kernel_*` and
  `semantic/kernel/`, the draft's tests and `redundant_deletion` are out of scope.
