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
- `driver::pinned_repairs::each_pinned_repair_is_carried_out_by_its_programs`,
  its pairs `op5-neg-redundant-proved.wf` and `op5-neg-redundant-refuted.wf`:
  the decided condition is what they reject.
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

Conformance cases and their verdicts are not changed here. Each test below
gives the active rules a case that the draft refuses, so it needs the switch's
verdict for that case. The rule after a case is the draft's first rejection of
it; the active rules accept each one.

`backend::tests`:

- `arrays::const_runs_are_immutable_globals_and_execute_through_index_and_len`:
  `const2-pos-array-lookup` (OP-5).
- `arrays::whole_constant_copies_load_from_static_storage`:
  `const2-pos-whole-array-copy-patch`, `const2-pos-whole-struct-copy` (OP-5).
- `indexed_reductions::indexed_field_family_acquisition_failure_releases_earlier_sibling_slabs`:
  `par2-pos-indexed-fields` (OP-5).
- `windows::chunk_summary_instances_preserve_window_abi_and_avoid_allocation`:
  `x-wc-chunk-summary-run` (EFF-1).
- `windows::range_references_cross_helpers_without_transferring_ownership`:
  `x-buffer-borrowed-columns-run` (OP-5).

`lowering`:

- `rewrite::tests::places_through_a_page_are_rewritten`:
  `op4-pos-nested-run-places`, `op4-pos-paged-page-place` (OP-5).
- `rewrite::tests::segment_and_entry_elements_are_rewritten`:
  `eff1-pos-segments-indexed-field-row` (EFF-1),
  `op4-pos-segment-place-measure-and-element` (OP-5).
- `tests::indexed_field_families_share_the_root_length_and_keep_distinct_projections`:
  `par2-pos-indexed-fields` (OP-5).

`semantic::tests`:

- `entailment::origin_transport_retains_definitions_and_signed_parents`:
  `ent4-pos-origin-named-conversion` (OP-5).
- `counted_ranges::continue_cleanup_retains_target_and_reverse_scope_release_order`:
  `continue-pos-cleanup` (OP-5).
- `loop_permission::indexed_marks_and_record_fields_retain_their_family_contracts`:
  `par2-pos-indexed-fields` (OP-5).
- `owned_places::copy_destructuring_preserves_its_source_and_noncopy_requires_move`:
  `prov6-pos-copy-destructuring-source-live` (OP-5).
- `owned_places::copy_destructuring_preserves_nested_copy_struct_and_array_fields`:
  `prov6-pos-copy-destructuring-nested-array` (OP-5).
- `range_references::a_borrow_below_a_direct_page_selector_reuses_the_guarded_length`:
  `op4-pos-nested-run-places` (OP-5).
- `range_references::a_range_reference_forms_and_reslices`:
  `ref4-pos-range-reference-and-reslice` (OP-5).
- `references::a_content_write_at_or_below_the_path_keeps_the_reference_valid`:
  `ref2-pos-content-write-keeps-validity` (OP-5).
- `references::an_index_inside_a_path_is_captured_at_formation`:
  `ref1-pos-index-captured-at-formation` (OP-5).
- `windows::a_destructuring_consume_takes_the_whole_owner`:
  `win3-pos-destructuring-consume` (OP-5).
- `windows::a_measure_read_is_a_place_of_type_u64`:
  `op15-pos-measure-read-is-a-place` (EFF-1).
- `windows::a_window_part_is_row_vocabulary_and_not_a_place`:
  `win2-pos-part-effect-row` (EFF-1).
- `windows::allocation_is_total`: `stor8-pos-allocation-is-total` (OP-5).
- `windows::assignment_releases_an_affine_old_value_and_refuses_a_linear_one`:
  `win3-pos-overwrite-releases-affine` (OP-5).
- `windows::box_content_is_read_written_and_unboxed_through_its_field`:
  `type9-pos-box-content-read-write-unbox` (OP-5).
- `windows::clear_empties_every_shape_and_keeps_its_capacity`:
  `op10-pos-clear-every-shape`, `op10-pos-clear-keeps-window-reference`,
  `op10-pos-clear-retains-byte-buffer` (OP-5).
- `windows::grow_remakes_a_boxed_window`: `op10-pos-boxed-window-grow` (OP-5).
- `windows::swap_admits_runtime_capacity_owners_and_map_targets`:
  `type9-pos-runtime-box-swap` (OP-5).
- `windows::swap_exchanges_two_owned_places`:
  `op11-pos-swap-exchanges-values` (OP-5).
- `windows::the_back_operations_move_the_boundary`:
  `op10-pos-place-back-take-back` (OP-5).
- `windows::the_construction_functions_build_every_shape`:
  `op13-pos-construction-functions`, `op13-pos-slots-from-and-into-array`
  (OP-5).
- `windows::the_shifting_operations_move_runs_and_boundaries`:
  `op10-pos-insert-remove-append-split` (OP-5).

`driver::pinned_repairs`:

- `each_pinned_repair_is_carried_out_by_its_programs` and
  `harness::a_complete_pair_passes_and_names_its_kind`, on the pair
  `type9-neg-runtime-slots-content-swap.wf`: its repaired program is the case
  `type9-pos-runtime-box-swap` (OP-5).

Walks over the cases, which judge by the new checker or compare against it and
so are outside this work's scope; they take the switch's verdicts with the
cases:

- `driver::tests::place_questions::each_form_of_question_is_answered_by_the_new_checker`
- `driver::tests::kernel_corpus::no_obligation_the_old_checker_refutes_is_proved_by_the_new`
- `driver::tests::relation_formation::every_relation_the_active_checker_forms_the_new_formation_forms`
- `receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths`

### Elsewhere

- `lib/std` rows out of the draft's order are restated by `DRAFT_PARTS` in
  `compiler/src/library.rs`, which #480 removes.
- Not judged: `driver::pinned_repairs::each_draft_repair_is_carried_out_by_its_programs`
  and `harness::a_draft_pair_judged_under_the_active_rules_fails` stop in the
  judgment on a type over INV-2's limit; both already judge by the draft.
- The new checker's own tests under `semantic/tests/kernel_*` and
  `semantic/kernel/`, the draft's tests and `redundant_deletion` are out of scope.
