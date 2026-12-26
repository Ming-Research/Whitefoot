#!/usr/bin/env perl
# Run one shard of a test group, for the gate's Linux jobs (decision `slowest-gate-groups-run-in-parts-on-linux`).
#
#   shard-tests.pl unit i/N CARGO
#       The library's tests (`--lib`) by exact name from libtest's list.
#       The Linux parts keep readers of shared setup together and place the
#       tests recorded as slow by their seconds (`partition`).
#   shard-tests.pl corpus walk-i/N CARGO
#       The conformance walk, the one test that checks every manifest case,
#       over every N-th case from the i-th (WHITEFOOT_CONFORMANCE_SHARD), and
#       beside it the verdict ledger's test over every N-th entry from the i-th.
#       Each walk part then runs, in a process of its own with the same
#       variable, the changed-path receipt coverage test over every N-th
#       accepted case from the i-th, and after it the ledger's receipt test
#       over every N-th entry from the i-th.
#   shard-tests.pl corpus receipts CARGO
#       The proof-receipt test alone, over every case in one process.
#   shard-tests.pl corpus rest CARGO
#       Every other test of the CLI and integration targets.
#   shard-tests.pl --self-test
#
# libtest has no shard option, so this uses its list and exact names. Every
# shard checks that libtest reported as many results (passed, failed and
# ignored) as it selected, so a name that matched no test, or one that matched
# more, fails the shard instead of passing it with less coverage. The five
# corpus-wide tests are named in full and must each be listed exactly once:
# a renamed test stops the corpus parts instead of leaving them to run it twice
# or not at all. A filter is always exact: a test whose name only contains one
# of those names is neither skipped nor run by their parts.
#
# Every run also asks libtest for each test's seconds (`--report-time`, which
# stable libtest accepts only with `-Z unstable-options`), so that
# .github/junit.py gives each testcase a time and the engine can judge a test
# by it. libtest allows that option where RUSTC_BOOTSTRAP is set, and the
# variable is given only to the process that runs a test binary, through
# cargo's target runner, never to rustc: the build stays a stable build and
# keeps its cache.
use strict;
use warnings;

my $usage = "usage: shard-tests.pl unit I/N CARGO | corpus walk-I/N CARGO | corpus receipts CARGO | corpus rest CARGO | --self-test\n";
my $walk = 'conformance::adapter::the_corpus_reaches_its_declared_verdict_through_the_ordinary_compiler_path';
my $receipts = 'conformance::adapter::a_shared_proof_receipt_cache_reaches_every_declared_source_verdict';
my $ledger = 'conformance::adapter::ledger::the_ledger_reaches_its_target_under_the_draft_rules';
my $ledger_receipts = 'conformance::adapter::ledger::receipts::shared_proof_receipts_reach_every_target_under_the_draft_rules';
my $path_coverage = 'receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths';

# These tests read kernel_corpus::corpus(), or the active and draft pair
# runs in pinned_repairs::harness. Each initializer is shared per process.
# `--self-test` reads the driver tests' sources and requires every test that
# calls corpus(), directly or through a function of its file, to be named.
my @corpus_readers = qw(
    driver::tests::kernel_corpus::a_wrong_answer_about_places_is_found
    driver::tests::kernel_corpus::apart_certificates_keep_their_verdict
    driver::tests::kernel_corpus::no_obligation_the_old_checker_refutes_is_proved_by_the_new
    driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new
    driver::tests::kernel_corpus::the_access_list_covers_the_old_checkers_footprints
    driver::tests::kernel_corpus::the_derivation_runs_over_every_function_of_the_corpus
    driver::tests::kernel_corpus::the_named_cases_accumulate_as_par4_reads_them
    driver::tests::kernel_corpus::the_permission_judgment_runs_over_every_function_of_the_corpus
    driver::tests::kernel_corpus::the_questions_about_places_are_answered_as_the_active_checker_answers_them
    driver::tests::kernel_corpus::the_sources_answer_every_record_of_the_corpus
    driver::tests::kernel_corpus::the_state_builds_for_every_form_of_the_corpus
    driver::tests::kernel_corpus::the_table_lowering_reads_is_the_same_from_either_checker
    driver::tests::property_table::every_type_property_the_active_checker_decides_the_table_gives_or_the_redesign_changed
    driver::tests::redundancy_corpus::the_redundancy_judgments_repeat_over_the_corpus
    driver::tests::relation_formation::every_relation_the_active_checker_forms_the_new_formation_forms
);
my @repair_readers = qw(
    driver::pinned_repairs::each_draft_repair_is_carried_out_by_its_programs
    driver::pinned_repairs::each_pinned_repair_is_carried_out_by_its_programs
    driver::pinned_repairs::every_rejection_kind_has_a_repair_pair
    driver::pinned_repairs::every_relation_reason_has_a_repair_pair
);

my @corpus_targets = ('--bins', '--test', '*');
my @runner = ('--config', q{target.'cfg(unix)'.runner=['env','RUSTC_BOOTSTRAP=1']});
my @times = ('-Z', 'unstable-options', '--report-time');
my $quiet = 0;

sub main {
    if (@_ == 1 && $_[0] eq '--self-test') {
        self_test();
        return 0;
    }
    $| = 1;
    if (@_ == 3 && $_[0] eq 'unit') {
        my ($index, $count) = parse_shard($_[1]);
        return run_unit($_[2], $index, $count, \&command);
    }
    if (@_ == 3 && $_[0] eq 'corpus') {
        return run_corpus($_[2], [parse_corpus_part($_[1])], \&command);
    }
    die $usage;
}

# `i/N` with 1 <= i <= N.
sub parse_shard {
    my ($shard) = @_;
    $shard =~ m{^([1-9][0-9]*)/([1-9][0-9]*)$} && $1 <= $2
        or die "test shards: a shard is I/N with 1 <= I <= N, got '$shard'\n";
    return ($1, $2);
}

# `walk-i/N`, `receipts` or `rest`: the part and, for the walk, its shard.
sub parse_corpus_part {
    my ($part) = @_;
    return ($part) if $part eq 'receipts' || $part eq 'rest';
    $part =~ m{^walk-(.+)$}
        or die "test shards: a corpus part is walk-I/N, receipts or rest, got '$part'\n";
    return ('walk', parse_shard($1));
}

# Ordinary library tests whose libtest durations, averaged over the last full
# gate runs of the Linux unit group that recorded them, were 2.5 s or more.
# Tests ran concurrently and on several CPU models, so the durations estimate
# relative work within the suite. The runs, the starting load below and
# their calculation are in
# research/investigations/test-economy/corpus-walk-and-unit-part-balance.md.
# A name that is no longer listed is ignored and a new slow test is placed with
# the other tests by the cycle below; either only moves the balance of the
# parts, never which tests run. Refresh the durations from the engine's
# per-test times of full runs when the parts drift apart.
my @heavy = (
    ['driver::tests::decided_conditions::no_condition_the_new_checker_decides_is_contradicted_by_a_run', 58629],
    ['semantic::entailment::state::tests::seeded_closures_match_complete_closures_on_real_programs', 27642],
    ['driver::tests::doc_edit_differential::every_doc_text_gets_the_verdict_a_fresh_build_gives', 24132],
    ['semantic::tests::kernel_derive::probes::a_chain_of_joins_that_move_by_a_joined_part_grows_at_most_five_fold_when_it_doubles', 23506],
    ['driver::tests::doc_edit_differential::a_walk_of_doc_and_code_edits_agrees_with_fresh_builds_and_reuses_over_docs_alone', 22120],
    ['semantic::entailment::state::tests::generated_flows_close_incrementally_like_the_complete_closure', 20274],
    ['driver::tests::kernel_corpus::every_certificate_is_judged_beside_the_old_checker_and_its_target', 17738],
    ['semantic::tests::place_sets::every_decision_on_the_graph_is_that_of_the_listed_places', 13447],
    ['backend::tests::ranges::compute_oracle_rejects_wrong_values_and_missing_worker_observations', 11850],
    ['semantic::tests::kernel_permission::a_certificate_reads_the_branches_each_iteration_takes', 11000],
    ['semantic::kernel::derive::tests::a_bound_over_more_than_4096_atoms_is_computed', 10436],
    ['semantic::kernel::derive::tests::reference::the_decision_is_the_one_the_draft_s_sentences_give', 10252],
    ['backend::tests::ranges::blocked_compute_matches_independent_oracles_at_runtime_dimensions', 9492],
    ['driver::tests::place_oracle::random_places_are_apart_where_every_assignment_of_their_indices_says_so', 8991],
    ['backend::tests::ranges::irregular_compute_matches_independent_sort_and_graph_oracles', 8767],
    ['backend::tests::ranges::stable_scatter_matches_an_independent_oracle_and_hands_out_output_work', 8498],
    ['semantic::tests::kernel_derive::random_joins::stopping_changes_no_outcome_over_random_programs', 7894],
    ['semantic::tests::kernel_state::fact_lists::the_facts_at_every_point_are_those_whole_lists_give', 7871],
    ['semantic::tests::kernel_permission::a_certificate_the_branches_do_not_separate_is_rejected', 7744],
    ['backend::tests::unused_references::a_wide_loop_reads_and_measures_the_captures_it_uses_split_or_not', 7683],
    ['semantic::tests::kernel_derive::probes::a_guarded_chain_with_a_goal_at_each_join_grows_at_most_five_fold_when_it_doubles', 7394],
    ['semantic::tests::kernel_derive::probes::a_chain_of_joins_that_leave_an_input_out_grows_at_most_five_fold_when_it_doubles', 7387],
    ['driver::tests::doc_edit_differential::a_doc_edit_in_each_record_of_a_multi_module_program_reuses_the_module', 6785],
    ['semantic::tests::kernel_derive::held_values::what_joins_say_of_places_that_share_values_holds_in_every_run', 6746],
    ['semantic::tests::kernel_derive::probes::a_guarded_chain_s_work_grows_at_most_five_fold_when_it_doubles', 6237],
    ['backend::tests::parallel::recursive_controls_preserve_scalar_and_destination_results', 6171],
    ['backend::tests::enumeration_records::a_record_that_contradicts_its_family_layout_ends_the_walk', 5945],
    ['semantic::tests::kernel_derive::merged_facts::a_goal_has_the_outcome_it_has_with_an_entry_for_each_path', 5664],
    ['semantic::tests::kernel_derive::probes::a_condition_of_shared_truth_rows_grows_at_most_five_fold_when_it_doubles', 5565],
    ['semantic::tests::range_facts::the_instance_ceiling_counts_both_rounds_without_recounting_duplicates', 5541],
    ['semantic::tests::header_descriptions::a_reference_kept_across_random_loops_ends_where_the_drafts_rule_says', 5454],
    ['semantic::tests::kernel_derive::executed_exits::no_goal_an_execution_falsifies_is_proved_where_nested_loops_are_left', 5450],
    ['semantic::kernel::derive::tests::levels::what_is_tried_grows_with_the_square_of_the_open_cases', 5370],
    ['semantic::tests::kernel_permission::alone::nested_crossing_pairs_judged_by_halves_grow_at_most_five_fold_when_the_nesting_doubles', 5255],
    ['backend::tests::enumeration_records::a_batch_of_only_self_and_parent_entries_asks_the_host_again', 5107],
    ['semantic::tests::kernel_derive::probes::a_chain_of_lengths_joins_chose_grows_at_most_five_fold_when_it_doubles', 5068],
    ['backend::tests::deterministic_target::a_host_that_accepts_nothing_reaches_source_as_write_zero', 5052],
    ['backend::tests::ranges::stencil_matches_an_independent_dimension_and_step_matrix', 4916],
    ['backend::tests::ranges::formal_compute_records_preserve_utf8_and_range_results_on_a_worker', 4845],
    ['semantic::tests::shared_references::a_call_with_two_joined_references_grows_with_their_levels', 4794],
    ['backend::tests::enumeration_records::a_batch_that_fills_the_range_decodes_every_record_it_holds', 4709],
    ['backend::tests::test_clock::a_compiled_program_reads_before_a_deadline_and_times_out_at_it', 4699],
    ['backend::tests::deterministic_target::a_nonregular_result_survives_a_failed_provisional_close', 4636],
    ['backend::tests::deterministic_target::read_no_progress_answers_are_internal_until_one_positioned_read_progresses', 4582],
    ['backend::tests::enumeration_records::the_self_and_parent_entries_are_left_out', 4533],
    ['semantic::tests::kernel_derive::a_join_bounds_no_more_parts_than_the_ceiling', 4413],
    ['backend::tests::completion::linked_enum_results_preserve_narrow_tags_payloads_and_destinations', 4399],
    ['backend::tests::deterministic_target::write_no_progress_answers_are_internal_until_one_write_progresses', 4391],
    ['driver::draft_rules::tests::expansion::corners::drawn_graphs_have_the_verdict_of_a_full_count', 4359],
    ['backend::tests::arrays::general_run_elements_close_recursive_descriptor_layout_and_cleanup', 4349],
    ['backend::tests::deterministic_target::a_forced_short_write_reports_the_absolute_endpoint_after_the_host_prefix', 4343],
    ['backend::tests::arrays::full_array_zero_extents_and_zero_byte_elements_execute_without_payload_access', 4335],
    ['backend::tests::completion::unknown_description_never_enters_the_allocating_glibc_lookup', 4287],
    ['semantic::tests::kernel_derive::probes::a_chain_with_an_invariant_at_each_step_grows_at_most_five_fold_when_it_doubles', 4221],
    ['backend::tests::arrays::general_run_elements_preserve_nested_owners_across_generic_calls', 4196],
    ['backend::tests::arrays::const_runs_are_immutable_globals_and_execute_through_index_and_len', 4189],
    ['backend::tests::arrays::filled_arrays_cross_function_boundaries_and_keep_a_checked_read', 4185],
    ['driver::tests::lowering_corners::corpus_programs_compile_under_the_budget_and_refusal_controls', 4160],
    ['backend::tests::arrays::constant_typed_places_execute_shared_calls_and_nested_projections', 4140],
    ['semantic::kernel::sources::tests::truths::generated_joined_truth_values_are_never_derived_wrongly', 4107],
    ['backend::tests::ranges::formal_compute_fir_preserves_ordered_rounding_and_inputs_on_a_worker', 4101],
    ['semantic::tests::header_descriptions::each_write_of_random_loops_names_the_places_the_drafts_rule_gives', 4079],
    ['backend::tests::arrays::general_run_elements_preserve_array_places_and_standing_extents', 4061],
    ['backend::tests::arrays::a_long_loop_over_a_dynamically_indexed_run_keeps_the_frame_bounded', 3945],
    ['semantic::tests::kernel_derive::probes::sums_a_chain_of_branches_passes_in_turn_grow_the_work_at_most_five_fold_when_they_double', 3907],
    ['backend::tests::enumeration_records::every_native_entry_kind_maps_into_the_closed_portable_set', 3901],
    ['backend::tests::cost_shape::the_output_batch_costs_one_host_write_per_full_batch', 3856],
    ['semantic::tests::float_conversion::only_whole_type_conversion_domains_need_no_operand_evidence', 3717],
    ['driver::tests::doc_edit_differential::an_edit_of_code_is_never_taken_for_a_doc_edit', 3714],
    ['backend::tests::arrays::full_owning_arrays_preserve_insert_order_exchange_and_exact_cleanup', 3652],
    ['driver::tests::redundant_deletion::joins::a_test_beside_two_strands_is_decided_exactly_where_its_deletion_moves_either_join', 3626],
    ['semantic::tests::float_conversion::rounding_conversion_admits_exactly_the_float_destination_pairs', 3626],
    ['backend::tests::arrays::abandoned_full_array_construction_releases_each_initialized_prefix_once', 3624],
    ['semantic::tests::kernel_permission::resting::an_outer_certificate_keeps_its_permission_over_the_inner_loop_it_rests_on', 3624],
    ['backend::tests::deterministic_target::an_affine_output_drop_does_not_call_a_close', 3609],
    ['backend::tests::arrays::full_arrays_preserve_boxed_element_ownership_through_generic_helpers', 3591],
    ['semantic::kernel::sources::tests::truths::generated_truth_values_are_derived_exactly', 3549],
    ['semantic::tests::entailment::real_sources_retain_complete_proof_roots_without_counted_false_positives', 3435],
    ['semantic::tests::kernel_derive::left_out::an_input_left_out_decides_nothing_of_a_read_through_a_reference', 3399],
    ['semantic::tests::kernel_permission::enumerated::two_iterations_through_random_joined_references_get_the_verdict_of_their_listed_places', 3386],
    ['backend::tests::arrays::indexed_set_has_no_bounds_branch_and_updates_the_run', 3337],
    ['backend::tests::deterministic_target::a_mid_stream_read_failure_stops_the_drain_after_the_bytes_it_delivered', 3305],
    ['backend::tests::deterministic_target::an_explicit_close_that_fails_is_attempted_once_and_never_retried', 3283],
    ['driver::tests::a_recorded_verdict_is_reused_exactly_while_its_inputs_are_unchanged', 3228],
    ['semantic::tests::kernel_derive::probes::the_parts_a_join_bounds_leave_an_unrelated_goal_within_the_atoms_ceiling', 3049],
    ['driver::tests::doc_edits::a_reworded_doc_reuses_the_emitted_module', 3001],
    ['backend::tests::large_value_semantics::copies_of_large_values_stay_independent_on_both_sides_of_the_bound', 2989],
    ['semantic::tests::kernel_derive::stopped_joins::every_way_of_choosing_a_part_stops_at_the_ceiling', 2790],
    ['semantic::range_judgment::walk::together::tests::a_certificate_is_judged_again_a_bounded_number_of_times', 2768],
    ['semantic::tests::kernel_derive::probes::a_symmetric_chain_s_work_grows_at_most_five_fold_when_it_doubles', 2738],
    ['semantic::tests::kernel_derive::probes::a_boxed_length_a_program_reads_at_each_step_grows_at_most_five_fold_when_they_double', 2639],
    ['driver::draft_rules::tests::contract_check_corners::a_computed_operand_over_a_nested_definition_has_its_own_type', 2616],
    ['driver::tests::place_questions::each_form_of_question_is_answered_by_the_new_checker', 2565],
    ['semantic::tests::kernel_permission::alone::crossing_pairs_one_inside_another_grow_at_most_five_fold_when_the_nesting_doubles', 2546],
);

# The work of the pinned repair group (its readers' shared initializer and
# what follows it), in the same milliseconds, which part 2 carries before it
# is given any of `@heavy`.
my $repair_start = 162_910;

exit main(@ARGV);

# Keep the readers of one shared initializer together: the corpus readers in
# part 1, which takes no other test, and the pinned repairs in part 2. The
# names in `@heavy` go longest first to whichever of parts 2 to N carries the
# least so far, part 2 starting at `$repair_start`; every other test advances
# a cycle through parts 2 to N by sorted name. Fewer than four parts only
# cycle through all of them by sorted name.
sub partition {
    my ($names, $index, $count) = @_;
    my @names = sort { $a cmp $b } @$names;
    return @names[grep { $_ % $count == $index - 1 } 0 .. $#names] unless $count >= 4;

    my %reader = (map({ $_ => 1 } @corpus_readers), map({ $_ => 2 } @repair_readers));
    my %duration = map { $_->[0] => $_->[1] } @heavy;
    my (%part, @slow);
    my $next = 0;
    for my $name (@names) {
        my $reading = delete $reader{$name};
        if (defined $reading) {
            $part{$name} = $reading;
        } elsif ($name =~ /^driver::pinned_repairs::/) {
            $part{$name} = 2;
        } elsif (exists $duration{$name}) {
            push @slow, $name;
        } else {
            $part{$name} = 2 + $next++ % ($count - 1);
        }
    }
    die "test shards: unit: missing reader '$_'\n" for sort keys %reader;
    my %load = map { $_ => 0 } 2 .. $count;
    $load{2} = $repair_start;
    for my $name (sort { $duration{$b} <=> $duration{$a} || $a cmp $b } @slow) {
        my ($lightest) = sort { $load{$a} <=> $load{$b} || $a <=> $b } 2 .. $count;
        $part{$name} = $lightest;
        $load{$lightest} += $duration{$name};
    }
    return grep { $part{$_} == $index } @names;
}

# The names of libtest's terse list: lines `name: test`; any other line (the
# summary, blank lines) names no test.
sub listed_names {
    my ($listing) = @_;
    return map { /^(.+): (?:test|benchmark)$/ ? ($1) : () } split /\n/, $listing;
}

# The sum of passed, failed and ignored over the summaries libtest printed,
# one for each test binary cargo ran.
sub reported_total {
    my ($text) = @_;
    my ($total, $summaries) = (0, 0);
    while ($text =~ /^test result: (?:ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored;/mg) {
        $total += $1 + $2 + $3;
        $summaries++;
    }
    return ($total, $summaries);
}

# The text a command printed to standard output and standard error, copied to
# ours as it comes when $stream is set, and its status; a signal is 128 plus
# its number. Both streams join in one pipe, so cargo's `Running` line for a
# test binary stays before that binary's results in what the gate's log and
# .github/junit.py read, and the `Running` lines of a listing, which has no
# results, never reach that log: a listing's text is only shown when it fails.
sub command {
    my ($stream, @command) = @_;
    my $pid = open my $output, '-|';
    defined $pid or die "test shards: fork: $!\n";
    if (!$pid) {
        open STDERR, '>&', \*STDOUT;
        exec @command or die "test shards: execute @command: $!\n";
    }
    my $text = '';
    while (my $line = <$output>) {
        $text .= $line;
        print $line if $stream && !$quiet;
    }
    close $output;
    my $status = $?;
    return ($text, ($status & 127) ? 128 + ($status & 127) : $status >> 8);
}

sub cargo_test {
    my ($cargo, @targets) = @_;
    return ($cargo, 'test', '--profile', 'gate', @targets, '--locked', '--offline', @runner);
}

# Run the tests named (exact) or all but those skipped, require libtest to
# report the number expected, and give cargo's status. Only the walk and its
# path-coverage invocation receive the shard variable.
sub run_selected {
    my ($runner, $label, $expected, $walk_shard, @command) = @_;
    my $status;
    my $text;
    {
        local $ENV{WHITEFOOT_CONFORMANCE_SHARD};
        if (defined $walk_shard) {
            $ENV{WHITEFOOT_CONFORMANCE_SHARD} = $walk_shard;
        } else {
            delete $ENV{WHITEFOOT_CONFORMANCE_SHARD};
        }
        ($text, $status) = $runner->(1, @command);
    }
    return $status if $status;
    my ($reported, $summaries) = reported_total($text);
    $summaries > 0 or die "test shards: $label: libtest printed no summary\n";
    $reported == $expected or die "test shards: $label: selected $expected tests, libtest reported $reported "
        . "(passed + failed + ignored)\n";
    print "test shards: $label: $reported tests reported, as selected\n" unless $quiet;
    return 0;
}

# A listing that fails (cargo could not build or list the tests) shows what it
# printed, which the success path keeps back, and gives its status.
sub listing_failed {
    my ($listing, $status) = @_;
    print $listing unless $quiet;
    return $status;
}

sub run_unit {
    my ($cargo, $index, $count, $runner) = @_;
    my @test = cargo_test($cargo, '--lib');
    my ($listing, $status) = $runner->(0, @test, '--', '--list', '--format', 'terse');
    return listing_failed($listing, $status) if $status;
    my @names = listed_names($listing);
    my %seen;
    $seen{$_}++ and die "test shards: unit: the test '$_' is listed twice\n" for @names;
    my @selected = partition(\@names, $index, $count);
    @selected or die "test shards: unit $index/$count selects none of the " . scalar(@names) . " tests\n";
    print "test shards: unit $index/$count selects ", scalar(@selected), " of ", scalar(@names), " tests\n" unless $quiet;
    return run_selected($runner, "unit $index/$count", scalar(@selected), undef,
        @test, '--', @times, '--exact', @selected);
}

sub run_corpus {
    my ($cargo, $selection, $runner) = @_;
    my ($part, $index, $count) = @$selection;
    my @test = cargo_test($cargo, @corpus_targets);
    my ($listing, $status) = $runner->(0, @test, '--', '--list', '--format', 'terse');
    return listing_failed($listing, $status) if $status;
    my @names = listed_names($listing);
    my @assigned = ($walk, $receipts, $ledger, $path_coverage, $ledger_receipts);
    for my $name (@assigned) {
        my $listed = grep { $_ eq $name } @names;
        $listed == 1 or die "test shards: corpus: the test '$name' is listed $listed times, expected once\n";
    }
    if ($part eq 'walk') {
        my $walk_status = run_selected($runner, "corpus walk $index/$count", 2, "$index/$count",
            @test, '--', @times, '--exact', '--nocapture', $walk, $ledger);
        return $walk_status if $walk_status;
        # In a process of its own, after the walk, so that the walk's seconds
        # and the tests' use of every processor stay apart.
        for my $part (['corpus receipt path coverage', $path_coverage], ['ledger receipts', $ledger_receipts]) {
            my ($label, $name) = @$part;
            my $part_status = run_selected($runner, "$label $index/$count", 1, "$index/$count",
                @test, '--', @times, '--exact', '--nocapture', $name);
            return $part_status if $part_status;
        }
        return 0;
    }
    if ($part eq 'receipts') {
        return run_selected($runner, 'corpus receipts', 1, undef,
            @test, '--', @times, '--exact', '--nocapture', $receipts);
    }
    return run_selected($runner, 'corpus rest', scalar(@names) - scalar(@assigned), undef,
        @test, '--', @times, '--exact', map { ('--skip', $_) } @assigned);
}

# The names, as libtest lists them, of the tests under the driver's tests
# directory that call kernel_corpus::corpus(), directly or through functions
# of their own file. A call of a method or of a longer name is none.
sub corpus_callers {
    my ($root) = @_;
    my @files = find_sources($root, '');
    @files or die "test shards: no test sources under $root\n";
    my @callers;
    for my $file (@files) {
        open my $handle, '<', "$root/$file" or die "test shards: read $root/$file: $!\n";
        my @lines = <$handle>;
        close $handle;
        my (%body, %test);
        my $marked = 0;
        for my $at (0 .. $#lines) {
            my $line = $lines[$at];
            $marked = 1 if $line =~ /^\s*#\[test\]/;
            next unless $line =~ /^(\s*)(?:pub(?:\([^)]*\))?\s+)?fn\s+(\w+)/;
            my ($indent, $name) = ($1, $2);
            my $end = $at;
            $end++ while $end < $#lines && $lines[$at] !~ /\}\s*$/ && $lines[$end] !~ /^$indent\}\s*$/;
            # The lines after the signature's name, so that a definition is
            # no call of itself.
            (my $first = $line) =~ s/\bfn\s+\w+//;
            $body{$name} = join '', $first, @lines[$at + 1 .. $end];
            $test{$name} = 1 if $marked;
            $marked = 0;
        }
        my %uses = (corpus => 1);
        my $grew = 1;
        while ($grew) {
            $grew = 0;
            for my $name (keys %body) {
                next if $uses{$name};
                next unless grep { $body{$name} =~ /(?<![.\w])$_\s*\(/ } keys %uses;
                $uses{$name} = $grew = 1;
            }
        }
        (my $module = $file) =~ s/\.rs$//;
        $module =~ s{/}{::}g;
        push @callers, map { "driver::tests::${module}::$_" } grep { $uses{$_} } sort keys %test;
    }
    return @callers;
}

sub find_sources {
    my ($root, $under) = @_;
    opendir my $handle, "$root/$under" or die "test shards: list $root/$under: $!\n";
    my @entries = sort grep { !/^\./ } readdir $handle;
    closedir $handle;
    return map { -d "$root/$under$_" ? find_sources($root, "$under$_/") : /\.rs$/ ? ("$under$_") : () } @entries;
}

# The same orchestration against a stand-in for cargo and libtest, which
# reports what libtest would for the arguments it was given. Only `command`
# starts real children, to check the pipe, the status and the signal.
sub check {
    my ($condition, $name) = @_;
    $condition or die "test shards self-test: $name\n";
}

sub dies_with {
    my ($action, $pattern, $name) = @_;
    my $passed = eval { $action->(); 1 };
    my $message = $@;
    my $matched = $message =~ $pattern ? 1 : 0;
    check(!$passed && $matched, "$name: expected failure matching $pattern, got " . ($passed ? 'success' : $message));
}

sub self_test {
    $quiet = 1;
    my @names = map { "m::t$_" } 0 .. 9;
    my @shards = map { [partition(\@names, $_, 3)] } 1 .. 3;
    check(join(',', @{$shards[0]}) eq 'm::t0,m::t3,m::t6,m::t9', 'shard 1/3 takes positions 0 3 6 9');
    my %all = map { $_ => 1 } map { @$_ } @shards;
    check(keys(%all) == 10 && 10 == map({ @$_ } @shards), 'the shards are disjoint and complete');
    check(join(',', partition([qw(b a B)], 1, 1)) eq 'B,a,b', 'names sort bytewise');

    for my $bad ('0/3', '4/3', '1/0', '1', 'a/b', '1/3/4', '', 'walk-1/3') {
        dies_with(sub { parse_shard($bad) }, qr/a shard is I\/N/, "unit shard '$bad'");
    }
    for my $bad ('walk', 'walk-4/3', 'walk-0/3', 'rest/3', 'receipt', 'walk-') {
        dies_with(sub { parse_corpus_part($bad) }, qr/corpus part is|a shard is/, "corpus part '$bad'");
    }
    check(join(',', parse_corpus_part('walk-2/3')) eq 'walk,2,3', 'a walk part names its shard');

    # Every test that reads the shared corpus is kept with its readers, or
    # the part it lands in builds the corpus a second time.
    (my $here = $0) =~ s{[^/]*$}{};
    my %listed_reader = map { $_ => 1 } @corpus_readers;
    my @callers = corpus_callers("${here}../compiler/src/driver/tests");
    check(@callers > 0, 'the source scan finds tests that call corpus()');
    my @unlisted = grep { !$listed_reader{$_} } @callers;
    check(!@unlisted, "a test calls corpus() and \@corpus_readers does not name it: @unlisted");

    # Stand-in cargo: listings by target, and libtest's own exact or substring
    # selection over the listed names, recorded with the environment variable.
    my (@calls, %listing_of);
    my $runner = sub {
        my ($stream, @command) = @_;
        push @calls, {command => [@command], shard => $ENV{WHITEFOOT_CONFORMANCE_SHARD}, present => (exists $ENV{WHITEFOOT_CONFORMANCE_SHARD} ? 1 : 0)};
        my $key = join(' ', grep { $_ eq '--lib' } @command) || 'corpus';
        my @listed = @{$listing_of{$key}};
        if (grep { $_ eq '--list' } @command) {
            return (join('', map { "$_: test\n" } @listed) . scalar(@listed) . " tests, 0 benchmarks\n", 0);
        }
        my $after = (grep { $command[$_] eq '--' } 0 .. $#command)[0];
        my @arguments = @command[$after + 1 .. $#command];
        my $exact = grep { $_ eq '--exact' } @arguments;
        my (@filters, @skips);
        for my $i (0 .. $#arguments) {
            push @skips, $arguments[$i + 1] if $arguments[$i] eq '--skip';
            # `-Z unstable-options` is libtest's option and its value, no filter.
            next if $arguments[$i] eq '-Z' || ($i && $arguments[$i - 1] eq '-Z');
            push @filters, $arguments[$i] if $arguments[$i] !~ /^--/ && ($i == 0 || $arguments[$i - 1] ne '--skip');
        }
        my $matches = sub {
            my ($name, $filter) = @_;
            return $exact ? $name eq $filter : index($name, $filter) >= 0;
        };
        my @run = grep {
            my $name = $_;
            (!@filters || grep { $matches->($name, $_) } @filters) && !grep { $matches->($name, $_) } @skips;
        } @listed;
        return ("compiling...\n", 0) if $ENV{SELF_TEST_NO_SUMMARY};
        return ("test result: FAILED. " . (@run - 1) . " passed; 1 failed; 0 ignored; 0 measured; 0 filtered out\n", 101)
            if $ENV{SELF_TEST_FAILURE};
        my $short = $ENV{SELF_TEST_REPORT_SHORT} ? 1 : 0;
        return ("test result: ok. " . (@run - $short) . " passed; 0 failed; 0 ignored; 0 measured; 0 filtered out\n", 0);
    };

    # Unit: shard 2/3 of ten tests runs exactly its names, with no variable.
    %listing_of = ('--lib' => [@names]);
    @calls = ();
    check(run_unit('cargo', 2, 3, $runner) == 0, 'unit shard passes');
    my @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
    check(@run_call == 1, 'unit runs one command');
    my $runner_text = join(' ', @runner);
    my $times_text = join(' ', @times);
    check(join(' ', @{$run_call[0]{command}}) eq "cargo test --profile gate --lib --locked --offline $runner_text -- $times_text --exact m::t1 m::t4 m::t7",
        'unit shard 2/3 runs positions 1 4 7 by exact name, asking for each test\'s seconds');
    check($runner_text =~ /RUSTC_BOOTSTRAP=1/ && $times_text eq '-Z unstable-options --report-time',
        'the seconds are asked for with RUSTC_BOOTSTRAP given through cargo\'s test runner');

    check(!$run_call[0]{present}, 'a unit shard carries no walk variable');
    {
        local $ENV{SELF_TEST_REPORT_SHORT} = 1;
        dies_with(sub { run_unit('cargo', 1, 3, $runner) }, qr/selected 4 tests, libtest reported 3/, 'a missing result');
    }
    {
        local $ENV{SELF_TEST_NO_SUMMARY} = 1;
        dies_with(sub { run_unit('cargo', 1, 3, $runner) }, qr/printed no summary/, 'a run with no libtest summary');
    }
    {
        local $ENV{SELF_TEST_FAILURE} = 1;
        check(run_unit('cargo', 1, 3, $runner) == 101, 'a failing test gives cargo\'s own status');
    }
    %listing_of = ('--lib' => ['m::t0']);
    dies_with(sub { run_unit('cargo', 2, 3, $runner) },
        qr/selects none/, 'a shard past the test count');
    %listing_of = ('--lib' => ['m::t0', 'm::t0']);
    dies_with(sub { run_unit('cargo', 1, 1, $runner) }, qr/listed twice/, 'a name listed twice');

    # A shuffled listing with a new repair test and a lookalike of a corpus
    # reader. Missing readers must stop even the parts that do not run them.
    my @repairs = (@repair_readers, 'driver::pinned_repairs::another::test');
    my @ordinary = ("$corpus_readers[0]_extra", @names);
    my @listed = reverse (@repairs, @ordinary, @corpus_readers);
    for my $reader ($corpus_readers[0], $repair_readers[0]) {
        $listing_of{'--lib'} = [@listed, $reader];
        dies_with(sub { run_unit('cargo', 4, 4, $runner) }, qr/\Q$reader\E' is listed twice/, 'duplicate reader');
    }
    $listing_of{'--lib'} = \@listed;
    {
        local $ENV{SELF_TEST_REPORT_SHORT} = 1;
        dies_with(sub { run_unit('cargo', 1, 4, $runner) }, qr/selected \d+ tests, libtest reported/, 'missing reader result');
    }
    {
        local $ENV{SELF_TEST_FAILURE} = 1;
        check(run_unit('cargo', 2, 4, $runner) == 101, 'repair part keeps the failing status');
    }
    my @expected = (
        [@corpus_readers],
        [@repairs, @ordinary[0, 3, 6, 9]],
        [@ordinary[1, 4, 7, 10]],
        [@ordinary[2, 5, 8]],
    );
    my @union;
    for my $part (1 .. 4) {
        @calls = ();
        check(run_unit('cargo', $part, 4, $runner) == 0, "unit $part/4 passes");
        my @command = @{$calls[-1]{command}};
        my ($exact) = grep { $command[$_] eq '--exact' } 0 .. $#command;
        check(@calls == 2 && defined $exact, "unit $part/4 lists once and runs by exact name");
        my @selected = @command[$exact + 1 .. $#command];
        check(join(',', @selected) eq join(',', sort @{$expected[$part - 1]}), "unit $part/4 assignment");
        push @union, @selected;
    }
    check(join(',', sort @union) eq join(',', sort @listed), 'four parts run every name once');
    for my $reader (@corpus_readers, @repair_readers) {
        $listing_of{'--lib'} = [grep { $_ ne $reader } @listed];
        dies_with(sub { run_unit('cargo', 4, 4, $runner) }, qr/missing reader '\Q$reader\E'/, 'renamed reader');
    }

    # Use the recorded heavy names except one, which simulates a stale entry.
    # The ordinary listing also contains a new repair reader by prefix and a
    # name that only looks like a corpus reader.
    my @recorded = sort { $b->[1] <=> $a->[1] || $a->[0] cmp $b->[0] } @heavy;
    check(@recorded > 1, 'recorded seconds are loaded');
    pop @recorded;
    $listing_of{'--lib'} = [reverse (@listed, map { $_->[0] } @recorded)];
    for my $count (4, 5) {
        my %assigned;
        for my $part (1 .. $count) {
            @calls = ();
            check(run_unit('cargo', $part, $count, $runner) == 0, "weighted unit $part/$count passes");
            my @command = @{$calls[-1]{command}};
            my ($exact) = grep { $command[$_] eq '--exact' } 0 .. $#command;
            for my $name (@command[$exact + 1 .. $#command]) {
                check(!exists $assigned{$name}, "weighted unit $count runs '$name' only once");
                $assigned{$name} = $part;
            }
        }
        check(join(',', sort keys %assigned) eq join(',', sort @{$listing_of{'--lib'}}),
            "weighted unit $count runs every listed name");
        check(join(',', sort grep { $assigned{$_} == 1 } keys %assigned) eq join(',', sort @corpus_readers),
            "weighted unit $count keeps only the corpus readers in part 1");
        check(!(grep { $assigned{$_} != 2 } @repairs), "weighted unit $count keeps the repairs together");
        my @load = (0, 0, $repair_start, (0) x ($count - 2));
        for my $record (@recorded) {
            my ($name, $duration) = @$record;
            my $part = $assigned{$name};
            check($part >= 2 && !(grep { $load[$_] < $load[$part] } 2 .. $count),
                "weighted unit $count places '$name' in a lightest part");
            $load[$part] += $duration;
        }
        for my $index (0 .. $#ordinary) {
            my $name = $ordinary[$index];
            check($assigned{$name} == 2 + $index % ($count - 1),
                "weighted unit $count cycles through ordinary names");
        }
    }

    # Corpus-wide tests are assigned by exact name, including when another
    # test name contains the assigned name.
    my $longer = "$walk" . '_with_more';
    my @corpus = ('a::one', 'b::two', $walk, $receipts, $ledger, $longer, "x::$receipts", $path_coverage, "x::$path_coverage", $ledger_receipts);
    %listing_of = (corpus => [@corpus]);
    for my $index (1 .. 3) {
        local $ENV{WHITEFOOT_CONFORMANCE_SHARD} = '1/4';
        @calls = ();
        check(run_corpus('cargo', ['walk', $index, 3], $runner) == 0, "walk $index of 3 passes");
        @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
        check(@run_call == 3, "walk $index of 3 runs path coverage and the ledger's receipts after the walk");
        my $prefix = "cargo test --profile gate --bins --test * --locked --offline $runner_text -- $times_text --exact --nocapture";
        check(join(' ', @{$run_call[0]{command}}) eq "$prefix $walk $ledger",
            "walk $index of 3 runs the walk and ledger by exact full name");
        check(join(' ', @{$run_call[1]{command}}) eq "$prefix $path_coverage",
            "walk $index of 3 runs path coverage alone by exact full name");
        check(join(' ', @{$run_call[2]{command}}) eq "$prefix $ledger_receipts",
            "walk $index of 3 runs the ledger's receipt test alone by exact full name");
        check(!(grep { !$_->{present} || $_->{shard} ne "$index/3" } @run_call),
            "walk $index of 3 gives each invocation the same shard");
    }
    @calls = ();
    check(run_corpus('cargo', ['receipts'], $runner) == 0, 'the receipts part passes');
    @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
    check($run_call[0]{command}[-1] eq $receipts && !$run_call[0]{present},
        'the receipts part runs the receipt test alone, with no variable');
    {
        local $ENV{WHITEFOOT_CONFORMANCE_SHARD} = '3/3';
        @calls = ();
        check(run_corpus('cargo', ['rest'], $runner) == 0, 'the rest part passes');
        @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
        check(!$run_call[0]{present}, 'the rest part clears an ambient walk variable');
        check(join(' ', @{$run_call[0]{command}}[-15 .. -1]) eq "-- $times_text --exact --skip $walk --skip $receipts --skip $ledger --skip $path_coverage --skip $ledger_receipts",
            'the rest part skips the five assigned tests by exact full name');
    }
    {
        local $ENV{SELF_TEST_REPORT_SHORT} = 1;
        dies_with(sub { run_corpus('cargo', ['rest'], $runner) }, qr/selected 5 tests, libtest reported 4/,
            'a corpus part that reports fewer tests');
    }
    for my $missing ($walk, $receipts, $ledger, $path_coverage, $ledger_receipts) {
        %listing_of = (corpus => [grep { $_ ne $missing } @corpus]);
        dies_with(sub { run_corpus('cargo', ['rest'], $runner) }, qr/listed 0 times/, 'a renamed test');
    }
    %listing_of = (corpus => [@corpus, $walk]);
    dies_with(sub { run_corpus('cargo', ['walk', 1, 3], $runner) }, qr/listed 2 times/, 'a test listed twice');
    %listing_of = (corpus => [@corpus, $path_coverage]);
    dies_with(sub { run_corpus('cargo', ['walk', 2, 3], $runner) }, qr/listed 2 times/,
        'the path coverage test is listed twice');

    # The real pipe: output, status and signal.
    my ($text, $status) = command(0, 'perl', '-e', 'print "a\n"; exit 3');
    check($text eq "a\n" && $status == 3, 'command reports output and exit status');
    ($text, $status) = command(1, 'perl', '-e', '$| = 1; print STDERR "first\n"; print "second\n"');
    check($text eq "first\nsecond\n" && $status == 0, 'a streamed command keeps its error output before its output');
    ($text, $status) = command(0, 'perl', '-e', '$| = 1; print STDERR "Running a\n"; print "a: test\n"');
    check($text eq "Running a\na: test\n" && $status == 0
        && join(',', listed_names($text)) eq 'a', 'a listing keeps its standard error out of ours and in its text');
    ($text, $status) = command(0, 'perl', '-e', 'kill 9, $$');
    check($status == 137, 'command reports a signal as 128 plus its number');
    print "test shards: self-test ok\n";
}
