#!/usr/bin/env perl
# Run one shard of a test group, for the gate's Linux jobs (decision `slowest-gate-groups-run-in-parts-on-linux`).
#
#   shard-tests.pl unit i/N CARGO
#       The library's tests (`--lib`) by exact name from libtest's list.
#       The four Linux parts keep readers of shared setup together.
#   shard-tests.pl corpus walk-i/N CARGO
#       The conformance walk, the one test that checks every manifest case,
#       over every N-th case from the i-th (WHITEFOOT_CONFORMANCE_SHARD), and
#       beside it the verdict ledger's test over every N-th entry from the i-th.
#       Walk 2/3 then runs the complete changed-path receipt coverage test.
#   shard-tests.pl corpus receipts CARGO
#       The proof-receipt test alone, over every case in one process.
#   shard-tests.pl corpus rest CARGO
#       Every other test of the CLI and integration targets.
#   shard-tests.pl --self-test
#
# libtest has no shard option, so this uses its list and exact names. Every
# shard checks that libtest reported as many results (passed, failed and
# ignored) as it selected, so a name that matched no test, or one that matched
# more, fails the shard instead of passing it with less coverage. The four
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
my $path_coverage = 'receipt_coverage::every_accepted_analysis_is_taken_from_its_receipt_under_other_paths';

# These tests read kernel_corpus::corpus(), or the active and draft pair
# runs in pinned_repairs::harness. Each initializer is shared per process.
my @corpus_readers = qw(
    driver::tests::kernel_corpus::apart_certificates_keep_their_verdict
    driver::tests::kernel_corpus::no_obligation_the_old_checker_refutes_is_proved_by_the_new
    driver::tests::kernel_corpus::no_permission_the_old_checker_grants_is_refused_by_the_new
    driver::tests::kernel_corpus::the_derivation_runs_over_every_function_of_the_corpus
    driver::tests::kernel_corpus::the_named_cases_accumulate_as_par4_reads_them
    driver::tests::kernel_corpus::the_permission_judgment_runs_over_every_function_of_the_corpus
    driver::tests::kernel_corpus::the_sources_answer_every_record_of_the_corpus
    driver::tests::kernel_corpus::the_state_builds_for_every_form_of_the_corpus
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
exit main(@ARGV);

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

# Reserve the first of the four parts for the shared corpus walk. Keep
# pinned repairs in the second. Only ordinary names advance the cycle
# through parts 2 to 4.
sub partition {
    my ($names, $index, $count) = @_;
    my @names = sort { $a cmp $b } @$names;
    return @names[grep { $_ % $count == $index - 1 } 0 .. $#names] unless $count == 4;

    my %reader = (map({ $_ => 1 } @corpus_readers), map({ $_ => 2 } @repair_readers));
    my $next = 0;
    my @chosen;
    for my $name (@names) {
        my $part = delete $reader{$name};
        $part //= $name =~ /^driver::pinned_repairs::/ ? 2 : 2 + $next++ % 3;
        push @chosen, $name if $part == $index;
    }
    die "test shards: unit: missing reader '$_'\n" for sort keys %reader;
    return @chosen;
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
# report the number expected, and give cargo's status. The walk's shard
# reaches only the run that names the walk.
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
    open my $trace, '>', $ENV{WF_UNIT_INVENTORY} or die "open inventory: $!";
    print {$trace} "listed $_\n" for sort @names;
    print {$trace} "selected $_\n" for sort @selected;
    close $trace or die "write inventory: $!";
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
    my @assigned = ($walk, $receipts, $ledger, $path_coverage);
    for my $name (@assigned) {
        my $listed = grep { $_ eq $name } @names;
        $listed == 1 or die "test shards: corpus: the test '$name' is listed $listed times, expected once\n";
    }
    if ($part eq 'walk') {
        my $walk_status = run_selected($runner, "corpus walk $index/$count", 2, "$index/$count",
            @test, '--', @times, '--exact', '--nocapture', $walk, $ledger);
        return $walk_status if $walk_status || $index != 2 || $count != 3;
        return run_selected($runner, 'corpus receipt path coverage', 1, undef,
            @test, '--', @times, '--exact', $path_coverage);
    }
    if ($part eq 'receipts') {
        return run_selected($runner, 'corpus receipts', 1, undef,
            @test, '--', @times, '--exact', '--nocapture', $receipts);
    }
    return run_selected($runner, 'corpus rest', scalar(@names) - scalar(@assigned), undef,
        @test, '--', @times, '--exact', map { ('--skip', $_) } @assigned);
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
    dies_with(sub { run_unit('cargo', 11, 11, $runner) },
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

    # Corpus-wide tests are assigned by exact name, including when another
    # test name contains the assigned name.
    my $longer = "$walk" . '_with_more';
    my @corpus = ('a::one', 'b::two', $walk, $receipts, $ledger, $longer, "x::$receipts", $path_coverage, "x::$path_coverage");
    %listing_of = (corpus => [@corpus]);
    @calls = ();
    {
        local $ENV{WHITEFOOT_CONFORMANCE_SHARD} = '3/3';
        check(run_corpus('cargo', ['walk', 2, 3], $runner) == 0, 'the walk part passes');
    }
    @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
    check(join(' ', @{$run_call[0]{command}}) eq "cargo test --profile gate --bins --test * --locked --offline $runner_text -- $times_text --exact --nocapture $walk $ledger",
        'the walk part runs the walk and the ledger test by exact full name');
    check($run_call[0]{shard} eq '2/3', 'the walk part carries its shard');
    check(@run_call == 2, 'walk 2 of 3 also runs the full path coverage test');
    check(join(' ', @{$run_call[1]{command}}) =~ / --exact (?:--nocapture )?\Q$path_coverage\E\z/,
        'the path coverage invocation selects only that test by its exact name');
    check(!$run_call[1]{present}, 'the path coverage invocation has no walk variable');
    for my $index (1, 3) {
        @calls = ();
        check(run_corpus('cargo', ['walk', $index, 3], $runner) == 0, "walk $index of 3 passes");
        @run_call = grep { !grep { $_ eq '--list' } @{$_->{command}} } @calls;
        check(@run_call == 1 && $run_call[0]{shard} eq "$index/3"
            && join(' ', @{$run_call[0]{command}}) =~ / --exact --nocapture \Q$walk $ledger\E\z/,
            "walk $index of 3 runs only its two walks");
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
        check(join(' ', @{$run_call[0]{command}}[-13 .. -1]) eq "-- $times_text --exact --skip $walk --skip $receipts --skip $ledger --skip $path_coverage",
            'the rest part skips the four assigned tests by exact full name');
    }
    {
        local $ENV{SELF_TEST_REPORT_SHORT} = 1;
        dies_with(sub { run_corpus('cargo', ['rest'], $runner) }, qr/selected 5 tests, libtest reported 4/,
            'a corpus part that reports fewer tests');
    }
    for my $missing ($walk, $receipts, $ledger, $path_coverage) {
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
