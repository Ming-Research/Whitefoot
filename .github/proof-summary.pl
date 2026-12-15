#!/usr/bin/env perl
# The summary that .github/proof-check.sh prints last when a stage of the Lean
# check failed. The wf-agents engine shows an agent only the end of a failed
# step's output (the last 4000 bytes before GitHub's error line), and the six
# stages print Lake's progress lines and, from the stages after `lake build`,
# the same errors again. This prints, within 3500 bytes, each failed stage and
# each distinct Lean error once, with its file, line and column and the start
# of its message, so that the agent sees which proof failed and where.
#
#   proof-summary.pl LOGDIR   LOGDIR holds `stages`, a line `LABEL EXIT` for
#                             each stage in the order it ran, and LABEL.log,
#                             each stage's output. Prints nothing when every
#                             stage exited 0.
#   proof-summary.pl --self-test
#
# A Lean error is a line `error: FILE.lean:LINE:COL: TEXT` (Lake) or
# `FILE.lean:LINE:COL: error: TEXT` (Lean), and the lines after it up to the
# next message, Lake's progress line or a line of another kind are its text.
# A failed stage with no such error, such as a `lake exe` stage that reports
# its own message, is shown by the end of its output.
#
# A `lean` that the kernel stopped for the stage's memory limit
# (.github/proof-check.sh) has no such line: Lake names the module in the
# failed job's line `✖ [N/M] Building MODULE` and says only `error: Lean exited
# with code 137` after it. That error is shown as `MODULE/PATH.lean: Lean exited
# with code 137`, and the line proof-check.sh adds to the stage's output, `proof-check:
# STAGE reached its memory limit of N MiB: ...`, is shown after the errors.
use strict;
use warnings;
use Encode ();
use File::Temp qw(tempdir);

# The most bytes of the summary, besides the line that counts what is left out.
use constant LIMIT => 3500;
# The most bytes of a stage's output shown where no Lean error was found.
use constant TAIL => 1500;
# The most bytes of one line shown, and the most lines of one message.
use constant LINE => 44;
use constant LINES => 1;

sub bytes { return length Encode::encode('UTF-8', $_[0]); }

sub cut_bytes {
    my ($text, $most) = @_;
    return $text if bytes($text) <= $most;
    $text = substr($text, 0, $most);
    chop $text while bytes($text) > $most - 3;
    return $text . '...';
}

sub log_lines {
    my ($path) = @_;
    open my $file, '<:raw', $path or return ();
    local $/;
    my $raw = <$file> // '';
    close $file;
    my $text = Encode::decode('UTF-8', $raw);
    $text =~ s/\e\[[0-9;]*[A-Za-z]//g;
    $text =~ s/\r\n?/\n/g;
    return split /\n/, $text, -1;
}

# What run-check.pl and Lake print about the work and not about a failure.
sub progress {
    my ($line) = @_;
    return 1 if $line =~ /^== /;
    return 1 if $line =~ /^(?:real|user|sys) [\d.]+$/;
    return 1 if $line =~ /^\s*[\x{2714}\x{2716}\x{26A0}\x{28FF}]/;
    return 1 if $line =~ /^\s*\[\d+\/\d+\]/;
    return 1 if $line =~ /^proof-check: \S+ used at most /;
    return 0;
}

sub errors {
    my (@lines) = @_;
    my (@found, $current, $module);
    my $end = sub {
        push @found, $current if $current && $current->{severity} eq 'error';
        undef $current;
    };
    for my $line (@lines) {
        if ($line =~ /^(?:(error|warning|info): )?(\S+?\.lean):(\d+):(\d+): (?:(error|warning|info): )?(.*)$/) {
            $end->();
            my ($before, $file, $row, $column, $after, $text) = ($1, $2, $3, $4, $5, $6);
            $file =~ s{^(?:\./)+}{};
            $current = { severity => $before // $after // 'error', where => "$file:$row:$column", lines => [$text] };
        } elsif ($line =~ /^\s*\x{2716} \[\d+\/\d+\] Building (\S+)/) {
            # The job that failed: the module of the `error: Lean exited` that follows its trace line.
            $end->();
            $module = $1;
        } elsif (defined $module && $line =~ /^error: Lean exited with code (\d+)$/) {
            my $code = $1;
            $end->();
            (my $path = $module) =~ s{\.}{/}g;
            push @found, { severity => 'error', where => "$path.lean", lines => ["Lean exited with code $code"] };
        } elsif (progress($line)) {
            $end->();
            undef $module;
        } elsif ($line =~ /^(?:error|warning|info|trace|proof-check): / || $line =~ /^Some required /) {
            $end->();
        } elsif ($current && @{ $current->{lines} } < LINES) {
            push @{ $current->{lines} }, $line;
        }
    }
    $end->();
    return @found;
}

sub shown {
    my ($error) = @_;
    my @lines = @{ $error->{lines} };
    pop @lines while @lines > 1 && $lines[-1] =~ /^\s*$/;
    my $first = shift @lines;
    (my $where = $error->{where}) =~ s{^Fixtures/Ownership|\.lean|:\d+$}{}g;
    return join "\n", cut_bytes("$where: $first", LINE), map { cut_bytes("  $_", LINE) } @lines;
}

sub tail_of {
    my (@lines) = @_;
    my @kept = grep { !progress($_) } @lines;
    pop @kept while @kept && $kept[-1] =~ /^\s*$/;
    my (@tail, $size);
    $size = 0;
    for my $line (reverse @kept) {
        my $text = cut_bytes($line, 2 * LINE);
        last if $size + bytes($text) + 1 > TAIL;
        unshift @tail, $text;
        $size += bytes($text) + 1;
    }
    return join "\n", map { "  $_" } @tail;
}

sub summary {
    my ($dir) = @_;
    open my $stages, '<', "$dir/stages" or die "proof-summary: no $dir/stages: $!\n";
    my @failed;
    while (my $line = <$stages>) {
        my ($label, $code) = split ' ', $line;
        push @failed, [ $label, $code ] if defined $code && $code != 0;
    }
    close $stages;
    return '' unless @failed;
    my @blocks = ([ 'head', 'proof check failed in: ' . join(', ', map { "$_->[0] (exit $_->[1])" } @failed) ]);
    my %seen;
    for my $stage (@failed) {
        my ($label) = @$stage;
        my @lines = log_lines("$dir/$label.log");
        my @all = errors(@lines);
        if (@all) {
            my @new = grep { !$seen{"$_->{where}\n$_->{lines}[0]"}++ } @all;
            push @blocks, [ 'stage', "$label:" ];
            push @blocks, [ 'error', shown($_) ] for @new;
            # The line proof-check.sh adds to the stage that reached its memory limit.
            push @blocks, [ 'error', cut_bytes($_, LINE) ] for grep { /^proof-check: \S+ reached its memory limit of / } @lines;
            push @blocks, [ 'note', '  the errors of the stages before' ] unless @new;
        } else {
            push @blocks, [ 'tail', "$label, the end of its output:\n" . tail_of(@lines) ];
        }
    }
    my ($used, $left, @out) = (0, 0);
    for my $block (@blocks) {
        my $need = bytes($block->[1]) + 1;
        if ($block->[0] eq 'head' || $used + $need <= LIMIT) {
            push @out, $block->[1];
            $used += $need;
        } else {
            $left++ unless $block->[0] eq 'stage' || $block->[0] eq 'note';
        }
    }
    push @out, "and $left more not shown" if $left;
    return join("\n", @out) . "\n";
}

sub self_test {
    my $failed = 0;
    # The condition is the last argument, as a scalar: a failed match in list
    # context is an empty list, which would shift the description into its place.
    my $check = sub {
        my ($what, $ok) = @_;
        return if $ok;
        $failed++;
        print STDERR "proof-summary self-test failed: $what\n";
    };
    my $run = sub {
        my ($dir) = @_;
        open my $out, '-|', $^X, $0, $dir or die "run: $!";
        local $/;
        my $text = <$out> // '';
        close $out;
        return Encode::decode('UTF-8', $text);
    };
    my $stages = sub {
        my ($dir, @rows) = @_;
        open my $file, '>', "$dir/stages" or die;
        print {$file} "$_\n" for @rows;
        close $file;
    };
    my $log = sub {
        my ($dir, $label, $text) = @_;
        open my $file, '>:utf8', "$dir/$label.log" or die;
        print {$file} $text;
        close $file;
    };
    my $progress = sub { join '', map { "\x{2714} [$_/400] Built WhitefootProof.Module$_ (0.${_}s)\n" } 1 .. 200 };
    my $run_lines = "== START proof-build (limit 1800s): lake build ==\n== RUNNING proof-build: 30 s, child 7, group 7 ==\n";
    my $first = "error: ././././WhitefootProof/Sealing.lean:12:3: unsolved goals\nx : Nat\n\x{22A2} x + 0 = x\nmore of the goal\nand more\n";
    my $second = "error: ./WhitefootProof/Facts.lean:40:7: type mismatch\n  " . ('long ' x 80) . "\n";

    # Two errors, the same two again from a later stage, progress lines between and more than 4000 bytes of output.
    my $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-coverage 0', 'proof-build 1', 'proof-theorems 1', 'proof-runs 0');
    $log->($dir, 'proof-coverage', "coverage ok\n");
    $log->($dir, 'proof-build', $run_lines . $progress->() . $first . $progress->() . $second
        . "error: build failed\nSome required targets logged failures:\n- WhitefootProof.Sealing\n== END proof-build: 90.00 s, exit 1 ==\n");
    $log->($dir, 'proof-theorems', $run_lines . $progress->() . $first . $second . "error: build failed\n== END proof-theorems: 5.00 s, exit 1 ==\n");
    my $text = $run->($dir);
    my $step_output = join '', map { 'x' x 100 . "\n" } 1 .. 60;
    for my $label (qw(proof-coverage proof-build proof-theorems)) {
        open my $file, '<:raw', "$dir/$label.log" or die;
        local $/;
        $step_output .= <$file>;
    }
    $step_output .= Encode::encode('UTF-8', $text);
    my $tail = substr $step_output, -4000;
    $check->('the sample step output is longer than the engine reads', scalar(length($step_output) > 5000));
    $check->('the summary is within its limit: ' . bytes($text), scalar(bytes($text) <= LIMIT + 60));
    $check->('the whole summary is in the last 4000 bytes', scalar(index($tail, Encode::encode('UTF-8', $text)) >= 0));
    for my $where ('WhitefootProof/Sealing.lean:12:3: unsolved goals', 'WhitefootProof/Facts.lean:40:7: type mismatch') {
        my $count = () = $text =~ /\Q$where\E/g;
        $check->("$where is in the summary once, not $count times", scalar($count == 1));
    }
    $check->('the message lines follow the error', scalar($text =~ /^  \x{22A2} x \+ 0 = x$/m));
    $check->('no progress line is in the summary', scalar($text !~ /Built WhitefootProof/ && $text !~ /^==/m));
    $check->('the failed stages are named, and only them',
        scalar($text =~ /proof-build \(exit 1\), proof-theorems \(exit 1\)/ && $text !~ /proof-runs \(exit/));
    $check->('a long line is cut', scalar(!grep { bytes($_) > LINE } split /\n/, $text));

    # A failed stage with no Lean error is shown by the end of its output.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 0', 'proof-runs 1');
    $log->($dir, 'proof-build', $progress->());
    $log->($dir, 'proof-runs', $run_lines . ("a line of the run\n" x 300) . "the case stuck at its step 7\n\x{2714} [1/2] Built Fixtures (0.1s)\n== END proof-runs: 3.00 s, exit 1 ==\n");
    $text = $run->($dir);
    $check->('the end of an output without errors is shown',
        scalar($text =~ /proof-runs, the end of its output:\n/ && $text =~ /the case stuck at its step 7\n\z/));
    $check->('the end of the output is cut: ' . bytes($text), scalar(bytes($text) <= TAIL + 400));

    # Nothing failed: nothing printed.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 0', 'proof-runs 0');
    $log->($dir, 'proof-build', $progress->() . $first);
    $check->('a check whose stages all passed prints nothing', scalar($run->($dir) eq ''));

    # Lean's own form of a message, and a warning that is no error.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 1');
    $log->($dir, 'proof-build', "warning: WhitefootProof/A.lean:1:1: declaration uses 'sorry'\nWhitefootProof/B.lean:2:5: error: unknown identifier 'foo'\n");
    $text = $run->($dir);
    $check->("an error in Lean's own form is shown and a warning is not",
        scalar($text =~ m{^WhitefootProof/B\.lean:2:5: unknown identifier 'foo'$}m && $text !~ /A\.lean/));

    # A message ends at a progress line and at the line run-check.pl prints after the stage.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 1');
    $log->($dir, 'proof-build', "error: A.lean:1:2: boom\n\x{2714} [1/2] Built X (0.1s)\n== END proof-build: 1.00 s, exit 1 ==\n");
    $text = $run->($dir);
    $check->('a message ends at a progress line', scalar($text =~ /A\.lean:1:2: boom/ && $text !~ /Built/));
    $log->($dir, 'proof-build', "error: A.lean:1:2: boom\n== END proof-build: 1.00 s, exit 1 ==\n");
    $text = $run->($dir);
    $check->('a message ends at the line run-check prints after the stage', scalar($text =~ /A\.lean:1:2: boom/ && $text !~ /== END/));

    # Lake's own output of a failed build, as the fast workflow's check showed it
    # for a false theorem (Lean v4.35.0): the trace line of the failed command
    # before the error, and after it Lake's list of the failed targets, which is
    # no part of the message.
    my $lake_head = "== START proof-build (limit 1800s): lake build ==\n\x{2716} [82/91] Building WhitefootProof.TmpBroken (195ms)\n"
        . "trace: .> LEAN_PATH=/proof/.lake/build/lib/lean lean /proof/WhitefootProof/TmpBroken.lean -o /proof/.lake/build/lib/lean/WhitefootProof/TmpBroken.olean --json\n";
    my $lake_tail = "Some required targets logged failures:\n- WhitefootProof.TmpBroken\nerror: build failed\nreal 0.70\n== END proof-build: 0.70 s, exit 1 ==\n";
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 1');
    $log->($dir, 'proof-build', $lake_head . "error: WhitefootProof/TmpBroken.lean:1:41: Tactic `decide` proved that the proposition\n  1 = 2\nis false\n" . $lake_tail);
    $text = $run->($dir);
    $check->('a multi-line Lake error is shown with its lines',
        scalar($text =~ /^WhitefootProof\/TmpBroken\.lean:1:41: Tactic `decide` proved that the proposition\n    1 = 2\n  is false\n\z/m));
    $check->('Lake\'s trace line is not shown', scalar($text !~ /LEAN_PATH/));
    $log->($dir, 'proof-build', $lake_head . "error: WhitefootProof/TmpBroken.lean:1:41: unknown identifier 'foo'\n" . $lake_tail);
    $text = $run->($dir);
    $check->('a one-line Lake error is shown', scalar($text =~ /^WhitefootProof\/TmpBroken\.lean:1:41: unknown identifier 'foo'$/m));
    $check->('Lake\'s list of the failed targets is no part of the message',
        scalar($text !~ /Some required targets/ && $text !~ /- WhitefootProof\.TmpBroken/ && $text !~ /build failed/));
    $log->($dir, 'proof-build', $lake_head . "error: WhitefootProof/TmpBroken.lean:1:41: unknown identifier 'foo'\n" . "trace: .> a later command\n" . $lake_tail);
    $check->('a trace line ends a message', scalar($run->($dir) !~ /later command/));

    # A `lean` the kernel stopped for its memory limit, as the fast workflow's
    # check showed it (Lean v4.35.0): Lake names no file in its error, only the
    # module of the failed job before it, and proof-check.sh adds the line that
    # says the limit was reached.
    my $stopped_head = "== START proof-build (limit 900s): lake build ==\n\x{2714} [973/975] Built Fixtures.ArrivalOrderTrace (4.1s)\n"
        . "\x{2716} [974/975] Building Fixtures.ArrivalOrderProbe (21s)\n"
        . "trace: .> LEAN_PATH=/proof/.lake/build/lib/lean lean /proof/Fixtures/ArrivalOrderProbe.lean -o /proof/.lake/build/lib/lean/Fixtures/ArrivalOrderProbe.olean --json\n"
        . "error: Lean exited with code 137\n";
    my $stopped_tail = "Some required targets logged failures:\n- Fixtures.ArrivalOrderProbe\nerror: build failed\nreal 21.10\n== END proof-build: 21.10 s, exit 1 ==\n";
    my $reached = "proof-check: proof-build reached its memory limit of 13653 MiB: its processes together needed more, and the kernel stopped the largest of them (1 times)\n";
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-coverage 0', 'proof-build 1', 'proof-theorems 0');
    $log->($dir, 'proof-coverage', "coverage ok\nproof-check: proof-coverage used at most 90 MiB of its memory limit of 13653 MiB\n");
    $log->($dir, 'proof-build', $stopped_head . $stopped_tail . $reached);
    $log->($dir, 'proof-theorems', "theorems ok\nproof-check: proof-theorems used at most 120 MiB of its memory limit of 13653 MiB\n");
    $text = $run->($dir);
    my $stopped = () = $text =~ m{^Fixtures/ArrivalOrderProbe\.lean: Lean exited with code 137$}mg;
    $check->("a stopped lean is shown once by its file, not $stopped times", scalar($stopped == 1));
    $check->('the line that says the limit was reached is shown',
        scalar($text =~ /^proof-check: proof-build reached its memory limit of 13653 MiB: /m));
    $check->('the lines around a stopped lean are not shown',
        scalar($text !~ /LEAN_PATH/ && $text !~ /Some required targets/ && $text !~ /build failed/ && $text !~ /Building Fixtures/));
    $check->('the summary of a stopped lean names the failed stage only', scalar($text =~ /proof check failed in: proof-build \(exit 1\)\n/));

    # An error that Lake prints for a stage with no failed job before it is not turned into a file.
    $log->($dir, 'proof-build', "error: Lean exited with code 1\n" . $stopped_tail);
    $check->('a Lean exit with no failed module before it has no file', scalar($run->($dir) !~ /\.lean: Lean exited/));

    # A failed `lake exe` stage that was stopped keeps its own last message, and the routine line of a stage that fit is no message.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-runs 1');
    $log->($dir, 'proof-runs', $run_lines . "the case stuck at its step 7\nproof-check: proof-runs used at most 200 MiB of its memory limit of 13653 MiB\n");
    $text = $run->($dir);
    $check->('the routine memory line is no part of the end of an output',
        scalar($text =~ /the case stuck at its step 7\n\z/ && $text !~ /used at most/));
    $log->($dir, 'proof-runs', $run_lines . "the case stuck at its step 7\nerror: A.lean:1:2: boom\nmore\n" . "proof-check: proof-runs reached its memory limit of 13653 MiB: its processes together needed more, and the kernel stopped the largest of them (1 times)\n");
    $text = $run->($dir);
    $check->('the limit line is not a line of the message before it',
        scalar($text =~ m{^A\.lean:1:2: boom\n  more\n}m &&$text !~ /^ +proof-check/m));

    # Many errors: the summary keeps its limit and counts what it leaves out.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 1');
    $log->($dir, 'proof-build', join '', map { "error: WhitefootProof/Many.lean:$_:1: failure number $_\nthe goal $_\n" } 1 .. 100);
    $text = $run->($dir);
    my $shown = () = $text =~ /^WhitefootProof\/Many\.lean:\d+:1: /mg;
    my ($more) = $text =~ /^and (\d+) more not shown$/m;
    $check->('a summary of many errors is within its limit: ' . bytes($text), scalar(bytes($text) <= LIMIT + 60));
    $check->("the count of errors left out is exact ($shown shown)",
        scalar($shown > 0 && $shown < 100 && defined $more && $more + $shown == 100));

    # A byte that is no UTF-8 does not stop the summary.
    $dir = tempdir(CLEANUP => 1);
    $stages->($dir, 'proof-build 1');
    open my $raw, '>:raw', "$dir/proof-build.log" or die;
    print {$raw} "error: A.lean:1:2: bad \xff byte\n";
    close $raw;
    $check->('a byte that is no UTF-8 is read', scalar($run->($dir) =~ /A\.lean:1:2: bad /));
    exit 1 if $failed;
    print "proof-summary self-test: ok\n";
}

if (@ARGV == 1 && $ARGV[0] eq '--self-test') {
    self_test();
} elsif (@ARGV == 1) {
    print Encode::encode('UTF-8', summary($ARGV[0]));
} else {
    print STDERR "usage: proof-summary.pl LOGDIR | --self-test\n";
    exit 2;
}
