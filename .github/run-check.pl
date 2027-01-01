#!/usr/bin/env perl
# One host lock for a heavy command, with separate groups for parallel stages.
# Perl and POSIX are already used by CI and available on the supported hosts.
use strict;
use warnings;
use Cwd qw(getcwd);
use Errno qw(EEXIST ENOENT);
use Fcntl qw(O_CREAT O_EXCL O_WRONLY);
use File::Basename qw(dirname);
use POSIX qw(WNOHANG setpgid);
use Time::HiRes qw(clock_gettime CLOCK_MONOTONIC sleep);

my $usage = "usage: run-check.pl LABEL COMMAND [ARG ...] | --budget-verdict RECORD [RECORD ...]\n";
@ARGV >= 2 or die $usage;
if ($ARGV[0] eq '--budget-verdict') {
    shift;
    die $usage if grep { $_ eq '' } @ARGV;
    budget_verdict(@ARGV);
}
my $label = shift;
my $stage_group = delete $ENV{WHITEFOOT_CHECK_STAGE_GROUP};
my $lock = $ENV{WHITEFOOT_CHECK_LOCK_DIR} // "/tmp/whitefoot-check-$<.lock";
my $stage_groups = "$lock/stages";
my $owner_pid = $$;
my $owns_lock = 0;
my $child;
sub read_file {
    my ($path) = @_;
    open my $file, '<', $path or return '';
    local $/;
    return <$file> // '';
}
my $recorded = read_file("$lock/pid");
chomp $recorded;
if (($ENV{WHITEFOOT_CHECK_OWNER} // '') eq $recorded
    && $recorded =~ /^\d+$/ && kill(0, $recorded)) {
    # The same top-level command owns nested targets, even across worktrees.
} elsif (mkdir $lock, 0700) {
    $owns_lock = 1;
    $ENV{WHITEFOOT_CHECK_OWNER} = $$;
    open my $pid, '>', "$lock/pid" or die "write lock PID: $!\n";
    print {$pid} "$$\n";
    close $pid;
    open my $command, '>', "$lock/command" or die "write lock command: $!\n";
    print {$command} scalar(gmtime) . " UTC: " . getcwd() . ": $label @ARGV\n";
    close $command;
} else {
    warn "verification is already owned by another command:\n",
        read_file("$lock/pid"), read_file("$lock/command"),
        "lock: $lock; inspect the recorded PID before removing a stale lock\n";
    exit 75;
}
END {
    if (defined $owner_pid && $$ == $owner_pid) {
        if ($stage_group && !$owns_lock && $child) {
            rmdir "$stage_groups/$child";
        }
        if ($owns_lock) {
            rmdir "$stage_groups/$_" for registered_stage_groups();
            rmdir $stage_groups;
            unlink "$lock/pid", "$lock/command", "$lock/stop";
            rmdir $lock;
        }
    }
}
sub registered_stage_groups {
    opendir my $groups, $stage_groups or return ();
    my @groups = grep { /^[1-9][0-9]*$/ } readdir $groups;
    closedir $groups;
    return @groups;
}
# The first stage that reaches its deadline leaves its label for the owner; a
# later one finds the record and leaves it, since the owner stops only once.
sub record_stage_deadline {
    my ($label) = @_;
    if (sysopen my $stop, "$lock/stop", O_CREAT | O_EXCL | O_WRONLY, 0600) {
        print {$stop} "$label\n";
        close $stop or warn "close $lock/stop: $!\n";
    } elsif (!$!{EEXIST}) {
        warn "record the stage's deadline in $lock/stop: $!\n";
    }
}
my $owns_group = $owns_lock || $stage_group;
$ENV{WHITEFOOT_CHECK_LOCK_DIR} = $lock;
# Builds and the test pool keep Cargo's and the test harness's own default,
# every processor available to this process, unless the caller names fewer:
# the lock above already keeps other heavy commands off the host.
my $budget_record = $ENV{WHITEFOOT_TIME_BUDGET_RECORD} // '';
my ($pending_record, $record_failed);
if ($budget_record ne '') {
    # Checked before the stage runs, so a record that cannot be written stops
    # the command here instead of changing a finished stage's status.
    $budget_record =~ m{^/} or die "WHITEFOOT_TIME_BUDGET_RECORD must be an absolute path\n";
    open my $record, '>>', $budget_record or die "open budget record $budget_record: $!\n";
    close $record or die "close budget record $budget_record: $!\n";

    # Reserve a marker before running the command. A later append can fail
    # even if both records were writable here, for example if the disk fills.
    # Each nested or parallel stage holds its own marker until it has recorded
    # everything, so another stage's success cannot clear its failure.
    my $pending_dir = "$budget_record.pending";
    mkdir $pending_dir, 0700 or -d $pending_dir or die "create $pending_dir: $!\n";
    $pending_record = sprintf '%s/stage-%d-%.9f', $pending_dir, $$, clock_gettime(CLOCK_MONOTONIC);
    sysopen my $marker, $pending_record, O_CREAT | O_EXCL | O_WRONLY, 0600 or die "create $pending_record: $!\n";
    close $marker or die "close $pending_record: $!\n";
}
my $budget_file = $ENV{WHITEFOOT_TIME_BUDGET_FILE} // dirname(__FILE__) . '/time-budgets.txt';
my %hosts = (linux => 'linux', darwin => 'macos', MSWin32 => 'windows', msys => 'windows', cygwin => 'windows');
my $host = $hosts{$^O} // $^O;
my $limit = $ENV{WHITEFOOT_CHECK_TIMEOUT} // 1800;
$limit =~ /^\d+$/ && $limit > 0 or die "WHITEFOOT_CHECK_TIMEOUT must be positive seconds\n";
# The rows the table declares scaled: `scale ROW OFFSET REFERENCE` above the
# header, whole seconds. The cells of such a row are the seconds a stage
# allows when its estimate plus OFFSET is REFERENCE seconds, and its budget is
# the cell scaled to the estimate the caller gives in WHITEFOOT_BUDGET_ESTIMATE
# (see scaled_budget).
my %scales;
# With WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET the command is stopped no earlier
# than that many seconds past its budget, so that a slow stage is reported over
# budget before it is stopped. A stage with no budget keeps the limit above.
my $over_budget = delete $ENV{WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET};
if (defined $over_budget) {
    $over_budget =~ /^\d+$/ or die "WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET must be whole seconds\n";
    my ($budget, $problem) = scaled_budget($label, (budget_for($label))[0, 1]);
    if (!defined $problem && defined $budget && $budget ne '-' && $budget + $over_budget > $limit) {
        $limit = $budget + $over_budget;
    }
}
# WHITEFOOT_CHECK_TIMEOUT_CAP, the seconds left before a deadline of the
# caller's, bounds the limit however it was reached, the margin over the budget
# included.
my $cap = delete $ENV{WHITEFOOT_CHECK_TIMEOUT_CAP};
if (defined $cap) {
    $cap =~ /^\d+$/ && $cap > 0 or die "WHITEFOOT_CHECK_TIMEOUT_CAP must be positive seconds\n";
    $limit = $cap if $cap < $limit;
}
# How long a stopped group has between TERM and KILL. The fast workflow gives
# a test stopped for time 10 seconds, as the wf-agents engine's projects do.
my $kill_after = $ENV{WHITEFOOT_CHECK_KILL_AFTER} // 2;
$kill_after =~ /^\d+$/ or die "WHITEFOOT_CHECK_KILL_AFTER must be whole seconds\n";
my $started = clock_gettime(CLOCK_MONOTONIC);
my $next_report = $started + 30;
my ($cancelled, $stopping);
$SIG{INT} = sub { $cancelled //= 130 };
$SIG{TERM} = sub { $cancelled //= 143 };
$SIG{HUP} = sub { $cancelled //= 129 };
$SIG{PIPE} = sub { $cancelled //= 141 };
$| = 1;
print "== START $label (limit ${limit}s): @ARGV ==\n";
$child = fork;
defined $child or die "fork check: $!\n";
if ($child == 0) {
    $SIG{INT} = $SIG{TERM} = $SIG{HUP} = $SIG{PIPE} = 'DEFAULT';
    if ($stage_group && !$owns_lock) {
        # Register before leaving the owner's process group. Cancellation can
        # then reach this command through either the launcher's group or its own.
        mkdir $stage_groups, 0700 or -d $stage_groups or die "create stage registry: $!\n";
        mkdir "$stage_groups/$$", 0700 or die "register stage process group: $!\n";
    }
    if ($owns_group) {
        # The parent makes the same call below, and macOS sometimes refuses
        # this one with EPERM when the two coincide, after the group is set.
        defined setpgid(0, 0) or getpgrp() == $$ or die "create check process group: $!\n";
        $ENV{WHITEFOOT_CHECK_PGID} = $$;
    }
    # No external `time`: Git for Windows, whose perl runs this wrapper on the
    # Windows hosts, has no /usr/bin/time. The CPU times come from this
    # process's own `times` below.
    exec { $ARGV[0] } @ARGV;
    die "execute check: $!\n";
}
my $group = $owns_group ? $child : $ENV{WHITEFOOT_CHECK_PGID};
setpgid($child, $child) if $owns_lock;
defined $group && $group =~ /^\d+$/ or die "missing owned check process group\n";
# A short command can finish well before the next poll. Let its exit
# interrupt sleep. Only waitpid reads the status, and the timer still
# covers missed signals, timeouts and processes left in the group.
$SIG{CHLD} = sub {} if $host eq 'linux' || $host eq 'macos';
my ($status, $completed);
my $left_children;
sub signal_group {
    my ($signal) = @_;
    my $alive = kill $signal, -$group;
    # Signal the launcher first so it cannot keep starting stages during stop.
    if ($owns_lock) {
        $alive += kill $signal, -$_ for registered_stage_groups();
    }
    return $alive;
}
while (1) {
    my $now = clock_gettime(CLOCK_MONOTONIC);
    if (!defined $status) {
        my $waited = waitpid($child, WNOHANG);
        if ($waited == $child) {
            $status = $?;
            $completed = $now;
        }
    }
    my $children_alive = defined $status && $owns_group && !defined $stopping && signal_group(0);
    if ($children_alive
        && $now - $completed >= 0.5 && !defined $cancelled) {
        warn "== $label left child processes after command exit ==\n";
        $left_children = 1;
        $cancelled = ($status & 127) ? 128 + ($status & 127) : ($status >> 8) || 1;
    }
    $cancelled //= 124 if $now - $started >= $limit;
    if (defined $cancelled && !defined $stopping) {
        $stopping = $now;
        # Written before any line or signal that the stop itself may cut off.
        record_stop($label, $cancelled == 124 ? 'deadline exceeded' : 'interrupted')
            if !$left_children && $budget_record ne '';
        if ($owns_lock) {
            # A stage that reached its deadline left its label in the lock. Its
            # own stop line goes through its output pipe, which this stop may
            # cut, so the owner prints the line on its own output.
            chomp(my $stage = read_file("$lock/stop"));
            warn "== STOP $stage: deadline exceeded ==\n" if length $stage;
        }
        warn "== STOP $label: ", ($cancelled == 124 ? 'deadline exceeded' : 'interrupted'), " ==\n";
        # Deadlines and external interrupts stop the entire owned command.
        # A parallel stage's leftover children fail only that stage.
        $SIG{TERM} = 'IGNORE';
        if (!$owns_lock && !$left_children) {
            record_stage_deadline($label) if $cancelled == 124;
            kill 'TERM', $ENV{WHITEFOOT_CHECK_OWNER};
        }
        signal_group('TERM');
    }
    if (defined $stopping && $now - $stopping >= $kill_after) {
        signal_group('KILL');
        waitpid($child, 0) if !defined $status;
        last;
    }
    last if defined $status && !defined $stopping && !$children_alive;
    if ($now >= $next_report) {
        printf "== RUNNING %s: %.0f s, child %d, group %d ==\n", $label, $now - $started, $child, $group;
        $next_report = $now + 30;
    }
    sleep 0.1;
}
my $code = $cancelled // (($status & 127) ? 128 + ($status & 127) : $status >> 8);
my $elapsed = clock_gettime(CLOCK_MONOTONIC) - $started;
if (defined $status && $host ne 'windows') {
    # The format of `time -p`: the command's wall time and the CPU times of
    # everything this process has reaped, which is the command and its
    # descendants that were waited for. A Windows host prints none of the three
    # lines: its perl counts no native descendant's CPU time (a cargo, clang or
    # test image child shows 0; research/investigations/test-economy/
    # time-budgets.md, "Windows I/O host stages"), so the numbers would be
    # wrong, and the END line below already gives the wall time.
    my ($user, $system) = (times)[2, 3];
    printf STDERR "real %.2f\nuser %.2f\nsys %.2f\n", $completed - $started, $user, $system;
}
printf "== END %s: %.2f s, exit %d ==\n", $label, $elapsed, $code;
check_budget($label, $elapsed);
if (defined $pending_record && !$record_failed) {
    unlink $pending_record or warn "cannot clear budget record marker $pending_record: $!\n";
}
exit $code;

# Linux budgets select an exact CPU model's class; unknown models use the
# slowest class. No overrun fails a job: CI lists them, and the wf-agents
# engine judges each stage's seconds against its budget in the check before a
# merge and names the work (.github/junit.py
# `stages` writes both for it). A missing budget or a table problem is a TABLE
# entry, which budget_verdict fails on everywhere. The command's own exit
# status never changes: CI appends typed entries to WHITEFOOT_TIME_BUDGET_RECORD
# and judges them after every stage has run. Every stage that ends also appends
# its seconds and budget to the file `$WHITEFOOT_TIME_BUDGET_RECORD.stages`
# (see record_stage), including stages the wrapper stops. Without a record,
# completed commands print the comparison only.
sub check_budget {
    my ($label, $elapsed) = @_;
    return if defined $cancelled && $budget_record eq '';
    my ($budget, $problem, $note) = budget_for($label);
    ($budget, $problem) = scaled_budget($label, $budget, $problem);
    record_stage($label, $elapsed, !defined $problem && defined $budget && $budget ne '-' ? $budget : '');
    # The stop already supplies the command's failure. Keep its timing for
    # the engine without adding an entry to the job's budget verdict.
    return if defined $cancelled;
    if (defined $note) {
        # The figure named is the one judged below, a scaled row's included.
        $note .= ' (' . (defined $budget && $budget ne '-' ? "$budget s" : 'unavailable') . ')';
        print "== BUDGET NOTE: $note ==\n";
        record_budget('NOTE', $note);
    }
    my ($verdict, $kind) = ('', 'REPORT-ONLY');
    if (defined $problem) {
        $verdict = $problem;
        $kind = 'TABLE';
    } elsif (!defined $budget || $budget eq '-') {
        return if $budget_record eq '';
        $verdict = sprintf "%s has no %s budget in %s", $label, $host, $budget_file;
        $kind = 'TABLE';
    } elsif ($elapsed > $budget) {
        $verdict = sprintf "%s took %.1f s, over its %d s %s budget", $label, $elapsed, $budget, $host;
    } else {
        printf "== BUDGET %s: %.1f s of %d s (%s) ==\n", $label, $elapsed, $budget, $host;
        return;
    }
    warn "== OVER BUDGET: ", lc($kind), ": $verdict ==\n";
    record_budget($kind, $verdict);
}

# One line for every stage that ends, tab-separated: its label, its seconds and
# its budget in seconds (empty when it has none), in the file beside the
# overrun record. A failed append is reported both here and in the job's
# final verdict, leaving the command's status intact.
sub record_stage {
    my ($stage, $seconds, $budget) = @_;
    return if $budget_record eq '';
    my $problem = append_record("$budget_record.stages", sprintf "%s\t%.3f\t%s\n", $stage, $seconds, $budget);
    if (defined $problem) {
        $record_failed = 1;
        warn "== STAGE TIMING COLLECTION FAILED: $problem ==\n";
        record_budget('COLLECTION', "$stage: $problem");
    }
}

# One line for every stage this wrapper stops at a deadline or an interrupt,
# tab-separated: its label and why, in the file beside the overrun record, which
# .github/junit.py reads to say the stage was stopped.
sub record_stop {
    my ($stage, $reason) = @_;
    my $problem = append_record("$budget_record.stopped", "$stage\t$reason\n");
    warn "== COULD NOT RECORD THE STOP: $problem ==\n" if defined $problem;
}

sub record_budget {
    my ($kind, $message) = @_;
    return if $budget_record eq '';
    my $problem = append_record($budget_record, "  $kind: $message\n");
    if (defined $problem) {
        $record_failed = 1;
        warn "== COULD NOT RECORD $kind: $problem ==\n";
    }
}

sub append_record {
    my ($path, $line) = @_;
    open my $record, '>>', $path or return "open $path: $!";
    my $written = print {$record} $line;
    my $problem = $written ? undef : "write $path: $!";
    close $record or $problem //= "close $path: $!";
    return $problem;
}

# Returns a budget (undef for no row), a table problem, and a fallback note.
sub budget_for {
    my ($label) = @_;
    open my $file, '<', $budget_file or return (undef, "cannot read $budget_file: $!");
    my (@columns, %cpu_classes);
    %scales = ();
    while (my $line = <$file>) {
        next if $line =~ /^\s*(#|$)/;
        if (!@columns && $line =~ /^cpu\s+(\S+)\s+(.+?)\s*$/) {
            $cpu_classes{$2} = $1;
            next;
        }
        if (!@columns && $line =~ /^scale(?:\s|$)/) {
            return (undef, "$budget_file: a scale line is `scale ROW OFFSET REFERENCE`, in whole seconds above 0")
                if $line !~ /^scale\s+(\S+)\s+([1-9]\d*)\s+([1-9]\d*)\s*$/;
            $scales{$1} = [$2, $3];
            next;
        }
        my ($name, @values) = split ' ', $line;
        if (!@columns) {
            return (undef, "$budget_file: the table header must name the hosts and CPU classes") if $name ne 'label';
            @columns = @values;
            next;
        }
        next if $name ne $label;
        if ($host ne 'linux') {
            for my $index (0 .. $#columns) {
                next if $columns[$index] ne $host;
                my $value = $values[$index] // '';
                return (undef, "$budget_file: $label needs seconds or - for $host") if $value !~ /^(\d+|-)$/;
                return ($value, undef);
            }
            return (undef, undef);
        }
        my $cpuinfo = read_file($ENV{WHITEFOOT_CPUINFO} // '/proc/cpuinfo');
        my ($model) = $cpuinfo =~ /^model name[ \t]*:[ \t]*(.*?)[ \t]*$/m;
        $model = '<unavailable>' if !defined $model || $model eq '';
        my $class = $cpu_classes{$model};
        my %linux_classes = map { $_ => 1 } values %cpu_classes;
        my $slowest;
        for my $index (0 .. $#columns) {
            next if !$linux_classes{$columns[$index]};
            my $value = $values[$index] // '';
            return (undef, "$budget_file: $label needs seconds or - for $columns[$index]") if $value !~ /^(\d+|-)$/;
            return ($value, undef) if defined $class && $columns[$index] eq $class;
            $slowest = $value if $value ne '-' && (!defined $slowest || $value > $slowest);
        }
        my $note = sprintf 'Linux CPU model "%s" has no class column; %s uses the slowest Linux class budget',
            $model, $label;
        return ($slowest, undef, $note);
    }
    return (undef, undef);
}

# The budget of a stage whose row is scaled: the cell times the estimate plus
# the row's OFFSET, over its REFERENCE, rounded up to a whole second, in integer
# milliseconds so that no float error moves an exact result. A stage with no
# budget (`-`, no row or a problem) keeps what it has. A scaled row needs the
# estimate in seconds, up to three decimals, in WHITEFOOT_BUDGET_ESTIMATE; a
# missing or malformed one is a table problem, and a stage of any other row
# ignores the variable.
sub scaled_budget {
    my ($label, $budget, $problem) = @_;
    return ($budget, $problem) if defined $problem || !defined $budget || $budget eq '-' || !$scales{$label};
    my $estimate = $ENV{WHITEFOOT_BUDGET_ESTIMATE} // '';
    my ($whole, $fraction) = $estimate =~ /^(\d+)(?:\.(\d{1,3}))?$/
        or return (undef, "$label is a scaled row of $budget_file and needs WHITEFOOT_BUDGET_ESTIMATE, its estimate in seconds"
            . ($estimate eq '' ? '' : ", not '$estimate'"));
    my $milliseconds = $whole * 1000 + substr(($fraction // '') . '000', 0, 3);
    my ($offset, $reference) = @{ $scales{$label} };
    my $scaled = $budget * ($offset * 1000 + $milliseconds);
    return (int(($scaled + $reference * 1000 - 1) / ($reference * 1000)), undef);
}

# The final verdict of a job. An overrun of a stage's budget is listed and
# never fails the job, wherever the job runs: the engine judges the budgets in
# the check before a merge and names the work. A budget that is missing or a
# table that cannot be read, a collection failure and an unrecognized entry
# are faults that fail the verdict everywhere.
sub budget_record_lines {
    my ($record) = @_;
    -f $record or die "cannot read budget record $record: expected a regular file\n";
    open my $file, '<', $record or die "open budget record $record: $!\n";
    my $text = '';
    while (1) {
        my $count = read $file, my $chunk, 8192;
        defined $count or die "read budget record $record: $!\n";
        last if !$count;
        $text .= $chunk;
    }
    close $file or die "close budget record $record: $!\n";
    return grep { /\S/ } split /\n/, $text;
}

sub pending_budget_records {
    my ($record) = @_;
    my $path = "$record.pending";
    if (!opendir(my $dir, $path)) {
        return () if $! == ENOENT;
        return "cannot inspect $path: $!";
    } else {
        local $! = 0;
        my @pending = grep { /^stage-/ } readdir $dir;
        return "cannot read $path: $!" if $!;
        closedir $dir or return "cannot close $path: $!";
        return () unless @pending;
        return "$record: incomplete timing records for " . scalar(@pending) . " stage(s)";
    }
}

sub budget_verdict {
    print "time budgets: overruns are listed here and judged by the engine before a merge\n";
    my (@entries, @record_faults);
    for my $record (@_) {
        push @entries, eval { budget_record_lines($record) };
        if ($@) {
            chomp $@;
            push @record_faults, $@;
        }
        push @record_faults, pending_budget_records($record);
    }
    # A verdict over records that name no stage has held nothing to a budget,
    # and saying that every stage was within it would pass a job that timed
    # none.
    if (!@entries && !@record_faults && !grep { -s "$_.stages" } @_) {
        print "== STAGE TIMING COLLECTION FAILED ==\n";
        print "@_: no stage was recorded\n";
        exit 1;
    }
    if (!@entries && !@record_faults) {
        print "time budgets: every recorded stage finished within its budget\n";
        exit 0;
    }
    my $over = join '', map { "$_\n" } @entries;
    my @collection = grep { /^  COLLECTION: / } @entries;
    my @fixed = grep { !/^  (?:REPORT-ONLY|NOTE|COLLECTION): / } @entries;
    if (!@fixed && !@collection && !@record_faults) {
        my $overruns = grep { /^  REPORT-ONLY: / } @entries;
        print(($overruns
            ? "time budgets: overruns are listed and do not fail the job\n"
            : "time budgets: no overruns; notes follow\n"), $over);
        print "Find what grew (the gate lists each job's ten slowest tests).\n",
            "The head of .github/time-budgets.txt says how to fix it and when to change a budget.\n" if $overruns;
        exit 0;
    }
    print "== STAGE TIMING COLLECTION FAILED ==\n" if @collection || @record_faults;
    print "$_\n" for @record_faults;
    print "== TIME BUDGET TABLE FAULT ==\n" if @fixed;
    print $over;
    print "A budget row is missing or the table cannot be read; fix .github/time-budgets.txt.\n" if @fixed;
    exit 1;
}
