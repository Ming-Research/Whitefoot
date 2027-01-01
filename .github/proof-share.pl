#!/usr/bin/env perl
# Stands in for `lean` on one machine of a divided Lean build (proof.yml and
# fast.yml), so that Lake builds this machine's modules and takes the others'
# while the build goes on. The plan (`assign` of .github/proof-sources.pl) names one machine for
# each module to rebuild. One machine makes it from the speeds that all of them
# measure, and the action proof-share brings it to each.
#
#   proof-share.pl sample DIR LEAN   Times LEAN over the small modules that
#                       DIR/base names, from `proof/`, four of one at once, and
#                       writes the seconds to DIR/speed. An error of Lean is time
#                       like any other, as every machine compiles the same
#                       source. Writes nothing where there is no such module or
#                       they take over 30 s; the machine then tells no speed.
#   proof-share.pl wait DIR          Waits for DIR/plan until 10 minutes after
#                       DIR was made ready (the time of DIR/machine), and fails
#                       where it does not come: the machine then builds
#                       nothing, since a plan of its own could differ from the
#                       others'.
#   proof-share.pl install DIR LEAN  Puts this script in the place of the program
#                       LEAN, which it keeps beside it as `lean-own`. DIR holds
#                       `plan`, `machine` (this machine's number) and what the
#                       action proof-share puts there.
#   proof-share.pl made DIR          Reads file names, each ended by a zero byte,
#                       relative to `proof/`, and prints those that are not of a
#                       module taken from another machine.
#
# As `lean` it does one of three things:
#
#   - A call that compiles no module is Lean's own.
#   - A module of this machine is compiled by Lean once one of four places is
#     free. Of the modules that wait, the first in the plan goes first. What
#     Lean wrote and said goes to `out/ID` where another machine needs it.
#   - A module of another machine is waited for, and what that machine's Lean
#     wrote and said, and its exit status, are given as if Lean had run here.
#     Where that machine is given up (`gone/MACHINE`, or no sign of the action
#     for 180 s), the module is compiled here.
#
# Lake runs this script only when everything the module imports is there, and
# writes the module's trace itself. The last job checks every trace again over
# the products of all machines.
use strict;
use warnings;
use Fcntl qw(:flock);

use constant { SAMPLE_LIMIT => 30, PLAN_LIMIT => 600 };

my $settings = $0 . '.share';
if (($ARGV[0] // '') eq 'sample') {
    sample(@ARGV[1, 2]);
    exit;
}
if (($ARGV[0] // '') eq 'wait') {
    my $share = $ARGV[1];
    my $limit = $ENV{WHITEFOOT_PLAN_LIMIT} // PLAN_LIMIT;
    my $began = (stat "$share/machine")[9] // die "read $share/machine: $!\n";
    my $asked = time;
    until (-e "$share/plan") {
        if (time - $began > $limit) {
            print read_file("$share/exchange.log") if -e "$share/exchange.log";
            print "::error::No division of the build came within $limit s, so this machine built nothing. Machine 0 makes it for all; the exchange's lines above say what this machine saw.\n";
            exit 1;
        }
        select undef, undef, undef, 0.25;
    }
    printf "The division was here after a wait of %d s, %d s after the exchange was made ready.\n", time - $asked, time - $began;
    exit;
}
if (($ARGV[0] // '') eq 'install') {
    my (undef, $share, $lean) = @ARGV;
    require File::Copy;
    mkdir "$share/$_" for qw(out in gone places waiting);
    rename $lean, "$lean-own" or die "move $lean: $!\n";
    File::Copy::copy($0, $lean) or die "write $lean: $!\n";
    chmod 0755, $lean or die "chmod $lean: $!\n";
    open my $out, '>', "$lean.share" or die "write $lean.share: $!\n";
    print {$out} $share;
    close $out or die "write $lean.share: $!\n";
    exit;
}
if (($ARGV[0] // '') eq 'made') {
    my $share = $ARGV[1];
    my %other;
    for my $one (plan($share)) {
        (my $stem = $one->{path}) =~ s/\.lean\z//;
        $other{$stem} = 1 if -e "$share/in/$one->{id}.taken";
    }
    local $/ = "\0";
    while (defined(my $file = <STDIN>)) {
        chomp $file;
        my ($stem) = $file =~ m{\A\.lake/build/(?:lib/lean|ir)/(.+?)\.(?:olean|ilean|ir|trace|setup\.json|c|bc)(?:\.|\z)};
        print "$file\0" unless defined $stem && $other{$stem};
    }
    exit;
}

open my $in, '<', $settings or die "read $settings: $!\n";
my $share = <$in>;
close $in;
my $own = "$0-own";
my ($source, $olean, $ilean, $c, $setup);
for my $at (0 .. $#ARGV) {
    $source //= $ARGV[$at] if $ARGV[$at] =~ /\.lean\z/;
    my $next = $ARGV[$at + 1];
    $olean = $next if $ARGV[$at] eq '-o';
    $ilean = $next if $ARGV[$at] eq '-i';
    $c = $next if $ARGV[$at] eq '-c';
    $setup = $next if $ARGV[$at] eq '--setup';
}
# Lake starts with as many threads as modules may wait; Lean has its own number.
delete $ENV{LEAN_NUM_THREADS};
exec {$own} $own, @ARGV or die "start $own: $!\n" unless defined $source && defined $olean;

my ($module) = grep { $source =~ m{(?:\A|/)\Q$_->{path}\E\z} && $olean =~ m{(?:\A|/)lib/lean/\Q@{[$_->{path} =~ s/\.lean\z//r]}\E\.olean\z} } plan($share);
my $here = read_file("$share/machine");
if ($module && $module->{machine} != $here) {
    my $from = "$share/in/$module->{id}";
    until (-d $from) {
        last if -e "$share/gone/$module->{machine}";
        # The action touches `alive` at each look at the other machines' products.
        last if time - ((stat "$share/alive")[9] // 0) > 180;
        select undef, undef, undef, 0.25;
    }
    if (-d $from) {
        (my $stem = $olean) =~ s/\.olean\z//;
        opendir my $list, $from or die "read $from: $!\n";
        for my $file (sort readdir $list) {
            my $to = $file eq 'ilean' ? $ilean : $file eq 'c' ? $c : $file =~ /\A(?:olean|ir)/ ? "$stem.$file" : undef;
            next unless defined $to;
            unlink $to;
            rename "$from/$file", $to or die "put $to: $!\n";
        }
        open my $mark, '>', "$from.taken" or die "write $from.taken: $!\n";
        close $mark;
        print STDOUT read_file("$from/stdout");
        print STDERR read_file("$from/stderr");
        exit read_file("$from/status");
    }
    open my $log, '>>', "$share/compiled-here" or die "write $share/compiled-here: $!\n";
    print {$log} "$module->{machine} $module->{path}\n";
    close $log;
}

my $place = take_place($module ? $module->{id} : '99999');
# The time from the setup file to the trace is the module's time in the record
# of the timings, so it leaves out the wait for a place.
utime undef, undef, $setup if defined $setup;
my $work = "$share/places/work-$$";
mkdir $work or die "make $work: $!\n";
my $child = fork // die "fork: $!\n";
if (!$child) {
    open STDOUT, '>', "$work/stdout" or die "write $work/stdout: $!\n";
    open STDERR, '>', "$work/stderr" or die "write $work/stderr: $!\n";
    exec {$own} $own, @ARGV or die "start $own: $!\n";
}
waitpid $child, 0;
# A process stopped by a signal ends as a shell reports it.
my $status = $? & 127 ? 128 + ($? & 127) : $? >> 8;
close $place;
print STDOUT read_file("$work/stdout");
print STDERR read_file("$work/stderr");
if ($module && $module->{machine} == $here && $module->{kind} eq 'shared') {
    (my $stem = $olean) =~ s/\.olean\z//;
    give($_, "$work/" . substr($_, length "$stem.")) for grep { -f } map { "$stem.$_" } qw(olean olean.server olean.private ir ir.sig);
    give($ilean, "$work/ilean") if defined $ilean && -f $ilean;
    give($c, "$work/c") if defined $c && -f $c;
    open my $out, '>', "$work/status" or die "write $work/status: $!\n";
    print {$out} $status;
    close $out or die "write $work/status: $!\n";
    rename $work, "$share/out/$module->{id}" or die "give $module->{path}: $!\n";
} else {
    unlink "$work/stdout", "$work/stderr";
    rmdir $work;
}
exit $status;

sub plan {
    my ($share) = @_;
    open my $in, '<', "$share/plan" or die "read $share/plan: $!\n";
    return map { my ($id, $machine, $kind, $path) = /\A([0-9]+) ([0-9]+) (\S+) (.+)\n\z/ or die "$share/plan has the line $_";
        { id => $id, machine => $machine, kind => $kind, path => $path } } <$in>;
}

# The wall seconds of four compilations at once of each module of the sample.
sub sample {
    my ($share, $lean) = @_;
    require Time::HiRes;
    open my $in, '<', "$share/base" or die "read $share/base: $!\n";
    my @modules = map { /\Asample (.+)\n\z/ ? $1 : () } <$in>;
    if (!@modules) {
        print "There is no module to tell this machine's speed by.\n";
        return;
    }
    my $limit = $ENV{WHITEFOOT_SAMPLE_LIMIT} // SAMPLE_LIMIT;
    my $began = Time::HiRes::time();
    for my $module (@modules) {
        my %running;
        for (1 .. 4) {
            my $child = fork // die "fork: $!\n";
            if (!$child) {
                open STDOUT, '>', '/dev/null';
                open STDERR, '>', '/dev/null';
                exec {$lean} $lean, '-j1', $module or exit 127;
            }
            $running{$child} = 1;
        }
        while (%running) {
            for my $child (keys %running) {
                next unless waitpid($child, 1) == $child;    # 1 is WNOHANG
                delete $running{$child};
                if ($? >> 8 == 127) {
                    kill 'KILL', keys %running;
                    waitpid $_, 0 for keys %running;
                    print "::warning::$lean did not start, so this machine tells no speed.\n";
                    return;
                }
            }
            if (%running && Time::HiRes::time() - $began > $limit) {
                kill 'KILL', keys %running;
                waitpid $_, 0 for keys %running;
                print "::warning::The sample was stopped after $limit s in $module, so this machine tells no speed.\n";
                return;
            }
            Time::HiRes::sleep(0.005) if %running;
        }
    }
    my $seconds = sprintf '%.3f', Time::HiRes::time() - $began;
    open my $out, '>', "$share/speed" or die "write $share/speed: $!\n";
    print {$out} "$seconds\n";
    close $out or die "write $share/speed: $!\n";
    print "This machine compiled the sample, @modules, in $seconds s.\n";
}

sub read_file {
    my ($path) = @_;
    open my $in, '<:raw', $path or die "read $path: $!\n";
    local $/;
    return <$in> // '';
}

# A second name for the file, or a copy where the disk differs.
sub give {
    my ($from, $to) = @_;
    return if link $from, $to;
    require File::Copy;
    File::Copy::copy($from, $to) or die "copy $from: $!\n";
}

# Waits until this module is the first of those that wait and a place is free,
# and returns the place, which is held until it is closed.
sub take_place {
    my ($id) = @_;
    my $mine = "$id-$$";
    my $waiting = "$share/waiting";
    open my $mark, '>', "$waiting/$mine" or die "write $waiting/$mine: $!\n";
    close $mark;
    while (1) {
        opendir my $list, $waiting or die "read $waiting: $!\n";
        my ($first) = sort grep { /\A[0-9]+-[0-9]+\z/ } readdir $list;
        closedir $list;
        if (defined $first && $first eq $mine) {
            for my $number (0 .. 3) {
                open my $place, '>', "$share/places/$number" or die "write $share/places/$number: $!\n";
                if (flock $place, LOCK_EX | LOCK_NB) {
                    unlink "$waiting/$mine";
                    return $place;
                }
            }
        } elsif (defined $first) {
            # One that was stopped while it waited.
            my ($process) = $first =~ /-([0-9]+)\z/;
            unlink "$waiting/$first" unless kill 0, $process;
        }
        select undef, undef, undef, 0.05;
    }
}
