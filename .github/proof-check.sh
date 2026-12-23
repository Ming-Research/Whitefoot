#!/usr/bin/env bash
# The six stages that check the Lean models of the specification, `proof/`,
# in the order proof.yml and the fast workflow's check `proof` both run them,
# so that the list is written once:
#
#   proof-check.sh [LOGDIR]
#
# Run it from the root of a checkout; each stage runs in `proof/` under
# .github/run-check.pl with its own label, which names its row of
# .github/time-budgets.txt. A stage that fails does not stop the ones after
# it, so that one run shows every failure. Each stage's output is printed and
# also kept in LOGDIR/LABEL.log, and LOGDIR/stages lists each stage with its
# exit status in the order it ran. When any stage failed, the script prints
# one last line naming the failed stages and exits 1; the whole output of the
# stages, every Lean error uncut, is what the wf-agents engine keeps of a
# failed step. On Linux it first prints the CPU model's line of
# /proc/cpuinfo (WHITEFOOT_CPUINFO names another file), so that the log names
# the CPU class its times belong to.
#
# Each stage runs under a memory limit where the host can give one: Linux with
# cgroup v2, the memory controller enabled for the root cgroup's children and
# sudo without a password, which GitHub's hosted runners have. The stage runs
# in a cgroup of its own whose memory.max is WHITEFOOT_PROOF_MEMORY_MAX bytes,
# or the machine's memory less 2 GiB, and whose memory.swap.max is 0. A
# stage whose processes together reach the limit has its largest process
# stopped by the kernel, which is the `lean` that grew without bound; Lake
# goes on with the other modules and reports the stopped one, the stage fails,
# and its output ends with a line that says the limit was reached. The check
# then writes, for each such stage, one line to LOGDIR/memory and prints it
# last, after the line naming the failed stages: the modules stopped for memory
# were not checked (or, where Lake stopped no module, that the stage's check did
# not finish), and which stages reported errors that are not from memory, so
# that a check stopped for memory is not read as a proof error, nor a proof
# error hidden behind it. Every stage's output ends with a line of how much of its
# limit its processes used at most. A host that cannot give the limit prints
# `no memory limit:` and its reason, and runs the stages as before. A hosted
# runner with no limit lost the runner, and with it the whole job's result,
# for a build that needed 15 GiB or more (runs 49491059251 and 49491378236, and
# the three 15 to 17.5 GiB trials), which is what the limit replaces by a
# failed stage that names its file; the record is
# research/investigations/test-economy/proof-memory.md, which also has the
# choices below:
#
#   no swap      on a runner whose swap is zram a stage that used swap left the
#                machine no memory before the kernel's global OOM killer ran
#   2 GiB left   with 1 GiB left, 203 MiB of memory were available at the kill
#   the cost     a build that needs between the limit (13.6 to 13.9 GiB on a
#                hosted runner) and 15 GiB fails here, and might have passed
#                with no limit; main's cold build peaks at 11.4 GiB
#   the kill     can come about 70 s after the processes reach the limit
#   shared limit the limit is the stage's, not a file's: two files that peak
#                at once can have the larger one stopped though it fits alone
#   memory.peak  counts page cache as well as the processes' own memory
#
# Every stage stops at the seconds of WHITEFOOT_CHECK_TIMEOUT, as run-check.pl
# reads it. WHITEFOOT_PROOF_BUILD_TIMEOUT, where set, gives the build stage
# alone its own limit in seconds, so that a workflow can give the build more
# time than the other stages. The build stage also runs with
# WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET=300, so that it is stopped no earlier
# than 300 s past its budget: a build that is slow is reported by its budget
# before it is stopped, however large the rebuild.
#
# The build stage's label, and the row of the budget table it is held to,
# follow what the build starts from; how much of the model a restored build
# rebuilds sets its budget and a class, `narrow` or `wide`, that LOGDIR/build-class
# keeps for the fast workflow's decision to save the directory
# (research/investigations/test-economy/proof-build-cache.md, "The build's
# time by how much a change rebuilds", and lean-stage-budgets.md, "Budgets that
# scale with the estimate"):
#
#   nothing restored, module timings kept  proof-build, a scaled row like the
#                                           restored build's: the estimate is
#                                           that of the whole model, from the
#                                           timings a passing build left in
#                                           proof/whitefoot-times; class cold
#   nothing restored, no usable timings     proof-build-unestimated, its own row;
#                                           class cold
#   restore with an estimate of the rebuild proof-build-cached, whose cells are
#                                           the seconds a build may take when its
#                                           estimate plus 30 s is 100 s, so that
#                                           its budget is the cell scaled to
#                                           this build's estimate (run-check.pl,
#                                           WHITEFOOT_BUDGET_ESTIMATE); class
#                                           narrow or wide
#   restore without a source record or      proof-build-unestimated, its own row;
#   without an estimate                     class wide
#
# A workflow sets WHITEFOOT_PROOF_CACHE to `restored` after restoring the Lake
# build directory it keeps between runs. A restored directory may also hold the
# built files of a module whose source has since been deleted, so a restored
# run first prunes the artifacts of deleted modules from
# `proof/.lake/build/lib/lean` and `proof/.lake/build/ir` using Lake's artifact
# names and prints how many it deleted. An import of a deleted module then
# fails as it does in a build from nothing. A directory that the variable does
# not name as restored is left as it is.
#
# How much a restored build rebuilds is counted before it runs, from the
# record `proof/.lake/whitefoot-sources` that the build which made the
# directory left in it: one line `SHA1 PATH` for every module file, written
# after a build stage that passed and deleted after one that failed. The
# modules to rebuild, k of the n module files, are those whose source differs
# from the record or is not in it, with every module that imports one of them,
# directly or not, read from the module headers. The time estimate uses the
# last build's interval between Lake's setup and trace files for each module,
# and the median of the known intervals for modules without one. The estimate
# is the larger of the total divided by available processors and the longest
# import chain. The class is wide when more than a third of the modules, or more
# than a third of the whole model's estimate, rebuild or the estimate passes
# 125 s, and narrow otherwise. Without usable timing data, processor count or an
# acyclic import graph there is no estimate, and the build runs as
# proof-build-unestimated and is wide. Each label has a row of its own in the
# budget table, so that each row is recomputed from the builds that belong to
# it; a build from nothing is rare.
#
# A build from nothing has no stamps to read, so a passing build also writes
# `proof/whitefoot-times`, one line `MILLISECONDS PATH` for every module with an
# interval, which the workflows keep beside the Lake directory (proof.yml saves
# it on main in an entry of its own, small enough to outlast the directory). A
# build that restored it estimates the whole model from it as it estimates a
# rebuild from the stamps, with every module to build, and prints the same
# `estimated rebuild Y s of Y s` line. The timings are those of main's last
# build, so a slowdown main has built is in the estimate; what a build from
# nothing reports against them is a machine, a toolchain or a degree of
# parallelism that got slower (research/investigations/test-economy/
# lean-stage-budgets.md, "Budgets for builds from nothing").
#
# The fast workflow copies this driver from the checked commit or takes main's
# for a commit older than the script. The cache
# helpers come from the checkout, or beside the driver when it came from main.
set -u
set -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs=${1:-$(mktemp -d "${TMPDIR:-/tmp}/proof-check.XXXXXX")}
mkdir -p "$logs"
: > "$logs/stages"
rm -f "$logs/memory"
cpuinfo=${WHITEFOOT_CPUINFO:-/proc/cpuinfo}
[ -r "$cpuinfo" ] && grep -m 1 'model name' "$cpuinfo"

# The memory limit of each stage: memory_limit is its bytes, empty where the
# host cannot give one.
memory_limit=
case ${WHITEFOOT_PROOF_MEMORY_MAX:-1} in
0* | *[!0-9]*)
    echo "proof-check: WHITEFOOT_PROOF_MEMORY_MAX must be a positive whole number of bytes, not '$WHITEFOOT_PROOF_MEMORY_MAX'" >&2
    exit 1
    ;;
esac
memory_reason=
if [ "$(uname -s)" != Linux ]; then
    memory_reason='the host is not Linux'
elif [ "$(stat -fc %T /sys/fs/cgroup 2>/dev/null)" != cgroup2fs ]; then
    memory_reason='the host has no cgroup v2'
elif ! grep -qw memory /sys/fs/cgroup/cgroup.subtree_control 2>/dev/null; then
    memory_reason="the memory controller is not enabled for the root cgroup's children"
elif ! sudo -n true 2>/dev/null; then
    memory_reason='sudo asks for a password'
else
    memory_limit=${WHITEFOOT_PROOF_MEMORY_MAX:-}
    if [ -z "$memory_limit" ]; then
        memory_kb=$(awk '/^MemTotal:/ { print $2 }' /proc/meminfo)
        memory_limit=$(( ${memory_kb:-0} * 1024 - 2 * 1024 * 1024 * 1024 ))
        if [ "$memory_limit" -lt $(( 1024 * 1024 * 1024 )) ]; then
            memory_limit=
            memory_reason='the host has less than 3 GiB of memory'
        fi
    fi
fi
if [ -n "$memory_limit" ]; then
    echo "proof-check: each stage runs under a memory limit of $(( memory_limit / 1048576 )) MiB, with no swap"
else
    echo "proof-check: no memory limit: $memory_reason"
fi

# The modes run from the root of the checkout: `record` writes the source
# hashes and the module timings, and `classify` and `cold` print
# `K C N CLASS ESTIMATE` (the estimate of the rebuild in seconds, `-` where
# there is none) followed by the diagnostic, or `unknown` without a valid source
# record (`classify`, a restored directory) or without kept module timings
# (`cold`, a build from nothing: every module is to build).
read -r -d '' sources_tool <<'PERL' || true
use strict;
use warnings;
use Digest::SHA;
use Encode qw(decode_utf8 encode_utf8);
use File::Find;
use List::Util qw(max);
use Time::HiRes ();
my $mode = shift @ARGV;
my $record = 'proof/.lake/whitefoot-sources';
my $times = 'proof/whitefoot-times';
my %sha;
find({
    wanted => sub {
        return if !-f $_ || !/\.lean$/;
        my $path = substr($File::Find::name, length('proof/'));
        return if $path eq 'lakefile.lean';
        open my $file, '<:raw', $_ or die "read $File::Find::name: $!\n";
        $sha{$path} = Digest::SHA->new(1)->addfile($file)->hexdigest;
    },
    preprocess => sub { grep { $_ ne '.lake' && $_ ne '.' && $_ ne '..' } @_ },
    no_chdir => 0,
}, 'proof');

# The interval of each module between Lake's setup and trace files, in
# milliseconds, of the build that made the directory.
sub stamp_intervals {
    my %interval;
    for my $name (keys %sha) {
        (my $stem = $name) =~ s/\.lean$//;
        my $setup = (Time::HiRes::stat("proof/.lake/build/ir/$stem.setup.json"))[9];
        my $trace = (Time::HiRes::stat("proof/.lake/build/lib/lean/$stem.trace"))[9];
        next unless defined $setup && defined $trace && $trace > $setup;
        $interval{$name} = int(($trace - $setup) * 1000 + 0.5);
    }
    return %interval;
}

# The intervals a passing build wrote to `proof/whitefoot-times`, for the
# modules the tree has.
sub kept_intervals {
    my %interval;
    open my $in, '<', $times or return %interval;
    while (my $line = <$in>) {
        $interval{$2} = $1 if $line =~ /^([1-9][0-9]*) (.+)$/ && exists $sha{$2};
    }
    return %interval;
}

if ($mode eq 'record') {
    -d 'proof/.lake' or mkdir 'proof/.lake' or die "make proof/.lake: $!\n";
    open my $out, '>', $record or die "write $record: $!\n";
    print {$out} "$sha{$_} $_\n" for sort keys %sha;
    close $out or die "write $record: $!\n";
    my %interval = stamp_intervals();
    if (%interval) {
        open my $timings, '>', $times or die "write $times: $!\n";
        print {$timings} "$interval{$_} $_\n" for sort keys %interval;
        close $timings or die "write $times: $!\n";
    } else {
        unlink $times;
    }
    exit 0;
}
$mode eq 'classify' || $mode eq 'cold' or die "unknown mode $mode\n";
# A build from nothing builds every module, so nothing is kept and nothing
# is read from a record of sources; it needs the module timings.
my %kept;
if ($mode eq 'cold') {
    my %known = kept_intervals();
    do { print "unknown\n"; exit 0 } unless %known;
} else {
    open my $in, '<', $record or do { print "unknown\n"; exit 0 };
    while (my $line = <$in>) {
        $line =~ /^([0-9a-f]{40}) (.+)$/ or do { print "unknown\n"; exit 0 };
        $kept{$2} = $1;
    }
}

# Identifier ranges from Lean 4.35.0's Init/Meta/Defs.lean.
# Copyright (c) 2019 Microsoft Corporation. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Meta/Defs.lean#L89-L130
my $letter_like = join '', qw(
    \x{c0}-\x{d6}\x{d8}-\x{f6}\x{f8}-\x{17f}
    \x{391}-\x{39f}\x{3a1}-\x{3a2}\x{3a4}-\x{3a9}
    \x{3b1}-\x{3ba}\x{3bc}-\x{3fb}\x{1f00}-\x{1ffe}
    \x{2100}-\x{214f}\x{1d49c}-\x{1d59f}
);
my $subscript = '\x{2080}-\x{2089}\x{2090}-\x{209c}\x{1d62}-\x{1d6a}\x{2c7c}';
my $id_first = qr/[A-Za-z_$letter_like]/;
my $id_rest = qr/[A-Za-z_0-9'!?$letter_like$subscript]/;
my $name_dot = qr/\.(?=$id_first|\x{ab})/;

sub skip_header_space {
    my ($source) = @_;
    while (1) {
        next if $$source =~ /\G(?:\s+|--[^\n]*)/gc;
        # Lean treats documentation openers as tokens. Ordinary comments
        # can nest, including ones between the tokens of an import.
        last unless $$source =~ m{\G/-(?![-!])}gc;
        my $depth = 1;
        while ($depth && $$source =~ m{/-|-/}gc) {
            $depth += $& eq '/-' ? 1 : -1;
        }
        pos($$source) = length($$source) if $depth;
    }
}

sub header_keyword {
    my ($source, $keyword) = @_;
    # Lake's Lean.parseImports' matches keyword prefixes before reading the
    # module name, so `import all℘` puts an edge to ℘ in Lake's build graph.
    return 0 unless $$source =~ /\G\Q$keyword\E/gc;
    skip_header_space($source);
    return 1;
}

sub header_imports {
    my ($path) = @_;
    open my $file, '<:raw', $path or die "read $path: $!\n";
    local $/;
    my $source = decode_utf8(<$file> // '');
    my @paths;
    skip_header_space(\$source);
    header_keyword(\$source, 'module');
    header_keyword(\$source, 'prelude');
    while (1) {
        header_keyword(\$source, 'public');
        header_keyword(\$source, 'meta');
        last unless header_keyword(\$source, 'import');
        header_keyword(\$source, 'all');
        my @parts;
        while ($source =~ /\G(?:\x{ab}([^\x{bb}]*)\x{bb}|($id_first$id_rest*))/gc) {
            push @parts, $1 // $2;
            last unless $source =~ /\G$name_dot/gc;
        }
        last unless @parts;
        push @paths, encode_utf8(join('/', @parts) . '.lean');
        skip_header_space(\$source);
    }
    return @paths;
}

my (%imports, %importers);
for my $path (keys %sha) {
    for my $imported (header_imports("proof/$path")) {
        next unless exists $sha{$imported};
        $imports{$path}{$imported} = 1;
        $importers{$imported}{$path} = 1;
    }
}
my @changed = grep { !defined $kept{$_} || $kept{$_} ne $sha{$_} } keys %sha;
my %rebuilt = map { $_ => 1 } @changed;
my @queue = keys %rebuilt;
while (defined(my $name = shift @queue)) {
    for my $importer (keys %{ $importers{$name} // {} }) {
        next if $rebuilt{$importer};
        $rebuilt{$importer} = 1;
        push @queue, $importer;
    }
}

sub estimate {
    my %interval = $mode eq 'cold' ? kept_intervals() : stamp_intervals();
    my @known = sort { $a <=> $b } values %interval;
    return 'no positive previous module timings' unless @known;
    my $middle = int(@known / 2);
    my $median = int(($known[$middle] + $known[int($#known / 2)]) / 2);

    my $processors = qx(nproc 2>/dev/null);
    chomp $processors;
    return 'could not determine the available processor count'
        if $? != 0 || $processors !~ /\A[1-9][0-9]*\z/;

    my %pending = map { $_ => scalar keys %{ $imports{$_} // {} } } keys %sha;
    my @ready = grep { !$pending{$_} } keys %sha;
    my (%chain, %rebuild_chain);
    my ($work, $rebuild_work, $longest, $rebuild_longest, $visited) = (0, 0, 0, 0, 0);
    while (defined(my $name = shift @ready)) {
        my $weight = max(1000, $interval{$name} // $median);
        my $rebuild_weight = $rebuilt{$name} ? $weight : 0;
        my @parents = keys %{ $imports{$name} // {} };
        $work += $weight;
        $rebuild_work += $rebuild_weight;
        $chain{$name} = $weight + max(0, @chain{@parents});
        $rebuild_chain{$name} = $rebuild_weight + max(0, @rebuild_chain{@parents});
        $longest = max($longest, $chain{$name});
        $rebuild_longest = max($rebuild_longest, $rebuild_chain{$name});
        ++$visited;
        for my $importer (keys %{ $importers{$name} // {} }) {
            push @ready, $importer if --$pending{$importer} == 0;
        }
    }
    return 'the import graph has a cycle' if $visited != keys %sha;

    # Compare the estimates scaled by the processor count to keep the exact
    # one-third boundary in integer arithmetic.
    my $full_score = max($work, $processors * $longest);
    my $rebuild_score = max($rebuild_work, $processors * $rebuild_longest);
    return (undef, $rebuild_score, $full_score, $processors, scalar @known);
}

my $module_count = keys %sha;
my $rebuild_count = keys %rebuilt;
my $wide_by_count = 3 * $rebuild_count > $module_count;
my ($unavailable, $rebuild_score, $full_score, $processors, $known_count) = estimate();
my $wide_by_time = !defined $unavailable && 3 * $rebuild_score > $full_score;
my $wide_by_limit = !defined $unavailable && $rebuild_score > 125_000 * $processors;
printf "%d %d %d %s %s\n", $rebuild_count, scalar(@changed), $module_count,
    $wide_by_count || $wide_by_time || $wide_by_limit ? 'wide' : 'narrow',
    defined $unavailable ? '-' : sprintf('%.3f', $rebuild_score / ($processors * 1000));
if (defined $unavailable) {
    print "using module count only; $unavailable\n";
} else {
    my $reason = $mode eq 'cold' ? 'every module to build'
        : $wide_by_count ? 'wide by module count'
        : $wide_by_time ? 'wide by estimated time'
        : $wide_by_limit ? 'wide by estimated time over 125 s' : 'narrow by count and estimated time';
    printf "estimated rebuild %.3f s of %.3f s (%d processors, %d of %d previous module timings); %s\n",
        $rebuild_score / ($processors * 1000), $full_score / ($processors * 1000),
        $processors, $known_count, $module_count, $reason;
}
PERL

build_label=proof-build
build_class=cold
build_estimate=
if [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    pruner=$here/proof-cache.pl
    [ -f "$pruner" ] || pruner=$PWD/.github/proof-cache.pl
    removed=$(cd proof && perl "$pruner") || { echo "proof-check: pruning the restored cache failed" >&2; exit 1; }
    echo "proof-check: deleted $removed built files of modules with no source"
    classified=$(perl -e "$sources_tool" classify) || { echo "proof-check: classifying the modules to rebuild failed" >&2; exit 1; }
    if [ "$classified" = unknown ]; then
        build_label=proof-build-unestimated
        build_class=wide
        echo "proof-check: the kept directory has no record of its sources; the build runs as $build_label, held to $build_label"
    else
        read -r rebuilt changed modules rebuild_class rebuild_estimate <<< "${classified%%$'\n'*}"
        if [ "$rebuild_estimate" = - ]; then
            build_label=proof-build-unestimated
            build_class=wide
        else
            build_label=proof-build-cached
            build_class=$rebuild_class
            build_estimate=$rebuild_estimate
        fi
        echo "proof-check: $rebuilt of $modules modules to rebuild ($changed changed since the kept directory was built); the build runs as $build_label, held to $build_label"
        echo "proof-check: ${classified#*$'\n'}"
    fi
else
    cold=$(perl -e "$sources_tool" cold) || { echo "proof-check: estimating the build from nothing failed" >&2; exit 1; }
    cold_estimate=-
    [ "$cold" = unknown ] || read -r _ _ _ _ cold_estimate <<< "${cold%%$'\n'*}"
    if [ "$cold_estimate" = - ]; then
        build_label=proof-build-unestimated
        echo "proof-check: nothing restored and no usable module timings kept; the build runs as $build_label"
        [ "$cold" = unknown ] || echo "proof-check: ${cold#*$'\n'}"
    else
        build_estimate=$cold_estimate
        echo "proof-check: nothing restored; the build runs as proof-build"
        echo "proof-check: ${cold#*$'\n'}"
    fi
fi
echo "$build_class" > "$logs/build-class"
stages=(
    "proof-coverage lake exe coverage"
    "$build_label lake build"
    "proof-theorems lake exe theorems"
    "proof-conformance lake exe conformance"
    "proof-runs lake exe runs"
    "proof-syntax lake exe syntax"
)
failed=0
# The stages the kernel stopped a process of for memory, and those run with
# `--no-build`.
memory_stages=
unbuilt_stages=
# `--no-build` for the stages after a `lake build` that finished with failures.
# Lake keeps no record of a failed module, so each `lake exe` would elaborate it
# again; with the flag a stage that needs it fails at once and one whose targets
# are built runs as before. After a build that was stopped, or never ran, the
# later stages still build what they need.
no_build=
for stage in "${stages[@]}"; do
    read -r -a words <<< "$stage"
    label=${words[0]}
    limit_option=()
    if [ "$label" = "$build_label" ]; then
        limit_option=(env WHITEFOOT_CHECK_TIMEOUT_OVER_BUDGET=300)
        [ -z "${WHITEFOOT_PROOF_BUILD_TIMEOUT:-}" ] \
            || limit_option+=("WHITEFOOT_CHECK_TIMEOUT=$WHITEFOOT_PROOF_BUILD_TIMEOUT")
    fi
    [ -z "$no_build" ] || unbuilt_stages="$unbuilt_stages $label"
    # The build's estimate scales the budget of a scaled row (run-check.pl).
    estimate_option=()
    [ "$label" = "$build_label" ] && [ -n "$build_estimate" ] \
        && estimate_option=(env "WHITEFOOT_BUDGET_ESTIMATE=$build_estimate")
    status=0
    cg=
    enter=()
    if [ -n "$memory_limit" ]; then
        cg=/sys/fs/cgroup/whitefoot-proof-$$-$label
        # The stage's shell moves itself into the cgroup, then becomes the
        # command, so that every process of the stage is in it.
        enter=(bash -c 'echo $$ | sudo -n tee "$0/cgroup.procs" > /dev/null || { echo "proof-check: could not move the stage into its memory limit" >&2; exit 1; }; exec "$@"' "$cg")
        if ! { sudo -n mkdir "$cg" && echo "$memory_limit" | sudo -n tee "$cg/memory.max" > /dev/null \
                && { [ ! -e "$cg/memory.swap.max" ] || echo 0 | sudo -n tee "$cg/memory.swap.max" > /dev/null; }; }; then
            echo "proof-check: could not make the memory limit of $label at $cg; the stage did not run" | tee "$logs/$label.log"
            sudo -n rmdir "$cg" 2> /dev/null
            cg=
            status=1
        fi
    fi
    if [ "$status" -eq 0 ]; then
        (cd proof && ${enter[@]+"${enter[@]}"} ${limit_option[@]+"${limit_option[@]}"} ${estimate_option[@]+"${estimate_option[@]}"} perl ../.github/run-check.pl "$label" "${words[1]}" ${no_build:+"$no_build"} "${words[@]:2}") 2>&1 | tee "$logs/$label.log" || status=$?
        # Lake exits 1 when it has tried every target and some failed. The status
        # run-check.pl prints for it says Lake ran: a stage that could not enter
        # its memory limit also ends with 1.
        if [ "$label" = "$build_label" ] && grep -q "^== END $label: .*, exit 1 ==\$" "$logs/$label.log"; then
            no_build=--no-build
        fi
    fi
    if [ -n "$cg" ]; then
        limit_mib=$(( memory_limit / 1048576 ))
        peak_mib=unknown
        peak=$(cat "$cg/memory.peak" 2> /dev/null) && peak_mib=$(( peak / 1048576 ))
        kills=$(awk '$1 == "oom_kill" { print $2 }' "$cg/memory.events" 2> /dev/null)
        if [ "${kills:-0}" -gt 0 ]; then
            echo "proof-check: $label reached its memory limit of $limit_mib MiB: its processes together needed more, and the kernel stopped the largest of them ($kills times)" | tee -a "$logs/$label.log"
            [ "$status" -ne 0 ] || status=1
            memory_stages="$memory_stages $label"
        else
            echo "proof-check: $label used at most $peak_mib MiB of its memory limit of $limit_mib MiB" | tee -a "$logs/$label.log"
        fi
        if ! sudo -n rmdir "$cg"; then
            echo "proof-check: could not remove the memory limit of $label at $cg" >&2
            failed=1
        fi
    fi
    echo "$label $status" >> "$logs/stages"
    [ "$status" -eq 0 ] || failed=1
    if [ "$label" = "$build_label" ]; then
        # What the directory was built from, and how long each module took,
        # for the next restore of it and for a build from nothing.
        if [ "$status" -eq 0 ]; then
            perl -e "$sources_tool" record || { echo "proof-check: writing the record of the sources failed" >&2; failed=1; }
        else
            rm -f proof/.lake/whitefoot-sources proof/whitefoot-times
        fi
    fi
done
if [ "$failed" -ne 0 ]; then
    failed_stages=$(awk '$2 != 0 { printf "%s%s (exit %s)", sep, $1, $2; sep = ", " }' "$logs/stages")
    [ -z "$failed_stages" ] || echo "proof check failed in: $failed_stages"
    if [ -n "$memory_stages" ]; then
        # The stages with an error that is not from memory: a stopped stage
        # whose log has an `error:` line of Lake's other than a stopped
        # module's and the summary of the failed build, and any other failed
        # stage that could build what it needed.
        others=
        unbuilt_failed=
        while read -r label status; do
            if [[ " $memory_stages " == *" $label "* ]]; then
                grep '^error: ' "$logs/$label.log" | grep -Evq '^error: (Lean exited with code 137|build failed)$' \
                    || continue
            elif [ "$status" -eq 0 ]; then
                continue
            elif [[ " $unbuilt_stages " == *" $label "* ]]; then
                unbuilt_failed=1
                continue
            fi
            others="$others${others:+, }$label"
        done < "$logs/stages"
    fi
    for label in $memory_stages; do
        line="proof-check: lack of memory: $label reached its memory limit of $(( memory_limit / 1048576 )) MiB"
        if grep -q '^error: Lean exited with code 137$' "$logs/$label.log"; then
            line="$line; the modules Lake reports with exit code 137, and what imports them, were not checked, which says nothing about their proofs"
        else
            line="$line; its check did not finish, so its result is unknown"
        fi
        if [ -n "$others" ]; then
            line="$line; errors that are not from memory were reported in $others: read them"
        elif [ -z "$unbuilt_failed" ]; then
            line="$line; no other error was reported"
        fi
        # After a build that finished with failures the later stages build
        # nothing, so one may fail only for a module the build did not finish.
        [ -z "$unbuilt_failed" ] \
            || line="$line; the later stages build nothing (--no-build), so their failures may only be the modules the build did not finish"
        echo "$line" | tee -a "$logs/memory"
    done
    exit 1
fi
