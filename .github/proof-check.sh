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
# and its output ends with a line that says the limit was reached. Every stage's output ends with a line of how much of its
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
# The build stage's label, and the row of the budget table it is held to,
# follow what the build starts from and how much of the model it rebuilds
# (research/investigations/test-economy/proof-build-cache.md, "The build's
# time by how much a change rebuilds"):
#
#   nothing restored                          proof-build, its own row
#   restored, at most a third by both          proof-build-cached, its own row
#   module count and estimated rebuild time
#   restored, over a third by either measure   proof-build-cached-wide, held to
#   or no record of the restored sources       the row of proof-build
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
# import chain. Without usable timing data, processor count or an acyclic
# import graph, classification uses the module count. A wide build is held
# to the cold row and keeps its own label so that the cold row is recomputed
# from builds from nothing only.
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

# Both modes run from the root of the checkout: `record` writes the source
# hashes and `classify` prints `K C N CLASS` followed by the budget diagnostic,
# or `unknown` without a valid source record.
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
if ($mode eq 'record') {
    -d 'proof/.lake' or mkdir 'proof/.lake' or die "make proof/.lake: $!\n";
    open my $out, '>', $record or die "write $record: $!\n";
    print {$out} "$sha{$_} $_\n" for sort keys %sha;
    close $out or die "write $record: $!\n";
    exit 0;
}
$mode eq 'classify' or die "unknown mode $mode\n";
open my $in, '<', $record or do { print "unknown\n"; exit 0 };
my %kept;
while (my $line = <$in>) {
    $line =~ /^([0-9a-f]{40}) (.+)$/ or do { print "unknown\n"; exit 0 };
    $kept{$2} = $1;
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
    my %interval;
    for my $name (keys %sha) {
        (my $stem = $name) =~ s/\.lean$//;
        my $setup = (Time::HiRes::stat("proof/.lake/build/ir/$stem.setup.json"))[9];
        my $trace = (Time::HiRes::stat("proof/.lake/build/lib/lean/$stem.trace"))[9];
        next unless defined $setup && defined $trace && $trace > $setup;
        $interval{$name} = int(($trace - $setup) * 1000 + 0.5);
    }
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
printf "%d %d %d %s\n", $rebuild_count, scalar(@changed), $module_count,
    $wide_by_count || $wide_by_time ? 'wide' : 'narrow';
if (defined $unavailable) {
    print "using module count only; $unavailable\n";
} else {
    my $reason = $wide_by_count ? 'wide by module count'
        : $wide_by_time ? 'wide by estimated time' : 'narrow by count and estimated time';
    printf "estimated rebuild %.3f s of %.3f s (%d processors, %d of %d previous module timings); %s\n",
        $rebuild_score / ($processors * 1000), $full_score / ($processors * 1000),
        $processors, $known_count, $module_count, $reason;
}
PERL

build_label=proof-build
build_row=
if [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    pruner=$here/proof-cache.pl
    [ -f "$pruner" ] || pruner=$PWD/.github/proof-cache.pl
    removed=$(cd proof && perl "$pruner") || { echo "proof-check: pruning the restored cache failed" >&2; exit 1; }
    echo "proof-check: deleted $removed built files of modules with no source"
    classified=$(perl -e "$sources_tool" classify) || { echo "proof-check: classifying the modules to rebuild failed" >&2; exit 1; }
    if [ "$classified" = unknown ]; then
        build_label=proof-build-cached-wide
        build_row=proof-build
        echo "proof-check: the kept directory has no record of its sources; the build runs as $build_label, held to $build_row"
    else
        read -r rebuilt changed modules rebuild_class <<< "${classified%%$'\n'*}"
        build_label=proof-build-cached
        # A wide build keeps its own label and the row of a build from nothing.
        if [ "$rebuild_class" = wide ]; then
            build_label=proof-build-cached-wide
            build_row=proof-build
        fi
        echo "proof-check: $rebuilt of $modules modules to rebuild ($changed changed since the kept directory was built); the build runs as $build_label, held to ${build_row:-$build_label}"
        echo "proof-check: ${classified#*$'\n'}"
    fi
else
    echo "proof-check: nothing restored; the build runs as proof-build"
fi
stages=(
    "proof-coverage lake exe coverage"
    "$build_label lake build"
    "proof-theorems lake exe theorems"
    "proof-conformance lake exe conformance"
    "proof-runs lake exe runs"
    "proof-syntax lake exe syntax"
)
failed=0
for stage in "${stages[@]}"; do
    read -r -a words <<< "$stage"
    label=${words[0]}
    row_option=()
    [ "$label" = "$build_label" ] && [ -n "$build_row" ] && row_option=(--row "$build_row")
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
        (cd proof && ${enter[@]+"${enter[@]}"} perl ../.github/run-check.pl ${row_option[@]+"${row_option[@]}"} "$label" "${words[@]:1}") 2>&1 | tee "$logs/$label.log" || status=$?
    fi
    if [ -n "$cg" ]; then
        limit_mib=$(( memory_limit / 1048576 ))
        peak_mib=unknown
        peak=$(cat "$cg/memory.peak" 2> /dev/null) && peak_mib=$(( peak / 1048576 ))
        kills=$(awk '$1 == "oom_kill" { print $2 }' "$cg/memory.events" 2> /dev/null)
        if [ "${kills:-0}" -gt 0 ]; then
            echo "proof-check: $label reached its memory limit of $limit_mib MiB: its processes together needed more, and the kernel stopped the largest of them ($kills times)" | tee -a "$logs/$label.log"
            [ "$status" -ne 0 ] || status=1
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
        # What the directory was built from, for the next restore of it.
        if [ "$status" -eq 0 ]; then
            perl -e "$sources_tool" record || { echo "proof-check: writing the record of the sources failed" >&2; failed=1; }
        else
            rm -f proof/.lake/whitefoot-sources
        fi
    fi
done
if [ "$failed" -ne 0 ]; then
    failed_stages=$(awk '$2 != 0 { printf "%s%s (exit %s)", sep, $1, $2; sep = ", " }' "$logs/stages")
    [ -z "$failed_stages" ] || echo "proof check failed in: $failed_stages"
    # Temporary for W1236, reverted below: each distinct Lean error of the
    # stages in one part of the fixtures, last, where the engine shows it.
    perl -e '
use strict; use warnings;
my ($dir, $part) = @ARGV;
my $cap = 600;
open my $st, "<", "$dir/stages" or die "no stages\n";
my @labels = map { (split " ")[0] } grep { /\S/ } <$st>;
close $st;
my (%seen, @all);
for my $label (@labels) {
    open my $f, "<:encoding(UTF-8)", "$dir/$label.log" or next;
    my $cur;
    while (my $l = <$f>) {
        $l =~ s/\e\[[0-9;]*[A-Za-z]//g;
        $l =~ s/[\r\n]+$//;
        if ($l =~ m{^error: (?:\./)*(\S+?\.lean):(\d+):(\d+): (.*)$} || $l =~ m{^(?:\./)*(\S+?\.lean):(\d+):(\d+): error: (.*)$}) {
            my $key = "$1:$2:$3";
            $cur = $seen{$key}++ ? undef : { file => $1, row => $2, where => $key, text => [$4] };
            push @all, $cur if $cur;
        } elsif ($cur && $l !~ /^(?:error|warning|info|trace|proof-check): / && $l !~ /^== /
                 && $l !~ /^\s*[\x{2714}\x{2716}\x{26A0}]/ && @{ $cur->{text} } < 5) {
            push @{ $cur->{text} }, $l;
        } else {
            undef $cur;
        }
    }
    close $f;
}
my $inpart = sub {
    my ($e) = @_;
    my $ot = $e->{file} =~ m{OwnershipTargets\.lean$};
    my $r = $e->{row};
    return $part eq "ALL" ? 1
         : $part eq "A" ? (!$ot || $r < 800)
         : $part eq "B" ? ($ot && $r >= 800 && $r < 900)
         : $part eq "C" ? ($ot && $r >= 900 && $r < 980)
         : ($ot && $r >= 980);
};
my @mine = grep { $inpart->($_) } @all;
binmode STDOUT, ":encoding(UTF-8)";
for my $e (@mine) {
    my @t = @{ $e->{text} };
    pop @t while @t > 1 && $t[-1] =~ /^\s*$/;
    my $text = join " | ", @t;
    if (length $text > $cap) {
        my $h = int(($cap - 5) / 2);
        $text = substr($text, 0, $h) . " ... " . substr($text, -$h);
    }
    print "$e->{where}: $text\n";
}
printf "lean errors: %d distinct in all stages, %d of them in part %s, listed above\n", scalar @all, scalar @mine, $part;
' "$logs" ALL
    exit 1
fi
