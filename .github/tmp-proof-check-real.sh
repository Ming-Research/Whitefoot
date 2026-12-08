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
# .github/proof-summary.pl's summary of the failures as the last of its
# output, which is what the wf-agents engine shows an agent of a failed step,
# and exits 1. On Linux it first prints the CPU model's line of
# /proc/cpuinfo (WHITEFOOT_CPUINFO names another file), so that the log names
# the CPU class its times belong to.
#
# The build stage's label, and the row of the budget table it is held to,
# follow what the build starts from and how much of the model it rebuilds
# (research/investigations/test-economy/proof-build-cache.md, "The build's
# time by how much a change rebuilds"):
#
#   nothing restored                          proof-build, its own row
#   restored, at most a third rebuilt         proof-build-cached, its own row
#   restored, more than a third rebuilt,
#   or no record of the restored sources      proof-build-cached-wide, held to
#                                             the row of proof-build
#
# A workflow sets WHITEFOOT_PROOF_CACHE to `restored` after restoring the Lake
# build directory it keeps between runs. A restored directory may also hold the
# built files of a module whose source has since been deleted, so a restored
# run first deletes every file under `proof/.lake/build/lib/lean` and
# `proof/.lake/build/ir` whose module (the path below that directory up to its
# first dot) has no `proof/<module>.lean`, and prints how many it deleted: a
# build with such a directory then fails on an import of a deleted module as a
# build from nothing does. A directory that the variable does not name as
# restored is left as it is.
#
# How much a restored build rebuilds is counted before it runs, from the
# record `proof/.lake/whitefoot-sources` that the build which made the
# directory left in it: one line `SHA1 PATH` for every module file, written
# after a build stage that passed and deleted after one that failed. The
# modules to rebuild, k of the n module files, are those whose source differs
# from the record or is not in it, with every module that imports one of them,
# directly or not, read from the `import` lines; a build rebuilds a third or
# less when 3k <= n. A wide build does a part of the work of a build from
# nothing, so it is held to that row; it keeps its own label so that the row of
# a build from nothing is recomputed from builds from nothing only.
#
# The fast workflow runs this file and proof-summary.pl as the checked commit
# holds them, as proof.yml does, so that a stage the commit adds is run on that
# commit; a commit that holds none of them, older than this script, is checked
# by main's, beside the checkout's own `.github/run-check.pl`.
set -u
set -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs=${1:-$(mktemp -d "${TMPDIR:-/tmp}/proof-check.XXXXXX")}
mkdir -p "$logs"
: > "$logs/stages"
cpuinfo=${WHITEFOOT_CPUINFO:-/proc/cpuinfo}
[ -r "$cpuinfo" ] && grep -m 1 'model name' "$cpuinfo"

# The program that writes the record of the module files' sources and counts
# the modules a build would rebuild from it (see the header). Its two modes
# run from the root of the checkout: `record` writes the record and `count`
# prints `K C N`, or `unknown` where there is no record. It lives here, not in
# a script of its own, because the fast workflow copies only this file and
# proof-summary.pl from a commit.
read -r -d '' sources_tool <<'PERL' || true
use strict;
use warnings;
use Digest::SHA;
use File::Find;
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
$mode eq 'count' or die "unknown mode $mode\n";
open my $in, '<', $record or do { print "unknown\n"; exit 0 };
my %kept;
while (my $line = <$in>) {
    $line =~ /^([0-9a-f]{40}) (.+)$/ or do { print "unknown\n"; exit 0 };
    $kept{$2} = $1;
}
sub module { my ($path) = @_; $path =~ s/\.lean$//; $path =~ s{/}{.}g; return $path }
my %file = map { module($_) => $_ } keys %sha;
my %importers;
for my $name (keys %file) {
    open my $file, '<', "proof/$file{$name}" or die "read proof/$file{$name}: $!\n";
    while (my $line = <$file>) {
        next if $line !~ /^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?([^-]*)/;
        for my $imported (split ' ', $1) {
            $importers{$imported}{$name} = 1 if exists $file{$imported};
        }
    }
}
my @changed = grep { !defined $kept{$_} || $kept{$_} ne $sha{$_} } keys %sha;
my %rebuilt = map { module($_) => 1 } @changed;
my @queue = keys %rebuilt;
while (defined(my $name = shift @queue)) {
    for my $importer (keys %{ $importers{$name} // {} }) {
        next if $rebuilt{$importer}++;
        push @queue, $importer;
    }
}
printf "%d %d %d\n", scalar(keys %rebuilt), scalar(@changed), scalar(keys %sha);
PERL

build_label=proof-build
build_row=
if [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    removed=0
    for root in proof/.lake/build/lib/lean proof/.lake/build/ir; do
        [ -d "$root" ] || continue
        while IFS= read -r -d '' file; do
            rel=${file#"$root"/}
            if [ ! -f "proof/${rel%%.*}.lean" ]; then
                rm -f -- "$file"
                removed=$((removed + 1))
            fi
        done < <(find "$root" -type f -print0)
    done
    echo "proof-check: deleted $removed built files of modules with no source"
    counted=$(perl -e "$sources_tool" count) || { echo "proof-check: counting the modules to rebuild failed" >&2; exit 1; }
    if [ "$counted" = unknown ]; then
        build_label=proof-build-cached-wide
        build_row=proof-build
        echo "proof-check: the kept directory has no record of its sources; the build runs as $build_label, held to $build_row"
    else
        read -r rebuilt changed modules <<< "$counted"
        build_label=proof-build-cached
        # A wide build keeps its own label and the row of a build from nothing.
        if [ $((3 * rebuilt)) -gt "$modules" ]; then
            build_label=proof-build-cached-wide
            build_row=proof-build
        fi
        echo "proof-check: $rebuilt of $modules modules to rebuild ($changed changed since the kept directory was built); the build runs as $build_label, held to ${build_row:-$build_label}"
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
    (cd proof && perl ../.github/run-check.pl ${row_option[@]+"${row_option[@]}"} "$label" "${words[@]:1}") 2>&1 | tee "$logs/$label.log" || status=$?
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
    perl "$here/proof-summary.pl" "$logs"
    exit 1
fi
