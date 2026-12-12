#!/usr/bin/env bash
set -eu
python3 - "$0" <<'PROBE'
from pathlib import Path
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

root = Path.cwd()
driver = Path(sys.argv[1]).read_text().split('\n# Proof driver\n', 1)[1]
current = driver.split("<<'PERL' || true\n", 1)[1].split('\nPERL\n', 1)[0]
old = 'use strict;\nuse warnings;\nuse Digest::SHA;\nuse Encode qw(decode_utf8 encode_utf8);\nuse File::Find;\nuse List::Util qw(max);\nuse Time::HiRes ();\nmy $mode = shift @ARGV;\nmy $record = \'proof/.lake/whitefoot-sources\';\nmy %sha;\nfind({\n    wanted => sub {\n        return if !-f $_ || !/\\.lean$/;\n        my $path = substr($File::Find::name, length(\'proof/\'));\n        return if $path eq \'lakefile.lean\';\n        open my $file, \'<:raw\', $_ or die "read $File::Find::name: $!\\n";\n        $sha{$path} = Digest::SHA->new(1)->addfile($file)->hexdigest;\n    },\n    preprocess => sub { grep { $_ ne \'.lake\' && $_ ne \'.\' && $_ ne \'..\' } @_ },\n    no_chdir => 0,\n}, \'proof\');\nif ($mode eq \'record\') {\n    -d \'proof/.lake\' or mkdir \'proof/.lake\' or die "make proof/.lake: $!\\n";\n    open my $out, \'>\', $record or die "write $record: $!\\n";\n    print {$out} "$sha{$_} $_\\n" for sort keys %sha;\n    close $out or die "write $record: $!\\n";\n    exit 0;\n}\n$mode eq \'classify\' or die "unknown mode $mode\\n";\nopen my $in, \'<\', $record or do { print "unknown\\n"; exit 0 };\nmy %kept;\nwhile (my $line = <$in>) {\n    $line =~ /^([0-9a-f]{40}) (.+)$/ or do { print "unknown\\n"; exit 0 };\n    $kept{$2} = $1;\n}\n\n# Identifier ranges from Lean 4.35.0\'s Init/Meta/Defs.lean.\n# Copyright (c) 2019 Microsoft Corporation. All rights reserved.\n# Released under Apache 2.0 license as described in the file LICENSE.\n# https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Meta/Defs.lean#L89-L130\nmy $letter_like = join \'\', qw(\n    \\x{c0}-\\x{d6}\\x{d8}-\\x{f6}\\x{f8}-\\x{17f}\n    \\x{391}-\\x{39f}\\x{3a1}-\\x{3a2}\\x{3a4}-\\x{3a9}\n    \\x{3b1}-\\x{3ba}\\x{3bc}-\\x{3fb}\\x{1f00}-\\x{1ffe}\n    \\x{2100}-\\x{214f}\\x{1d49c}-\\x{1d59f}\n);\nmy $subscript = \'\\x{2080}-\\x{2089}\\x{2090}-\\x{209c}\\x{1d62}-\\x{1d6a}\\x{2c7c}\';\nmy $id_first = qr/[A-Za-z_$letter_like]/;\nmy $id_rest = qr/[A-Za-z_0-9\'!?$letter_like$subscript]/;\nmy $name_dot = qr/\\.(?=$id_first|\\x{ab})/;\n\nsub skip_header_space {\n    my ($source) = @_;\n    while (1) {\n        next if $$source =~ /\\G(?:\\s+|--[^\\n]*)/gc;\n        # Lean treats documentation openers as tokens. Ordinary comments\n        # can nest, including ones between the tokens of an import.\n        last unless $$source =~ m{\\G/-(?![-!])}gc;\n        my $depth = 1;\n        while ($depth && $$source =~ m{/-|-/}gc) {\n            $depth += $& eq \'/-\' ? 1 : -1;\n        }\n        pos($$source) = length($$source) if $depth;\n    }\n}\n\nsub header_keyword {\n    my ($source, $keyword) = @_;\n    return 0 unless $$source =~ /\\G\\Q$keyword\\E(?!$id_rest|$name_dot)/gc;\n    skip_header_space($source);\n    return 1;\n}\n\nsub header_imports {\n    my ($path) = @_;\n    open my $file, \'<:raw\', $path or die "read $path: $!\\n";\n    local $/;\n    my $source = decode_utf8(<$file> // \'\');\n    my @paths;\n    skip_header_space(\\$source);\n    header_keyword(\\$source, \'module\');\n    header_keyword(\\$source, \'prelude\');\n    while (1) {\n        header_keyword(\\$source, \'public\');\n        header_keyword(\\$source, \'meta\');\n        last unless header_keyword(\\$source, \'import\');\n        header_keyword(\\$source, \'all\');\n        my @parts;\n        while ($source =~ /\\G(?:\\x{ab}([^\\x{bb}]*)\\x{bb}|($id_first$id_rest*))/gc) {\n            push @parts, $1 // $2;\n            last unless $source =~ /\\G$name_dot/gc;\n        }\n        last unless @parts;\n        push @paths, encode_utf8(join(\'/\', @parts) . \'.lean\');\n        skip_header_space(\\$source);\n    }\n    return @paths;\n}\n\nmy (%imports, %importers);\nfor my $path (keys %sha) {\n    for my $imported (header_imports("proof/$path")) {\n        next unless exists $sha{$imported};\n        $imports{$path}{$imported} = 1;\n        $importers{$imported}{$path} = 1;\n    }\n}\nmy @changed = grep { !defined $kept{$_} || $kept{$_} ne $sha{$_} } keys %sha;\nmy %rebuilt = map { $_ => 1 } @changed;\nmy @queue = keys %rebuilt;\nwhile (defined(my $name = shift @queue)) {\n    for my $importer (keys %{ $importers{$name} // {} }) {\n        next if $rebuilt{$importer};\n        $rebuilt{$importer} = 1;\n        push @queue, $importer;\n    }\n}\n\nsub estimate {\n    my %interval;\n    for my $name (keys %sha) {\n        (my $stem = $name) =~ s/\\.lean$//;\n        my $setup = (Time::HiRes::stat("proof/.lake/build/ir/$stem.setup.json"))[9];\n        my $trace = (Time::HiRes::stat("proof/.lake/build/lib/lean/$stem.trace"))[9];\n        next unless defined $setup && defined $trace && $trace > $setup;\n        $interval{$name} = int(($trace - $setup) * 1000 + 0.5);\n    }\n    my @known = sort { $a <=> $b } values %interval;\n    return \'no positive previous module timings\' unless @known;\n    my $middle = int(@known / 2);\n    my $median = int(($known[$middle] + $known[int($#known / 2)]) / 2);\n\n    my $processors = qx(nproc 2>/dev/null);\n    chomp $processors;\n    return \'could not determine the available processor count\'\n        if $? != 0 || $processors !~ /\\A[1-9][0-9]*\\z/;\n\n    my %pending = map { $_ => scalar keys %{ $imports{$_} // {} } } keys %sha;\n    my @ready = grep { !$pending{$_} } keys %sha;\n    my (%chain, %rebuild_chain);\n    my ($work, $rebuild_work, $longest, $rebuild_longest, $visited) = (0, 0, 0, 0, 0);\n    while (defined(my $name = shift @ready)) {\n        my $weight = max(1000, $interval{$name} // $median);\n        my $rebuild_weight = $rebuilt{$name} ? $weight : 0;\n        my @parents = keys %{ $imports{$name} // {} };\n        $work += $weight;\n        $rebuild_work += $rebuild_weight;\n        $chain{$name} = $weight + max(0, @chain{@parents});\n        $rebuild_chain{$name} = $rebuild_weight + max(0, @rebuild_chain{@parents});\n        $longest = max($longest, $chain{$name});\n        $rebuild_longest = max($rebuild_longest, $rebuild_chain{$name});\n        ++$visited;\n        for my $importer (keys %{ $importers{$name} // {} }) {\n            push @ready, $importer if --$pending{$importer} == 0;\n        }\n    }\n    return \'the import graph has a cycle\' if $visited != keys %sha;\n\n    # Compare the estimates scaled by the processor count to keep the exact\n    # one-third boundary in integer arithmetic.\n    my $full_score = max($work, $processors * $longest);\n    my $rebuild_score = max($rebuild_work, $processors * $rebuild_longest);\n    return (undef, $rebuild_score, $full_score, $processors, scalar @known);\n}\n\nmy $module_count = keys %sha;\nmy $rebuild_count = keys %rebuilt;\nmy $wide_by_count = 3 * $rebuild_count > $module_count;\nmy ($unavailable, $rebuild_score, $full_score, $processors, $known_count) = estimate();\nmy $wide_by_time = !defined $unavailable && 3 * $rebuild_score > $full_score;\nprintf "%d %d %d %s\\n", $rebuild_count, scalar(@changed), $module_count,\n    $wide_by_count || $wide_by_time ? \'wide\' : \'narrow\';\nif (defined $unavailable) {\n    print "using module count only; $unavailable\\n";\n} else {\n    my $reason = $wide_by_count ? \'wide by module count\'\n        : $wide_by_time ? \'wide by estimated time\' : \'narrow by count and estimated time\';\n    printf "estimated rebuild %.3f s of %.3f s (%d processors, %d of %d previous module timings); %s\\n",\n        $rebuild_score / ($processors * 1000), $full_score / ($processors * 1000),\n        $processors, $known_count, $module_count, $reason;\n}'

with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as scratch:
    case = Path(scratch)
    shutil.copy(root/'proof/lean-toolchain', case/'lean-toolchain')
    names = ('M01℘', 'M03', 'M04', '℘', 'all℘', 'M07')
    declarations = ''.join(f'lean_lib {name}\n' for name in names)
    (case/'lakefile.lean').write_text('import Lake\nopen Lake DSL\npackage import_probe\n' + declarations)
    for name in names:
        (case/f'{name}.lean').write_text('module\nprelude\n')
    (case/'M03.lean').write_text('module\nprelude\nimport M01℘\nimport all℘\nimport M04\n')
    (case/'M07.lean').write_text('module\nprelude\nimport «all℘»\n')
    output = subprocess.check_output(
        ['lake', 'query', '--json', '+M03:imports', '+M07:imports'], cwd=case, text=True)
    imports = [json.loads(line) for line in output.splitlines()]
    print(f'Lake direct local imports for M03 and M07: {imports}', flush=True)
    assert imports == [['M01℘', '℘', 'M04'], ['all℘']], imports

assert os.environ.get('WHITEFOOT_PROOF_CACHE') == 'restored'
samples = [[], []]
for pair in range(12):
    output = {}
    for arm in (0, 1) if pair % 2 == 0 else (1, 0):
        begin = time.perf_counter()
        output[arm] = subprocess.check_output(
            ['perl', '-e', (old, current)[arm], 'classify'], text=True)
        elapsed = (time.perf_counter() - begin) * 1000
        if pair:
            samples[arm].append(elapsed)
    assert 'previous module timings' in output[0] and output[0] == output[1], output
    if pair == 0:
        print(f'Both classifiers on the restored cache: {output[0].strip()}', flush=True)
for name, times in zip(('before', 'after'), samples):
    print(f'Classifier {name}, wall ms: median={statistics.median(times):.2f}, '
          f'range={min(times):.2f}..{max(times):.2f}', flush=True)
print(f'Paired median difference: {statistics.median(b-a for a,b in zip(*samples)):.2f} ms', flush=True)
PROBE
exit $?
# Proof driver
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
#   restored, at most a third by both          proof-build-cached, its own row
#   module count and estimated rebuild time
#   restored, over a third by either measure   proof-build-cached-wide, held to
#   or no record of the restored sources       the row of proof-build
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
# directly or not, read from the module headers. The time estimate uses the
# last build's interval between Lake's setup and trace files for each module,
# and the median of the known intervals for modules without one. The estimate
# is the larger of the total divided by available processors and the longest
# import chain. Without usable timing data, processor count or an acyclic
# import graph, classification uses the module count. A wide build is held
# to the cold row and keeps its own label so that the cold row is recomputed
# from builds from nothing only.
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

# Both modes run from the root of the checkout: `record` writes the source
# hashes and `classify` prints `K C N CLASS` followed by the budget diagnostic,
# or `unknown` without a valid source record. The fast workflow copies only
# this file and proof-summary.pl from a commit.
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
