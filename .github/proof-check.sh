#!/usr/bin/env bash
# One-use CI probe. Compare predictions over the same copy of the base cache.
# Only the build stage of the unmodified driver below is needed for each case.
set -eu
python3 - "$0" <<'PY'
from pathlib import Path
import hashlib, os, re, shutil, statistics, subprocess as sp, sys, tempfile, time

base = '48dfda04486cbc135018cc2c4245c09e6ebd3f92'
branch = 'e772c0e09063687fa6fdf0dde634d6df4f110ef7'
root = Path.cwd()
scratch = tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP'])
tmp = Path(scratch.name)
driver = tmp / 'proof-check.sh'
body = Path(sys.argv[1]).read_text().split('\n# Original driver\n', 1)[1]
stages = body[body.index('stages=('):body.index('\nfailed=0')]
assert '"$build_label lake build"' in stages
driver.write_text(body.replace(stages, 'stages=("$build_label lake build")'))
shutil.copyfile(Path(sys.argv[1]).with_name('proof-summary.pl'), tmp/'proof-summary.pl')
rows = []
estimates = {}
old_classifier = 'use strict;\nuse warnings;\nuse Digest::SHA;\nuse File::Find;\nmy $mode = shift @ARGV;\nmy $record = \'proof/.lake/whitefoot-sources\';\nmy %sha;\nfind({\n    wanted => sub {\n        return if !-f $_ || !/\\.lean$/;\n        my $path = substr($File::Find::name, length(\'proof/\'));\n        return if $path eq \'lakefile.lean\';\n        open my $file, \'<:raw\', $_ or die "read $File::Find::name: $!\\n";\n        $sha{$path} = Digest::SHA->new(1)->addfile($file)->hexdigest;\n    },\n    preprocess => sub { grep { $_ ne \'.lake\' && $_ ne \'.\' && $_ ne \'..\' } @_ },\n    no_chdir => 0,\n}, \'proof\');\nif ($mode eq \'record\') {\n    -d \'proof/.lake\' or mkdir \'proof/.lake\' or die "make proof/.lake: $!\\n";\n    open my $out, \'>\', $record or die "write $record: $!\\n";\n    print {$out} "$sha{$_} $_\\n" for sort keys %sha;\n    close $out or die "write $record: $!\\n";\n    exit 0;\n}\n$mode eq \'count\' or die "unknown mode $mode\\n";\nopen my $in, \'<\', $record or do { print "unknown\\n"; exit 0 };\nmy %kept;\nwhile (my $line = <$in>) {\n    $line =~ /^([0-9a-f]{40}) (.+)$/ or do { print "unknown\\n"; exit 0 };\n    $kept{$2} = $1;\n}\nsub module { my ($path) = @_; $path =~ s/\\.lean$//; $path =~ s{/}{.}g; return $path }\nmy %file = map { module($_) => $_ } keys %sha;\nmy %importers;\nfor my $name (keys %file) {\n    open my $file, \'<\', "proof/$file{$name}" or die "read proof/$file{$name}: $!\\n";\n    while (my $line = <$file>) {\n        next if $line !~ /^\\s*(?:(?:public|private)\\s+)?import\\s+(?:all\\s+)?([^-]*)/;\n        for my $imported (split \' \', $1) {\n            $importers{$imported}{$name} = 1 if exists $file{$imported};\n        }\n    }\n}\nmy @changed = grep { !defined $kept{$_} || $kept{$_} ne $sha{$_} } keys %sha;\nmy %rebuilt = map { module($_) => 1 } @changed;\nmy @queue = keys %rebuilt;\nwhile (defined(my $name = shift @queue)) {\n    for my $importer (keys %{ $importers{$name} // {} }) {\n        next if $rebuilt{$importer}++;\n        push @queue, $importer;\n    }\n}\nprintf "%d %d %d\\n", scalar(keys %rebuilt), scalar(@changed), scalar(keys %sha);'
def classifier(script):
    return script.split("<<'PERL' || true\n", 1)[1].split('\nPERL\n', 1)[0]
def compare_classification_cost(tree):
    samples = [[], []]
    commands = [['perl', '-e', old_classifier, 'count'],
                ['perl', '-e', classifier(body), 'classify']]
    for round in range(12):
        for i in (0, 1) if round % 2 == 0 else (1, 0):
            start = time.perf_counter()
            sp.run(commands[i], cwd=tree, check=True, stdout=sp.DEVNULL)
            elapsed = (time.perf_counter() - start) * 1000
            if round:
                samples[i].append(elapsed)
    old, new = samples
    report(f'Classification only, 11 paired samples (ms): old median={statistics.median(old):.2f} '
           f'range={min(old):.2f}..{max(old):.2f}, new median={statistics.median(new):.2f} '
           f'range={min(new):.2f}..{max(new):.2f}, paired difference median='
           f'{statistics.median(b-a for a,b in zip(old,new)):.2f}')

select = 'Whitefoot.SyntaxProof.Select'
def report(line):
    rows.append(line)
    print(line, flush=True)

def files(tree):
    proof = tree / 'proof'
    return {'.'.join(p.relative_to(proof).with_suffix('').parts):p
            for p in proof.rglob('*.lean')
            if '.lake' not in p.parts and p.name != 'lakefile.lean'}

def interval(cache, m):
    stem = m.replace('.', '/')
    try:
        a = (cache / ('build/ir/'+stem+'.setup.json')).stat().st_mtime_ns
        b = (cache / ('build/lib/lean/'+stem+'.trace')).stat().st_mtime_ns
    except FileNotFoundError:
        return None
    return (b-a)/1e9

def profile(tree):
    lake = tree / 'proof/.lake'
    vals = {m:interval(lake,m) for m in files(tree)}
    good = {k:v for k,v in vals.items() if v is not None and v >= 0}
    report(f'cache {tree.name}: paired={len(good)}/{len(vals)} zeros={sum(v==0 for v in good.values())} negative={sum(v is not None and v<0 for v in vals.values())} Select={vals.get(select)}')
    return good

def checkout(tree, rev, cache):
    tree.mkdir(exist_ok=True)
    (tree/'.github').symlink_to(root/'.github')
    with tempfile.TemporaryFile() as f:
        sp.run(['git','archive',rev,'proof'],stdout=f,check=True)
        f.seek(0)
        sp.run(['tar','xf','-','-C',tree],stdin=f,check=True)
    if cache.is_dir():
        sp.run(['cp','-a',cache,tree/'proof/.lake'],check=True)

def digest(p):
    return hashlib.sha1(p.read_bytes()).digest()

def predict(name,tree,old,hist):
    paths = files(tree)
    deps = {}
    for m,p in paths.items():
        deps[m] = set()
        for line in p.read_text().splitlines():
            hit = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?([^-]*)',line)
            if hit:
                deps[m].update(paths.keys() & set(hit[1].split()))
    changed = {m for m,p in paths.items() if old.get(m)!=digest(p)}
    dirty = changed.copy()
    while True:
        more = {m for m in paths.keys()-dirty if deps[m] & dirty}
        if not more:
            break
        dirty |= more
    p = len(os.sched_getaffinity(0))
    def metrics(names,w):
        def span(m):
            if m not in memo:
                memo[m]=w[m]+max((span(d) for d in deps[m]&names),default=0)
            return memo[m]
        memo={}
        work=sum(w[m] for m in sorted(names))
        length=max((span(m) for m in names),default=0)
        return (work,length,max(length,work/p),max((w[m] for m in names),default=0))
    known = [hist[m] for m in paths.keys() & hist.keys()]
    default = max(1,statistics.median(known)) if known else 1
    w = {m:max(1,hist.get(m,default)) for m in paths}
    allm=metrics(set(paths),w)
    part=metrics(dirty,w)
    pairs=' '.join('%.2f/%.2f'%(a,b) for a,b in zip(part,allm))
    report(f'{name}: k={len(dirty)}/{len(paths)} changed={len(changed)} new={len(paths.keys()-old.keys())} unknown={len(dirty-hist.keys())} median={default:.2f} W L max(L,W/P) peak: {pairs}')
    print('predicted',name,*sorted(dirty))
    print('weights',name,*[f'{m}={v:.3f}' for m,v in sorted(w.items())])
    return dirty

def build(name,tree,dirty=None):
    logs = tmp / (name+'-logs')
    record = tmp / (name+'-budget')
    env = dict(os.environ,WHITEFOOT_TIME_BUDGET_RECORD=str(record),
               WHITEFOOT_PROOF_CACHE='restored' if (tree/'proof/.lake').is_dir() else '')
    result = sp.run(['bash',driver,logs],cwd=tree,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    log = result.stdout
    print(log,flush=True)
    result.check_returncode()
    end = re.search(r'^== END (proof-build\S*): ([\d.]+) s, exit 0 ==',log,re.M)
    print('budget for push using the implemented label',flush=True)
    verdict = sp.run(['perl','.github/run-check.pl','--budget-verdict',record],
                     env=dict(env,GITHUB_REF='refs/heads/main',GITHUB_EVENT_NAME='push'))
    timed = {}
    paths = files(tree)
    for m,t,u in re.findall(r'\[\d+/\d+\] Built (\S+) \(([\d.]+)(ms|s)\)',log):
        if m in paths:
            timed[m] = float(t)/(1000 if u=='ms' else 1)
    mismatch=[]
    deltas=[]
    for m,t in sorted(timed.items()):
        v=interval(tree/'proof/.lake',m)
        if v is not None:
            deltas.append(abs(t-v))
        if t>=10 and (v is None or abs(t-v)>2):
            mismatch.append((m,t,v))
    print('timed',name,*[f'{m}={v:.3f}' for m,v in sorted(timed.items())])
    report(f'{name}: {end[1]} {end[2]}s main={verdict.returncode} timed={len(timed)} sum={sum(timed.values()):.1f} peak={max(timed.values(),default=0)} paired={len(deltas)} errMax={max(deltas,default=0):.3f} bad10={mismatch[:3]}')
    if dirty is not None:
        missing=sorted(dirty-timed.keys())
        extra=sorted(timed.keys()-dirty)
        count=re.search(r'(\d+) of \d+ modules to rebuild',log)
        report(f'{name}: driver={count[1] if count else "unknown"} missing={len(missing)} {missing[:4]} extra={len(extra)} {extra[:12]}')
    if name != 'setup':
        expected = 'proof-build-cached-wide' if name == '875' else 'proof-build-cached'
        assert end[1] == expected, (name, end[1], expected)
        if name == '875':
            assert re.search(r'BUDGET proof-build-cached-wide: .*held to row proof-build', log), log[-4000:]
        if name == 'delay':
            assert re.search(r'^  ENFORCED: proof-build-cached took .*over its .* budget$', record.read_text(), re.M)
        assert verdict.returncode == (name == 'delay'), (name, verdict.returncode)
        estimate = next(line for line in log.splitlines() if line.startswith('proof-check: estimated rebuild'))
        estimates[name] = estimate
        report(f'{name}: {estimate}')
    return verdict.returncode

cpu = next(l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name'))
report(f'{cpu}, P={len(os.sched_getaffinity(0))} restore={os.getenv("WHITEFOOT_PROOF_CACHE")}')
cache = root/'proof/.lake'
profile(root)
print('sample shared libraries:',[x.name for x in (cache/'build/lib/lean').glob('*.so')][:4],flush=True)
for rev in (base,branch):
    if sp.run(['git','cat-file','-e',rev+'^{commit}'],stderr=sp.DEVNULL).returncode:
        sp.run(['git','fetch','--quiet','--no-tags','--depth=1','origin',rev],check=True)
seed=tmp/'seed'
checkout(seed,base,cache)
build('setup',seed)
hist=profile(seed)
old={m:digest(f) for m,f in files(seed).items()}
for name in ['ordinary','875','delay']:
    with tempfile.TemporaryDirectory(dir=tmp) as d:
        tree=Path(d)
        checkout(tree,branch if name=='875' else base,seed/'proof/.lake')
        if name!='875':
            with (tree/'proof/Whitefoot/CarriedProofs.lean').open('a') as f:
                f.write('\ntheorem replayControl : True := trivial\n')
                if name=='delay':
                    f.write('#eval IO.sleep 105000\n')
        dirty=predict(name,tree,old,hist)
        if name == 'ordinary':
            compare_classification_cost(tree)
        build(name,tree,dirty)
assert estimates['ordinary'] == estimates['delay']
print('The implemented classifier passed the three same-cache controls.')
print('\n'.join(rows))
PY
exit $?
# Original driver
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
# directly or not, read from the `import` lines. The time estimate uses the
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
sub module { my ($path) = @_; $path =~ s/\.lean$//; $path =~ s{/}{.}g; return $path }
my %file = map { module($_) => $_ } keys %sha;
my (%imports, %importers);
for my $name (keys %file) {
    open my $file, '<', "proof/$file{$name}" or die "read proof/$file{$name}: $!\n";
    while (my $line = <$file>) {
        next if $line !~ /^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?([^-]*)/;
        for my $imported (split ' ', $1) {
            next unless exists $file{$imported};
            $imports{$name}{$imported} = 1;
            $importers{$imported}{$name} = 1;
        }
    }
}
my @changed = grep { !defined $kept{$_} || $kept{$_} ne $sha{$_} } keys %sha;
my %rebuilt = map { module($_) => 1 } @changed;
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
    for my $name (keys %file) {
        (my $stem = $file{$name}) =~ s/\.lean$//;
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

    my %pending = map { $_ => scalar keys %{ $imports{$_} // {} } } keys %file;
    my @ready = grep { !$pending{$_} } keys %file;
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
    return 'the import graph has a cycle' if $visited != keys %file;

    # Compare the estimates scaled by the processor count to keep the exact
    # one-third boundary in integer arithmetic.
    my $full_score = max($work, $processors * $longest);
    my $rebuild_score = max($rebuild_work, $processors * $rebuild_longest);
    return (undef, $rebuild_score, $full_score, $processors, scalar @known);
}

my $module_count = keys %file;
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
