#!/usr/bin/env bash
# Temporary measurement of one change (item 680): the merge base's and the
# branch tip's own compilers on apps/firn, each from a copy of one warm cache,
# after no edit, one reworded `doc` string of an interface record, one
# reworded `doc` string of a function body and one edited constant, and on a
# cold build and a cold check. Removed with .github/workflows/tmp-doc-edit-rebuild.yml
# before the full check; the protocol and the criterion are in
# research/experiments/doc-edit-rebuild/README.md.
#
#   tmp-doc-edit-rebuild.sh arms|cold|edits|summary
#
# `base` is the branch's merge base with main, `branch` is the tip. The tip
# carries one line more, which prints the microseconds `prepare` spends on the
# text of one module's records without `doc` strings, to standard error; it
# changes no emitted byte.
set -euo pipefail
if [ -d "$HOME/.cargo/bin" ]; then
    export PATH="$HOME/.cargo/bin:$PATH"
fi

out=${DE_OUT:?DE_OUT names the scratch directory}
repo=$(pwd)
stage=${1:?stage}
mkdir -p "$out/logs" "$out/progs" "$out/llvm"

compiler() { echo "$out/arms/$1/compiler/target/gate/whitefootc"; }

# The arms of one repetition, alternating which goes first.
order() { if [ $(($1 % 2)) = 1 ]; then echo "base branch"; else echo "branch base"; fi; }

# idle: waits until the machine's load settles, so that the compilers' own
# build does not stand in the first runs.
idle() {
    local load i
    for i in $(seq 1 120); do
        load=$(cut -d' ' -f1 /proc/loadavg)
        if awk -v l="$load" 'BEGIN { exit !(l < 1.0) }'; then
            echo "idle after $((i * 5)) s, load $load"
            return 0
        fi
        sleep 5
    done
    echo "::warning::the load stayed at $load for 600 s"
}

# timed_row LABEL ARM SCENARIO REP COMMAND...: one run, one row of results.tsv:
# label, arm, scenario, repetition, seconds, status, load before, whether the
# module was reused, front end, compile and link milliseconds from --report,
# and the microseconds spent on the records' text without `doc` strings.
timed_row() {
    local label=$1 arm=$2 scenario=$3 rep=$4 start end status=0 seconds load reused front compile link meanings
    shift 4
    load=$(cut -d' ' -f1 /proc/loadavg)
    start=$(date +%s.%N)
    "$@" >"$out/logs/$label.out" 2>"$out/logs/$label.err" || status=$?
    end=$(date +%s.%N)
    seconds=$(awk -v a="$start" -v b="$end" 'BEGIN { printf "%.2f", b - a }')
    field() { grep -o "\"$1\":[a-z0-9.]*" "$out/logs/$label.out" | head -1 | cut -d: -f2 || true; }
    reused=$(field module_reused)
    front=$(field front_end_ms)
    compile=$(field compile_ms)
    link=$(field link_ms)
    meanings=$(awk '/^WF-MEANINGS/ { s += $2 } END { print s + 0 }' "$out/logs/$label.err")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
        "$label" "$arm" "$scenario" "$rep" "$seconds" "$status" "$load" "${reused:--}" "${front:--}" \
        "${compile:--}" "${link:--}" "$meanings" | tee -a "$out/results.tsv"
    return "$status"
}

# must LABEL ...: timed_row, and the step fails on a nonzero status.
must() {
    local label=$1
    if ! timed_row "$@"; then
        detail=$(grep -v '^WF-MEANINGS' "$out/logs/$label.err" | tail -c 2500 | sed ':a;N;$!ba;s/%/%25/g;s/\r//g;s/\n/%0A/g')
        echo "::error::$label failed: $detail"
        exit 1
    fi
}

# edit FILE FROM TO: FROM occurs once in FILE and becomes TO.
edit() {
    test "$(grep -cF -- "$2" "$1")" = 1
    FROM=$2 TO=$3 perl -0pi -e 's/\Q$ENV{FROM}\E/$ENV{TO}/' "$1"
    test "$(grep -cF -- "$3" "$1")" = 1
}

# source SCENARIO: a fresh copy of apps/firn at one path, edited as the
# scenario says. One path for every build, so the display path of a quoted
# position is the same in each.
source_of() {
    rm -rf "$out/src"
    cp -r "$repo/apps/firn" "$out/src"
    local doc='Reads one byte, or zero at a position the range does not hold.'
    local reworded='Reads one byte, or else zero at a position the range does not hold.'
    case $1 in
    none) ;;
    doc-interface) edit "$out/src/bytes/module.wfm" "$doc" "$reworded" ;;
    doc-body) edit "$out/src/bytes/bytes.wf" "$doc" "$reworded" ;;
    constant) edit "$out/src/bytes/bytes.wf" 'if length <= 24_u64 {' 'if length <= 23_u64 {' ;;
    *) echo "unknown scenario $1" >&2; exit 2 ;;
    esac
}

# build ARM SCENARIO REP CACHE: the build of apps/firn in $out/src.
build() {
    local arm=$1 scenario=$2 rep=$3 cache=$4 label=$1-$2-$3
    rm -f "$out/prog"
    must "$label" "$arm" "$scenario" "$rep" "$(compiler "$arm")" --graph "$out/src/modules.wfg" \
        --entry firn --cache "$cache" -o "$out/prog" --report
    mv "$out/prog" "$out/progs/$label"
}

# same LABEL A B: whether two files are byte-identical.
same() {
    local label=$1 a=$2 b=$3 verdict
    if [ ! -e "$a" ] || [ ! -e "$b" ]; then
        verdict=DIFFERENT-one-absent
    elif cmp -s "$a" "$b"; then
        verdict=identical
    else
        verdict=DIFFERENT
    fi
    printf '%s\t%s\n' "$label" "$verdict" | tee -a "$out/identity.tsv"
}

# same_program LABEL A B: two linked programs. Two builds of one compiler
# already differ where the runtime's C source is written to a directory named
# by the compiler's process id, whose path is compiled in, and in the 20-byte
# build-id the linker computes over the result. The programs are the same when
# they differ in nothing else.
same_program() {
    local label=$1 a=$2 b=$3 verdict
    if [ ! -e "$a" ] || [ ! -e "$b" ]; then
        verdict=DIFFERENT-one-absent
    else
        verdict=$(python3 -I - "$a" "$b" <<'PY'
import re, struct, sys
a = open(sys.argv[1], 'rb').read()
b = open(sys.argv[2], 'rb').read()
pid = re.compile(rb'/tmp/whitefootc-([0-9]+)-')
mask = lambda x: pid.sub(lambda m: b'/tmp/whitefootc-' + b'X' * len(m.group(1)) + b'-', x)

def sections(d):
    if d[:4] != b'\x7fELF' or d[4] != 2:
        return None
    shoff = struct.unpack_from('<Q', d, 0x28)[0]
    entsize, number, names = struct.unpack_from('<HHH', d, 0x3A)
    headers = [struct.unpack_from('<IIQQQQIIQQ', d, shoff + i * entsize) for i in range(number)]
    table = headers[names][4]
    found = {}
    for name, kind, _, _, offset, size, *_ in headers:
        text = d[table + name:d.index(b'\0', table + name)].decode()
        found[text] = (kind, offset, d[offset:offset + size] if kind != 8 else b'')
    return found

sa, sb = sections(a), sections(b)
if sa is None or sb is None:
    print("DIFFERENT-not-elf-%d-and-%d-bytes" % (len(a), len(b)))
    sys.exit(0)
if len(a) == len(b):
    ma, mb = mask(a), mask(b)
    if ma == mb:
        print("identical")
        sys.exit(0)
    differing = [i for i, (x, y) in enumerate(zip(ma, mb)) if x != y]
    note = sa.get('.note.gnu.build-id')
    if note and all(note[1] <= i < note[1] + len(note[2]) for i in differing):
        print("identical-apart-from-%d-bytes-of-build-id" % len(differing))
        sys.exit(0)
if '.text' not in sa or '.text' not in sb or sa['.text'][2] != sb['.text'][2]:
    print("DIFFERENT-text-section")
else:
    names = sorted(n for n in set(sa) | set(sb)
                   if n not in ('.note.gnu.build-id', '.shstrtab', '.symtab', '.strtab')
                   and (sa.get(n) or (0, 0, None))[2] != (sb.get(n) or (0, 0, None))[2])
    print("text-identical-file-differs-%d-vs-%d-bytes-in-%s" % (len(a), len(b), ','.join(names) or 'no-section'))
PY
)
    fi
    printf '%s\t%s\n' "$label" "$verdict" | tee -a "$out/identity.tsv"
}

case "$stage" in
heavy)
    # heavy LABEL COMMAND...: the command under run-check.pl, which refuses
    # while another heavy command of the machine holds its lock (status 75);
    # then this waits and asks again, for up to two hours.
    label=${2:?label}
    shift 2
    for attempt in $(seq 1 240); do
        status=0
        perl .github/run-check.pl "$label" "$@" || status=$?
        [ "$status" = 75 ] || exit "$status"
        echo "attempt $attempt: another heavy command holds the machine's lock"
        sleep 30
    done
    echo "::error::the machine's lock stayed held for two hours"
    exit 75
    ;;

arms)
    git fetch --no-tags origin '+refs/heads/*:refs/remotes/origin/*'
    base=$(sh .github/merge-base.sh)
    branch=$(git rev-parse HEAD)
    rm -rf "$out/arms"
    git worktree prune
    git worktree add --detach "$out/arms/base" "$base"
    git worktree add --detach "$out/arms/branch" "$branch"
    file=$out/arms/branch/compiler/src/driver/module_syntax.rs
    pattern='remember_meanings(cache, check.target, &complete);'
    test "$(grep -cF "$pattern" "$file")" = 1
    perl -0pi -e 's/remember_meanings\(cache, check\.target, &complete\);/{ let started = std::time::Instant::now(); remember_meanings(cache, check.target, &complete); eprintln!("WF-MEANINGS {}", started.elapsed().as_micros()); }/' "$file"
    test "$(grep -c 'WF-MEANINGS' "$file")" = 1
    for arm in base branch; do
        cargo fetch --locked --manifest-path "$out/arms/$arm/compiler/Cargo.toml"
        make -C "$out/arms/$arm/compiler" build
    done
    {
        echo "base $base"
        echo "branch $branch"
        echo "cpu $(lscpu | sed -n 's/^Model name: *//p')"
        echo "clang $(/usr/bin/clang --version | head -1)"
        echo "firn $(git rev-parse HEAD:apps/firn)"
    } >"$out/manifest.txt"
    : >"$out/results.tsv"
    : >"$out/identity.tsv"
    ;;

cold)
    # A cold build and a cold check of apps/firn, three of each for every
    # arm, each into an empty cache; the last cold build's cache of each arm is
    # the warm cache the edits start from.
    idle
    source_of none
    for rep in 1 2 3; do
        for arm in $(order "$rep"); do
            rm -rf "$out/cache-cold"
            build "$arm" cold "$rep" "$out/cache-cold"
            if [ "$rep" = 3 ]; then
                rm -rf "$out/warm-$arm"
                mv "$out/cache-cold" "$out/warm-$arm"
            fi
            rm -rf "$out/cache-check"
            must "$arm-check-$rep" "$arm" check "$rep" "$(compiler "$arm")" --check --graph "$out/src/modules.wfg" \
                --entry firn --cache "$out/cache-check" --report
        done
    done
    rm -rf "$out/cache-check" "$out/cache-cold"
    for rep in 1 2 3; do
        same_program "cold-program-$rep" "$out/progs/base-cold-$rep" "$out/progs/branch-cold-$rep"
    done
    ;;

edits)
    # Each edit is built from a fresh copy of the arm's warm cache, three
    # repetitions interleaved between the arms, then the LLVM text of the
    # same edit from one more copy.
    idle
    for scenario in none doc-interface doc-body constant; do
        source_of "$scenario"
        for rep in 1 2 3; do
            for arm in $(order "$rep"); do
                rm -rf "$out/cache-run"
                cp -a "$out/warm-$arm" "$out/cache-run"
                build "$arm" "$scenario" "$rep" "$out/cache-run"
            done
            same_program "program-$scenario-$rep" "$out/progs/base-$scenario-$rep" "$out/progs/branch-$scenario-$rep"
        done
        for arm in base branch; do
            rm -rf "$out/cache-run"
            cp -a "$out/warm-$arm" "$out/cache-run"
            status=0
            "$(compiler "$arm")" --emit-llvm -o "$out/llvm/$arm-$scenario.ll" --graph "$out/src/modules.wfg" \
                --entry firn --cache "$out/cache-run" >"$out/logs/llvm-$arm-$scenario.out" 2>"$out/logs/llvm-$arm-$scenario.err" || status=$?
            printf 'llvm-%s-%s\tstatus %s\n' "$arm" "$scenario" "$status" | tee -a "$out/identity.tsv"
        done
        same "llvm-$scenario-base-vs-branch" "$out/llvm/base-$scenario.ll" "$out/llvm/branch-$scenario.ll"
    done
    rm -rf "$out/cache-run"
    # A reworded `doc` string leaves the emitted text as the unedited program's.
    for arm in base branch; do
        for scenario in doc-interface doc-body; do
            same "llvm-$arm-$scenario-vs-none" "$out/llvm/$arm-$scenario.ll" "$out/llvm/$arm-none.ll"
        done
    done
    ;;

summary)
    table() { sed ':a;N;$!ba;s/%/%25/g;s/\n/%0A/g' "$1" 2>/dev/null || true; }
    echo "::notice::results (label arm scenario rep seconds status load reused front_end_ms compile_ms link_ms meanings_us)%0A$(table "$out/results.tsv")"
    echo "::notice::identity%0A$(table "$out/identity.tsv")"
    {
        echo "### Manifest"
        echo '```'
        cat "$out/manifest.txt"
        echo '```'
        echo "### Builds and checks (label, arm, scenario, repetition, seconds, status, load before, module reused, front end ms, compile ms, link ms, meanings us)"
        echo '```'
        cat "$out/results.tsv"
        echo '```'
        echo "### Identity"
        echo '```'
        cat "$out/identity.tsv"
        echo '```'
    } >>"${GITHUB_STEP_SUMMARY:-/dev/stdout}"
    if grep -q 'DIFFERENT' "$out/identity.tsv"; then
        echo "::error::an output differs from its comparison"
        exit 1
    fi
    ;;

*)
    echo "unknown stage $stage" >&2
    exit 2
    ;;
esac
