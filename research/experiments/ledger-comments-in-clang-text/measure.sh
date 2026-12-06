#!/usr/bin/env bash
# Measures what a cached whole-program build costs when the same program is
# built from a second directory, with the merge-base compiler (A) and the
# compiler of the change (C). Explicitly requested research, never a gate; the
# README names the question and the criteria that were fixed before it ran.
#
#   measure.sh BASE_COMPILER NEW_COMPILER SCRATCH_DIRECTORY REPOSITORY_ROOT \
#              FIRN_CHECKOUT HALO_CHECKOUT SNOWGHOST_CHECKOUT \
#              FIRN_PINNED_COMPILER HALO_COMPARE_CHECKOUT SNOWGHOST_OLDER_CHECKOUT
#
# The checkouts are Ming-Research/Firn-wf, Halo-wf and Snowghost-wf with their
# submodules (the last two also at the commits the README names); a missing one
# is said and skipped. FIRN_PINNED_COMPILER is the compiler release Firn-wf's
# own whitefoot.pin names, which does not generate wait-site constants and is
# used only to repeat the question's scenario. Linux only (strace).
set -uo pipefail

base=$1
new=$2
work=$3
repository=$4
firn=${5:-}
halo=${6:-}
snowghost=${7:-}
pinned=${8:-}
halo_compare=${9:-}
snowghost_older=${10:-}

mkdir -p "$work"
say() { echo "$@" | tee -a "$work/summary.txt"; }
rows="$work/rows.tsv"
printf 'program\tarm\tround\tphase\tseconds\tcompiled\treused\tmodule_reused\tstatus\n' | tee "$rows"

# Compiler arguments of the build in hand besides its program's own, the arms
# a program is built with (A the merge base, C the change, P the compiler
# Firn-wf pins) and the compiler that prints the emitted modules.
EXTRA=()
ARMS="A C"
EMIT=$base
compiler_of() {
    case $1 in
        A) echo "$base" ;;
        C) echo "$new" ;;
        P) echo "$pinned" ;;
    esac
}

# The program under measurement: P is its name, SRC the checkout it is copied
# from, GRAPH its graph relative to SRC, ENTRY its entry and FLAGS the
# compiler arguments its own build uses.
program_firn() { P=firn-wf; SRC=$firn; GRAPH=firn/modules.wfg; ENTRY=firn; FLAGS=(--par --par-call-grain off); }
program_apps() { P=apps-firn; SRC=$repository/apps/firn; GRAPH=modules.wfg; ENTRY=firn; FLAGS=(); }

# Directory a is the program, directory b the same program with one `doc`
# string of one source written differently.
setup() {
    local root="$work/$P"
    rm -rf "$root"
    mkdir -p "$root"
    cp -r "$SRC" "$root/a"
    rm -rf "$root/a/.git"
    cp -r "$root/a" "$root/b"
    local file
    file=$(cd "$root/b" && grep -rl --include='*.wf' 'doc "' . | sort | head -1)
    if [ -z "$file" ]; then
        say "$P: no source has a doc string to edit"
        return 1
    fi
    perl -0pi -e 's/doc "/doc "Edited by the measurement. /' "$root/b/$file"
    say "$P: the edit is the first doc string of $file ($(cd "$root" && diff -r a b | grep -c '^>') line changed)"
}

# One build; the row of the results is program, arm, round, phase, seconds and
# the report's counts. The status is the compiler's exit status.
build() {
    local arm=$1 round=$2 phase=$3 compiler=$4 dir=$5 spelling=$6 cache=$7
    local root="$work/$P"
    local graph=$GRAPH
    [ "$spelling" = abs ] && graph="$root/$dir/$GRAPH"
    local log="$root/log-$arm-$round-$phase.txt"
    local began finished status
    began=$(date +%s.%N)
    (cd "$root/$dir" && "$compiler" "${FLAGS[@]}" "${EXTRA[@]}" --graph "$graph" --entry "$ENTRY" \
        --cache "$cache" --report -o "$root/out-$arm-$round-$phase") > "$log" 2>&1
    status=$?
    finished=$(date +%s.%N)
    local report compiled reused module
    report=$(grep '^{"build"' "$log" | head -1)
    compiled=$(printf '%s' "$report" | sed -En 's/.*"objects_compiled":([0-9]+).*/\1/p')
    reused=$(printf '%s' "$report" | sed -En 's/.*"objects_reused":([0-9]+).*/\1/p')
    module=$(printf '%s' "$report" | sed -En 's/.*"module_reused":([a-z]+).*/\1/p')
    awk -v p="$P" -v a="$arm" -v r="$round" -v ph="$phase" -v b="$began" -v f="$finished" \
        -v c="${compiled:-?}" -v u="${reused:-?}" -v m="${module:-?}" -v s="$status" \
        'BEGIN { printf "%s\t%s\t%s\t%s\t%.2f\t%s\t%s\t%s\t%s\n", p, a, r, ph, f - b, c, u, m, s }' \
        | tee -a "$rows"
    if [ "$status" != 0 ]; then
        say "$P $arm round $round $phase: exit $status: $(tail -c 600 "$log" | tr '\n' ' ')"
    fi
    return "$status"
}

rounds() {
    local round order arm compiler cache
    for round in 1 2 3; do
        order=$ARMS
        if [ "$ARMS" = "A C" ] && [ $((round % 2)) = 0 ]; then order="C A"; fi
        for arm in $order; do
            compiler=$(compiler_of "$arm")
            cache="$work/$P/cache-$arm-$round"
            rm -rf "$cache"
            build "$arm" "$round" fill-abs "$compiler" a abs "$cache/abs" || continue
            build "$arm" "$round" fill-rel "$compiler" a rel "$cache/rel" || continue
            build "$arm" "$round" edit-abs "$compiler" b abs "$cache/abs"
            build "$arm" "$round" edit-rel "$compiler" b rel "$cache/rel"
            # A function-fragmented build never compiles the whole text, but the
            # driver renders the host text for it too: its cold build is timed.
            EXTRA=(--fragments function)
            build "$arm" "$round" frag-cold "$compiler" a rel "$cache/frag"
            EXTRA=()
        done
    done
}

# What the emitted modules of a and b hold, from the merge-base compiler, which
# prints the ledger comments the change leaves out of clang's text too.
emission() {
    local root="$work/$P" dir
    for dir in a b; do
        (cd "$root/$dir" && "$EMIT" "${FLAGS[@]}" --graph "$root/$dir/$GRAPH" --entry "$ENTRY" \
            --emit-llvm -o "$root/emit-$dir.ll") > "$root/emit-$dir.log" 2>&1 \
            || { say "$P: --emit-llvm of $dir failed: $(tail -c 600 "$root/emit-$dir.log" | tr '\n' ' ')"; return; }
    done
    local lock differing other other_not_wait waits waits_with_path
    lock=$(grep -c '^; lock: ' "$root/emit-a.ll")
    differing=$(diff "$root/emit-a.ll" "$root/emit-b.ll" | grep -c '^[<>]')
    other=$(diff "$root/emit-a.ll" "$root/emit-b.ll" | grep '^[<>]' | grep -vc '^[<>] ; lock: ')
    other_not_wait=$(diff "$root/emit-a.ll" "$root/emit-b.ll" | grep '^[<>]' | grep -v '^[<>] ; lock: ' \
        | grep -vc '^[<>] @\.wf_wait\.')
    waits=$(grep -c '^@\.wf_wait\.' "$root/emit-a.ll")
    waits_with_path=$(naming_directory "$root/emit-a.ll" "$root/a")
    say "$P emission: $lock lock lines; a and b differ in $differing lines, $other of them not lock lines, $other_not_wait of those neither lock lines nor wait-site constants; $waits wait-site constants, $waits_with_path naming the directory"
}

# How many wait-site constants of module $1 name directory $2: the constants
# are byte arrays written as \XX escapes, so they are decoded first.
naming_directory() {
    grep '^@\.wf_wait\.' "$1" | DIRECTORY=$2 perl -ne '
        next unless /c"(.*)"/;
        (my $text = $1) =~ s/\\([0-9A-Fa-f]{2})/chr(hex($1))/ge;
        $count++ if index($text, $ENV{DIRECTORY}) >= 0;
        END { print $count + 0 }'
}

# One cold build of a per compiler under strace as process 1 of a PID
# namespace, so that the staging directory has the same name in every build:
# the bytes written to files and the executable, and whether the two
# executables are identical.
bytes() {
    local root="$work/$P" arm compiler dir counted
    for arm in A C; do
        compiler=$base
        [ "$arm" = C ] && compiler=$new
        dir="$root/trace-$arm"
        mkdir -p "$dir"
        sudo unshare --pid --fork --kill-child strace -ff -y -qq \
            -e trace=write,pwrite64,writev,pwritev -o "$dir/t" \
            env -C "$root/a" "$compiler" "${FLAGS[@]}" --graph "$GRAPH" --entry "$ENTRY" \
            --cache "$dir/cache" --report -o "$dir/out" > "$dir/report.json" 2>&1
        counted=$(cat "$dir"/t.* | awk '
            match($0, /^(write|pwrite64|writev|pwritev)\([0-9]+<[^>]*>/) {
                path = substr($0, RSTART, RLENGTH)
                sub(/^[a-z0-9]+\([0-9]+</, "", path)
                sub(/>$/, "", path)
                if (!match($0, / = [0-9]+$/)) next
                if (path ~ /^(pipe:|socket:|anon_inode:|\/dev\/)/) next
                total += substr($0, RSTART + 3) + 0
            }
            END { printf "%d", total }')
        say "$P bytes $arm: $counted written to files, executable $(stat -c %s "$dir/out" 2>/dev/null || echo missing) bytes"
    done
    if cmp -s "$root/trace-A/out" "$root/trace-C/out"; then
        say "$P cmp A C (cold build of a, equal process ids): identical"
    else
        say "$P cmp A C (cold build of a, equal process ids): $(cmp -l "$root/trace-A/out" "$root/trace-C/out" 2>&1 | wc -l) bytes differ"
    fi
}

# median, range and counts of the seconds of one (program, arm, phase).
summary() {
    local arm phase
    for arm in $ARMS; do
        for phase in fill-abs fill-rel edit-abs edit-rel frag-cold; do
            say "$(awk -F'\t' -v p="$P" -v a="$arm" -v ph="$phase" '
                $1 == p && $2 == a && $4 == ph && $9 == 0 { s[++n] = $5; c = c " " $6 }
                END {
                    if (n == 0) { printf "%s %s %s: no build", p, a, ph; exit }
                    for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (s[j] < s[i]) { t = s[i]; s[i] = s[j]; s[j] = t }
                    m = int((n + 1) / 2); printf "%s %s %s: n=%d min=%.2f median=%.2f max=%.2f range=%.2f compiled:%s", p, a, ph, n, s[1], s[m], s[n], s[n] - s[1], c
                }' "$rows")"
        done
    done
}

measure() {
    say "== $P =="
    setup || return
    rounds
    emission
    [ "$ARMS" = "A C" ] && bytes
    summary
}

if [ -n "$firn" ] && [ -d "$firn" ]; then
    program_firn
    measure
else
    say "no Firn-wf checkout: the downstream program is not measured"
fi
program_apps
measure

# The scenario of the question with the compiler release Firn-wf pins. That
# release does not generate wait-site constants, so its count of them is not a
# count of the program's wait sites.
if [ -n "$firn" ] && [ -d "$firn" ] && [ -n "$pinned" ] && [ -x "$pinned" ]; then
    program_firn
    P=firn-wf-pinned
    ARMS=P
    EMIT=$pinned
    say "firn-wf pinned compiler: $(sed -n 's/^release = //p' "$firn/whitefoot.pin")"
    measure
    ARMS="A C"
    EMIT=$base
else
    say "no pinned compiler for Firn-wf: the scenario of the question is not repeated"
fi

# Wait-site constants of the other downstream programs, from the merge-base
# compiler's emitted module (the change leaves them as they are).
count_waits() {
    local name=$1 dir=$2 graph=$3 entry=$4
    shift 4
    if [ -z "$dir" ] || [ ! -d "$dir" ]; then
        say "$name: no checkout, not counted"
        return
    fi
    local out="$work/waits-$name.ll"
    if ! (cd "$dir/$(dirname "$graph")" && "$base" "$@" --graph "$dir/$graph" --entry "$entry" --emit-llvm -o "$out") \
        > "$work/waits-$name.log" 2>&1; then
        say "$name: the merge-base compiler cannot emit it: $(tail -c 600 "$work/waits-$name.log" | tr '\n' ' ')"
        return
    fi
    say "$name: $(grep -c '^@\.wf_wait\.' "$out") wait-site constants, $(naming_directory "$out" "$dir") naming the checkout's directory, of $(grep -c '^; lock: ' "$out") lock lines"
}
count_waits halo-vm-suite "$halo" tests/halo-vm/modules.wfg suite
count_waits halo-bench "$halo" tests/halo-bench/modules.wfg bench
count_waits halo-compare-commit-vm-suite "$halo_compare" tests/halo-vm/modules.wfg suite
count_waits halo-compare-commit-bench "$halo_compare" tests/halo-bench/modules.wfg bench
count_waits snowghost-layout-oracle "$snowghost" renderer/modules.wfg layout_oracle
count_waits snowghost-older-layout-oracle "$snowghost_older" renderer/modules.wfg layout_oracle
