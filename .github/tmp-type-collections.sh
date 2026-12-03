#!/usr/bin/env bash
# Temporary measurement of one change (item 649): the emitter collects a
# program's types once for each emission instead of once for each release
# helper it names. Removed with .github/workflows/tmp-type-collections.yml
# before the full check; the protocol and the criterion are in
# research/experiments/type-collections-once/README.md.
#
#   tmp-type-collections.sh arms|halo|firn|programs|summary
#
# Two compilers are built from the same sources apart from the change: `base`
# is the branch's merge base with main, `branch` is the tip. Both carry the
# same one-line instrument that prints WF-TYPE-COLLECTION to standard error
# each time `program_types` runs; it changes no emitted byte.
set -euo pipefail
if [ -d "$HOME/.cargo/bin" ]; then
    export PATH="$HOME/.cargo/bin:$PATH"
fi

out=${TC_OUT:?TC_OUT names the scratch directory}
repo=$(pwd)
stage=${1:?stage}
mkdir -p "$out/logs"

compiler() { echo "$out/arms/$1/compiler/target/gate/whitefootc"; }

# timed LABEL COMMAND...: one run, with its seconds, collections and status
# appended to results.tsv. A nonzero status is returned, not fatal.
timed() {
    local label=$1
    shift
    local start end status=0 seconds collections
    start=$(date +%s.%N)
    "$@" >"$out/logs/$label.out" 2>"$out/logs/$label.err" || status=$?
    end=$(date +%s.%N)
    seconds=$(awk -v a="$start" -v b="$end" 'BEGIN { printf "%.2f", b - a }')
    collections=$(grep -c '^WF-TYPE-COLLECTION' "$out/logs/$label.err" || true)
    printf '%s\t%s\t%s\t%s\n' "$label" "$seconds" "$collections" "$status" | tee -a "$out/results.tsv"
    return "$status"
}

# must LABEL COMMAND...: timed, and the step fails on a nonzero status.
must() {
    local label=$1
    if ! timed "$@"; then
        # The page of a run shows annotations to a reader who is not signed
        # in, so the failure's last lines go into one.
        detail=$(grep -v '^WF-TYPE-COLLECTION' "$out/logs/$label.err" | tail -c 2500 | sed ':a;N;$!ba;s/%/%25/g;s/\r//g;s/\n/%0A/g')
        echo "::error::$label failed: $detail"
        exit 1
    fi
}

# same LABEL A B: whether two files are byte-identical; both absent counts as
# the same outcome and is said so.
same() {
    local label=$1 a=$2 b=$3 verdict
    if [ ! -e "$a" ] && [ ! -e "$b" ]; then
        verdict=both-absent
    elif [ ! -e "$a" ] || [ ! -e "$b" ]; then
        verdict=DIFFERENT-one-absent
    elif cmp -s "$a" "$b"; then
        verdict=identical
    else
        verdict=DIFFERENT
    fi
    printf '%s\t%s\n' "$label" "$verdict" | tee -a "$out/identity.tsv"
}

# same_program LABEL A B: two linked programs of the two compilers. Two builds
# of one compiler already differ where the runtime's C source is written to a
# directory named by the compiler's process id, whose path is compiled in, and
# in the 20-byte build-id the linker computes over the result. The programs
# are the same when they differ in nothing else: the same length, and after
# the process ids are masked, at most 20 bytes in one run.
same_program() {
    local label=$1 a=$2 b=$3 verdict
    if [ ! -e "$a" ] && [ ! -e "$b" ]; then
        verdict=both-absent
    elif [ ! -e "$a" ] || [ ! -e "$b" ]; then
        verdict=DIFFERENT-one-absent
    else
        verdict=$(python3 -I - "$a" "$b" <<'PY'
import re, struct, sys
a = open(sys.argv[1], 'rb').read()
b = open(sys.argv[2], 'rb').read()
pid = re.compile(rb'/tmp/whitefootc-([0-9]+)-')
mask = lambda x: pid.sub(lambda m: b'/tmp/whitefootc-' + b'X' * len(m.group(1)) + b'-', x)

def sections(d):
    """Name -> (type, offset, bytes) of each section of an ELF64 little-endian file."""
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
# The files differ beyond the process ids and the build-id; compare what the
# machine runs. The same compiler's two builds are the control for this.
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
arms)
    git fetch --no-tags origin '+refs/heads/*:refs/remotes/origin/*'
    base=$(git merge-base origin/main HEAD)
    branch=$(git rev-parse HEAD)
    rm -rf "$out/arms"
    git worktree prune
    git worktree add --detach "$out/arms/base" "$base"
    git worktree add --detach "$out/arms/branch" "$branch"
    # Halo is built by the compiler its whitefoot.pin names, which is older than
    # the merge base and refuses Halo's sources under a later rule; its two
    # arms are that compiler with and without the change, which applies to it
    # as the patch beside this script.
    rm -rf "$out/halo"
    git clone --quiet https://github.com/Ming-Research/Halo-wf.git "$out/halo"
    pin=$(sed -n 's/^release = wf-\([0-9a-f]*\)$/\1/p' "$out/halo/whitefoot.pin")
    pin=$(git rev-parse --verify "$pin^{commit}")
    git worktree add --detach "$out/arms/pinbase" "$pin"
    git worktree add --detach "$out/arms/pinbranch" "$pin"
    git -C "$out/arms/pinbranch" apply "$repo/.github/tmp-type-collections-pin.patch"
    for arm in base branch pinbase pinbranch; do
        file=$out/arms/$arm/compiler/src/backend/emitter/cleanup.rs
        pattern='fn program_types(program: &IrProgram) -> Result<Vec<IrType>, BackendFailure> {'
        test "$(grep -cF "$pattern" "$file")" = 1
        sed -i "/fn program_types(program: &IrProgram) -> Result<Vec<IrType>, BackendFailure> {/a\\    eprintln!(\"WF-TYPE-COLLECTION\");" "$file"
        test "$(grep -c 'WF-TYPE-COLLECTION' "$file")" = 1
        cargo fetch --locked --manifest-path "$out/arms/$arm/compiler/Cargo.toml"
        make -C "$out/arms/$arm/compiler" build
    done
    {
        echo "base $base"
        echo "branch $branch"
        echo "halo $(git -C "$out/halo" rev-parse HEAD)"
        echo "halo pin $pin"
        echo "cpu $(lscpu | sed -n 's/^Model name: *//p')"
        echo "clang $(/usr/bin/clang --version | head -1)"
    } >"$out/manifest.txt"
    : >"$out/results.tsv"
    : >"$out/identity.tsv"
    ;;

halo)
    # Halo's end-to-end program as tests/build-program.py builds it, cold and
    # then after a change of six lines in one function, three rebuilds from
    # copies of the cold build's cache, the two compilers interleaved.
    halo=$out/halo
    e2e=$halo/tests/halo-e2e
    build() { # ARM CACHE OUTPUT [extra options]
        local arm=$1 cache=$2 output=$3
        shift 3
        (cd "$e2e" && "$(compiler "$arm")" --graph modules.wfg --entry test \
            --cache "$cache" -o "$output" --report "$@")
    }
    emit() { # ARM CACHE OUTPUT [extra options]
        local arm=$1 cache=$2 output=$3
        shift 3
        (cd "$e2e" && "$(compiler "$arm")" --graph modules.wfg --entry test \
            --cache "$cache" --emit-llvm -o "$output" "$@") >/dev/null 2>&1 || true
    }
    for arm in pinbase pinbranch; do
        must "halo-$arm-cold" build "$arm" "$out/cache-halo-$arm" "$out/halo-$arm-cold"
        emit "$arm" "$out/cache-halo-$arm" "$out/halo-$arm-cold.ll"
    done
    same halo-cold-llvm "$out/halo-pinbase-cold.ll" "$out/halo-pinbranch-cold.ll"
    same_program halo-cold-program "$out/halo-pinbase-cold" "$out/halo-pinbranch-cold"
    sed -i '/^fn later_scripts_probe/,/^}/ s/return 1\([0-9][0-9]\)_u8/return 2\1_u8/' "$e2e/test/later-scripts-probe.wf"
    git -C "$halo" diff --stat | tee "$out/halo-edit.txt"
    test "$(git -C "$halo" diff --numstat | awk '{ added += $1 } END { print added }')" = 6
    for i in 1 2 3; do
        for arm in pinbase pinbranch; do
            rm -rf "$out/cache-halo-$arm-edit$i"
            cp -a "$out/cache-halo-$arm" "$out/cache-halo-$arm-edit$i"
            must "halo-$arm-edit$i" build "$arm" "$out/cache-halo-$arm-edit$i" "$out/halo-$arm-edit$i"
        done
    done
    for arm in pinbase pinbranch; do
        emit "$arm" "$out/cache-halo-$arm-edit1" "$out/halo-$arm-edit.ll"
    done
    same halo-edit-llvm "$out/halo-pinbase-edit.ll" "$out/halo-pinbranch-edit.ll"
    same_program halo-edit-program "$out/halo-pinbase-edit1" "$out/halo-pinbranch-edit1"
    git -C "$halo" checkout --quiet -- .
    # The other two output paths of one build, cold. The overlapped lowering is
    # built at each arm's own paths. The fragment lowering names its cache
    # path in what it links, so each arm builds at one cache path and one
    # output path, and the base builds a second time as the control.
    for arm in pinbase pinbranch; do
        timed "halo-$arm-par" build "$arm" "$out/cache-halo-par-$arm" "$out/halo-$arm-par" --par || true
    done
    same_program "halo-par-program" "$out/halo-pinbase-par" "$out/halo-pinbranch-par"
    for run in pinbase:frag pinbranch:frag pinbase:fragcontrol; do
        arm=${run%%:*}
        name=${run##*:}
        rm -rf "$out/cache-halo-frag" "$out/halo-frag"
        timed "halo-$arm-$name" build "$arm" "$out/cache-halo-frag" "$out/halo-frag" --fragments function || true
        mv "$out/halo-frag" "$out/halo-$arm-$name" 2>/dev/null || true
    done
    same_program "halo-frag-program" "$out/halo-pinbase-frag" "$out/halo-pinbranch-frag"
    same_program "halo-frag-control-program" "$out/halo-pinbase-frag" "$out/halo-pinbase-fragcontrol"
    ;;

firn)
    for round in 1 2 3; do
        for arm in base branch; do
            rm -rf "$out/cache-firn-$arm"
            must "firn-$arm-cold$round" "$(compiler "$arm")" --graph apps/firn/modules.wfg --entry firn \
                --cache "$out/cache-firn-$arm" -o "$out/firn-$arm" --report
        done
    done
    for arm in base branch; do
        "$(compiler "$arm")" --graph apps/firn/modules.wfg --entry firn \
            --cache "$out/cache-firn-$arm" --emit-llvm -o "$out/firn-$arm.ll" >/dev/null 2>&1 || true
    done
    same firn-llvm "$out/firn-base.ll" "$out/firn-branch.ll"
    same_program firn-program "$out/firn-base" "$out/firn-branch"
    ;;

programs)
    # Every single-file program of tests/programs, lowered to LLVM text by
    # both compilers, ordinary and overlapped.
    mkdir -p "$out/programs/base" "$out/programs/branch"
    for source in tests/programs/*.wf; do
        name=$(basename "$source" .wf)
        for mode in plain par; do
            options=()
            if [ "$mode" = par ]; then options=(--par); fi
            for arm in base branch; do
                status=0
                "$(compiler "$arm")" "${options[@]}" --emit-llvm -o "$out/programs/$arm/$name.$mode.ll" "$source" \
                    >"$out/programs/$arm/$name.$mode.log" 2>&1 || status=$?
                echo "$status" >"$out/programs/$arm/$name.$mode.status"
            done
            same "program-$name-$mode" "$out/programs/base/$name.$mode.ll" "$out/programs/branch/$name.$mode.ll"
            same "program-$name-$mode-status" "$out/programs/base/$name.$mode.status" "$out/programs/branch/$name.$mode.status"
        done
    done
    ;;

summary)
    # The same table as annotations, for a reader who cannot see the summary.
    table=$(sed ':a;N;$!ba;s/%/%25/g;s/\n/%0A/g' "$out/results.tsv" 2>/dev/null || true)
    echo "::notice::results (label seconds collections status)%0A$table"
    identity=$(awk -F'\t' '{ count[$2]++ } END { for (verdict in count) printf "%s %s%%0A", count[verdict], verdict }' "$out/identity.tsv" 2>/dev/null || true)
    echo "::notice::identity%0A$identity"
    other=$(grep -v '	identical$\|	both-absent$' "$out/identity.tsv" | sed 's/%/%25/g' | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::identity other than identical%0A$other"
    absent=$(grep '	both-absent$' "$out/identity.tsv" | cut -f1 | while read -r label; do
        if [[ $label == program-* ]]; then
            rest=${label#program-}
            mode=${rest##*-}
            name=${rest%-*}
            printf '%s status %s;%%0A' "$label" "$(cat "$out/programs/base/$name.$mode.status" 2>/dev/null)"
        else
            printf '%s;%%0A' "$label"
        fi
    done)
    echo "::notice::both outputs absent%0A$absent"
    sizes=$(for file in "$out"/halo-pinbase-cold.ll "$out"/halo-pinbranch-cold.ll "$out"/halo-pinbase-edit.ll "$out"/halo-pinbranch-edit.ll "$out"/firn-base.ll "$out"/firn-branch.ll; do
        printf '%s %s bytes;%%0A' "$(basename "$file")" "$(stat -c %s "$file" 2>/dev/null || echo absent)"
    done)
    echo "::notice::LLVM text sizes%0A$sizes"
    milliseconds=$(for report in "$out"/logs/*.out; do
        if grep -q front_end_ms "$report"; then
            printf '%s %s%%0A' "$(basename "$report" .out)" "$(grep -o '"front_end_ms":[0-9.]*\|"compile_ms":[0-9.]*' "$report" | tr '\n' ' ')"
        fi
    done)
    echo "::notice::report milliseconds%0A$milliseconds"
    {
        echo "### Manifest"
        echo '```'
        cat "$out/manifest.txt"
        echo '```'
        echo "### Builds (label, seconds, type collections, status)"
        echo '```'
        cat "$out/results.tsv"
        echo '```'
        echo "### Front end and compile milliseconds from each build's --report"
        echo '```'
        for report in "$out"/logs/*.out; do
            if grep -q front_end_ms "$report"; then
                printf '%s\t%s\n' "$(basename "$report" .out)" \
                    "$(grep -o '"front_end_ms":[0-9.]*\|"compile_ms":[0-9.]*' "$report" | tr '\n' ' ')"
            fi
        done
        echo '```'
        echo "### Byte identity"
        echo '```'
        awk -F'\t' '{ count[$2]++ } END { for (verdict in count) print count[verdict], verdict }' "$out/identity.tsv"
        grep -v '	identical$\|	both-absent$' "$out/identity.tsv" || true
        echo '```'
    } >>"${GITHUB_STEP_SUMMARY:-/dev/stdout}"
    if grep -q 'DIFFERENT' "$out/identity.tsv"; then
        echo "::error::the two compilers' outputs differ"
        exit 1
    fi
    ;;

*)
    echo "unknown stage $stage" >&2
    exit 2
    ;;
esac
