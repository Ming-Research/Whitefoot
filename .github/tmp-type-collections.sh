#!/usr/bin/env bash
# Temporary measurement of one change (item 649), second part: the merge
# base's and the branch tip's own compilers on the two output paths the first
# part left to the pinned Halo compiler, the overlapped lowering of apps/firn
# and the fragment lowering of apps/firn and of every single-file program of
# tests/programs. Removed with .github/workflows/tmp-type-collections.yml
# before the full check; the protocol and the criterion are in
# research/experiments/type-collections-once/README.md.
#
#   tmp-type-collections.sh arms|firn|programs|summary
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
    for arm in base branch; do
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
        echo "cpu $(lscpu | sed -n 's/^Model name: *//p')"
        echo "clang $(/usr/bin/clang --version | head -1)"
    } >"$out/manifest.txt"
    : >"$out/results.tsv"
    : >"$out/identity.tsv"
    ;;

firn)
    # apps/firn on the overlapped lowering, and on the fragment lowering with
    # the base built a second time as the control. Each build starts from an
    # empty cache at one path and writes one output path, so what is compared
    # is not a path.
    fresh() { rm -rf "$out/cache-firn-modes" "$out/firn-modes"; }
    mode_build() { # LABEL ARM OPTIONS...
        local label=$1 arm=$2
        shift 2
        fresh
        timed "$label" "$(compiler "$arm")" --graph apps/firn/modules.wfg --entry firn \
            --cache "$out/cache-firn-modes" -o "$out/firn-modes" --report "$@"
        mv "$out/firn-modes" "$out/$label"
    }
    for arm in base branch; do
        mode_build "firn-$arm-par" "$arm" --par
    done
    same_program firn-par-program "$out/firn-base-par" "$out/firn-branch-par"
    for run in base:frag branch:frag base:fragcontrol; do
        arm=${run%%:*}
        name=${run##*:}
        mode_build "firn-$arm-$name" "$arm" --fragments function
    done
    same_program firn-frag-program "$out/firn-base-frag" "$out/firn-branch-frag"
    same_program firn-frag-control-program "$out/firn-base-frag" "$out/firn-base-fragcontrol"
    ;;

programs)
    # Every single-file program of tests/programs built on the fragment
    # lowering by both compilers, the cache at one path emptied before each
    # arm's builds.
    mkdir -p "$out/programs/base" "$out/programs/branch"
    for arm in base branch; do
        rm -rf "$out/cache-programs"
        for source in tests/programs/*.wf; do
            name=$(basename "$source" .wf)
            status=0
            rm -f "$out/program-frag"
            "$(compiler "$arm")" --cache "$out/cache-programs" --fragments function -o "$out/program-frag" "$source" \
                >"$out/programs/$arm/$name.frag.log" 2>&1 || status=$?
            echo "$status" >"$out/programs/$arm/$name.frag.status"
            if [ -e "$out/program-frag" ]; then mv "$out/program-frag" "$out/programs/$arm/$name.frag"; fi
        done
    done
    for source in tests/programs/*.wf; do
        name=$(basename "$source" .wf)
        same_program "program-$name-frag" "$out/programs/base/$name.frag" "$out/programs/branch/$name.frag"
        same "program-$name-frag-status" "$out/programs/base/$name.frag.status" "$out/programs/branch/$name.frag.status"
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
