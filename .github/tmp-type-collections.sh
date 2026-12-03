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
from collections import Counter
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

def symbols(secs):
    """The symbol names of the file with the numbers that vary between builds
    (the compiler's process id, ThinLTO's .llvm.<hash> suffix) replaced."""
    sym, strs = secs.get('.symtab'), secs.get('.strtab')
    if not sym or not strs:
        return None
    table, data, names = strs[2], sym[2], Counter()
    for off in range(0, len(data) - 23, 24):
        start = struct.unpack_from('<I', data, off)[0]
        name = table[start:table.index(b'\0', start)]
        name = pid.sub(b'/tmp/whitefootc-N-', name)
        names[re.sub(rb'\.llvm\.[0-9]+', b'.llvm.N', name)] += 1
    return names

def symbol_note(sa, sb):
    na, nb = symbols(sa), symbols(sb)
    if na is None or nb is None:
        return 'symbols=absent'
    only_a, only_b = na - nb, nb - na
    if not only_a and not only_b:
        return 'symbols=equal-after-normalizing-%d' % sum(na.values())
    sample = [x.decode('latin-1')[:50].replace(';', '_').replace(' ', '_') for x in list((only_a + only_b).keys())[:3]]
    return 'symbols=%d-vs-%d,only-in-first=%d,only-in-second=%d,e.g.=%s' % (
        sum(na.values()), sum(nb.values()), sum(only_a.values()), sum(only_b.values()), '|'.join(sample))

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
# machine runs, and say what differs. The same compiler's two builds are the
# control for this.
digits = lambda d: sorted({len(m) for m in pid.findall(d)})
detail = symbol_note(sa, sb) + ';pid-digits=%s-vs-%s' % (digits(a), digits(b))
ta, tb = sa.get('.text', (0, 0, b''))[2], sb.get('.text', (0, 0, b''))[2]
if ta != tb:
    ndiff = sum(1 for x, y in zip(ta, tb) if x != y) if len(ta) == len(tb) else -1
    print("DIFFERENT-text-section;text=%d-vs-%d;bytes-differ=%d;%s" % (len(ta), len(tb), ndiff, detail))
else:
    names = sorted(n for n in set(sa) | set(sb)
                   if n not in ('.note.gnu.build-id', '.shstrtab', '.symtab', '.strtab')
                   and (sa.get(n) or (0, 0, None))[2] != (sb.get(n) or (0, 0, None))[2])
    print("text-identical-file-differs-%d-vs-%d-bytes-in-%s;%s" % (len(a), len(b), ','.join(names) or 'no-section', detail))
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
        # The same second instrument in both: when TC_FRAGMENT_DUMP names a file,
        # each fragment's LLVM text is appended to it before it is compiled.
        main=$out/arms/$arm/compiler/src/bin/whitefootc.rs
        test "$(grep -cF 'std::fs::write(&part, text)' "$main")" = 1
        sed -i 's/std::fs::write(&part, text)/tc_write_fragment(\&part, index, name, text)/' "$main"
        test "$(grep -cF 'tc_write_fragment(&part, index, name, text)' "$main")" = 1
        cat >>"$main" <<'RUST'

fn tc_write_fragment(part: &Path, index: usize, name: &str, text: &str) -> std::io::Result<()> {
    if let Some(dump) = std::env::var_os("TC_FRAGMENT_DUMP") {
        let mut file = std::fs::OpenOptions::new().create(true).append(true).open(dump)?;
        writeln!(file, ";;; fragment {index} {name}")?;
        file.write_all(text.as_bytes())?;
    }
    std::fs::write(part, text)
}
RUST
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
    mkdir -p "$out/dumps"
    fresh() { rm -rf "$out/cache-firn-modes" "$out/firn-modes"; }
    mode_build() { # LABEL ARM OPTIONS...
        local label=$1 arm=$2
        shift 2
        fresh
        rm -f "$out/dumps/$label.ll"
        timed "$label" env TC_FRAGMENT_DUMP="$out/dumps/$label.ll" "$(compiler "$arm")" --graph apps/firn/modules.wfg --entry firn \
            --cache "$out/cache-firn-modes" -o "$out/firn-modes" --report "$@"
        mv "$out/firn-modes" "$out/$label"
    }
    for arm in base branch; do
        mode_build "firn-$arm-par" "$arm" --par
    done
    same_program firn-par-program "$out/firn-base-par" "$out/firn-branch-par"
    same fragtext-firn-par "$out/dumps/firn-base-par.ll" "$out/dumps/firn-branch-par.ll"
    for run in base:frag branch:frag base:fragcontrol; do
        arm=${run%%:*}
        name=${run##*:}
        mode_build "firn-$arm-$name" "$arm" --fragments function
    done
    same_program firn-frag-program "$out/firn-base-frag" "$out/firn-branch-frag"
    same_program firn-frag-control-program "$out/firn-base-frag" "$out/firn-base-fragcontrol"
    same fragtext-firn-frag "$out/dumps/firn-base-frag.ll" "$out/dumps/firn-branch-frag.ll"
    same ftcontrol-firn-frag "$out/dumps/firn-base-frag.ll" "$out/dumps/firn-base-fragcontrol.ll"
    ;;

programs)
    # Every single-file program of tests/programs built on the fragment
    # lowering by the base compiler, by the branch's, and by the base again as
    # the control, the cache at one path emptied before each build pass.
    mkdir -p "$out/programs/base" "$out/programs/branch" "$out/programs/base2"
    mkdir -p "$out/dumps/programs/base" "$out/dumps/programs/branch" "$out/dumps/programs/base2"
    for arm in base branch base2; do
        rm -rf "$out/cache-programs"
        for source in tests/programs/*.wf; do
            name=$(basename "$source" .wf)
            status=0
            rm -f "$out/program-frag" "$out/dumps/programs/$arm/$name.ll"
            TC_FRAGMENT_DUMP="$out/dumps/programs/$arm/$name.ll" "$(compiler "${arm%2}")" --cache "$out/cache-programs" --fragments function -o "$out/program-frag" "$source" \
                >"$out/programs/$arm/$name.frag.log" 2>&1 || status=$?
            echo "$status" >"$out/programs/$arm/$name.frag.status"
            if [ -e "$out/program-frag" ]; then mv "$out/program-frag" "$out/programs/$arm/$name.frag"; fi
        done
    done
    for source in tests/programs/*.wf; do
        name=$(basename "$source" .wf)
        same_program "program-$name-frag" "$out/programs/base/$name.frag" "$out/programs/branch/$name.frag"
        same "program-$name-frag-status" "$out/programs/base/$name.frag.status" "$out/programs/branch/$name.frag.status"
        same_program "control-$name-frag" "$out/programs/base/$name.frag" "$out/programs/base2/$name.frag"
        same "fragtext-$name" "$out/dumps/programs/base/$name.ll" "$out/dumps/programs/branch/$name.ll"
        same "ftcontrol-$name" "$out/dumps/programs/base/$name.ll" "$out/dumps/programs/base2/$name.ll"
    done
    ;;

summary)
    # The same table as annotations, for a reader who cannot see the summary.
    table=$(sed ':a;N;$!ba;s/%/%25/g;s/\n/%0A/g' "$out/results.tsv" 2>/dev/null || true)
    echo "::notice::results (label seconds collections status)%0A$table"
    # Counts of each kind of verdict, the numbers inside a verdict and its
    # example names left out; the lines of the non-program builds in full.
    kinds=$(awk -F'\t' '{ split($1, p, "-"); print p[1] "\t" $2 }' "$out/identity.tsv" \
        | sed -E 's/e\.g\.=[^;]*//; s/[0-9]+/N/g' | sort | uniq -c | sed 's/%/%25/g' \
        | awk '{ printf "%s%%0A", $0 }')
    echo "::notice::verdict kinds (count, label kind, verdict)%0A$kinds"
    firn=$(grep '^firn-' "$out/identity.tsv" | sed 's/%/%25/g' | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::firn verdicts in full%0A$firn"
    fragtext=$(grep '^fragtext-\|^ftcontrol-' "$out/identity.tsv" | awk -F'\t' '{ split($1, p, "-"); print p[1] "\t" $2 }' | sort | uniq -c | sed 's/%/%25/g' | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::fragment LLVM texts, base against branch (fragtext) and base against base (ftcontrol)%0A$fragtext"
    fragtext_different=$(grep '^fragtext-.*	DIFFERENT\|^ftcontrol-.*	DIFFERENT' "$out/identity.tsv" | head -12 | sed 's/%/%25/g' | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::fragment texts that differ%0A$fragtext_different"
    sizes=$(for dump in "$out"/dumps/*.ll; do
        printf '%s %s bytes %s fragments%%0A' "$(basename "$dump" .ll)" "$(wc -c <"$dump")" "$(grep -c '^;;; fragment ' "$dump" || true)"
    done)
    programs_dumped=$(for arm in base branch base2; do
        printf '%s %s dumps %s bytes;%%0A' "$arm" "$(find "$out/dumps/programs/$arm" -type f -size +0 | wc -l)" "$(cat "$out"/dumps/programs/$arm/*.ll 2>/dev/null | wc -c)"
    done)
    echo "::notice::fragment text sizes%0A$sizes$programs_dumped"
    different=$(grep '	DIFFERENT' "$out/identity.tsv" | grep -v '^firn-\|^fragtext-\|^ftcontrol-' | head -12 | cut -c1-420 | sed 's/%/%25/g' | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::first program verdicts that differ in the machine code%0A$different"
    program=$(grep '^program-.*-frag	' "$out/identity.tsv" | grep -v 'DIFFERENT' | sed 's/;.*//' | sed -E 's/^[^	]*	//; s/[0-9]+/N/g' | sort | uniq -c | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::program verdicts without a machine-code difference%0A$program"
    symbols=$(grep '^program-.*-frag	\|^control-.*-frag	' "$out/identity.tsv" | awk -F'\t' '{
            split($1, p, "-"); kind = p[1]; note = "no-symbol-note"
            if (match($2, /symbols=equal/)) note = "symbols-equal-after-normalizing"
            else if (match($2, /symbols=[0-9]/)) note = "symbols-differ"
            else if (match($2, /symbols=absent/)) note = "symbols-absent"
            else if ($2 == "identical") note = "file-identical"
            else if ($2 ~ /^identical-apart/) note = "identical-apart-from-build-id"
            print kind " " note }' | sort | uniq -c | awk '{ printf "%s%%0A", $0 }' || true)
    echo "::notice::symbol tables, base against branch (program) and base against base (control)%0A$symbols"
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
