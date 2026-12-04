#!/usr/bin/env bash
# Measures what a cached build of Firn writes to disk, and how long it takes,
# with the merge-base compiler and the compiler of the change. Explicitly
# requested research, never a gate; the README names the question and the
# criteria that were fixed before it ran.
#
#   tmp-fragment-writes.sh BASE_COMPILER NEW_COMPILER SCRATCH_DIRECTORY REPOSITORY_ROOT
#
# Linux only: the bytes are counted from strace's record of every write, pwrite,
# writev and pwritev the whole process tree of one build makes to a file (an fd
# whose path is not a pipe, a socket or under /dev). lld writes its output
# through a mapping that strace does not see, so the executable's size is added.
set -euo pipefail

base=$1
new=$2
work=$3
repository=$4

rm -rf "$work"
mkdir -p "$work"
src="$work/src"
cp -r "$repository/apps/firn" "$src"
original="$work/bytes.wf.original"
variant="$work/bytes.wf.variant"
cp "$src/bytes/bytes.wf" "$original"
# One body of Firn, `bytes_new`, with its one addition written the other way
# round: the same value, a different function text.
sed '63,78s/let position = start +wrap offset;/let position = offset +wrap start;/' \
    "$original" > "$variant"
test "$(diff "$original" "$variant" | grep -c '^>')" = 1 \
    || { echo "the edit is not one line" >&2; exit 1; }

results="$work/results.tsv"
printf 'config\tphase\tfile_bytes_written\tfragment_ll_bytes\texecutable_bytes\ttotal_bytes\treport\n' \
    | tee "$results"

# ARGS gets the compiler arguments of one build: mode `function` splits by
# function, mode `whole` does not split.
arguments() {
    local mode=$1 cache=$2 out=$3
    ARGS=(--graph "$src/modules.wfg" --entry firn --cache "$cache" --report -o "$out")
    if [ "$mode" = function ]; then
        ARGS+=(--fragments function)
    fi
}

use() { cp "$1" "$src/bytes/bytes.wf"; }

# One build under strace: the row of the results is config, phase, the bytes
# written to files by the tree, of them to fragment-N.ll, the executable's size.
traced() {
    local config=$1 phase=$2 compiler=$3 mode=$4 cache=$5 out=$6
    local dir="$work/trace-$config-$phase"
    rm -rf "$dir"
    mkdir -p "$dir"
    arguments "$mode" "$cache" "$out"
    strace -ff -y -qq -e trace=write,pwrite64,writev,pwritev -o "$dir/t" \
        "$compiler" "${ARGS[@]}" > "$dir/report.json"
    local counted
    counted=$(cat "$dir"/t.* | awk '
        match($0, /^(write|pwrite64|writev|pwritev)\([0-9]+<[^>]*>/) {
            head = substr($0, RSTART, RLENGTH)
            path = head
            sub(/^[a-z0-9]+\([0-9]+</, "", path)
            sub(/>$/, "", path)
            if (!match($0, / = [0-9]+$/)) next
            written = substr($0, RSTART + 3) + 0
            if (path ~ /^(pipe:|socket:|anon_inode:|\/dev\/)/) next
            total += written
            if (path ~ /\/fragment-[0-9]+\.ll$/) fragment += written
        }
        END { printf "%d\t%d", total, fragment }')
    local executable
    executable=$(stat -c %s "$out")
    local files=${counted%%$'\t'*}
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$config" "$phase" "$files" "${counted##*$'\t'}" \
        "$executable" "$((files + executable))" "$(grep '^{"build"' "$dir/report.json" | head -1)" \
        | tee -a "$results"
}

# One build with its wall time in seconds on a quiet process tree.
timed() {
    local config=$1 phase=$2 compiler=$3 mode=$4 cache=$5 out=$6
    arguments "$mode" "$cache" "$out"
    local began finished
    began=$(date +%s.%N)
    "$compiler" "${ARGS[@]}" > /dev/null
    finished=$(date +%s.%N)
    awk -v c="$config" -v p="$phase" -v b="$began" -v f="$finished" \
        'BEGIN { printf "timing\t%s\t%s\t%.2f\n", c, p, f - b }' | tee -a "$work/timing.tsv"
}

# Bytes: each configuration builds the original, then the edit, over its own
# fresh cache; the edit is the row that counts. A2 and C2 repeat A and C over a
# cache of their own, to tell a difference between compilers from the
# difference two builds of one compiler already have.
for entry in "A $base function" "B $base whole" "C $new function" "A2 $base function" "C2 $new function"; do
    read -r config compiler mode <<< "$entry"
    cache="$work/cache-$config"
    use "$original"
    traced "$config" cold "$compiler" "$mode" "$cache" "$work/out-$config-cold"
    use "$variant"
    traced "$config" edit "$compiler" "$mode" "$cache" "$work/out-$config-edit"
done

echo "== executables of the edited source =="
for pair in "A A2" "C C2" "A C" "A2 C2"; do
    read -r left right <<< "$pair"
    if cmp -s "$work/out-$left-edit" "$work/out-$right-edit"; then
        echo "cmp $left $right: identical"
    else
        echo "cmp $left $right: $(cmp -l "$work/out-$left-edit" "$work/out-$right-edit" | wc -l) bytes differ"
    fi
done
for pair in "A C"; do
    read -r left right <<< "$pair"
    cmp -s "$work/out-$left-cold" "$work/out-$right-cold" \
        && echo "cmp $left $right (original source): identical" \
        || echo "cmp $left $right (original source): differ"
done

# Seconds: the caches of A and C hold the edit now. Six rounds; in each, the
# two compilers take turns going first, and each does the edit and then
# restores the original.
: > "$work/timing.tsv"
use "$original"
for config in A C; do
    compiler=$base
    [ "$config" = C ] && compiler=$new
    arguments function "$work/cache-$config" "$work/out-$config-time"
    "$compiler" "${ARGS[@]}" > /dev/null
done
for round in 1 2 3 4 5 6; do
    if [ $((round % 2)) = 1 ]; then order="A C"; else order="C A"; fi
    for config in $order; do
        compiler=$base
        [ "$config" = C ] && compiler=$new
        use "$variant"
        timed "$config" "edit-$round" "$compiler" function "$work/cache-$config" "$work/out-$config-time"
        use "$original"
        timed "$config" "restore-$round" "$compiler" function "$work/cache-$config" "$work/out-$config-time"
    done
done
echo "== timing summary (rounds 2 to 6, edit and restore) =="
for config in A C; do
    awk -F'\t' -v c="$config" '$2 == c && $3 !~ /-1$/ { print $4 }' "$work/timing.tsv" | sort -n | awk -v c="$config" '
        { v[NR] = $1 }
        END { printf "%s: n=%d min=%.2f median=%.2f max=%.2f range=%.2f\n", c, NR, v[1], (NR % 2 ? v[(NR + 1) / 2] : (v[NR / 2] + v[NR / 2 + 1]) / 2), v[NR], v[NR] - v[1] }'
done
