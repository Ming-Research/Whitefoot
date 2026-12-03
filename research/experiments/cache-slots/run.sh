#!/usr/bin/env bash
# Builds apps/firn with `--cache` once cold and then after a number of one-line
# edits, with two compilers on the same runner, and prints for each build its
# wall and processor time, the size of the cache families that grow, and
# whether the two compilers' executables are equal. Explicitly requested
# research, never a gate; the question and the criterion are in README.md.
#
#   run.sh BASE_COMPILER CANDIDATE_COMPILER EDITS SCRATCH_DIRECTORY
#
# Each compiler builds a copy of the program of its own, into a cache of its
# own, and the two builds of one edit run one after the other, the order
# alternating from edit to edit. The edit changes the first byte of one text
# constant of the connection module, so the emitted module and the program
# object differ at every step. Output is tab-separated, one row for each
# compiler and edit.
set -euo pipefail

base=$1
candidate=$2
edits=$3
scratch=$4
here=$(cd "$(dirname "$0")" && pwd)
repository=$(cd "$here/../../.." && pwd)

mkdir -p "$scratch"
TIMEFORMAT='%R %U %S'

# Bytes held under a directory, 0 when there is none.
bytes() {
    if [ -d "$1" ]; then du -sb "$1" | cut -f1; else echo 0; fi
}

# One timed build of one compiler: prints its row.
build() {
    local label=$1 compiler=$2 step=$3
    local program=$scratch/$label/firn cache=$scratch/$label/cache
    local executable=$scratch/$label/out-$step
    mkdir -p "$scratch/$label"
    if [ ! -d "$program" ]; then cp -R "$repository/apps/firn" "$program"; fi
    sed -i "s/^const text_noproto: Array<u8, 36> =\[[0-9]*_u8,/const text_noproto: Array<u8, 36> =[$((78 + step))_u8,/" \
        "$program/commands/connection.wf"
    local timing=$scratch/$label/timing log=$scratch/$label/log
    { time "$compiler" --graph "$program/modules.wfg" --entry firn \
        --cache "$cache" --report -o "$executable" > "$log" 2>&1; } 2> "$timing"
    read -r wall user system < "$timing"
    local report
    report=$(grep '^{"build":' "$log" || true)
    local reused compiled
    reused=$(printf '%s' "$report" | sed -n 's/.*"module_reused":\([a-z]*\).*/\1/p')
    compiled=$(printf '%s' "$report" | sed -n 's/.*"objects_compiled":\([0-9]*\).*/\1/p')
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$label" "$step" "$wall" "$user" "$system" \
        "$(bytes "$cache/entry-modules")" "$(bytes "$cache/program-objects")" "$(bytes "$cache")" \
        "${reused:-?}" "${compiled:-?}"
}

printf 'compiler\tedit\twall_s\tuser_s\tsystem_s\tentry_modules_bytes\tprogram_objects_bytes\tcache_bytes\tmodule_reused\tobjects_compiled\n'
for step in $(seq 0 "$edits"); do
    if [ $((step % 2)) -eq 0 ]; then
        build base "$base" "$step"
        build candidate "$candidate" "$step"
    else
        build candidate "$candidate" "$step"
        build base "$base" "$step"
    fi
    if cmp -s "$scratch/base/out-$step" "$scratch/candidate/out-$step"; then
        printf 'equal\t%s\n' "$step"
    else
        printf 'DIFFERENT\t%s\n' "$step"
    fi
done
