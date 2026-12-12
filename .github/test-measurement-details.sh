#!/usr/bin/env bash
# Exercise the real measurement harness and the workflow's post-timing collector
# with one piece and one round. No compiler, runner cache or research input is needed.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

mkdir -p "$work/base" "$work/twin" "$work/candidate/measure"
cat > "$work/candidate/measure/probe" <<'MEASUREMENT'
set -euo pipefail
details=$MEASURE_SCRATCH/../details
case "$MEASURE_PHASE" in
    pieces) printf 'sample\n' > "$MEASURE_ROWS" ;;
    prepare)
        mkdir -p "$details"
        printf '%s\tprepare\t7\n' "$MEASURE_SIDE" >> "$details/counts.tsv"
        ;;
    time)
        printf '%s\ttime\t%s\t%s\t11\n' "$MEASURE_SIDE" "$MEASURE_ROUND" "$MEASURE_PIECE" >> "$details/counts.tsv"
        printf 'wall,1\n' > "$MEASURE_ROWS"
        ;;
esac
MEASUREMENT

harness=(python3 -I "$root/ci/measure.py")
checkouts=(--base "$work/base" --twin "$work/twin" --candidate "$work/candidate" --scratch "$work/scratch")
"${harness[@]}" prepare probe "${checkouts[@]}"
"${harness[@]}" time probe "${checkouts[@]}" --first 1 --rounds 1 --out "$work/measurement.csv"
cp "$work/measurement.csv" "$work/original.csv"

scratch="$work/scratch/probe"
printf 'ordinary scratch\n' > "$scratch/build.log"
ln -s "$scratch/build.log" "$scratch/details/linked.log"
mkdir "$scratch/details/nested"
printf 'nested scratch\n' > "$scratch/details/nested/output.log"

collector="$root/.github/stage-measurement-details.sh"
if [[ ! -f "$collector" ]]; then
    echo 'test-measurement-details: successful measurement has no details collector' >&2
    exit 1
fi
bash "$collector" "$scratch" "$work/artifact"
cmp "$work/original.csv" "$work/measurement.csv"
test "$(find "$work/artifact" -mindepth 1 -print)" = "$work/artifact/counts.tsv"
{
    for side in base twin candidate; do printf '%s\tprepare\t7\n' "$side"; done
    for side in base twin candidate; do printf '%s\ttime\t1\tsample\t11\n' "$side"; done
} > "$work/expected.tsv"
diff -u "$work/expected.tsv" "$work/artifact/counts.tsv"

mkdir "$work/ordinary"
bash "$collector" "$work/ordinary" "$work/empty-artifact"
test ! -e "$work/empty-artifact"
ln -s "$scratch/details" "$work/ordinary/details"
bash "$collector" "$work/ordinary" "$work/linked-artifact"
test ! -e "$work/linked-artifact"
