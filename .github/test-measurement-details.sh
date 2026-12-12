#!/usr/bin/env bash
# Exercise the real measurement harness and the workflow's post-timing collector
# with one piece and one round. No compiler, runner cache or research input is needed.
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

fail() {
    echo "test-measurement-details: $*" >&2
    exit 1
}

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
printf 'hidden scratch\n' > "$scratch/details/.hidden.log"
ln -s "$scratch/build.log" "$scratch/details/linked.log"
mkdir "$scratch/details/nested"
printf 'nested scratch\n' > "$scratch/details/nested/output.log"

collector="$root/.github/stage-measurement-details.sh"
[[ -f "$collector" ]] || fail 'successful measurement has no details collector'
bash "$collector" "$scratch" "$work/artifact"
cmp "$work/original.csv" "$work/measurement.csv" || fail 'collection changed the timing CSV'
[[ -d "$work/artifact" ]] || fail 'collection omitted the details artifact'
[[ "$(find "$work/artifact" -mindepth 1 -print)" == "$work/artifact/counts.tsv" ]] || fail 'collection staged unexpected files'
{
    for side in base twin candidate; do printf '%s\tprepare\t7\n' "$side"; done
    for side in base twin candidate; do printf '%s\ttime\t1\tsample\t11\n' "$side"; done
} > "$work/expected.tsv"
diff -u "$work/expected.tsv" "$work/artifact/counts.tsv" || fail 'collection changed the details TSV'

mkdir "$work/ordinary"
bash "$collector" "$work/ordinary" "$work/absent-artifact"
[[ ! -e "$work/absent-artifact" ]] || fail 'measurement without details staged an artifact'
mkdir -p "$work/empty/details"
bash "$collector" "$work/empty" "$work/empty-artifact"
[[ ! -e "$work/empty-artifact" ]] || fail 'empty details directory staged an artifact'
ln -s "$scratch/details" "$work/ordinary/details"
bash "$collector" "$work/ordinary" "$work/linked-artifact"
[[ ! -e "$work/linked-artifact" ]] || fail 'collection followed a linked details directory'
