#!/usr/bin/env bash
# Exercise the real measurement harness and the workflow's post-timing collector
# with one piece and two rounds. No compiler, runner cache or research input is needed.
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
"${harness[@]}" time probe "${checkouts[@]}" --first 1 --rounds 2 --out "$work/measurement.csv"
# The harness's CLI contract fixes the header, three-side rotation and metric rows.
# Compare those fields to the fixture and check the elapsed time independently.
python3 -I - "$work/measurement.csv" <<'PY'
import csv
import math
import sys

with open(sys.argv[1], newline="", encoding="utf-8") as source:
    rows = csv.reader(source)
    assert next(rows) == ["side", "round", "piece", "took", "wall"]
    expected = [
        ("base", "1"), ("twin", "1"), ("candidate", "1"),
        ("twin", "2"), ("candidate", "2"), ("base", "2"),
    ]
    observed = []
    for side, round_number, piece, took, wall in rows:
        assert piece == "sample" and float(wall) == 1
        seconds = float(took)
        assert math.isfinite(seconds) and seconds > 0
        observed.append((side, round_number))
    assert observed == expected, observed
PY
cp "$work/measurement.csv" "$work/original.csv"

scratch="$work/scratch/probe"
printf 'phase\000data\377' > "$scratch/details/-phase data.bin"
printf 'ordinary scratch\n' > "$scratch/build.log"
printf 'hidden scratch\n' > "$scratch/details/.hidden.log"
printf 'invalid artifact filename\n' > "$scratch/details/counts:legacy.tsv"
ln -s "$scratch/build.log" "$scratch/details/linked.log"
mkdir "$scratch/details/nested"
printf 'nested scratch\n' > "$scratch/details/nested/output.log"

collector="$root/.github/stage-measurement-details.sh"
[[ -f "$collector" ]] || fail 'successful measurement has no details collector'
bash "$collector" "$scratch" "$work/artifact"
cmp "$work/original.csv" "$work/measurement.csv" || fail 'collection changed the timing CSV'
[[ -d "$work/artifact" ]] || fail 'collection omitted the details artifact'
printf '%s\n' "$work/artifact/-phase data.bin" "$work/artifact/counts.tsv" > "$work/expected-files"
find "$work/artifact" -mindepth 1 -print | LC_ALL=C sort > "$work/staged-files"
diff -u "$work/expected-files" "$work/staged-files" || fail 'collection staged a different set of files'
cmp "$scratch/details/-phase data.bin" "$work/artifact/-phase data.bin" || fail 'collection changed the binary detail'
{
    for side in base twin candidate; do printf '%s\tprepare\t7\n' "$side"; done
    for side in base twin candidate; do printf '%s\ttime\t1\tsample\t11\n' "$side"; done
    for side in twin candidate base; do printf '%s\ttime\t2\tsample\t11\n' "$side"; done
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

# Every character the pinned upload-artifact action rejects in a file path
# (@actions/artifact path-and-artifact-name-validation: " : < > | * ? CR LF) must make the
# collector skip that file, and names with other punctuation must still be staged.
mkdir -p "$work/chars/details"
rejected=('"' ':' '<' '>' '|' '*' '?' $'\r' $'\n')
for ch in "${rejected[@]}"; do
    printf 'x\n' > "$work/chars/details/bad${ch}name"
done
for ok in 'a[b]' 'a b' "a'b" 'a\\b' 'a$b' 'a;b' 'a&b' 'a(b)' 'a,b' 'a=b'; do
    printf 'ok\n' > "$work/chars/details/$ok"
done
bash "$collector" "$work/chars" "$work/chars-artifact" > "$work/chars-output"
[[ $(grep -c '^::warning' "$work/chars-output") == ${#rejected[@]} ]] || fail 'each rejected file name must produce one warning'
for ch in "${rejected[@]}"; do
    [[ ! -e "$work/chars-artifact/bad${ch}name" ]] || fail "a file name with a rejected character was staged"
done
[[ $(find "$work/chars-artifact" -type f | wc -l) -eq 10 ]] || fail 'valid file names with other punctuation must all be staged'

# The workflow's file selection applies even if Bash starts with other glob options.
# See the Bash Reference Manual, "The Shopt Builtin" and "Bash Startup Files".
mkdir -p "$work/hidden/details"
printf 'hidden scratch\n' > "$work/hidden/details/.hidden.log"
printf 'shopt -s dotglob\n' > "$work/dotglob-settings"
printf 'shopt -s failglob\n' > "$work/failglob-settings"
glob_failures=0
if ! env BASH_ENV="$work/dotglob-settings" bash "$collector" "$work/hidden" "$work/dotglob-artifact" ||
    [[ -e "$work/dotglob-artifact" ]]; then
    echo 'test-measurement-details: a directory containing only hidden details must be skipped with dotglob enabled' >&2
    glob_failures=1
fi
if ! env BASH_ENV="$work/failglob-settings" bash "$collector" "$work/empty" "$work/failglob-artifact" ||
    [[ -e "$work/failglob-artifact" ]]; then
    echo 'test-measurement-details: an empty details directory must be skipped with failglob enabled' >&2
    glob_failures=1
fi
exit "$glob_failures"
