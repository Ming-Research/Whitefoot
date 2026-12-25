#!/usr/bin/env bash
# What a kept Lake build directory holds, and what a build does without each
# part of it. usage: sizes.sh, at the root of a checkout whose proof/.lake was
# restored and whose proof/ sources are those it was built from.
set -euo pipefail
cd proof
pristine=$RUNNER_TEMP/pristine
cp -a .lake "$pristine"
echo "== bytes and zstd bytes by kind"
(cd .lake && find . -type f -printf '%s %P\n') > "$RUNNER_TEMP/files"
kind() { sed -E 's@^build/([^/]+)/.*/[^/.]+(\..*)$@\1 \2@; t; s@^build/([^/]+)/[^.]*(\..*)$@\1 \2@; t; s@^build/([^/]+)/.*@\1 (none)@'; }
awk '{print $2}' "$RUNNER_TEMP/files" | kind | paste -d' ' <(awk '{print $1}' "$RUNNER_TEMP/files") - > "$RUNNER_TEMP/kinds"
awk '{k=$2" "$3; n[k]++; s[k]+=$1} END {for (k in s) print s[k], n[k], k}' "$RUNNER_TEMP/kinds" | sort -rn > "$RUNNER_TEMP/sums"
while read -r bytes count dir ext; do
    packed=$( (cd .lake && awk -v d="$dir" -v e="$ext" 'NR==FNR{split($0,a," "); if (a[2]==d && a[3]==e) w[FNR]=1; next} FNR in w {sub(/^[0-9]+ /,""); print}' "$RUNNER_TEMP/kinds" "$RUNNER_TEMP/files" | tr '\n' '\0' | xargs -0 cat) | zstd -q -T0 | wc -c)
    echo "$dir $ext files=$count bytes=$bytes zstd=$packed"
done < <(head -20 "$RUNNER_TEMP/sums")
tar -C . -cf - .lake | zstd -q -T0 | wc -c | sed 's/^/whole zstd=/'
targets() { lake build --wfail && lake build coverage theorems conformance runs syntax; }
measure() {
    local label=$1 began status=0
    shift
    rm -rf .lake && cp -a "$pristine" .lake
    "$@"
    tar -C . -cf - .lake | zstd -q -T0 | wc -c | sed "s/^/$label: kept zstd=/"
    began=$(date +%s)
    targets > "$RUNNER_TEMP/$label.log" 2>&1 || status=$?
    echo "$label: status=$status seconds=$(($(date +%s) - began)) built=$(grep -c ' Built ' "$RUNNER_TEMP/$label.log" || true) replayed=$(grep -c ' Replayed ' "$RUNNER_TEMP/$label.log" || true)"
    { grep ' Built ' "$RUNNER_TEMP/$label.log" || true; } | sed -E 's/.* Built ([^ ]+).*/\1/' | head -8 | tr '\n' ' '; echo
}
del() { find .lake/build -type f -regextype posix-extended -regex "$1" -delete; }
echo "== the olean files compressed harder before the cache compresses them"
(cd .lake && find . -name '*.olean' -print0 | sort -z | xargs -0 tar -cf "$RUNNER_TEMP/olean.tar")
for level in 3 9 15 19; do
    began=$(date +%s%3N)
    bytes=$(zstd -q -T0 -$level --long=27 -c "$RUNNER_TEMP/olean.tar" | tee "$RUNNER_TEMP/olean.zst" | wc -c)
    packed=$(date +%s%3N)
    zstd -q -d --long=27 -c "$RUNNER_TEMP/olean.zst" > /dev/null
    echo "olean level=$level bytes=$bytes compress_ms=$((packed - began)) decompress_ms=$(($(date +%s%3N) - packed))"
done
rm "$RUNNER_TEMP/olean.tar" "$RUNNER_TEMP/olean.zst"
measure nothing true
measure no-bin del '.*/build/bin/.*'
measure no-native-libs del '.*\.(so|a)'
measure no-objects del '.*\.(o|o\.export|o\.noexport)'
measure no-bin-libs del '.*(/build/bin/.*|\.(so|a))'
measure no-ilean del '.*\.ilean(\.hash)?'
