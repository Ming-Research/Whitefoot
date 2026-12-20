# Run in the base checkout during a manual pilot. Reconstruct the trial
# entry in scratch, then read the two unmodified downloads together.
set -euo pipefail
input="$MEASURE_CANDIDATE/research/experiments/generic-expansion"
run=50558391115
dest="$MEASURE_SCRATCH/replay"
mkdir -p "$dest/measure" "$dest/download"
cp measure/firn-check-time "$dest/measure/"
cd "$dest"
git apply "$input/measurement.patch"
test "$(git hash-object measure/firn-check-time)" = c43aa622717b3fb1fe75b2889bfac7d16d72c86a
cd "$input/delivered/$run"
sha256sum --check - <<'HASHES'
2b22db22f5beabae92a1017622d21f01d030f12a69fefbd81411cd6011ac5691  measurement.zip
21400d7ce57471cb924de8b6ef2a35193883334eda5af4c72e3676ef00ff7703  measurement-details.zip
HASHES
for archive in measurement.zip measurement-details.zip; do
  python3 -I -B -m zipfile -e "$archive" "$dest/download"
done
read_expansion_download() {
  python3 -I -B "$input/evidence.py" check-download "$dest/download" "$run" \
    4fa0358637bf53aa952273983f44fec66630fa46 730ac6c44e341462e82e1a74bf98ec97fc8da688 \
    1 6 expansion-probe
}
read_expansion_download
python3 -I -B "$input/download_controls.py" "$dest/download"
# Negative control on a scratch copy of this slice. Retain both leaf
# sites, the key inventory and every row count. Only change main's call.
sed -i 's/\["call",56,"main","fork",2,0\]/["call",56,"main","leaf",2,1]/' "$dest/download/expansion-candidate.jsonl"
if read_expansion_download 2>"$dest/error"; then
  echo "accepted a replacement for the main to fork request" >&2
  exit 1
fi
grep -F "request: missing (56, 'main', 'fork', 2, 0)" "$dest/error"
