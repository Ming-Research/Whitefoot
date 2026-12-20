# Run in the base checkout during a manual pilot. Reconstruct the trial
# entries in scratch, then read the unmodified downloads of each slice.
set -euo pipefail
input="$MEASURE_CANDIDATE/research/experiments/generic-expansion"
dest="$MEASURE_SCRATCH/replay"
mkdir -p "$dest/measure"
cp measure/firn-check-time "$dest/measure/"
cd "$dest"
# The entry of run 50558391115, then the one that also replays in base
# preparation, which runs 50592066403 and 50612687862 used.
git apply "$input/measurement.patch"
test "$(git hash-object measure/firn-check-time)" = c43aa622717b3fb1fe75b2889bfac7d16d72c86a
git apply << 'PATCH'
--- a/measure/firn-check-time
+++ b/measure/firn-check-time
@@ -218,2 +218,5 @@
       python3 -I -B "$expansion/evidence.py" self-test
+      if [ "$MEASURE_SIDE" = base ]; then
+        perl .github/run-check.pl expansion-replay bash "$expansion/replay.sh"
+      fi
     fi
PATCH
test "$(git hash-object measure/firn-check-time)" = 84c1ff3b872ac30a18f755e3f9a1b441887cfaf6

# Unpack one slice's two archives into a directory of its own.
unpack() {
  mkdir "$dest/download-$1"
  for archive in measurement.zip measurement-details.zip; do
    python3 -I -B -m zipfile -e "$input/delivered/$1/$archive" "$dest/download-$1"
  done
}

cd "$input/delivered"
sha256sum --check - <<'HASHES'
2b22db22f5beabae92a1017622d21f01d030f12a69fefbd81411cd6011ac5691  50558391115/measurement.zip
21400d7ce57471cb924de8b6ef2a35193883334eda5af4c72e3676ef00ff7703  50558391115/measurement-details.zip
f40b99d337094b0724884c766e6f4e8fa858fce20c0bde13f9d1b61b467715be  50592066403/measurement.zip
7c1e51b0c7070ebf32c951107821938429f6f39c795c7943c6523e4edb238967  50592066403/measurement-details.zip
e5217b4d7f246a695a789b31cf8944e8a1eace05cb1b93efa8af84c1e231c00f  50612687862/measurement.zip
11c4382cb989e9f0d843334746437d9e728bc657801fe28796812619277015b7  50612687862/measurement-details.zip
HASHES

run=50558391115
unpack $run
read_expansion_download() {
  python3 -I -B "$input/evidence.py" check-download "$dest/download-$run" "$run" \
    4fa0358637bf53aa952273983f44fec66630fa46 730ac6c44e341462e82e1a74bf98ec97fc8da688 \
    1 6 expansion-probe
}
read_expansion_download
python3 -I -B "$input/download_controls.py" "$dest/download-$run"
# Negative control on a scratch copy of this slice. Retain both leaf
# sites, the key inventory and every row count. Only change main's call.
sed -i 's/\["call",56,"main","fork",2,0\]/["call",56,"main","leaf",2,1]/' "$dest/download-$run/expansion-candidate.jsonl"
if read_expansion_download 2>"$dest/error"; then
  echo "accepted a replacement for the main to fork request" >&2
  exit 1
fi
grep -F "request: missing (56, 'main', 'fork', 2, 0)" "$dest/error"

# The two slices of the probe whose observer records each request kind at
# its compiler entry point, with event counts per request.
for slice in 50592066403:1 50612687862:7; do
  unpack "${slice%:*}"
  python3 -I -B "$input/evidence.py" check-download "$dest/download-${slice%:*}" "${slice%:*}" \
    b3d4e3dd7ac56781697ef654236d682bb17e68c1 24fd8ba394b540c272078bb6dd4beafe12a6c010 \
    "${slice#*:}" 6 expansion-probe
  echo "check-download ${slice%:*}: accepted"
done
python3 -I -B "$input/download_controls.py" "$dest/download-50592066403" requests
