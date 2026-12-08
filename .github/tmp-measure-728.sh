#!/usr/bin/env bash
# Temporary (item 728): runs one request of the measurement `fast-check` through the harness of the measure workflow
# (`ci/measure.py`), on the NUC, and writes what it measured and how long each step took as an annotation and a step
# summary; the engine runs a measurement only from main, so before the merge the branch's script is run this way. Removed,
# with .github/workflows/tmp-measure-728.yml, before the full check.
#
#   tmp-measure-728.sh LABEL ARGUMENTS PIECES ROUNDS [EXPECTED_FAILURE]
#
# PIECES is the pieces the request measures, apart by spaces, empty for every piece; ROUNDS is how many rounds to time,
# 0 for the prepare phase alone. With EXPECTED_FAILURE the request must fail and its output must hold that text: this is
# how a refusal is shown. The environment: TM_OUT (where logs and tables go), SCRATCH, RUNNER_TEMP (the base and the twin
# are its `base` and `twin`), MEASURE_CORE and GITHUB_STEP_SUMMARY; BASE_DIR, TWIN_DIR and CANDIDATE_DIR name another
# checkout for a side. It runs on the NUC, which only measurements use, and takes no gate.
set -uo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
out=${TM_OUT:?TM_OUT names the directory the logs go to}
mkdir -p "$out"
label=${1:?label}
arguments=${2:-}
pieces=${3:-}
rounds=${4:-1}
expected=${5:-}
measure=fast-check

# One annotation of 18 lines each, so that a long table is not cut off: GitHub keeps 10 of a kind to a step.
annotation() {
    awk -v title="$1" '
        function flush() {
            if (n) {
                gsub(/%/, "%25", buf); gsub(/\r/, "", buf); gsub(/\n/, "%0A", buf)
                printf "::notice title=%s %d::%s\n", title, ++part, buf
                n = 0; buf = ""
            }
        }
        { buf = buf (n ? "\n" : "") $0; n++; if (n >= 18) flush() }
        END { flush() }'
}

candidate=${CANDIDATE_DIR:-.}
base=${BASE_DIR:-$RUNNER_TEMP/base}
twin=${TWIN_DIR:-$RUNNER_TEMP/twin}
harness=(python3 -I "$GITHUB_WORKSPACE/ci/measure.py")
common=(--base "$base" --twin "$twin" --candidate "$candidate" --scratch "$SCRATCH" --arguments="$arguments" --pieces="$pieces")

# The engine's own measurements run on this machine too, and this job is not one of them, so the engine does not keep them
# apart: before each harness call the job waits until no other `ci/measure.py` prepare or time is running, so as not to
# disturb its timing nor the other's. The wait is bounded and counted in the annotation.
others() { pgrep -f 'ci/measure\.py (prepare|time) ' || true; }
waited=0
wait_for_others() {
    while [ -n "$(others)" ] && [ "$waited" -lt 5400 ]; do
        sleep 30
        waited=$((waited + 30))
    done
}

# What each side said of the machine and its warm entry, in the file `facts` of its scratch directory.
facts() {
    for side in base twin candidate; do
        [ -f "$SCRATCH/$measure/$side/facts" ] || continue
        sed "s/^/[$side] /" "$SCRATCH/$measure/$side/facts"
    done
    rm -f "$SCRATCH/$measure"/*/facts
}

wait_for_others
started=$(date +%s)
"${harness[@]}" prepare "$measure" "${common[@]}" > "$out/$label.prepare.log" 2>&1
status=$?
prepared=$(($(date +%s) - started))
{
    echo "request: $label ($measure), arguments: '$arguments', pieces: '${pieces:-all}', rounds: $rounds"
    echo "prepare exit $status after $prepared s (waited $waited s for other measurements)"
    facts | cut -c1-260
    if [ "$status" != 0 ]; then tail -n 25 "$out/$label.prepare.log" | cut -c1-300; fi
} | annotation "prepare $label"

if [ -n "$expected" ] && [ "$status" != 0 ]; then
    if grep -qF -- "$expected" "$out/$label.prepare.log"; then
        echo "The request was refused in its prepare phase, as expected: $expected" | annotation "expected refusal $label"
        exit 0
    fi
    echo "::error::the request $label failed in its prepare phase without saying '$expected'"
    exit 1
fi
if [ "$status" != 0 ]; then exit "$status"; fi
if [ -n "$expected" ] && [ "$rounds" -eq 0 ]; then
    echo "::error::the request $label should have failed with '$expected' in its prepare phase, and did not"
    exit 1
fi
if [ "$rounds" -eq 0 ]; then
    {
        echo "### $label ($measure, '$arguments'): prepare $prepared s"
        echo '```'
        cat "$out/$label.prepare.log"
        echo '```'
    } >> "$GITHUB_STEP_SUMMARY"
    exit 0
fi

wait_for_others
started=$(date +%s)
"${harness[@]}" time "$measure" "${common[@]}" --first 1 --rounds "$rounds" --out "$out/$label.csv" > "$out/$label.log" 2>&1
status=$?
timed=$((($(date +%s) - started)))
if [ -n "$expected" ]; then
    if [ "$status" != 0 ] && grep -qF -- "$expected" "$out/$label.log"; then
        {
            echo "The request was refused in its time phase, as expected, after $timed s: $expected"
            tail -n 12 "$out/$label.log" | cut -c1-300
        } | annotation "expected refusal $label"
        exit 0
    fi
    echo "::error::the request $label should have failed with '$expected' in its time phase, and its time exit is $status"
    tail -n 30 "$out/$label.log"
    exit 1
fi
summary=$(python3 -I - "$out/$label.csv" <<'PY' 2>&1
import csv, statistics, sys
try:
    rows = list(csv.DictReader(open(sys.argv[1])))
except OSError as why:
    print("no table:", why); sys.exit(0)
metrics = [c for c in rows[0] if c not in ("side", "round", "piece", "took")]
pieces = list(dict.fromkeys(r["piece"] for r in rows))
for piece in pieces:
    for metric in metrics:
        cell = {}
        for r in rows:
            if r["piece"] == piece:
                cell.setdefault(r["side"], {})[int(r["round"])] = float(r[metric])
        med = {side: statistics.median(v.values()) for side, v in cell.items()}
        def ratios(side):
            return [cell[side][k] / cell["base"][k] for k in cell["base"] if cell["base"][k] > 0 and k in cell[side]]
        parts = []
        for side in ("twin", "candidate"):
            r = ratios(side)
            parts.append(f"{side}/base {statistics.median(r):.4f} [{min(r):.4f}..{max(r):.4f}]" if r else f"{side}/base none")
        print(f"{piece} {metric}: base {med['base']:.6g}, twin {med['twin']:.6g}, candidate {med['candidate']:.6g}; " + "; ".join(parts))
PY
)
{
    echo "request: $label ($measure), arguments: '$arguments', pieces: '${pieces:-all}', rounds: $rounds"
    echo "prepare took $prepared s; time exit $status after $timed s"
    if [ "$status" = 0 ]; then echo "$summary"; else tail -n 60 "$out/$label.log" | cut -c1-300; fi
} | annotation "time $label"
{
    echo "### $label ($measure, '$arguments'): prepare $prepared s, time exit $status after $timed s"
    echo '```'
    if [ "$status" = 0 ]; then echo "$summary"; echo; cat "$out/$label.csv"; else tail -n 80 "$out/$label.log"; fi
    echo '```'
} >> "$GITHUB_STEP_SUMMARY"
exit "$status"
