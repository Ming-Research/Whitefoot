#!/usr/bin/env bash
# Temporary (item 693): runs one request of the measurements `firn-build` or `firn-bytes` through the harness of
# main's measure workflow (`ci/measure.py`), on the 14900K, and writes what it measured and how long each step took as an
# annotation and a step summary; the engine runs a measurement only from main, so before the merge the branch's scripts
# are run this way. The slice is the first one (6 rounds). Removed, with .github/workflows/tmp-measure-693.yml, before the
# full check.
#
#   tmp-measure-693.sh LABEL MEASURE ARGUMENTS [gate]
#
# The environment: TM_OUT (where logs and tables go), SCRATCH, RUNNER_TEMP (the base and the twin are its `base` and
# `twin`), MEASURE_CORE, and GITHUB_STEP_SUMMARY, and CANDIDATE_DIR, the candidate's checkout where it is not the working
# directory. With `gate`, the
# timed step takes the machine's gate, as a measurement of the NUC has the machine alone.
set -uo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
out=${TM_OUT:?TM_OUT names the directory the logs go to}
mkdir -p "$out"
label=${1:?label}
measure=${2:?measure}
arguments=${3:-}
gate=${4:-}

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

# The candidate's checkout: this one, or the one the environment names (the control's).
candidate=${CANDIDATE_DIR:-.}
harness=(python3 -I "$candidate/ci/measure.py")
common=(--base "$RUNNER_TEMP/base" --twin "$RUNNER_TEMP/twin" --candidate "$candidate" --scratch "$SCRATCH" --arguments="$arguments")

started=$(date +%s)
"${harness[@]}" prepare "$measure" "${common[@]}" >"$out/$label.prepare.log" 2>&1
status=$?
prepared=$(( $(date +%s) - started ))
{
    echo "request: $label ($measure), arguments: $arguments"
    echo "prepare exit $status after $prepared s"
    grep -E 'measure-compiler|the compiler of the twin' "$out/$label.prepare.log" | cut -c1-200 || true
    if [ "$status" != 0 ]; then tail -n 40 "$out/$label.prepare.log"; fi
} | annotation "prepare $label"
if [ "$status" != 0 ]; then exit "$status"; fi

started=$(date +%s)
if [ -n "$gate" ]; then
    # shellcheck disable=SC1091
    source "$HOME/.wf-agents-runner/measure-gate.sh"
    wait_for_a_quiet_machine
fi
"${harness[@]}" time "$measure" "${common[@]}" --first 1 --rounds 6 --out "$out/$label.csv" >"$out/$label.log" 2>&1
status=$?
timed=$(( $(date +%s) - started ))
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
took_total=$(python3 -I - "$out/$label.csv" <<'PY' 2>/dev/null
import csv, sys
rows = list(csv.DictReader(open(sys.argv[1])))
rounds = max(int(r["round"]) for r in rows)
print(f"{sum(float(r['took']) for r in rows):.1f} s of runs in {rounds} rounds, {sum(float(r['took']) for r in rows) / rounds:.1f} s a round")
PY
)
{
    echo "request: $label ($measure), arguments: $arguments"
    echo "prepare took $prepared s; time exit $status after $timed s (${took_total:-no rows})"
    if [ "$status" = 0 ]; then echo "$summary"; else tail -n 60 "$out/$label.log"; fi
} | annotation "time $label"
{
    echo "### $label ($measure, $arguments): prepare $prepared s, time exit $status after $timed s"
    echo '```'
    if [ "$status" = 0 ]; then echo "$summary"; echo; cat "$out/$label.csv"; else tail -n 80 "$out/$label.log"; fi
    echo '```'
} >> "$GITHUB_STEP_SUMMARY"
exit "$status"
