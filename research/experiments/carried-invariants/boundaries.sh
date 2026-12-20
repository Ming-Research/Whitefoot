# The generator, extraction, graph comparisons and mutation share one job.
set -euo pipefail
export CARRY_DUMP=$RUNNER_TEMP/transitions
export CARRY_INPUTS=$RUNNER_TEMP/transitions.tsv
python3 -I "$STUDY/transitions.py" generate "$CARRY_DUMP" > "$CARRY_INPUTS"
WHITEFOOT_CHECK_TIMEOUT=120 CARRY_COMPARE=yes bash "$PREPARE" extract
python3 -I "$TOOL" dumps --source "$MEASURE_SCRATCH/probe" "$CARRY_DUMP"/*.jsonl
python3 -I "$STUDY/transitions.py" compare "$CARRY_DUMP"
mkdir "$RUNNER_TEMP/altered"
cp "$CARRY_DUMP"/*.jsonl "$RUNNER_TEMP/altered/"
sed 's/"path":\[0\]/"path":[1]/g' "$CARRY_DUMP/boundary-00-whole.jsonl" > "$RUNNER_TEMP/altered/boundary-00-whole.jsonl"
if python3 -I "$STUDY/transitions.py" compare "$RUNNER_TEMP/altered" > "$RUNNER_TEMP/altered.log" 2>&1; then
    exit 1
fi
grep -F 'ValueError: boundary-00-whole' "$RUNNER_TEMP/altered.log"
