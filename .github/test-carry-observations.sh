set -euo pipefail
study=$1
export TOOL="$study/graphs.py" PREPARE="$study/prepare.sh"
export MEASURE_CANDIDATE="$GITHUB_WORKSPACE" MEASURE_CORE=0 CARGO_TERM_COLOR=never
export MEASURE_SCRATCH="$RUNNER_TEMP/carry/base" CARRY_DUMP="$RUNNER_TEMP/carry/dump"
export CARRY_INPUTS="$RUNNER_TEMP/indexed.tsv"
failed=0
python3 -I "$TOOL" selftest || failed=1

grep -F '"depth":0,"declared":true' "$study/supplementary-sweep.jsonl" > "$RUNNER_TEMP/direct"
python3 -I "$TOOL" calibration "$RUNNER_TEMP/direct" 0 leaf
sed 's/\[0,6\]/[0,3]/g' "$RUNNER_TEMP/direct" > "$RUNNER_TEMP/shared"
cut -c1-203 "$RUNNER_TEMP/direct" "$RUNNER_TEMP/shared"
status=0
python3 -I "$TOOL" calibration "$RUNNER_TEMP/shared" 0 leaf > "$RUNNER_TEMP/proof.log" || status=$?
echo "repeated proof exit=$status"
cat "$RUNNER_TEMP/proof.log"
if [[ $status != 1 ]] || ! grep -Fq 'repeated active proof' "$RUNNER_TEMP/proof.log"; then
    failed=1
fi

awk '$1 == "indexed-store"' "$study/inputs/list.tsv" > "$CARRY_INPUTS"
WHITEFOOT_CHECK_TIMEOUT=480 bash "$PREPARE" build
WHITEFOOT_CHECK_TIMEOUT=180 bash "$PREPARE" extract
file="$CARRY_DUMP/indexed-store.jsonl"
compare_carry_dumps() {
    WHITEFOOT_CHECK_TIMEOUT=90 perl .github/run-check.pl carry-graphs python3 -I "$TOOL" dumps \
        --source "$MEASURE_SCRATCH/probe" "$@"
}
compare_carry_dumps "$file" > "$RUNNER_TEMP/original.log"
grep -E 'provenance:|failures;' "$RUNNER_TEMP/original.log"
python3 -I - "$file" "$RUNNER_TEMP/changed.jsonl" <<'PY'
import json, sys
changed = False
with open(sys.argv[1]) as src, open(sys.argv[2], "w") as out:
    for line in src:
        if not changed and "record_due_compare" in line:
            row = json.loads(line)
            if (row["kind"] == "use" and row.get("operation") == "call"
                    and row["name"] != "priority_queue_heapify" and row["phase"] == "concrete"):
                for arg in row["arguments"]:
                    if arg.get("name") == "RecordDueOrder" and arg.get("function") == "record_due_compare":
                        assert arg["source"] != arg["at"]
                        print(row["name"], row["phase"], "replace source with at", arg)
                        arg["source"] = arg["at"]
                        line = json.dumps(row) + "\n"
                        changed = True
                        break
        out.write(line)
assert changed
PY
status=0
compare_carry_dumps "$RUNNER_TEMP/changed.jsonl" > "$RUNNER_TEMP/mutant.log" || status=$?
echo "substituted source exit=$status"
grep -E 'FAIL |failures;' "$RUNNER_TEMP/mutant.log"
if [[ $status != 1 ]] || ! grep -Fq 'missing or different binding member' "$RUNNER_TEMP/mutant.log"; then
    failed=1
fi
if ((failed)); then exit 1; fi

python3 -I "$TOOL" paired "$study/nuc" 0,1 elapsed > "$RUNNER_TEMP/paired"
diff -u "$study/nuc/comparison.txt" "$RUNNER_TEMP/paired"
grep -F '"declared":true' "$study/supplementary-sweep.jsonl" > "$RUNNER_TEMP/leaf"
grep -F '"declared":false' "$study/supplementary-sweep.jsonl" > "$RUNNER_TEMP/empty"
python3 -I "$TOOL" calibration "$RUNNER_TEMP/leaf" 0,1,2,3,4,5,6,7,8 leaf > "$RUNNER_TEMP/leaf.log"
python3 -I "$TOOL" calibration "$RUNNER_TEMP/empty" 0,1,2,3,4,5,6,7,8,9,10,11,12 empty > "$RUNNER_TEMP/empty.log"
tail -n1 "$RUNNER_TEMP/leaf.log" "$RUNNER_TEMP/empty.log"
awk '$1 != "indexed-store"' "$study/inputs/list.tsv" > "$RUNNER_TEMP/small.tsv"
export CARRY_DUMP="$RUNNER_TEMP/dump-small"
WHITEFOOT_CHECK_TIMEOUT=90 CARRY_COMPARE=yes CARRY_INPUTS="$RUNNER_TEMP/small.tsv" bash "$PREPARE" extract
compare_carry_dumps "$CARRY_DUMP"/*.jsonl
for program in halo-e2e firn-test snowghost; do
    bash "$study/downstream.sh" "$program"
done
