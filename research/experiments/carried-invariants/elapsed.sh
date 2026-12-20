# Preparation only. A hosted smoke test compares inputs and results
# without starting the timer. The NUC request uses the same two builds.
set -euo pipefail
mode=$1
case "$mode" in
    smoke) unset CARRY_ELAPSED ;;
    elapsed) export CARRY_ELAPSED=1 ;;
    *) exit 2 ;;
esac
study=$MEASURE_CANDIDATE/research/experiments/carried-invariants
scratch=$MEASURE_SCRATCH
details=$scratch/../details
mkdir -p "$details"
export CARRY_CALIBRATE=0,1
export CARRY_VARIANT=both
unset CARRY_BATCH_PLAN
for side in meter plain; do
    export CARRY_ALLOCATOR=$side
    export MEASURE_SCRATCH=$scratch/$side
    export CARRY_DUMP=$MEASURE_SCRATCH/rows
    WHITEFOOT_CHECK_TIMEOUT=600 bash "$study/prepare.sh" build
    if [[ "$side" == plain && "$mode" == elapsed ]]; then
        CARRY_BATCH_PLAN=$(python3 -I "$study/graphs.py" batches "$details/meter.jsonl")
        export CARRY_BATCH_PLAN
    fi
    WHITEFOOT_CHECK_TIMEOUT=120 bash "$study/prepare.sh" calibrate
    cp "$CARRY_DUMP/calibration.jsonl" "$details/$side.jsonl"
    for input in "$CARRY_DUMP"/fork-*.wf; do
        if [[ "$side" == meter ]]; then
            cp "$input" "$details/"
        else
            cmp "$input" "$details/$(basename "$input")"
        fi
    done
done
python3 -I "$study/graphs.py" paired "$details" "$CARRY_CALIBRATE" "$mode" | tee "$details/comparison.txt"
(
    cd "$study"
    sha256sum *.rs *.sh probe.patch graphs.py pilot.wf > "$details/instruments.sha256"
)
(
    cd "$details"
    {
        echo "run=$GITHUB_RUN_ID"
        echo "commit=$(git -C "$MEASURE_CANDIDATE" rev-parse HEAD)"
        echo "mode=$mode depths=$CARRY_CALIBRATE core=$MEASURE_CORE"
        echo "phase=base-prepare piece=carry-pilot"
        cat "$MEASURE_SCRATCH/probe/rust-toolchain.toml"
        grep -m 1 'model name' /proc/cpuinfo
    } > slice.txt
    sha256sum slice.txt instruments.sha256 fork-*.wf *.jsonl comparison.txt > files.sha256
    cat slice.txt files.sha256 instruments.sha256
    cat meter.jsonl plain.jsonl
)
