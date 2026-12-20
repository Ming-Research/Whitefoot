# Hosted deterministic sweep. Preserve every finished row before advancing.
set -euo pipefail
export WHITEFOOT_CHECK_TIMEOUT=90
file=$CARRY_DUMP/calibration.jsonl
case "$1" in
controls)
    for depth in 0 1; do
        CARRY_CALIBRATE=$depth bash "$PREPARE" calibrate
        cp "$file" "$RUNNER_TEMP/depth-$depth"
        python3 -I "$TOOL" calibration "$file" "$depth"
    done
    CARRY_DUPLICATE=1 CARRY_CALIBRATE=1 bash "$PREPARE" calibrate
    python3 -I "$TOOL" duplicate "$RUNNER_TEMP/depth-1" "$file"
    if python3 -I "$TOOL" calibration "$file" 1 > "$RUNNER_TEMP/duplicate.log"; then
        echo "missed the extra lift"
        exit 1
    fi
    cat "$RUNNER_TEMP/duplicate.log"
    grep -F 'FAIL depth 1 declared=True pass: lift sites' "$RUNNER_TEMP/duplicate.log"
    grep -F '1 failures;' "$RUNNER_TEMP/duplicate.log"
    ;;
early)
    CARRY_CALIBRATE=2,3,4 bash "$PREPARE" calibrate
    cat "$RUNNER_TEMP/depth-0" "$RUNNER_TEMP/depth-1" "$file" > "$RUNNER_TEMP/early"
    python3 -I "$TOOL" calibration "$RUNNER_TEMP/early" 0,1,2,3,4
    ;;
five)
    CARRY_CALIBRATE=5 bash "$PREPARE" calibrate
    cat "$RUNNER_TEMP/early" "$file" > "$RUNNER_TEMP/through-five"
    python3 -I "$TOOL" calibration "$RUNNER_TEMP/through-five" 0,1,2,3,4,5
    ;;
empty|leaf)
    export CARRY_VARIANT=$1
    out="$RUNNER_TEMP/sweep-$1"
    if [[ "$1" == empty ]]; then
        grep -F '"declared":false' "$RUNNER_TEMP/through-five" > "$out"
    else
        grep -F '"declared":true' "$RUNNER_TEMP/through-five" > "$out"
    fi
    depths=0,1,2,3,4,5
    for depth in 6 7 8 9 10 11 12; do
        echo "request depth=$depth variant=$1"
        export CARRY_CALIBRATE=$depth
        status=0
        bash "$PREPARE" calibrate || status=$?
        echo "exit=$status depth=$depth variant=$1"
        if ((status != 0)); then
            cat "$file"
            python3 -I "$TOOL" calibration "$file" "$depth" "$1"
            exit "$status"
        fi
        python3 -I "$TOOL" calibration "$file" "$depth" "$1"
        cat "$file" >> "$out"
        depths="$depths,$depth"
        python3 -I "$TOOL" calibration "$out" "$depths" "$1"
    done
    ;;
*) exit 2 ;;
esac
