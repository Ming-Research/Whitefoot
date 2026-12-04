#!/usr/bin/env bash
# Temporary (item 693): runs the measurements `firn-build` and `firn-bytes` through their real scripts, as their
# workflows (.github/workflows/measure.yml and measure-bytes.yml) do, since a work's own workflow runs only from main.
# It differs in what a workflow cannot say of itself: the commit and the base are fixed by the temporary workflow, the
# harness is the branch's, and each request writes its result as an annotation, which a person without the run's logs
# can read. Removed, with .github/workflows/tmp-measure-693.yml, before the full check.
#
#   tmp-measure-693.sh prepare LABEL ARGUMENTS      the untimed step of a timing request
#   tmp-measure-693.sh time LABEL ARGUMENTS         the timed step, in the machine's gate
#   tmp-measure-693.sh bytes LABEL ARGUMENTS        the measurement of bytes
#
# The environment: TM_OUT (where logs and tables go), SCRATCH, RUNNER_TEMP (the base and the twin are its `base` and
# `twin`), and GITHUB_STEP_SUMMARY. The working directory is the candidate's checkout.
set -uo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
out=${TM_OUT:?TM_OUT names the directory the logs go to}
mkdir -p "$out"
mode=${1:?mode}
label=${2:?label}
arguments=${3:-}

# annotation TITLE: the standard input as one annotation, its lines kept.
annotation() {
    printf '::notice title=%s::%s\n' "$1" "$(sed ':a;N;$!ba;s/%/%25/g;s/\r//g;s/\n/%0A/g')"
}

tail_of() { tail -n "${2:-40}" "$1"; }

case "$mode" in
prepare)
    started=$(date +%s)
    python3 -I .github/measure.py prepare firn-build --base "$RUNNER_TEMP/base" --twin "$RUNNER_TEMP/twin" \
        --candidate . --scratch "$SCRATCH" --arguments="$arguments" >"$out/$label.prepare.log" 2>&1
    status=$?
    {
        echo "request: $label, arguments: $arguments"
        echo "prepare exit $status after $(( $(date +%s) - started )) s"
        echo "compilers: $(cut -c1-240 "$out/$label.prepare.log" | grep 'compiler of the twin' || echo 'no line about the twin')"
        if [ "$status" != 0 ]; then tail_of "$out/$label.prepare.log" 40; fi
    } | annotation "prepare $label"
    exit "$status"
    ;;
time)
    pairs=$(python3 -I .github/measure-firn.py arguments firn-build "$arguments") || exit 1
    started=$(date +%s)
    python3 -I .github/measure.py time firn-build --base "$RUNNER_TEMP/base" --twin "$RUNNER_TEMP/twin" \
        --candidate . --scratch "$SCRATCH" --arguments="$arguments" --pairs "$pairs" \
        --out "$out/$label.csv" >"$out/$label.log" 2>&1
    status=$?
    seconds=$(( $(date +%s) - started ))
    {
        echo "request: $label, arguments: $arguments, pairs: $pairs"
        echo "timing exit $status after $seconds s (what the gate is held for, once it is taken)"
        if [ "$status" = 0 ]; then
            grep -E 'by the clock' "$out/$label.log" || true
            grep -E ',median,' "$out/$label.csv" | grep -E ',(wall|cold-build|cold-check|none|edit-[a-z-]+|[a-z-]+-(front-end|split|compile|link)),' || true
        else
            tail_of "$out/$label.log" 60
        fi
    } | annotation "time $label"
    {
        echo "### time $label ($arguments), exit $status after $seconds s"
        echo '```'
        if [ -f "$out/$label.csv" ]; then cat "$out/$label.csv"; else tail_of "$out/$label.log" 80; fi
        echo '```'
    } >> "$GITHUB_STEP_SUMMARY"
    exit "$status"
    ;;
bytes)
    started=$(date +%s)
    python3 -I .github/measure-firn.py bytes --base "$RUNNER_TEMP/base" --candidate . \
        --scratch "$SCRATCH/firn-build" --arguments "$arguments" --out "$out/$label.csv" >"$out/$label.log" 2>&1
    status=$?
    seconds=$(( $(date +%s) - started ))
    {
        echo "request: $label, arguments: $arguments"
        echo "bytes exit $status after $seconds s"
        if [ "$status" = 0 ]; then cat "$out/$label.csv"; else tail_of "$out/$label.log" 60; fi
    } | annotation "bytes $label"
    {
        echo "### bytes $label ($arguments), exit $status after $seconds s"
        echo '```'
        if [ -f "$out/$label.csv" ]; then cat "$out/$label.csv"; else tail_of "$out/$label.log" 80; fi
        echo '```'
    } >> "$GITHUB_STEP_SUMMARY"
    exit "$status"
    ;;
*)
    echo "unknown mode $mode" >&2
    exit 2
    ;;
esac
