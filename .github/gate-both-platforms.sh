#!/bin/sh
# Require every job the gate was asked for green for a revision, read from the
# jobs of gate.yml's runs for that revision. Only jobs of those
# runs count (`filter=latest` drops a job superseded by a re-run attempt), and
# the latest completed job of a name decides, so a re-run run supersedes an
# earlier one. Each expected `<name> (<os>)` must have concluded success.
#
# A run whose own group jobs all succeeded needs no listing. GitHub may record
# a finished job as complete minutes late: run 39607651901's corpus job ended
# 13:40:45 and the listing showed no completed entry for it for the 98 s this
# script listed, so a group that had passed read as absent; in run 40115097375
# the runtime job's steps ended 17:14:20 and it was recorded complete 17:24:40
# (research/investigations/test-economy/time-budgets.md). The run's own result
# is not late: GATE_RUN_RESULT is `needs.gate.result` of the run's job
# matrix, `success` exactly when every job (every group, or every part of a
# group that runs in parts) on every platform the run was asked for succeeded,
# so the verdict is that result, with no GitHub call. A
# group job that GitHub stops at its time limit without having recorded it
# complete ends `cancelled` and has no result: the run is then not `success`,
# this script reads the listing as below, finds no completed job and fails;
# only a re-run settles it.
#
# A run of nightly.yml that calls gate.yml has no run of gate.yml of its own,
# so where one of its groups did not succeed the listing below reads the runs
# gate.yml has for the commit, not that run's jobs, and may name no failed
# group (or find none: "no gate job"). That run is red all the same, by the
# failed group's job, and the verdict of this step is not what the night's
# state rests on.
#
# Otherwise (a group failed, was cancelled or was skipped, or GATE_RUN_RESULT
# is not set) the revision's runs are read. GitHub's API is sometimes flaky,
# and a listing taken while jobs are being recorded can lack some of them, so
# a flaky answer must not read as a red gate:
# - every `gh api` call is tried up to 5 times, waiting 1, 2, 4 and 8 times
#   GATE_RETRY_WAIT seconds (default 5: 5, 10, 20, 40 s) between tries; a call
#   that fails every time fails the step, naming the call;
# - when an expected job has no entry at all, everything (the runs and their
#   jobs) is listed again after GATE_RELIST_WAIT seconds (default 30), up to 4
#   listings in all, before judging; a job still without an entry after the
#   last listing fails as "no gate job";
# - a job with an entry that did not succeed (failure, timed_out) is a real
#   result: it fails the step at once, with no further listing, after every
#   group's line is printed; a cancelled job is no entry (see list).
#
# It reads GH_TOKEN, HEAD_SHA, GATE_JOBS (a JSON array of the expected job
# names, `<name> (<os>)`, as .github/gate-matrix.sh gives them: a name may hold
# spaces, so each is read as one), GATE_RUN_RESULT (the run's group matrix
# result, optional), GATE_REVIEW_BASE, and GITHUB_REPOSITORY. Static jobs from
# other runs count only when their review step records the same head and base.
# Uses RUNNER_TEMP (or a fresh
# temporary directory) for scratch files, and queries GitHub with `gh`.
# .github/test-gate-both-platforms.sh exercises it.
set -eu

wait_retry=${GATE_RETRY_WAIT:-5}
wait_relist=${GATE_RELIST_WAIT:-30}
attempts=5
listings=4

work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/gate-both-platforms.XXXXXX")
trap 'rm -rf "$work"' EXIT

# One job name to a line: a name may hold spaces (`unit 1 of 3 (ubuntu-24.04)`),
# so it is read a line at a time and never split on white space.
printf '%s\n' "$GATE_JOBS" | jq -er '.[]' > "$work/expected"
test -s "$work/expected"

if [ "${GATE_RUN_RESULT:-}" = success ]; then
    while IFS= read -r name; do
        echo "ok      $name"
    done < "$work/expected"
    echo "$HEAD_SHA: every job of this run succeeded; no listing is needed"
    exit 0
fi

# api LABEL ARGS...: gh api with retries; the answer goes to $work/answer.
api() {
    label=$1
    shift
    try=1
    delay=$wait_retry
    while :; do
        if gh api "$@" > "$work/answer" 2> "$work/error"; then
            return 0
        fi
        if [ "$try" -ge "$attempts" ]; then
            cat "$work/error" >&2
            echo "::error::gh api call failed $attempts times: $label"
            exit 1
        fi
        echo "gh api call failed (try $try of $attempts): $label; retrying in ${delay}s" >&2
        sleep "$delay"
        try=$((try + 1))
        delay=$((delay * 2))
    done
}

# list: rebuild $work/jobs.tsv from the runs of gate.yml for the revision.
# A cancelled job belongs to a run that was superseded or stopped, not to a
# result, so it is left out: it neither decides a name nor hides a result that
# came before it, as when a duplicate run is cancelled a second after the run
# it duplicates finished that job.
list() {
    api "list gate.yml runs for $HEAD_SHA" --paginate \
        "repos/$GITHUB_REPOSITORY/actions/workflows/gate.yml/runs?head_sha=$HEAD_SHA&per_page=100" \
        --jq '.workflow_runs[].id'
    runs=$(cat "$work/answer")
    : > "$work/jobs.tsv"
    for run in $runs; do
        api "list jobs of run $run" --paginate \
            "repos/$GITHUB_REPOSITORY/actions/runs/$run/jobs?filter=latest&per_page=100" \
            --jq '.jobs[] | select(.completed_at != null)
                | [.completed_at, .name, .conclusion,
                   ([.steps[]? | select(.conclusion == "success" and (.name | startswith("Review "))) | .name][0] // "")]
                | @tsv'
        cat "$work/answer" >> "$work/jobs.tsv"
    done
    awk -F '\t' -v base="${GATE_REVIEW_BASE:-}" -v review="Review $HEAD_SHA against ${GATE_REVIEW_BASE:-}" '
        $3 != "cancelled" && (base == "" || $2 !~ /^static \(/ || $4 == review)
    ' "$work/jobs.tsv" | sort -r > "$work/sorted.tsv"
}

# judge: print a line per expected job; set absent (no entry) and failed
# (entry without success) to the counts.
judge() {
    absent=0
    failed=0
    while IFS= read -r name; do
        found=$(awk -F '\t' -v name="$name" '$2 == name && !seen { seen = 1; print "x" $3 }' "$work/sorted.tsv")
        if [ -z "$found" ]; then
            echo "MISSING $name: no gate job"
            absent=$((absent + 1))
        elif [ "$found" = xsuccess ]; then
            echo "ok      $name"
        else
            echo "MISSING $name: ${found#x}"
            failed=$((failed + 1))
        fi
    done < "$work/expected"
}

count=1
while :; do
    list
    echo "Listing $count of $listings:"
    judge
    if [ "$failed" -ne 0 ] || [ "$absent" -eq 0 ] || [ "$count" -ge "$listings" ]; then
        break
    fi
    echo "$absent expected job(s) have no entry yet; listing again in ${wait_relist}s" >&2
    sleep "$wait_relist"
    count=$((count + 1))
done

if [ "$failed" -ne 0 ] || [ "$absent" -ne 0 ]; then
    echo "::error::$HEAD_SHA is not green on both platforms"
    exit 1
fi
