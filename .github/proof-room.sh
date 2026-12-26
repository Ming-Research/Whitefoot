#!/usr/bin/env bash
# How many machines a fast Lean check may divide its build over now:
#
#   proof-room.sh MOST WAIT SIZE...
#
# The sizes are numbers of machines, the largest first. It takes the first with
# which this workflow holds at most MOST jobs, writes `machines=SIZE` to
# GITHUB_OUTPUT and exits 0. It exits 1, saying why, where one machine is to
# build it all:
#
#   - no size fits
#   - the job that runs this waited WAIT seconds or more for its machine
#   - under 1500 requests are left of the token's allowance, which the joining
#     of the parts and the results of every workflow use too
#   - a request failed, so that none of this is known
#
# The jobs held are those not completed of every run of this workflow that is
# queued or in progress, this run's own besides this job, and at least one for a
# run. A run whose `proof-start` has not ended, or that lists no job yet, or
# whose step `Give the parts` passed with no part listed, is counted with the
# largest size besides: it may take that many. No run is counted after 170
# minutes, when the engine stops waiting for it (`too_long` of [ci.fast] in
# wf-agents.toml). The counting stops once no size can fit.
#
# It reads the job's own GITHUB_* variables, and GH_TOKEN, which needs the scope
# `actions: read`.
set -uo pipefail
[ $# -ge 3 ] || { echo "usage: proof-room.sh MOST WAIT SIZE..." >&2; exit 2; }
most=$1 wait=$2
shift 2
sizes=("$@")
largest=${sizes[0]} smallest=${sizes[${#sizes[@]}-1]}
one_machine() {
    echo "One machine builds it all: $1."
    exit 1
}
api=repos/$GITHUB_REPOSITORY/actions
workflow=${GITHUB_WORKFLOW_REF%%@*}
workflow=${workflow##*/}
scratch=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/proof-room.XXXXXX") || one_machine 'no scratch directory could be made'
trap 'rm -rf "$scratch"' EXIT

gh api --paginate --slurp "$api/runs/$GITHUB_RUN_ID/jobs?filter=latest&per_page=100" > "$scratch/jobs" \
    || one_machine "the run's jobs could not be listed"
waited=$(jq -er --arg job "$GITHUB_JOB" \
    '[.[].jobs[] | select(.name == $job)][0] | (.started_at | fromdate) - (.created_at | fromdate)' "$scratch/jobs") \
    || one_machine "the run's jobs do not say how long this one waited"
[ "$waited" -lt "$wait" ] || one_machine "this job waited $waited s for its machine, and $wait s means that machines are short"

# Asking for the allowance takes none of it.
left=$(gh api rate_limit | jq -er '.resources.core.remaining') \
    || one_machine 'how many requests are left could not be read'
[ "$left" -ge 1500 ] || one_machine "$left requests are left of the token's allowance, under 1500"

held=$(jq -er --arg job "$GITHUB_JOB" '[.[].jobs[] | select(.name != $job and .status != "completed")] | length' "$scratch/jobs") \
    || one_machine "the run's jobs could not be read"

since=$(jq -nr 'now - 170 * 60 | floor | todate')
: > "$scratch/runs"
for status in queued in_progress; do
    gh api --paginate --slurp "$api/workflows/$workflow/runs?status=$status&per_page=100&created=%3E%3D$since" >> "$scratch/runs" \
        || one_machine "the $status runs of $workflow could not be listed"
done
others=$(jq -rs --argjson own "$GITHUB_RUN_ID" \
    '[.[][].workflow_runs[].id] | unique | .[] | select(. != $own)' "$scratch/runs") \
    || one_machine "the listed runs of $workflow could not be read"

for run in $others; do
    [ $((held + smallest)) -le "$most" ] || break
    gh api --paginate --slurp "$api/runs/$run/jobs?filter=latest&per_page=100" > "$scratch/run" \
        || one_machine "the jobs of run $run could not be listed"
    holds=$(jq -e --argjson largest "$largest" '
        [.[].jobs[]] as $jobs
        | ([$jobs[] | select(.name == "proof-start")][0]) as $start
        | any($jobs[]; .name | test("^Lean part \\([0-9]+\\)$")) as $parts
        | ([1, ([$jobs[] | select(.status != "completed")] | length)] | max)
          + (if ($jobs | length) == 0
                or ($start != null
                    and ($start.status != "completed"
                         or (($parts | not)
                             and any($start.steps[]?; .name == "Give the parts" and .conclusion == "success"))))
             then $largest else 0 end)' "$scratch/run") \
        || one_machine "the jobs of run $run could not be read"
    held=$((held + holds))
done

for size in "${sizes[@]}"; do
    if [ $((held + size)) -le "$most" ]; then
        echo "machines=$size" >> "$GITHUB_OUTPUT"
        echo "There is room to divide over $size machines: $held jobs of $workflow are held, of at most $most, and this job waited $waited s for its machine."
        exit 0
    fi
done
one_machine "$held jobs of $workflow are held, and $smallest more would pass $most"
