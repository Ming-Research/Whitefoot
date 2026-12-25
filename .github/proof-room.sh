#!/usr/bin/env bash
# Whether a fast Lean check may take the machines of a divided build now:
#
#   proof-room.sh MOST RECENT WAIT
#
# Exits 0 where it may, and 1, saying why, where one machine is to build it all:
#
#   - the job that runs this waited WAIT seconds or more for its machine
#   - MOST other runs of this workflow are divided, or began in the RECENT
#     seconds before this one and may yet be
#   - a listing failed, so that neither is known
#
# A divided run is one not completed that has the artifact `lean-parts`, which
# its job uploads when this script lets it divide. Runs that began together do
# not see each other's artifact, so each counts the others as divided. No run
# is counted after 160 minutes, when the engine stops waiting for it (`too_long`
# of [ci.fast] in wf-agents.toml).
#
# It reads the job's own GITHUB_* variables, and GH_TOKEN, which needs the scope
# `actions: read`.
set -uo pipefail
[ $# -eq 3 ] || { echo "usage: proof-room.sh MOST RECENT WAIT" >&2; exit 2; }
most=$1 recent=$2 wait=$3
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

since=$(jq -nr 'now - 160 * 60 | floor | todate')
gh api --paginate --slurp "$api/workflows/$workflow/runs?per_page=100&created=%3E%3D$since" > "$scratch/runs" \
    || one_machine "the runs of $workflow could not be listed"
gh api --paginate --slurp "$api/artifacts?name=lean-parts&per_page=100" > "$scratch/artifacts" \
    || one_machine 'the marks of the divided checks could not be listed'
others=$(jq -ner --argjson own "$GITHUB_RUN_ID" --argjson recent "$recent" \
    --slurpfile runs "$scratch/runs" --slurpfile artifacts "$scratch/artifacts" '
    [$runs[0][].workflow_runs[]] as $all
    | [$artifacts[0][].artifacts[] | select(.expired | not) | .workflow_run.id] as $divided
    | ([$all[] | select(.id == $own)][0].created_at | fromdate) as $began
    | [$all[] | select(.id != $own and .status != "completed")
        | (.created_at | fromdate) as $at
        | select((.id | IN($divided[])) or ($at <= $began and $at >= $began - $recent))
        | .id] | unique | length') \
    || one_machine 'the listed runs do not hold this one'
[ "$others" -lt "$most" ] || one_machine "$others other checks are divided or have just begun, and at most $most are at once"
echo "There is room to divide: $others other checks are divided or have just begun, of at most $most, and this job waited $waited s for its machine."
