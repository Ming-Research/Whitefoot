#!/usr/bin/env bash
# How many machines a fast Lean check may divide its build over now:
#
#   proof-room.sh SHORT WAIT MANY FEW
#
# It gives `machines=MANY` as the step's output, or FEW where the job that runs
# this waited SHORT seconds or more for its machine: fewer machines take less
# time together, which counts once others wait for them. It exits 1, saying why,
# where one machine is to build it all:
#
#   - that job waited WAIT seconds or more
#   - under 1500 requests are left of the token's allowance, which the joining
#     of the parts and the results of every workflow use too
#   - a request failed, so that none of this is known
#
# It reads the job's own GITHUB_* variables, and GH_TOKEN, which needs the scope
# `actions: read`.
set -uo pipefail
[ $# = 4 ] || { echo "usage: proof-room.sh SHORT WAIT MANY FEW" >&2; exit 2; }
short=$1 wait=$2 machines=$3
one_machine() {
    echo "One machine builds it all: $1."
    exit 1
}
waited=$(gh api --paginate --slurp "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/jobs?filter=latest&per_page=100" | jq -er --arg job "$GITHUB_JOB" \
    '[.[].jobs[] | select(.name == $job)][0] | (.started_at | fromdate) - (.created_at | fromdate)') \
    || one_machine "the run's jobs do not say how long this one waited"
[ "$waited" -lt "$wait" ] || one_machine "this job waited $waited s for its machine, and $wait s means that machines are short"

# Asking for the allowance takes none of it.
left=$(gh api rate_limit | jq -er '.resources.core.remaining') \
    || one_machine 'how many requests are left could not be read'
[ "$left" -ge 1500 ] || one_machine "$left requests are left of the token's allowance, under 1500"
[ "$waited" -lt "$short" ] || machines=$4
echo "There is room to divide the build over $machines machines: this job waited $waited s for its own."
echo "machines=$machines" >> "$GITHUB_OUTPUT"
