#!/usr/bin/env bash
# Whether a fast Lean check may divide its build over several machines now:
#
#   proof-room.sh WAIT
#
# It exits 1, saying why, where one machine is to build it all:
#
#   - the job that runs this waited WAIT seconds or more for its machine
#   - under 1500 requests are left of the token's allowance, which the joining
#     of the parts and the results of every workflow use too
#   - a request failed, so that none of this is known
#
# It reads the job's own GITHUB_* variables, and GH_TOKEN, which needs the scope
# `actions: read`.
set -uo pipefail
[ $# = 1 ] || { echo "usage: proof-room.sh WAIT" >&2; exit 2; }
wait=$1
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
echo "There is room to divide the build: this job waited $waited s for its machine."
