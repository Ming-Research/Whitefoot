#!/usr/bin/env bash
# Wait until every part of a divided fast Lean build has ended. The job `proof`
# of fast.yml runs it, which starts with the parts, so that it has Lean and the
# kept build in place by the time they end:
#
#   PARTS     the parts' numbers, a JSON list; part N is the job `Lean part (N)`
#   GH_TOKEN  reads the run's jobs
#
# It writes to GITHUB_OUTPUT what `needs` would say of the parts:
#
#   result     `success` where all passed, `failure` where one failed, otherwise
#              `cancelled`; `skipped` where the build is not divided
#   undivided  `true` where the division did not come to a part
#
# A listing that fails is tried again. The job's own time limit ends the wait.
set -euo pipefail
if [ "$PARTS" = '[]' ]; then
    echo 'result=skipped' >> "$GITHUB_OUTPUT"
    exit 0
fi
cat > "$RUNNER_TEMP/parts-ended.jq" <<'JQ'
[.[].jobs[]] as $ran
| [$parts[] as $part | [$ran[] | select(.name == "Lean part (\($part))")][0]] as $jobs
| if any($jobs[]; .status != "completed") then empty
  else
    "result=\(if all($jobs[]; .conclusion == "success") then "success"
              elif any($jobs[]; .conclusion != "success" and .conclusion != "cancelled" and .conclusion != "skipped") then "failure"
              else "cancelled" end)",
    (if any($jobs[].steps[]?; .name == "Wait for the division" and .conclusion == "failure") then "undivided=true" else empty end)
  end
JQ
while :; do
    if gh api --paginate --slurp "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/jobs?filter=latest&per_page=100" > "$RUNNER_TEMP/parts-jobs.json" &&
        ended=$(jq -r --argjson parts "$PARTS" -f "$RUNNER_TEMP/parts-ended.jq" "$RUNNER_TEMP/parts-jobs.json"); then
        if [ -n "$ended" ]; then
            echo "$ended" | tee -a "$GITHUB_OUTPUT"
            echo "The parts ended after a wait of $SECONDS s."
            exit 0
        fi
    else
        echo 'The run could not be listed.'
    fi
    sleep "${WHITEFOOT_LOOK_EVERY:-10}"
done
