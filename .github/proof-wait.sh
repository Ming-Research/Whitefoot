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
#   WHITEFOOT_PROOF_DEADLINE   when the last stage ends, 230 minutes after the job started
#
# A look every 30 seconds is some 25 requests in a check of twenty minutes. Ten
# failed listings in a row, or parts not ended 300 minutes after the job
# started, fail the step, which leaves the job time to report and to keep what
# it has. After the wait the stages again have 230 minutes, but end by minute 340
# of the job's 350; the new deadline goes to GITHUB_ENV.
set -euo pipefail
if [ "$PARTS" = '[]' ]; then
    echo 'result=skipped' >> "$GITHUB_OUTPUT"
    exit 0
fi
cat > "$RUNNER_TEMP/parts-ended.jq" <<'JQ'
[.[].jobs[]] as $ran
| [$parts[] as $part | [$ran[] | select(.name == "Lean part (\($part))")][0]] as $jobs
| if any($jobs[]; .status != "completed" or .conclusion == null) then empty
  else
    "result=\(if all($jobs[]; .conclusion == "success") then "success"
              elif any($jobs[]; .conclusion != "success" and .conclusion != "cancelled" and .conclusion != "skipped") then "failure"
              else "cancelled" end)",
    (if any($jobs[].steps[]?; .name == "Wait for the division" and .conclusion == "failure") then "undivided=true" else empty end)
  end
JQ
failed=0
while :; do
    if timeout 60 gh api --paginate --slurp "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/jobs?filter=latest&per_page=100" > "$RUNNER_TEMP/parts-jobs.json" &&
        ended=$(jq -r --argjson parts "$PARTS" -f "$RUNNER_TEMP/parts-ended.jq" "$RUNNER_TEMP/parts-jobs.json"); then
        if [ -n "$ended" ]; then
            echo "$ended" | tee -a "$GITHUB_OUTPUT"
            echo "The parts ended after a wait of $SECONDS s."
            late=$((WHITEFOOT_PROOF_DEADLINE + 110 * 60))
            now=$(($(date +%s) + 230 * 60))
            echo "WHITEFOOT_PROOF_DEADLINE=$((now < late ? now : late))" >> "$GITHUB_ENV"
            exit 0
        fi
        failed=0
    else
        failed=$((failed + 1))
        echo 'The run could not be listed.'
        if [ "$failed" = 10 ]; then
            echo '::error::The run could not be listed ten times in a row, so nobody knows how the Lean parts ended.'
            exit 1
        fi
    fi
    if [ "$(date +%s)" -ge $((WHITEFOOT_PROOF_DEADLINE + 70 * 60)) ]; then
        echo '::error::The Lean parts had not ended 300 minutes after this job started.'
        exit 1
    fi
    sleep "${WHITEFOOT_LOOK_EVERY:-30}"
done
