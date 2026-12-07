#!/bin/sh
# Temporary (item 784), run by tmp-784-budgets.yml: commit what a job found to
# the branch. Removed with the workflow.
set -eu
git config user.name "github-actions[bot]"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
git add research/investigations/test-economy/tmp-784
git commit -m "Temporary results of the $1 job of item 784"
for attempt in 1 2 3 4 5; do
    git fetch origin "$GITHUB_REF_NAME"
    git rebase "origin/$GITHUB_REF_NAME"
    if git push origin "HEAD:refs/heads/$GITHUB_REF_NAME"; then
        exit 0
    fi
    sleep 5
done
exit 1
