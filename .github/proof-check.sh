#!/usr/bin/env bash
# The five stages that check the Lean models of the specification, `proof/`,
# in the order proof.yml and the fast workflow's check `proof` both run them,
# so that the list is written once:
#
#   proof-check.sh [LOGDIR]
#
# Run it from the root of a checkout; each stage runs in `proof/` under
# .github/run-check.pl with its own label, which names its row of
# .github/time-budgets.txt. A stage that fails does not stop the ones after
# it, so that one run shows every failure. Each stage's output is printed and
# also kept in LOGDIR/LABEL.log, and LOGDIR/stages lists each stage with its
# exit status in the order it ran. When any stage failed, the script prints
# .github/proof-summary.pl's summary of the failures as the last of its
# output, which is what the wf-agents engine shows an agent of a failed step,
# and exits 1.
#
# The build stage runs under the label `proof-build-cached` when the
# environment variable WHITEFOOT_PROOF_CACHE is `restored`, which the
# workflows set after restoring the Lake build directory they keep between
# runs, and under `proof-build` otherwise, so that a build that starts from a
# kept directory is held to its own row of .github/time-budgets.txt.
#
# The fast workflow runs this file and proof-summary.pl as main holds them,
# beside the checkout's own `.github/run-check.pl`, so that a commit older
# than this script is still checked by the stages the workflow names.
set -u
set -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs=${1:-$(mktemp -d "${TMPDIR:-/tmp}/proof-check.XXXXXX")}
mkdir -p "$logs"
: > "$logs/stages"
build_label=proof-build
[ "${WHITEFOOT_PROOF_CACHE:-}" = restored ] && build_label=proof-build-cached
stages=(
    "proof-coverage lake exe coverage"
    "$build_label lake build"
    "proof-theorems lake exe theorems"
    "proof-conformance lake exe conformance"
    "proof-runs lake exe runs"
)
failed=0
for stage in "${stages[@]}"; do
    read -r -a words <<< "$stage"
    label=${words[0]}
    status=0
    (cd proof && perl ../.github/run-check.pl "$label" "${words[@]:1}") 2>&1 | tee "$logs/$label.log" || status=$?
    echo "$label $status" >> "$logs/stages"
    [ "$status" -eq 0 ] || failed=1
done
if [ "$failed" -ne 0 ]; then
    perl "$here/proof-summary.pl" "$logs"
    exit 1
fi
