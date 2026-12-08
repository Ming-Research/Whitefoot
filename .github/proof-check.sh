#!/usr/bin/env bash
# The six stages that check the Lean models of the specification, `proof/`,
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
# kept directory is held to its own row of .github/time-budgets.txt. A restored
# directory may also hold the built files of a module whose source has since
# been deleted, so a restored run first deletes every file under
# `proof/.lake/build/lib/lean` and `proof/.lake/build/ir` whose module (the path
# below that directory up to its first dot) has no `proof/<module>.lean`, and
# prints how many it deleted: a build with such a directory then fails on an
# import of a deleted module as a build from nothing does. A directory that
# the variable does not name as restored is left as it is.
#
# The fast workflow runs this file and proof-summary.pl as the checked commit
# holds them, as proof.yml does, so that a stage the commit adds is run on that
# commit; a commit that holds none of them, older than this script, is checked
# by main's, beside the checkout's own `.github/run-check.pl`.
set -u
set -o pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
logs=${1:-$(mktemp -d "${TMPDIR:-/tmp}/proof-check.XXXXXX")}
mkdir -p "$logs"
: > "$logs/stages"
build_label=proof-build
if [ "${WHITEFOOT_PROOF_CACHE:-}" = restored ]; then
    removed=0
    for root in proof/.lake/build/lib/lean proof/.lake/build/ir; do
        [ -d "$root" ] || continue
        while IFS= read -r -d '' file; do
            rel=${file#"$root"/}
            if [ ! -f "proof/${rel%%.*}.lean" ]; then
                rm -f -- "$file"
                removed=$((removed + 1))
            fi
        done < <(find "$root" -type f -print0)
    done
    echo "proof-check: deleted $removed built files of modules with no source"
fi
[ "${WHITEFOOT_PROOF_CACHE:-}" = restored ] && build_label=proof-build-cached
stages=(
    "proof-coverage lake exe coverage"
    "$build_label lake build"
    "proof-theorems lake exe theorems"
    "proof-conformance lake exe conformance"
    "proof-runs lake exe runs"
    "proof-syntax lake exe syntax"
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
