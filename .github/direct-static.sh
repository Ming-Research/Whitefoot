#!/bin/sh
# Like change-scope.sh, count paths and their descendants on either side
# of a rename. Group tests that share fixtures. Print only tests to omit.
set -eu
# Each list gives the tests, then the other inputs of their fixtures.
unchanged() {
    tests=$1; shift
    for test in $tests; do set -- "$@" ".github/$test"; done
    if git diff --quiet --no-renames "$base" HEAD -- Makefile .gitattributes .github/direct-static.sh .github/change-scope.sh "$@"; then
        echo "$tests"
    else
        [ $? = 1 ] || exit 1
    fi
}
base=${1:?usage: direct-static.sh BASE}
unchanged 'test-proof-check.sh' '.github/proof-*' .github/workflows .github/junit.py .github/merge-base.sh .github/lot_manifest.py .github/run-check.pl .github/time-budgets.txt wf-agents.toml
unchanged 'test-run-check.sh' .github/run-check.pl .github/time-budgets.txt .github/workflows compiler/Makefile
unchanged 'test-measure-build-cache.sh' .github/measure-build-cache.sh .github/workflows/measure.yml .github/run-check.pl ci/measure-lock.py
unchanged 'junit.py' .github/workflows .github/actions '.github/proof-*' .github/run-check.pl .github/lot-check.py .github/lot_manifest.py .github/time-budgets.txt .github/merge-base.sh
unchanged 'host-toolchain.sh' .github/llvm-major .github/workflows
unchanged 'check-research-inputs.py check-measure-declaration.py test-measurement-details.sh' .github/stage-measurement-details.sh .github/workflows ci/measure.py measure wf-agents.toml research
unchanged 'measure-firn.py' '.github/measure-*' measure ci/measure.py wf-agents.toml
unchanged 'recompute-time-budgets.py' .github/time-budgets.txt .github/workflows .github/run-check.pl .github/proof-check.sh
unchanged 'shard-tests.pl' .github/junit.py
unchanged 'test-direct-check.py' .github/direct-check .github/junit.py '.github/fast-*' .github/gate-matrix.sh .github/workflows rust-toolchain.toml proof/lean-toolchain compiler/Makefile proof/fixture-inputs proof/Fixtures
unchanged 'test-static.sh test-completion-scratch.sh' compiler/Makefile
unchanged 'merge-base.sh test-merge-base.sh' .github/workflows .github/check-readme-translation.sh .github/check-spec-archives.sh .github/spec-version.sh
unchanged 'test-gate-scope.sh test-gate-both-platforms.sh' '.github/gate-*' .github/workflows .github/lot-check.py .github/lot_manifest.py .github/merge-base.sh .github/check-readme-translation.sh wf-agents.toml
unchanged 'test-gate-matrix.sh' '.github/gate-*' .github/workflows .github/time-budgets.txt .github/merge-base.sh .github/shard-tests.pl .github/host-toolchain.sh compiler/Makefile compiler/tests/conformance compiler/tests/receipt_coverage
unchanged 'test-compiler-release-retention.sh' '.github/compiler-release-*'
unchanged 'test-check-runtime-frames.sh corpus-windows.py' .github/toolchain
unchanged 'check-english.pl check-manual-size.pl check-guidance.py check-safety-claims.py check-reference-table.py check-spec-form.py check-readme-translation.sh' spec docs
unchanged 'test_input_times.py test-fast-state.sh' .github/actions/fast-cache '.github/fast-*' .github/workflows/fast.yml
unchanged 'spec-version.sh check-spec-archives.sh' spec .github/merge-base.sh
unchanged 'test_lint.py' design/skill
unchanged 'test_runner.py' tests/conformance spec
unchanged 'test-verdict.sh' tests/performance
# The scope regression audits compiler sources, the two workflows and
# the files they read. It also checks the names of all tracked files.
if git diff --quiet --no-renames --diff-filter=AD "$base" HEAD; then
    rows=$(sh .github/change-scope.sh --rows)
    inputs=$(printf '%s\n' "$rows" | awk '/^\.github\// && ($2 == "read" || $3 == "read") {print $1}')
    unchanged 'test-change-scope.sh' compiler wf-agents.toml $inputs
fi
