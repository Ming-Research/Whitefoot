#!/usr/bin/env bash
# Temporary (#1942): the parts of tmp-1942.yml.
cd proof || exit 1
status=0
show() { awk '/^(error|info|KTIME|COUNT|KEYS|BAD|PROBLEM|UNCHECKED)/{p=1} /^(trace:|✔|ℹ|==)/{p=0} /^✖/{print} p{print}' | cut -c1-900 | head -c 60000; }
one() {
  echo "--- $1"
  /usr/bin/time -f "PEAK $1 %M KiB, %e s" timeout "${2:-1500}" lake lean "$1" 2>&1 | grep -v '^\(✔\|ℹ\)' | cut -c1-900 | head -c 40000
}
build() { lake build "$@" > "$RUNNER_TEMP/log" 2>&1 || status=1; show < "$RUNNER_TEMP/log"; tail -n 5 "$RUNNER_TEMP/log" | cut -c1-300; }
case "$1" in
  counts) for f in Counts Stall Second; do one tmp/$f.lean; done ;;
  steps|steps-base) one tmp/KernelSteps.lean ;;
  modules)
    build Whitefoot.SourceArguments Whitefoot.SafetyProof Fixtures.RowsRealized Fixtures.FirstCaseCorners \
      Fixtures.FirstCase Fixtures.WaitingChild Fixtures.WaitRestoration \
      Fixtures.OverlapArguments Whitefoot.OverlapCaseProof.Judged Fixtures.Rows Fixtures.RowsAgainstRealization
    ;;
  walk) build Whitefoot.WaitingChild Whitefoot.WalkSafe Whitefoot.RaceByEvents Whitefoot.FirstCase
    one Whitefoot/FirstCaseWalk.lean 2400 ;;
esac
exit $status
