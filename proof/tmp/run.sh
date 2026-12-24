#!/usr/bin/env bash
# Temporary (#1942): the parts of tmp-1942.yml. The builds share a memory limit
# of 13 GB, so that one that grows without bound is stopped alone.
cd proof || exit 1
status=0
cg=/sys/fs/cgroup/tmp-1942
sudo -n mkdir $cg && echo 13000000000 | sudo -n tee $cg/memory.max > /dev/null && echo 0 | sudo -n tee $cg/memory.swap.max > /dev/null \
  && echo $$ | sudo -n tee $cg/cgroup.procs > /dev/null || exit 1
show() { awk '/^(error|info|KTIME|COUNT|KEYS|BAD|PROBLEM|UNCHECKED)/{p=1} /^(trace:|✔|ℹ|==)/{p=0} /^✖/{print} p{print}' | cut -c1-900 | head -c 40000; }
one() {
  /usr/bin/time -f "PEAK $1 %M KiB, %e s" -o "$RUNNER_TEMP/peak" timeout 1500 lake build "$1" > "$RUNNER_TEMP/log" 2>&1 || status=1
  echo "--- $1"; show < "$RUNNER_TEMP/log"; grep "Built ${1//./\\.} \|Building ${1//./\\.} " "$RUNNER_TEMP/log" | cut -c1-200
  tail -n 2 "$RUNNER_TEMP/log" | cut -c1-200; cat "$RUNNER_TEMP/peak"
}
case "$1" in
  counts) for f in TmpCounts TmpStall TmpSecond TmpKeys TmpRelay; do one Fixtures.$f; done ;;
  steps|steps-base) one Fixtures.TmpKernelSteps ;;
  modules)
    for m in Whitefoot.SourceRowsProof Whitefoot.SourceArguments Whitefoot.SyntaxProof.ReferentOperand Whitefoot.FirstCaseProof.Fixed Fixtures.UnboundHandlesTesting Fixtures.MissingStepsTesting Fixtures.RowsRealized Fixtures.FirstCaseCorners \
      Fixtures.FirstCase Fixtures.WaitingChild Fixtures.WaitRestoration Fixtures.OverlapArguments \
      Whitefoot.OverlapCaseProof.Judged Fixtures.Rows Fixtures.RowsAgainstRealization; do one $m; done ;;
  walk) one Whitefoot.FirstCaseWalk ;;
esac
exit $status
