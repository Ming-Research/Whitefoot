#!/usr/bin/env bash
# Temporary (#1942): the parts of tmp-1942.yml. The builds share a memory limit
# of 13 GB, so that one that grows without bound is stopped alone.
cd proof || exit 1
status=0
cg=/sys/fs/cgroup/tmp-1942
sudo -n mkdir $cg && echo 13000000000 | sudo -n tee $cg/memory.max > /dev/null && echo 0 | sudo -n tee $cg/memory.swap.max > /dev/null \
  && echo $$ | sudo -n tee $cg/cgroup.procs > /dev/null || exit 1
show() { awk '/^(error|info|KTIME|COUNT|KEYS|BAD|PROBLEM|UNCHECKED)/{p=1} /^(trace:|✔|ℹ|==)/{p=0} /^✖/{print} p{print}' | cut -c1-900 | head -c 30000; }
one() {
  # What it imports first, so that the peak is of the module's own process.
  lake build $(sed -n 's/^import \(Whitefoot[^ ]*\|Fixtures[^ ]*\)$/\1/p' "${1//.//}.lean") > "$RUNNER_TEMP/log" 2>&1 \
    || { status=1; echo "--- imports of $1"; show < "$RUNNER_TEMP/log"; return; }
  /usr/bin/time -f "PEAK $1 %M KiB, %e s" -o "$RUNNER_TEMP/peak" timeout 1500 lake build "$1" > "$RUNNER_TEMP/log" 2>&1 || status=1
  echo "--- $1"; show < "$RUNNER_TEMP/log"; grep "Built ${1//./\\.} \|Building ${1//./\\.} " "$RUNNER_TEMP/log" | cut -c1-200
  tail -n 2 "$RUNNER_TEMP/log" | cut -c1-200; cat "$RUNNER_TEMP/peak"
}
F=Whitefoot.FirstCaseProof
O=Whitefoot.OverlapCaseProof
case "$1" in
  facts) for m in $F.FactsPart0 $F.FactsPart1 $F.FactsPart2 $F.FactsClosure $F.DivisionPart0 $F.DivisionPart1 $F.DivisionPart2 $F.DivisionClosure; do one $m; done ;;
  walk) for m in $F.WalkPart0 $F.WalkPart1 $F.WalkPart2 $F.WalkPart3 Whitefoot.FirstCaseWalk Whitefoot.FirstCaseRealizes Whitefoot.WaitingChildKept Whitefoot.FirstCaseSafety Whitefoot.FirstCaseProgress; do one $m; done ;;
  overlap) for m in Whitefoot.OverlapCaseWalk $O.PremisesPart0 $O.PremisesPart1 Whitefoot.OverlapCasePremisesWalk Whitefoot.OverlapCaseTrees; do one $m; done ;;
  rest) for m in Fixtures.SecondCaseRows Fixtures.RowReleases Fixtures.FirstCaseCalls Whitefoot.OverlapStall Fixtures.TmpStall Fixtures.OverlapStall Whitefoot.SecondCaseWalk Whitefoot.FirstCaseDivisionWalk Fixtures.OwnershipAtomicRealizes; do one $m; done ;;
esac
exit $status
