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
# The stall closures with their kernel checks left out, and what they count.
stall() {
  lake build $(sed -n 's/^import \(Whitefoot[^ ]*\)$/\1/p' Whitefoot/OverlapStall.lean) > "$RUNNER_TEMP/log" 2>&1 || { status=1; show < "$RUNNER_TEMP/log"; return; }
  { sed -e 's/decide +kernel/sorry/' -e '/^end Kernel$/d' Whitefoot/OverlapStall.lean; cat tmp/Stall.lean; echo 'end Kernel'; } > tmp/StallNow.lean
  timeout 600 lake env lean tmp/StallNow.lean 2>&1 | grep -v "declaration uses" | cut -c1-900 | head -c 8000
}
# How many machines of the overlap case fail each piece of the premises' test.
premises() {
  lake build Whitefoot.OverlapCaseProof.PremisesTest > "$RUNNER_TEMP/log" 2>&1 || { status=1; show < "$RUNNER_TEMP/log"; return; }
  timeout 900 lake env lean tmp/Premises.lean 2>&1 | cut -c1-900 | head -c 8000
}
F=Whitefoot.FirstCaseProof
O=Whitefoot.OverlapCaseProof
case "$1" in
  facts) for m in $F.FactsPart0 $F.FactsPart1 $F.FactsPart2 $F.FactsPart3 $F.FactsPart4 $F.FactsPart5 $F.FactsClosure $F.DivisionPart0 $F.DivisionPart1 $F.DivisionPart2 $F.DivisionPart3 $F.DivisionPart4 $F.DivisionPart5 $F.DivisionClosure; do one $m; done ;;
  walk) for m in $F.WalkPart0 $F.WalkPart1 $F.WalkPart2 $F.WalkPart3 Whitefoot.FirstCaseWalk Whitefoot.FirstCaseRealizes Whitefoot.WaitingChildKept Whitefoot.FirstCaseSafety Whitefoot.FirstCaseProgress; do one $m; done ;;
  overlap) premises; for m in Whitefoot.OverlapCaseWalk $O.PremisesPart0 $O.PremisesPart1 Whitefoot.OverlapCasePremisesWalk Whitefoot.OverlapCaseTrees; do one $m; done ;;
  rest) stall; for m in Whitefoot.OverlapStall Fixtures.OverlapStall Fixtures.FirstCaseCalls Fixtures.PremiseForms Fixtures.FirstCaseStates Fixtures.OverlapCaseTrees; do one $m; done ;;
esac
exit $status
