import Fixtures.PendingTerm

namespace MemberProbe.CopyCases.Pending
open Kernel DerivedSites Probe.RowsRealized
set_option maxHeartbeats 0

def picks (n : Nat) : List StrandId :=
  (List.range n).map fun i => pick (schedule i)
section
open Lean Elab Term
elab "pending_picks%" : term => return listExpr (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) ((picks 26).map natsExpr)
end
def who : List StrandId := pending_picks%
def runs : List StrandId → Machine SourcePt → Option (Machine SourcePt)
  | [], m => some m
  | y :: ys, m => (stepBy termCode taking.unordered m y).bind (runs ys)
theorem active : (runs who (Machine.start termCode)).isSome = true := by decide +kernel

end MemberProbe.CopyCases.Pending
