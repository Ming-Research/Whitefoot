import Whitefoot.FirstCaseProof.WalkTest

/-! One part of the first case's walk under each conjunct of the node test. -/

namespace Kernel

def probe (node : Machine SourcePt → Bool) : Bool :=
  walkPart firstCaseCode ({} : Env).unordered node firstCasePhase firstCaseEndsWell
    (firstCaseWalkSteps - firstCaseSplit) 0 (Machine.start firstCaseCode) firstCaseFrontier firstCaseParts 0

set_option maxHeartbeats 4000000
set_option Elab.async false

theorem p_none : probe (fun _ => true) = true := by decide +kernel
theorem p_checked : probe (checked firstCaseCode) = true := by decide +kernel
theorem p_child : probe (childKeptAt firstCaseCode) = true := by decide +kernel
theorem p_realized : probe firstCaseRealized = true := by decide +kernel
theorem p_all : probe firstCaseNode = true := by decide +kernel

end Kernel
