import Whitefoot.FirstCaseProof.WalkTest

/-! One part of the first case's walk without its leaf test, and with each
machine's successors computed once. -/

namespace Kernel

def walkShared (node : Machine SourcePt → Bool) (leaf : Nat → Machine SourcePt → Bool) :
    Nat → Nat → Machine SourcePt → Bool
  | 0, _, _ => false
  | n + 1, a, m =>
    node m &&
      match nextMachines firstCaseCode ({} : Env).unordered m with
      | [] => leaf a m
      | m0 :: ms => (m0 :: ms).all fun m' => walkShared node leaf n (firstCasePhase a m') m'

def probe (node : Machine SourcePt → Bool) (leaf : Nat → Machine SourcePt → Bool) : Bool :=
  walkPart firstCaseCode ({} : Env).unordered node firstCasePhase leaf
    (firstCaseWalkSteps - firstCaseSplit) 0 (Machine.start firstCaseCode) firstCaseFrontier firstCaseParts 0

def probeShared (node : Machine SourcePt → Bool) (leaf : Nat → Machine SourcePt → Bool) : Bool :=
  let len := firstCaseFrontier.length / firstCaseParts + 1
  (firstCaseFrontier.take len).all fun p =>
    match machineAt firstCaseCode ({} : Env).unordered firstCasePhase p 0 (Machine.start firstCaseCode) with
    | some (a, m) => walkShared node leaf (firstCaseWalkSteps - firstCaseSplit) a m
    | none => false

set_option maxHeartbeats 4000000
set_option Elab.async false

theorem p_noleaf : probe (fun _ => true) (fun _ _ => true) = true := by decide +kernel
theorem s_noleaf : probeShared (fun _ => true) (fun _ _ => true) = true := by decide +kernel
theorem p_all : probe firstCaseNode firstCaseEndsWell = true := by decide +kernel
theorem s_all : probeShared firstCaseNode firstCaseEndsWell = true := by decide +kernel

end Kernel
