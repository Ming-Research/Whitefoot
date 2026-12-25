import Whitefoot.FirstCaseProof.FactsParts
namespace Kernel
theorem gather : (match factsClosure guardedDivisionFactsSpec guardedDivisionCode ({} : Env).unordered
    (Machine.fixUp (atomicHeaderAt firstCaseParams guardedDivisionCode.source) firstCaseWalk) Machine.sameKeyB
    factsFuel with
  | .closed S => decide (0 < S.length)
  | .outOfFuel => false) = true := by decide +kernel
end Kernel
