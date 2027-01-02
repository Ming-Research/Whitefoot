import Whitefoot.ThirdCaseChecks
import Whitefoot.DescribeProof.ClauseReads.Invariants

/-! Temporary measurement of the heap's row check (#2293). Removed before the full check. -/

namespace Kernel
namespace HeapCase.Tmp2293Rewrite

open ObligationProblem

set_option Elab.async false
set_option profiler true

def linked := link thirdCaseSource (normal 12).inputs

theorem present : linked.isSome := by decide +kernel

def heap := linked.get present

def code := sym heap

theorem row_ok (rest : ∀ b : Bool, b = true) : rowRejections (stateParams heap) code derives = [] := by
  apply List.isEmpty_iff.mp
  simp only [rowRejections, judgeRowAct, HeapCase.derives, ObligationProblem.derives,
    derivesHolds, derivesHeld, derivesFrom, derivesStated, derivesWith, derivesValues,
    proves, Der.provedBy_eq_fast]
  exact rest _

end HeapCase.Tmp2293Rewrite
end Kernel
