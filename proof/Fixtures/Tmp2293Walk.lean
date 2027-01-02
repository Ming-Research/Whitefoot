import Whitefoot.ThirdCaseChecks
import Whitefoot.DescribeProof.ClauseReads.Invariants

/-! Temporary measurement of the heap's row check (#2293). Removed before the full check. -/

namespace Kernel
namespace HeapCase.Tmp2293Walk

open ObligationProblem

set_option Elab.async false
set_option profiler true

def linked := link thirdCaseSource (normal 12).inputs

theorem present : linked.isSome := by decide +kernel

def heap := linked.get present

def code := sym heap

/-- The states and the rows, with no derivation asked of them. -/
theorem row_ok : (actRejections code derives (fun | .row .. => true | _ => false) fun st a =>
    match a with
    | .row _ r args _ => judgeRowAct (stateParams heap) (fun _ _ => true) st r args
    | _ => []).isEmpty = true := by decide +kernel

end HeapCase.Tmp2293Walk
end Kernel
