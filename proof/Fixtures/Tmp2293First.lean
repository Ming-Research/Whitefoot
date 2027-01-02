import Whitefoot.ThirdCaseChecks
import Whitefoot.DescribeProof.ClauseReads.Invariants

/-! Temporary measurement of the heap's row check (#2293). Removed before the full check. -/

namespace Kernel
namespace HeapCase.Tmp2293First

open ObligationProblem

set_option Elab.async false
set_option profiler true

def linked := link thirdCaseSource (normal 12).inputs

theorem present : linked.isSome := by decide +kernel

def heap := linked.get present

def code := sym heap

/-- The first branch of the derivation, with the fast evaluation written out. -/
def first (st : State setting) (ps : List Stated) (g : Stated) : Bool :=
  readable st (ps ++ [g]) &&
    (prepareClauses st [] ps g).any fun c =>
      match problemOf c.state c.typed c.prems false c.goal c.held c.made with
      | some p => decide p.WellFormed && Der.provedFast p
      | none => false

def firstOnly (st : State setting) : Obligation → Bool
  | .entails ps g => first st ps g
  | _ => false

/-- No rewriting: the kernel evaluates the first branch alone. -/
theorem row_ok : (actRejections code derives (fun | .row .. => true | _ => false) fun st a =>
    match a with
    | .row _ r args _ => judgeRowAct (stateParams heap) firstOnly st r args
    | _ => []).isEmpty = true := by decide +kernel

end HeapCase.Tmp2293First
end Kernel
