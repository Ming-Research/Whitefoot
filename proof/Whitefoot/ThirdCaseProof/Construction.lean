module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
import all Whitefoot.ArrayRows
public import Whitefoot.ThirdCaseExecution

/-! The link is built with the execution's inputs. For the normal witness
the first two root steps call the constructor and install its allocation. -/

@[expose] public section

namespace Kernel.HeapCase

set_option maxRecDepth 8192 in
theorem linked (inputs : Inputs) : (link thirdCaseSource inputs).isSome = true := by
  -- Let the kernel reduce the supplied definitions with the map order open.
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true))

def linkedProgram (inputs : Inputs) := (link thirdCaseSource inputs).get (linked inputs)

theorem link_program (inputs : Inputs) :
    link thirdCaseSource inputs = some (linkedProgram inputs) :=
  (Option.some_get (linked inputs)).symm

def rootStep (l : Linked) (env : Env) (m : M) : Option M :=
  stepAt l.code env m (.strand [])

def constructorCheck (l : Linked) (env : Env) (m : M) : Bool :=
  match rootStep l env m with
  | none => false
  | some a =>
    (top a).any (·.point == .enter 0) && allocations a == 0 &&
      (rootStep l env a).any fun b => allocations b == 1

set_option maxRecDepth 8192 in
theorem normalConstruction :
    let env := normal 12
    let l := linkedProgram env.inputs
    constructorCheck l env (startWith l.code {}) = true := by
  decide +kernel

def expectedReply (out : Held) : String × List Owned × Nat × Held × List Held :=
  (exitFn.name, [.int 8 false 12], 0, out, [])

end Kernel.HeapCase
