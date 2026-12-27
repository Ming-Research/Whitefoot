import Whitefoot.CallProof.ClosedStates
import Whitefoot.CallProof.RowClimb
import Whitefoot.OwnProofs.PassedValid
import Whitefoot.OwnProofs.WaitingAbove

/-!
# No state opened under a call made inside an atomic statement [WAIT-1]

A state among the old roots has an open statement in a frame below the
callee. Thus the callee cannot wait. Nor can any function it calls. This
rules out even the *name* of an open state at each of their nodes, including
a suspended caller's resume point. The store in which the binding is read
does not matter.
-/

namespace Kernel.CallProof

open CallWrites

variable {T Ty K C P : Type}

/-- The assignment in chapter 7's WAIT-1 check is the one declared at
chapter 9's boundaries (#762). -/
def WaitsDeclared (bodies : OwnProgram Ty) (prog : Prog T K) (vm : ViewMap) : Prop :=
  ∃ waits, WaitsFormed waits bodies ∧ ∀ k f, prog.fn? (vm.name k) = some f → waits k = f.boundary.waits

end Kernel.CallProof
