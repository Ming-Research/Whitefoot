module

public import Whitefoot.StateProof.Extend.Acts
public import Whitefoot.StateCode

/-! # The arrival of a quiet act [STATE-2] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

variable {σ : StateSetting}

/-- An act that changes no root of the state leaves the arrival as it was. -/
theorem quiet_same {S : State σ} {u : SValuation} {a b : ArrivalAt σ} {act : Act σ} (quiet : act.quiet = true)
    (taken : ActTaken σ S u a b act) : b = a := by
  cases act with
  | constant | declare | write | through | atomic | leave => simp [Act.quiet] at quiet
  | branch =>
    obtain ⟨_, _, same⟩ := taken
    exact same
  | _ =>
    obtain ⟨same, _⟩ := taken
    exact same

end Kernel.DescribeProof.HeldReferences
