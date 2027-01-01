module

public import Whitefoot.CallProof.HandBackRetention
public import Whitefoot.CallProof.HandBackHomes
public import Whitefoot.CallProof.ReturnBindings
public import Whitefoot.CallProof.RowClimb

/-! What the enclosing row needs of the references handed back at one turn:
the member that returns is their source, and no reference parameter of the
enclosing layer referred to a receiver when that layer first ran. -/

@[expose] public section


namespace Kernel.CallProof.HandBackPrivate

variable {c : Started SiteCode} {env : Env}

/-- Each name handed back at this turn comes from the member that returns.
The one input is the source end of the marked points this turn runs. -/
theorem owners {T : Type} {ty : SourceTyping} {r : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {p t : Nat} (inputs : CalleeRows.Inputs c ty)
    (run : RunTo c env ms p) (lt : t < p)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name) :
    ReturnOwners c r env ms t :=
  HandBackHomes.members inputs (run.before (Nat.le_of_lt lt))
    fun _ _ _ _ _ _ _ _ _ _ _ h => HandBackHomes.identifyEnd ends h

/-- A receiver holds a reference after the step, since a member writes back
nothing else (`PassedHandBack.retained`). So no reference parameter of an
enclosing layer referred to it when the layer first ran. -/
theorem source {T K : Type} {ty : SourceTyping} {prog : Prog T K}
    {r : Realization T SourcePt} {ms : Nat → Machine SourcePt} {p t : Nat}
    (inputs : CalleeRows.Inputs c ty) (run : RunTo c env ms p) (refs : ReferencesKept c env prog r ms p)
    (lt : t < p)
    (ends : ∀ s st fr name, RunningFrame c env (ms t) s st fr →
      r.memberEnd fr.point = some name → c.code.memberEnd fr.point = some name) :
    HandBackSource c r env ms p t :=
  HandBackSource.of_retained (HandBackSources.of_members (owners inputs run lt ends)) refs lt
    fun _ _ _ _ _ _ _ _ _ _ _ made layer below passed => layer.1.retained run lt made below passed

#print axioms owners
#print axioms source

end Kernel.CallProof.HandBackPrivate
