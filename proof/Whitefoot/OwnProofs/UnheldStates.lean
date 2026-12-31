module

public import Whitefoot.OwnProofs.SharedStateSteps
public import Whitefoot.OwnProofs.WholeRuns

@[expose] public section


namespace Kernel
namespace UnheldStates

open ExitFacts Strands ControlSame StrandLocal OpenStates OtherRoots
open StoreSame (Spares)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m₂ m' : Machine P} {s : StrandId}
  {e : List Effect} {o : ObjId}

theorem step_state (reach : R.run.Reached m) (hss : stepStrand R.code R.env m s = .next m₂ e)
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) (here : m.obj? o ≠ none) : Left o m m₂ :=
  run_state (R := R.run) reach hss unheld here

theorem production_state (reach : R.run.Reached m) (step : stepAt R.code R.env m (.host s) = some m')
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) : RootKept.Same (.state o) m.store m'.store :=
  run_production (R := R.run) reach step unheld

theorem step_left {src : StepSource} (reach : R.run.Reached m) (step : stepAt R.code R.env m src = some m')
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) (here : m.obj? o ≠ none) : Left o m m' :=
  run_left (R := R.run) reach step unheld here

end UnheldStates
end Kernel
