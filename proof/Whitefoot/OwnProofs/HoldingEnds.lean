module

public import Whitefoot.OwnProofs.SharedStateSteps
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.OwnProofs.RecordlessRows

@[expose] public section


namespace Kernel
namespace HoldingEnds

open ExitFacts Strands StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m₂ m' : Machine P} {s : StrandId}
  {e : List Effect} {o : ObjId}

theorem ends_step (reach : R.run.Reached m) (hss : stepStrand R.code R.env m s = .next m₂ e) {st : Strand P}
    (hs : m.strand? s = some st) (held : o ∈ st.holding) (free : ∀ y ∈ m₂.strands, o ∉ y.holding) :
    ∃ f store evs n, RunningFrame R.code R.env m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m₂.store = store :=
  by
    obtain ⟨f, store, evs, n, running, row, after⟩ := run_ends_step (R := R.run) reach hss hs held free
    exact ⟨f, store, evs, n, Realized.run_running.mp running, row, after⟩

theorem ends_at {source : StepSource} (reach : R.run.Reached m) (step : stepAt R.code R.env m source = some m') {y : Strand P}
    (mem : y ∈ m.strands) (held : o ∈ y.holding) (free : ∀ y ∈ m'.strands, o ∉ y.holding) :
    ∃ s st f store evs n, source = .strand s ∧ o ∈ st.holding ∧ RunningFrame R.code R.env m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m'.store = store :=
  by
    obtain ⟨s, st, f, store, evs, n, src, owns, running, row, after⟩ :=
      run_ends_at (R := R.run) reach step mem held free
    exact ⟨s, st, f, store, evs, n, src, owns, Realized.run_running.mp running, row, after⟩

end HoldingEnds
end Kernel
