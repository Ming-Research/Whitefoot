import Whitefoot.ExchangeDestination
import Whitefoot.StateProof.Writes
import Whitefoot.DescribeProof.Forms.Taken

namespace Review2416Reconstruction

open Kernel Kernel.FormsProof

/-- The original singleton interface admits reconstruction from any
covered input, even when the original run carried a known output.
The reconstructed run keeps the action and both arrivals, but only
requires the singleton input and forgets the extra output constraint. -/
theorem singleton_input {σ : StateSetting} {st : State σ} {act : Act σ}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {v : SValuation}
    (run : ActsTaken σ st [act] a b prior out) (input : prior v) (cover : CoversUnder σ st a v) :
    ActsTaken σ st [act] a b (fun w => w = v) (FromAct st act a b (fun w => w = v)) := by
  obtain ⟨batch, fresh, step⟩ := prepare_one run v input cover
  apply taken_one
  intro w same _
  subst w
  exact ⟨batch, fresh, step⟩

/-- Even a correct destination and a typed saved value cannot reconstruct
the ordinary write when the holder has ended. -/
theorem ended_destination {σ : StateSetting} {s : ExchangeOrigin.Site σ}
    {st : State σ} {a : ArrivalAt σ} {v : SValuation}
    (resolved : ExchangeOrigin.Destination st a v s.ref s.right.path s.q)
    (typed : ValueTyped st v (s.name ++ " operand 0"))
    (ended : referenceValid st a v s.ref = false) : ¬ WriteStands st v a s.last := by
  intro stands
  have valid := (ExchangeOrigin.Destination.write_stands (s := s) resolved typed).mp stands
  rw [ended] at valid
  cases valid

/-- Either execution constructor supplies an output satisfying the exact
postcondition, even when an ordinary step at this cut is impossible. -/
theorem covered_finish {σ : StateSetting} {s : ExchangeOrigin.Site σ}
    {mid : ArrivalAt σ} {out : SValuation → Prop} {last : ExchangeOrigin.Cut σ}
    (p : ExchangeOrigin.Pending s mid out) (laws : StateLaws σ)
    (wf : p.cut.st.WellFormed = true) (formed : s.last.formedIn p.cut.st = true)
    (run : ActsTaken.At p.cut [s.last] last) {v : SValuation} (input : out v)
    (cover : CoversUnder σ p.cut.st mid v) :
    ∃ u, last.admits u ∧ CoversUnder σ last.st last.arrival u ∧ KeepsInputs p.cut.st v u := by
  obtain ⟨u, admitted, after, kept, _⟩ := StateProof.finish_input laws wf formed run.pending_one.2.1 input cover
  refine ⟨u, admitted, ?_, kept⟩
  rw [run.state]
  exact after

#print axioms covered_finish
#print axioms StateProof.finish_input
#print axioms singleton_input
#print axioms ended_destination
#print axioms Kernel.ExchangeOrigin.Pending.destination
#print axioms Kernel.ExchangeOrigin.Destination.ordinary
#print axioms Kernel.ExchangeOrigin.Destination.write_stands

end Review2416Reconstruction
