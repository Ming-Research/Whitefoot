import Whitefoot.ExchangeDestination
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

#print axioms singleton_input
#print axioms ended_destination
#print axioms Kernel.ExchangeOrigin.Pending.destination
#print axioms Kernel.ExchangeOrigin.Destination.ordinary
#print axioms Kernel.ExchangeOrigin.Destination.write_stands

end Review2416Reconstruction
