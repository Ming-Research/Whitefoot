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

#print axioms singleton_input

end Review2416Reconstruction
