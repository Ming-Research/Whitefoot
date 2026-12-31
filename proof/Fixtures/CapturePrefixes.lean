import Whitefoot.OwnProofs.CaptureInduction

/-! # One assignment read by the consumers of a whole prefix -/

namespace CapturePrefixes

open Kernel CaptureArrival

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {Q : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource} {N : Nat} {b : Body Ty}
  {reads : Nat → ActId → List (Nat × Nat)}

/-- The ownership inputs of every turn and the history of every activation
come with the same assignment, also when the last step ends the execution. -/
theorem wholePrefix (s : Supply Q ms ss N b reads) :
    ∃ val tracks vs k, k ≤ N ∧ N ≤ k + 1 ∧ (Q.withVal val).InputsOn ms ss N ∧
      (∀ j ≤ k, val (ms j) = fun f => vs j f.readAct) ∧
      ∀ i ≤ k, ∀ a, ∃ j ≤ i, tracks i a = tracks j a ∧ DeliveredAt Q ms ss b tracks vs a j := by
  obtain ⟨val, tracks, vs, k, h⟩ := s.covered
  exact ⟨val, tracks, vs, k, h.last.1, h.last.2, h.inputs, h.held, fun i hi a => h.cut.delivered a i hi⟩

#print axioms wholePrefix

end CapturePrefixes
