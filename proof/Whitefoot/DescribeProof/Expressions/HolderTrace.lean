module

public import Whitefoot.OwnProofs.Resolution

/-!
# The trace of a live holder

A holder valid at an event names a reference valid in the trace.
-/

@[expose] public section

namespace Kernel.DescribeProof

/-- The static holder comes from the begin event. Its current trace
validity comes from the frame at the wait. -/
theorem holder_trace {lent : ObjId → Bool} {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {store : Store} {trace : History} {rootTy : Root → Option Ty} {b : Body Ty}
    {act : ActId} {a : AState Ty} {y : String}
    (agree : frameAgrees lent tc val store trace rootTy b act [] [] a = true)
    (valid : FirstEvent.Valid a.holders y) : Kernel.refValid trace (.binding act y) = true := by
  obtain ⟨z, found, good⟩ := valid
  have name : z.name = y := by simpa using List.find?_some found
  rw [← name]
  obtain ⟨_, _, _, _, _, _, now, _⟩ := holder_of_frameAgrees agree (List.mem_of_find?_eq_some found) good
  exact now

end Kernel.DescribeProof
