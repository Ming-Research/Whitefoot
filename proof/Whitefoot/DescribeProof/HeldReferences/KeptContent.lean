module

public import Whitefoot.StateProof.Growing

/-! # Values of earlier nodes after supplying an operand [STATE-2] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing

variable {σ : StateSetting}

theorem content_kept {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {u w : SValuation} (keeps : KeepsInputs S u w) {x : String}
    (has : S.has x = true) : contentIn (evalAll σ w T) x = contentIn (evalAll σ u S) x := by
  obtain ⟨n, hn, rfl⟩ := node_of_has has
  rw [content_sub w wS wT sub n hn, ← keeps n hn]

end Kernel.DescribeProof.HeldReferences
