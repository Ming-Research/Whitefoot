module

public import Whitefoot.DescribeProof.LedCuts
public import Whitefoot.DescribeProof.RootTypes.Code

/-!
# An offset between its evaluation and a direct use (#2191)

An offset may alias a node made before the row. Use the value of the
expression that produced the offset, including when that node is old.
The check of a later subscript needs the earlier offsets to be readable
at that check, even when the rest of the place has yet to be evaluated.
-/

@[expose] public section


namespace Kernel.LedAlike

open StateProof StateProof.Extend FormsProof DescribeProof

variable {σ : StateSetting} {st : State σ} {done : List (Act σ)} {v : SValuation} {i : String}

structure OffsetAt (st : State σ) (done : List (Act σ)) (v : SValuation) (i : String) : Prop where
  read : (st.applyAll (evaluating [i] done)).readsVal i = true
  typed : ValueTyped (st.applyAll done) v i

/-- Taking a longer prefix through other offsets keeps this name. -/
theorem OffsetAt.readable (offset : OffsetAt st done v i) (laws : StateLaws σ)
    (well : st.WellFormed = true) {pre later : List (Act σ)}
    (split : done = pre ++ later) (formed : st.actsFormed pre = true)
    (miss : ∀ x ∈ later, x.gives i = false) : (st.applyAll pre).readsVal i = true := by
  have read := offset.read
  rw [split, evaluating_done (names := [i]) (done := pre) (future := later) (fun x mem n inside => by
    obtain rfl := List.mem_singleton.1 inside
    exact miss x mem)] at read
  obtain ⟨rest, eq, _⟩ := evaluating_split [i] pre
  rw [eq, actsFormed_append, Bool.and_eq_true] at formed
  have kept := RootTypes.keeps_acts laws (wellFormed_iff.1 (acts_wellFormed laws well formed.1)) formed.2
  rw [eq, State.applyAll_append, State.readsVal, kept.names.canon (named_of_readsVal read)]
  exact kept.nodes.isVal read

end Kernel.LedAlike
