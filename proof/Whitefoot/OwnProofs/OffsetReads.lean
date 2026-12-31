module

public import Whitefoot.OwnProofs.EventPlaces
public import Whitefoot.KeyTapes
public import Whitefoot.ViewsProof.Positions

/-! # The reads of computed offsets in later arguments -/

@[expose] public section

namespace Kernel
variable {T : Type}

/-- A descriptor in the concatenated trace is either an explicit
offset value or a position read of the operand supplying it. -/
theorem ViewsProof.inputs_position_at {T : Type} {kw : ReadWidths} {c : Ctx T}
    {st : AState T} {ps : List (RPlace T)} {a : SAccess T} {k w : Nat} {q : RPlace T}
    (atIndex : (ps.flatMap (resolveInputs kw c st))[k]? = some a)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ p ∈ ps, ∃ r, (r = p ∨ r ∈ computedInputs c.body c.body.inlineOffsets p) ∧
      (a ∈ valueRead kw c st r ∨
        ∃ base, (base = r ∨ ∃ i, (i,base) ∈ c.body.directKeys) ∧
          ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc) := by
  obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  refine ⟨p,hp,?_⟩
  rcases resolveInputs_cases mem with h | ⟨r,hr,h | h⟩
  · exact ⟨p,.inl rfl,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inl h⟩

end Kernel
