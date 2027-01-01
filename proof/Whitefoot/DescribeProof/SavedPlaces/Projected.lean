module

public import Whitefoot.StateProof.Header.NamedPlaces
public import Whitefoot.StateProof.Beside

/-! # The first index of a projected reference [REF-1, STATE-5]

The index belongs to the captured sequence. A map in the selected
element has its own slots, reached only after this step.
-/

@[expose] public section

namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.NamedPlaces

variable {σ : StateSetting}

/-- A numbered part of a sequence, whether or not it holds a value. -/
theorem stands_part {w : Owned} {k : Nat} (inside : k < w.partCount) : Stands (some w) [k] := by
  intro r i s eq
  cases r with
  | nil =>
    cases eq
    cases w with
    | agg hp t ps => exact ⟨hp, t, ps, Writes.at_nil _, inside⟩
    | _ => exact absurd inside (Nat.not_lt_zero _)
  | cons _ _ => simp at eq

/-- An index into a run's content names the part it numbers, and what the rest of
the path names from there. -/
theorem wild_index {y : Owned} {u el e : σ.Ty} {i : String} {rest : SPath} {k : Nat} {r : Path}
    (inside : k < y.partCount) (element : σ.element u = some el)
    (below : (r, e) ∈ wildParts σ false (y.at? [k]) el rest) :
    ([k] ++ r, e) ∈ wildParts σ true (some y) u (.index i :: rest) := by
  have slots : (some y).bind (·.at? (slotsBelow σ true u)) = some y := Writes.at_nil y
  rw [wildParts, StateSetting.wild_of_element element, slots]
  refine List.mem_flatMap.2 ⟨k, ?_, List.mem_map.2 ⟨(r, e), below, rfl⟩⟩
  cases y with
  | agg _ _ ps => exact List.mem_range.2 inside
  | _ => exact absurd inside (Nat.not_lt_zero _)

/-- A projected index can stop at the element itself. The location
exists even if that element is vacant. -/
theorem projected_element {w : Owned} {ty el : σ.Ty} {k : Nat} {i : String}
    (inside : k < w.partCount) (element : σ.element ty = some el) :
    ([k], el) ∈ wildParts σ true (some w) ty [.index i] ∧ Stands (some w) [k] := by
  refine ⟨wild_index (r := []) inside element ?_, stands_part inside⟩
  rw [wildParts]
  exact List.mem_cons_self

end Kernel.DescribeProof.SavedPlaces
