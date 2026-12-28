import Whitefoot.DescribeProof.WaysKept.Paths
import Whitefoot.OwnProofs.FitEdit
import Whitefoot.OwnProofs.StoreEdits

/-!
# Address types along a surviving reference [REF-2, TYPE-2]

A route reads a variant tag at a field step, but does not inspect
window bounds. Thus even for a caller binding no longer tracked by the
analysis we can use the same root typing to project a fit at the end.
-/

namespace Kernel.WaysKept

variable {Ty : Type} {tc : TypeCells Ty} {rt : Root → Option Ty}
  {s t : Store} {held : Held} {z : Place}

private theorem part_kept {x y : Option Held} (same : RowKept.SameHead x y)
    {a : Owned} (got : x = some (.owned a)) (tc : TypeCells Ty) (T : Ty) (i : Nat) :
    ∃ b, y = some (.owned b) ∧ partTy tc T b i = partTy tc T a i := by
  cases same <;> cases got <;> exact ⟨_, rfl, rfl⟩

theorem HeadsKept.route (heads : HeadsKept s t held) (mem : z ∈ heldPlaces held) :
    ∀ (path : Path) (p : Place) (T U : Ty), (p.below path).covers z = true →
      RowEdit.route tc s p T path = some U → RowEdit.route tc t p T path = some U
  | [], _, _, _, _, h => h
  | i :: rest, p, T, U, over, h => by
    unfold RowEdit.route at h ⊢
    split at h
    · cases h
    · rename_i plain
      rw [ite_eq_right plain]
      cases el : tc.elem T with
      | none =>
        simp only [el] at h ⊢
        split at h
        · rename_i a got
          have above := ov_covers_below p (i :: rest)
          have ne : p ≠ z := by
            intro eq
            have back := (ov_covers_iff.mp over).2.length_le
            rw [← eq] at back
            exact Nat.not_lt_of_ge back StoreEdits.below_lt
          obtain ⟨b, read, same⟩ := part_kept (heads z p (ov_covers_trans above over) (.inl ⟨mem, ne⟩)) got tc T i
          obtain ⟨mid, part, next⟩ := Option.bind_eq_some_iff.mp h
          simp only [read, same, part, Option.bind_some]
          exact HeadsKept.route heads mem rest (p.below [i]) mid U
            (by rw [RowLastBinding.below_below]; exact over) next
        · cases h
      | some e =>
        simp only [el] at h ⊢
        cases rest with
        | nil => cases h
        | cons j tail =>
          dsimp only at h ⊢
          split at h
          · rename_i slot
            rw [ite_eq_left slot]
            exact HeadsKept.route heads mem tail (p.below [i, j]) e U (by rw [RowLastBinding.below_below]; exact over) h
          · cases h
termination_by path => path.length

theorem HeadsKept.address (heads : HeadsKept s t held) (mem : z ∈ heldPlaces held)
    {p : Place} {T : Ty} (over : p.covers z = true) (address : RowEdit.addressTy tc s rt p = some T) :
    RowEdit.addressTy tc t rt p = some T := by
  obtain ⟨U, root, path⟩ := Option.bind_eq_some_iff.mp address
  exact Option.bind_eq_some_iff.mpr ⟨U, root, heads.route mem p.path ⟨p.root, []⟩ U T over path⟩

/-- A covered target may itself be a descriptor. Its containing value
then lies between the argument and the target. -/
theorem HeadsKept.fit_below (heads : HeadsKept s t held) (mem : z ∈ heldPlaces held)
    (law : LawfulCells tc) {p : Place} {T U : Ty} (over : p.covers z = true)
    (address : RowEdit.addressTy tc s rt p = some T) (target : RowFormedStep.PlaceAt tc s rt U z)
    (fit : holdsFitExcept tc t T p [] = true) {c : Owned} (found : t.get? z = some (.owned c)) :
    holdsFitExcept tc t U z [] = true := by
  have project : ∀ q u, p.covers q = true → q.covers z = true → RowEdit.addressTy tc s rt q = some u →
      ∀ b, t.get? q = some (.owned b) → holdsFitExcept tc t u q [] = true := by
    intro q u above below addr b get
    obtain ⟨_, ok⟩ := FitEdit.fit_down law fit (heads.address mem over address) (heads.address mem below addr) above get
    exact FitEdit.fit_of_get get ok
  rcases target with addr | ⟨rfl, word⟩
  · exact project z U over (ov_covers_refl _) addr c found
  · obtain ⟨q, ws, u, rfl, path, base⟩ := wordPos_iff.mp word
    obtain ⟨b, get⟩ := EntriesTyped.get_owned_of_below (wordPath_ne path) found
    rcases RowEdit.word_over path base (.inl ⟨T, address⟩) over with above | eq
    · exact RowHeldFit.word_fit law path (project q u above (ov_covers_below _ _) base b get)
    · subst p
      rw [RowEdit.wordPos_typed address] at word
      cases word

end Kernel.WaysKept
