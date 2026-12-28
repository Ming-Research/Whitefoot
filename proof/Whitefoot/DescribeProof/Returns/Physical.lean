import Whitefoot.StateProof.Header.Written
import Whitefoot.StateProof.RowPlaces

/-!
# The physical places of an effect on a single referent

An observation of a present part already gives a writable slot.
An absent part, such as the next slot of a window, needs a separate
check. Support observations supply layout data and are never written.
-/

namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {idx : String → Option Int} {ty : σ.Ty} {row : RowRegion} {a : Owned}

/-- The checks on an observation before assigning physical places. -/
def PhysicalRow (σ : StateSetting) (row : RowRegion) (idx : String → Option Int)
    (ty : σ.Ty) (a : Owned) : Prop :=
  ∀ x ∈ row.parts σ idx ty (some a) false, x.typed = true ∧ x.backed = true ∧
    (x.support = false → a.unmapped x.path = true ∧
      (a.at? x.path = none → (a.setAt x.path none).isSome = true))

private theorem takes_part {r : Path} (clear : a.unmapped r = true)
    (empty : a.at? r = none → (a.setAt r none).isSome = true) :
    StateProof.CallWrites.Takes a a r := by
  have room : r ≠ [] → (a.setAt r none).isSome = true := by
    intro ne
    cases found : a.at? r with
    | none => exact empty found
    | some => exact setAt_of_at ne found
  refine ⟨?_, room⟩
  rintro y ⟨tail, rfl⟩ ne
  refine ⟨rfl, ?_⟩
  cases tail with
  | nil => exact absurd (List.append_nil y).symm ne
  | cons i rest =>
    have notMap := unmapped_iff.mp clear y (i :: rest) rfl (List.cons_ne_nil _ _)
    obtain ⟨b, write⟩ := Option.isSome_iff_exists.mp (room (by simp))
    obtain ⟨parent, _, found, _, step⟩ := setAt_above y i rest a b none write
    rw [CallWrites.shapeAt_some, found]
    cases parent with
    | agg => rfl
    | keyed m => exact absurd found (notMap m)
    | _ => cases step

theorem PhysicalRow.places (good : PhysicalRow σ row idx ty a) (q : Place) (ks : List Place) :
    ∃ ps, row.places σ idx ty (.ref q ks) (some a) = some ps ∧
      ∀ z ∈ ps, ∃ tail, z = ⟨q.root, q.path ++ tail⟩ ∧ StateProof.CallWrites.Takes a a tail := by
  obtain ⟨ps, places, _⟩ := RowPlaces.row_placed (σ := σ) (row := row) (idx := idx)
    (ty := ty) (h := .ref q ks) (w := some a) fun x mem =>
      ⟨(good x mem).1, (good x mem).2.1, fun _ => rfl⟩
  refine ⟨ps, places, ?_⟩
  intro z hz
  obtain ⟨x, mem, terminal, atPlace⟩ := HeaderPlaces.places_part places hz
  obtain ⟨clear, empty⟩ := (good x mem).2.2 terminal
  change some (⟨q.root, q.path ++ x.path⟩ : Place) = some z at atPlace
  exact ⟨x.path, (Option.some.inj atPlace).symm, takes_part clear empty⟩

end Kernel.DescribeProof.Returns
