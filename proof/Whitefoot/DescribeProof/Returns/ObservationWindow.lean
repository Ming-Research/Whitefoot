import Whitefoot.DescribeProof.Returns.ObservationEntry

/-!
# The window of an auxiliary observation

Recover the address in the entry store. The observation may be of a
later value. Only the shapes at the parents of the window must persist.
-/

namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites StateProof.PlacesAgree

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T}
  {s : Store} {p : Place} {b : T} {w W : Option Owned} {base : Path}
  {steps : List RowStep} {part : ObservedPart} {suffix : List (StepR T)}

/-- At each visited address that holds a value, entry typing supplies
the aggregate needed by a field step. -/
def FitsBelow (tc : TypeCells T) (s : Store) (rt : Root → Option T) (p : Place) : Prop :=
  ∀ c v a, p.covers c = true → RowEdit.addressTy tc s rt c = some v → ownedAt s c = some a →
    ∃ k, fitsF tc k v a [] = true

private theorem tag_kept {x y : Option Owned} {v : Nat}
    (same : x.map Owned.shape = y.map Owned.shape) (tag : x.bind Owned.tag? = some v) :
    y.bind Owned.tag? = some v := by
  obtain ⟨a, rfl, ha⟩ := Option.bind_eq_some_iff.mp tag
  cases a <;> try cases ha
  obtain ⟨a, rfl, eq⟩ := Option.map_eq_some_iff.mp same.symm
  cases a <;> cases eq
  exact ha

/-- The last step selects a word at a storage type. Neither a stale tag
nor a sibling of a different variant can establish the address. -/
theorem MeasureSupportAt.window (support : MeasureSupportAt σ part base w steps)
    (typed : RegionReads.PathTyped tc b (steps.map RowStep.toStepR ++ suffix))
    (present : W.bind (·.at? base) = w)
    (fit : FitsBelow tc s rt p) (addr : RowEdit.addressTy tc s rt (p.below base) = some b)
    (shapes : ∀ q : Path, q <+: base ++ steps.map RowStep.part → q ≠ base ++ steps.map RowStep.part →
      shapeAt W q = (ownedAt s (p.below q)).map Owned.shape) :
    ∃ pre i j rest t u, base ++ steps.map RowStep.part = pre ++ [i] ∧ part.path = pre ++ (j :: rest) ∧
      j ≠ Layout.slots ∧ j ≠ Layout.len ∧ j ≠ i ∧
      RowEdit.addressTy tc s rt (p.below pre) = some t ∧ tc.elem t = some u := by
  induction support generalizing b with
  | @measure pre a i j rest t m _ path slot len ne =>
    change RegionReads.PathTyped _ _ (.measure i :: suffix) at typed
    cases typed with
    | many _ _ impossible => cases impossible
    | measure _ _ elem => exact ⟨pre, i, j, rest, _, _, rfl, path, slot, len, ne, addr, elem⟩
  | @field pre x i tail exists_ _ ih =>
    change RegionReads.PathTyped _ _ (.field i :: _) at typed
    cases typed with
    | many _ _ impossible => cases impossible
    | @field _ u _ _ plain elem variants field more =>
      have same := shapes pre ⟨_, rfl⟩ (by simp [RowStep.part])
      unfold shapeAt at same
      rw [present] at same
      obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp exists_
      rw [eq] at same
      obtain ⟨v, held, _⟩ := Option.map_eq_some_iff.mp same.symm
      obtain ⟨_, good⟩ := fit _ _ _ (ov_covers_below p pre) addr held
      have tagged := TypedPath.tagged_of_fit plain good
      have target : partTy tc b v i = some u := by
        cases v <;> try cases tagged
        simpa only [partTy, variants] using field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain elem target)
      rw [below_twice] at child
      have next := ih more (by rw [at_append, present]) child (by
        simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using shapes)
      simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using next
  | @payload pre x tag i tail active _ ih =>
    change RegionReads.PathTyped _ _ (.payload tag i :: _) at typed
    cases typed with
    | many _ _ impossible => cases impossible
    | @payload _ u _ _ fs _ plain elem variant field more =>
      have same := shapes pre ⟨_, rfl⟩ (by simp [RowStep.part])
      unfold shapeAt at same
      rw [present] at same
      obtain ⟨v, held, tagged⟩ := Option.bind_eq_some_iff.mp (tag_kept same active)
      have target : partTy tc b v i = some u := by
        cases v <;> try cases tagged
        cases tagged
        cases vs : tc.variants b with
        | nil => rw [vs] at variant; cases variant
        | cons =>
          rw [vs] at variant
          simp only [partTy, vs, variant, Option.getD_some]
          exact field
      have child := RowHeldFit.addressTy_below addr (RowHeldFit.route_field (held_of_owned held) plain elem target)
      rw [below_twice] at child
      have next := ih more (by rw [at_append, present]) child (by
        simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using shapes)
      simpa only [List.map_cons, RowStep.part, List.append_assoc, List.singleton_append] using next

end Kernel.ReferentVersions
