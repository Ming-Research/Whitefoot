module

public import Whitefoot.DescribeProof.Returns.Physical
public import Whitefoot.StateProof.Selections

/-! # Destinations through a captured range

The leading index is an ordinal in the capture. Retain it when
recovering the physical place, including for a projected reslice. -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof PlacesAgree

variable {σ : StateSetting} {idx : String → Option Int} {ty el : σ.Ty}
  {s : Store} {es : List Place} {row : RowRegion}

def ProjectedPart (s : Store) (es : List Place) (x : ObservedPart) : Prop :=
  x.typed = true ∧ x.backed = true ∧ (x.support = false →
    ∃ i p tail, es[i]? = some p ∧ x.path = i :: tail ∧
      CallWrites.Takes (projectRange s es) (projectRange s es) (i :: tail))

def ProjectedRow (σ : StateSetting) (idx : String → Option Int) (ty : σ.Ty)
    (s : Store) (es : List Place) (o : ObservationPath) : Prop :=
  ∀ x ∈ observePath σ idx o [] ty (some (projectRange s es)) true, ProjectedPart s es x

private theorem element_part (elem : σ.element ty = some el) (held : ElementsHeld σ s ty es)
    {i : Nat} (inside : i < es.length) :
    ProjectedPart s es {
      path := [i]
      value := (projectRange s es).at? [i]
      typed := ((projectRange s es).at? [i]).all fun x => typedHeld σ (.owned x) el } := by
  obtain ⟨u, hu, each⟩ := held
  cases Option.some.inj (elem.symm.trans hu)
  obtain ⟨a, here, typed⟩ := each es[i] (List.getElem_mem inside)
  have atSlot : (projectRange s es).at? [i] = some a := by
    rw [run_part, List.getElem?_eq_getElem inside, Option.bind_some, here]
  refine ⟨?_, rfl, fun _ => ⟨i, es[i], [], List.getElem?_eq_getElem inside, rfl, ?_⟩⟩
  · change ((projectRange s es).at? [i]).all (fun x => typedHeld σ (.owned x) el) = true
    rw [atSlot]
    exact typed
  · exact takes_part rfl (fun missing => absurd (atSlot.symm.trans missing) (by simp))

theorem range_whole (held : ElementsHeld σ s ty es) : ProjectedRow σ idx ty s es [] := by
  intro x hx
  obtain ⟨el, elem⟩ := Option.isSome_iff_exists.mp held.element
  rw [observe_elements idx [] ty el _ elem] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact element_part elem held (i := i) (by rw [← projectRange_count s es]; exact List.mem_range.mp hi)

theorem ProjectedRow.places (good : ProjectedRow σ idx ty s es
    (row.region fun t => match t with | .name n => idx n | _ => none)) (base : RunBase) (ks : List Place) :
    ∃ ps, row.places σ idx ty (.range base es ks) (some (projectRange s es)) = some ps ∧
      ∀ z ∈ ps, ∃ i p tail, es[i]? = some p ∧ z = p.below tail ∧
        CallWrites.Takes (projectRange s es) (projectRange s es) (i :: tail) := by
  obtain ⟨ps, ok, _⟩ := RowPlaces.row_placed (σ := σ) (row := row) (idx := idx)
    (ty := ty) (h := .range base es ks) (w := some (projectRange s es)) (by
      intro x hx
      obtain ⟨typed, backed, each⟩ := good x hx
      refine ⟨typed, backed, fun terminal => ?_⟩
      obtain ⟨i, p, tail, found, path, _⟩ := each terminal
      rw [CallWrites.physical_placeOf, path]
      change (es[i]?.map fun p => p.below tail).isSome = true
      rw [found]
      rfl)
  refine ⟨ps, ok, ?_⟩
  intro z hz
  obtain ⟨x, hx, terminal, atPlace⟩ := HeaderPlaces.places_part ok hz
  obtain ⟨i, p, tail, found, path, takes⟩ := (good x hx).2.2 terminal
  rw [path] at atPlace
  change (es[i]?.map fun p => p.below tail) = some z at atPlace
  rw [found, Option.map_some] at atPlace
  exact ⟨i, p, tail, found, (Option.some.inj atPlace).symm, takes⟩

end Kernel.DescribeProof.Returns
