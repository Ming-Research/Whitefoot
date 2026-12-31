module

public import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
public import Whitefoot.DescribeProof.Returns.ObservationSubtree

/-! # Isolated measure words during ordinary typed writes (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

/-- A write covering the parent would either violate separation or
give a strictly shorter write on this very parameter. -/
theorem isolated_parent {T : Type} {body : Body T} {act : ActId} {entry : Store}
    {e : RowEntry} {z c p : Place} {keys : List Place} {j : Nat}
    (apart : ParameterWritesApart entry body act)
    (saved : entry.root? (.binding act (entryName e.path.param)) = some (.ref z keys))
    (mem : e ∈ body.row) (word : z.below e.path.below = c.below [j])
    (isolated : ∀ f ∈ body.row, f.cat = .writes → f.path.param = e.path.param →
      f.path.below <+: e.path.below → f.path.below = e.path.below)
    (under : ∃ q ∈ writeEntryPlaces entry body act, q.covers p = true) :
    p.covers c = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  obtain ⟨q, chosen, over⟩ := under
  obtain ⟨f, member, write, selected⟩ := WaitingKept.written_entry chosen
  have parent := ov_covers_trans over hit
  have covers := ov_covers_trans parent (ov_covers_below c [j])
  rw [← word] at covers
  by_cases same : f.path.param = e.path.param
  · rw [same, saved, heldRowPlaces_ref, List.mem_singleton] at selected
    subst q
    have pre : f.path.below <+: e.path.below :=
      (List.prefix_append_right_inj z.path).mp (ov_covers_iff.mp covers).2
    rw [isolated f member write same pre, word] at parent
    have lt : c.path.length < (c.below [j]).path.length := StoreEdits.below_lt
    exact (Nat.not_le_of_lt lt) (ov_covers_iff.mp parent).2.length_le
  have cut : CutPath e (.ref z keys) e.path.below (z.below e.path.below) := ⟨rfl, rfl⟩
  have clear := apart f member write e mem (Ne.symm same) q _ ⟨q, selected, ov_covers_refl q⟩
    (cut.under saved)
  simp [Place.overlaps, covers] at clear

/-- Each destination has its type in the store immediately before
the put. A direct layout edit is a separate case. -/
theorem RowStart.measures_of_typed_edits {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a : ArrivalAt σ} {last : Store} {T : Type}
    {body : Body T} {act : ActId} {known : List (String × FormalReads)}
    (S : RowStart known body act st a) (tc : TypeCells T) (rt : Root → Option T)
    (windows : ∀ r d z keys, st.formal? r = some d → a.capture d = some (.ref z keys) →
      ∀ e ∈ body.row, e.cat = .writes → e.path.param = d.parameter →
      (∃ i, RowStep.measure i ∈ e.path.steps) →
      (∀ f ∈ body.row, f.cat = .writes → f.path.param = d.parameter →
        f.path.below <+: e.path.below → f.path.below = e.path.below) →
      ∃ c : Place, ∃ j b u, z.below e.path.below = c.below [j] ∧ j ≠ Layout.slots ∧
        RowEdit.addressTy tc a.store rt c = some b ∧ tc.elem b = some u)
    (edits : a.store = last ∨ Relation.TransGen (fun s t : Store =>
      ∃ p value ty, s.put p value = some t ∧ RowEdit.addressTy tc s rt p = some ty ∧
        ∃ q ∈ writeEntryPlaces a.entry body act, q.covers p = true) a.store last) :
    MeasuresKeptAtReturn body.row st info v a last := by
  intro r d z keys formal cap e mem write param measured _ isolated p _ below
  obtain ⟨c, j, b, u, word, slot, addr, elem⟩ :=
    windows r d z keys formal cap e mem write param measured isolated
  have saved : a.entry.root? (.binding act (entryName e.path.param)) = some (.ref z keys) := by
    rw [param]
    exact (S.saved r d (S.formal formal)).trans cap
  let step := fun s t : Store =>
    ∃ p value ty, s.put p value = some t ∧ RowEdit.addressTy tc s rt p = some ty ∧
      ∃ q ∈ writeEntryPlaces a.entry body act, q.covers p = true
  let kept := fun s : Store => RowEdit.addressTy tc s rt c = some b ∧
    ownedAt s (c.below [j]) = ownedAt a.store (c.below [j])
  have advance : ∀ {s t}, step s t → kept s → kept t := by
    rintro s t ⟨dest, value, ty, put, typed, under⟩ ⟨atWindow, prior⟩
    have off := isolated_parent S.apart saved mem word
      (fun f hf cat name => isolated f hf cat (name.trans param)) under
    have miss := typed_spares_support atWindow elem slot off typed
    refine ⟨(RowEdit.addressTy_put put (fun h => by rw [off] at h; cases h)).trans atWindow, ?_⟩
    unfold ownedAt at prior ⊢
    rw [FrameStep.get?_put_apart put miss]
    exact prior
  have along : ∀ {s t}, Relation.TransGen step s t → kept s → kept t := by
    intro s t steps
    induction steps with
    | single one => exact advance one
    | tail _ one ih => exact fun prior => advance one (ih prior)
  have finish : kept last := by
    rcases edits with eq | steps
    · rw [← eq]
      exact ⟨addr, rfl⟩
    exact along steps ⟨addr, rfl⟩
  rw [word] at below
  obtain ⟨tail, rfl⟩ := covers_split below
  rw [ownedAt_suffix, ownedAt_suffix, finish.2]

end Kernel.ReferentVersions
