module

public import Whitefoot.RegionReads
public import Whitefoot.StateProof.Selections

/-!
# What an observation shows of a shorter one

A test of a variant observes the tag of a value, and a path to a field of the
variant's payload observes that tag on its way. So whatever is observed along
the first is observed along the second (`ObservedAlong`), and a write that
leaves the second leaves the first.
-/

@[expose] public section


namespace Kernel
namespace StateProof

open RegionReads

variable {σ : StateSetting}

private theorem tail_along {base : Path} {s : Option Nat} {F G : Nat → List ObservedPart}
    (more : ∀ k, ∀ x ∈ F k, x ∈ G k) : ∀ x ∈ slotTail base s F, x ∈ slotTail base s G := by
  intro x hx
  cases s with
  | none => exact hx
  | some k =>
    rcases List.mem_cons.1 hx with eq | hx
    · exact List.mem_cons.2 (.inl eq)
    · exact List.mem_cons_of_mem _ (more k x hx)

private theorem flat_along {α : Type} {ks : List α} {F G : α → List ObservedPart}
    (more : ∀ k, ∀ x ∈ F k, x ∈ G k) : ∀ x ∈ ks.flatMap F, x ∈ ks.flatMap G := by
  intro x hx
  obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨k, hk, more k x hx⟩

theorem observed_along (idx : String → Option Int) {o o' : ObservationPath} (along : ObservedAlong σ o o') :
    ∀ (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) {x : ObservedPart},
      x ∈ observePath σ idx o base ty w projected → x ∈ observePath σ idx o' base ty w projected := by
  induction along with
  | same => exact fun _ _ _ _ _ hx => hx
  | tag vn f rest none_ =>
    intro base ty w projected x hx
    rw [step_payload, none_ ty] at hx
    rw [step_payload]
    have eq : x = { absentPart base with number := (w.bind Owned.tag?).map Int.ofNat, present := w.isSome } := by
      rcases List.mem_cons.1 hx with eq | bad
      · exact eq
      · generalize σ.variants ty = vs at bad
        cases vs <;> exact absurd bad List.not_mem_nil
    exact List.mem_cons.2 (.inl eq)
  | @step s o o' _ ih =>
    have index : ∀ (z : Int) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool),
        ∀ x ∈ observePath σ idx (.index z :: o) base ty w projected,
          x ∈ observePath σ idx (.index z :: o') base ty w projected := by
      intro z base ty w projected x hx
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z _ base ty w projected he] at hx ⊢
        exact hx
      | some el =>
        rw [step_index idx z _ base ty el w projected he] at hx ⊢
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (tail_along (fun _ _ h => ih _ _ _ _ h) x hx)
    have stored : ∀ (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool) (k : Nat),
        ∀ x ∈ storedParts σ idx o base ty w projected k, x ∈ storedParts σ idx o' base ty w projected k := by
      intro base ty w projected k x hx
      cases he : σ.element ty with
      | none =>
        rw [stored_none idx _ base ty w projected k he] at hx ⊢
        exact hx
      | some el =>
        have eq : ∀ p, storedParts σ idx p base ty w projected k = slotTail base (storedOf projected w k) fun k =>
            observePath σ idx p (base ++ slotAt σ projected ty k) el (w.bind fun a => a.at? (slotAt σ projected ty k))
              false := by
          intro p
          unfold storedParts
          rw [he]
          rfl
        rw [eq] at hx ⊢
        exact tail_along (fun _ _ h => ih _ _ _ _ h) x hx
    intro base ty w projected x hx
    cases s with
    | missing =>
      rw [observe_missing] at hx ⊢
      exact hx
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f _ base ty w projected hf] at hx ⊢
        exact hx
      | some r =>
        rw [step_field idx f _ base ty r.2 r.1 w projected hf] at hx ⊢
        cases hw : w.isSome with
        | false =>
          rw [hw] at hx
          exact hx
        | true =>
          rw [hw, ite_eq_left rfl] at hx
          rw [ite_eq_left rfl]
          exact ih _ _ _ _ hx
    | payload v f =>
      rw [step_payload] at hx ⊢
      rcases List.mem_cons.1 hx with eq | hx
      · exact List.mem_cons.2 (.inl eq)
      refine List.mem_cons_of_mem _ ?_
      cases hv : σ.variants ty with
      | none =>
        rw [hv] at hx
        exact absurd hx List.not_mem_nil
      | some vs =>
        cases hf : σ.payloadField ty v f with
        | none =>
          rw [hv, hf] at hx
          exact absurd hx List.not_mem_nil
        | some r =>
          rw [hv, hf] at hx
          dsimp only at hx ⊢
          split at hx
          · rename_i active
            rw [ite_eq_left active]
            exact ih _ _ _ _ hx
          · exact absurd hx List.not_mem_nil
    | measure m =>
      cases projected with
      | false =>
        rw [step_measure] at hx ⊢
        exact hx
      | true =>
        rw [step_length] at hx ⊢
        exact hx
    | index z => exact index z base ty w projected x hx
    | every =>
      rw [step_every] at hx ⊢
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      refine List.mem_append_right _ ?_
      rcases List.mem_cons.1 hx with eq | hx
      · exact List.mem_cons.2 (.inl eq)
      · exact List.mem_cons_of_mem _ (flat_along (fun k => index _ base ty w projected) x hx)
    | group sel =>
      rw [step_group] at hx ⊢
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      refine List.mem_append_right _ ?_
      generalize positionsOf σ idx projected ty w sel = ks at hx ⊢
      cases ks with
      | none => exact hx
      | some ks =>
        rcases List.mem_cons.1 hx with eq | hx
        · exact List.mem_cons.2 (.inl eq)
        refine List.mem_cons_of_mem _ (flat_along (fun k x hx => ?_) x hx)
        cases sel with
        | interval => exact index _ base ty w projected x hx
        | _ => exact stored base ty w projected k x hx

end StateProof
end Kernel
