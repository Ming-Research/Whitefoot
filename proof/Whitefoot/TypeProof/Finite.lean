module

public import Whitefoot.TypeProof.Dependencies

/-! # Finite covers for the instance judgments

A cover can include extra elements and repeat elements. Only the final
enumeration of a judgment needs exact membership and no repetitions.
-/

@[expose] public section


namespace Kernel.L3

variable {α β : Type} {P Q : α → Prop}

def Cover (P : α → Prop) : Prop :=
  ∃ xs : List α, ∀ x, P x → x ∈ xs

theorem FiniteSet.cover (h : FiniteSet P) : Cover P := by
  obtain ⟨xs, _, mem⟩ := h
  exact ⟨xs, fun x => (mem x).mpr⟩

theorem Cover.finiteSet (h : Cover P) : FiniteSet P := by
  obtain ⟨xs, h⟩ := h
  induction xs generalizing P with
  | nil => exact ⟨[], by simp, fun x => ⟨(fun hx => nomatch hx), h x⟩⟩
  | cons x xs ih =>
    by_cases hx : P x
    · obtain ⟨ys, nd, mem⟩ := ih (P := fun y => y ≠ x ∧ P y)
        (fun y hy => (List.mem_cons.mp (h y hy.2)).resolve_left hy.1)
      refine ⟨x :: ys, List.nodup_cons.mpr ⟨?_, nd⟩, fun y => ?_⟩
      · simp [mem]
      · by_cases e : y = x
        · simp [e, hx]
        · simp [e, mem]
    · exact ih fun y hy =>
        (List.mem_cons.mp (h y hy)).resolve_left fun e => hx (e ▸ hy)

theorem Cover.mono (h : Cover P) (sub : ∀ x, Q x → P x) : Cover Q := by
  obtain ⟨xs, mem⟩ := h
  exact ⟨xs, fun x hx => mem x (sub x hx)⟩

theorem Cover.union (h : Cover P) (k : Cover Q) : Cover (fun x => P x ∨ Q x) := by
  obtain ⟨xs, left⟩ := h
  obtain ⟨ys, right⟩ := k
  exact ⟨xs ++ ys, fun x hx => List.mem_append.mpr (hx.imp (left x) (right x))⟩

theorem Cover.map (h : Cover P) (f : α → β) : Cover (fun y => ∃ x, P x ∧ f x = y) := by
  obtain ⟨xs, mem⟩ := h
  refine ⟨xs.map f, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact List.mem_map.mpr ⟨x, mem x hx, rfl⟩

theorem Cover.flatMap (h : Cover P) {R : α → β → Prop} (k : ∀ x, P x → Cover (R x)) :
    Cover (fun y => ∃ x, P x ∧ R x y) := by
  obtain ⟨xs, mem⟩ := h
  have per (x : α) : ∃ ys : List β, P x → ∀ y, R x y → y ∈ ys := by
    by_cases hx : P x
    · obtain ⟨ys, cover⟩ := k x hx
      exact ⟨ys, fun _ => cover⟩
    · exact ⟨[], fun hp => (hx hp).elim⟩
  refine ⟨xs.flatMap (fun x => Classical.choose (per x)), ?_⟩
  rintro y ⟨x, hp, hr⟩
  exact List.mem_flatMap.mpr ⟨x, mem x hp, Classical.choose_spec (per x) hp y hr⟩

end Kernel.L3
