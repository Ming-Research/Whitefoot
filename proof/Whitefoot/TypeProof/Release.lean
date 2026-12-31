module

public import Whitefoot.TypeProof.Interface
public import Whitefoot.TypeProof.RootCycles

/-! # Release work after substitution (TYPE-12)

The search reads only types a value can hold. The larger closure of owned
parts bounds the search even though that closure includes the element at
zero capacity. Its finite list is needed only in the proof.
-/

@[expose] public section


namespace Kernel
open L3

namespace ReleaseParts

local instance : LawfulBEq Ty where
  eq_of_beq h := Capabilities.eq_ty _ _ h
  rfl := RootCycles.ty_beq_refl _

variable {inv : Inventory} {ctx : List Bound} {root t u : Ty} {seen pending : List Ty}

private theorem owned (path : Reach (holdingStepTys inv) t u) : OwnedPart inv t u := by
  induction path with
  | refl x => exact Reach.refl x
  | step x y z edge _ ih =>
    unfold holdingStepTys at edge
    split at edge
    · contradiction
    · exact Reach.step x y z edge ih

private theorem extend (path : Reach (holdingStepTys inv) root t)
    (edge : u ∈ holdingStepTys inv t) : Reach (holdingStepTys inv) root u := by
  induction path with
  | refl x => exact .step x u u edge (.refl u)
  | step x y _ first _ ih => exact .step x y u first (ih edge)

/-- Every visited type was a miss and has contributed all its children.
The pending list can contain duplicates, including types already seen. -/
structure Frontier (inv : Inventory) (ctx : List Bound) (root : Ty)
    (seen pending : List Ty) : Prop where
  first : root ∈ seen ∨ root ∈ pending
  reached : ∀ x ∈ pending, Reach (holdingStepTys inv) root x
  visited : ∀ x ∈ seen, releaseAction inv ctx x ≠ true ∧
    ∀ y ∈ holdingStepTys inv x, y ∈ seen ∨ y ∈ pending

theorem Frontier.trim (h : Frontier inv ctx root seen pending) :
    Frontier inv ctx root seen (pending.dropWhile seen.contains) ∧
    ∀ x xs, pending.dropWhile seen.contains = x :: xs → x ∉ seen := by
  induction pending with
  | nil => exact ⟨h, fun _ _ e => nomatch e⟩
  | cons x xs ih =>
    by_cases mem : x ∈ seen
    · have skip (y : Ty) (hy : y ∈ seen ∨ y ∈ x :: xs) : y ∈ seen ∨ y ∈ xs := by
        rcases hy with old | next
        · exact .inl old
        rcases List.mem_cons.mp next with rfl | tail
        · exact .inl mem
        · exact .inr tail
      have step : Frontier inv ctx root seen xs :=
        ⟨skip _ h.first, fun y hy => h.reached y (List.mem_cons_of_mem _ hy),
          fun y hy => ⟨(h.visited y hy).1, fun z hz => skip z ((h.visited y hy).2 z hz)⟩⟩
      have found : seen.contains x = true := List.contains_iff_mem.mpr mem
      simpa only [List.dropWhile, found] using ih step
    · have keep : (x :: xs).dropWhile seen.contains = x :: xs := by
        simp [List.dropWhile, mem]
      rw [keep]
      exact ⟨h, by rintro _ _ e; cases e; exact mem⟩

theorem Frontier.advance (h : Frontier inv ctx root seen (t :: pending))
    (miss : releaseAction inv ctx t ≠ true) :
    Frontier inv ctx root (t :: seen) (holdingStepTys inv t ++ pending) := by
  have keep (y : Ty) (hy : y ∈ seen ∨ y ∈ t :: pending) :
      y ∈ t :: seen ∨ y ∈ holdingStepTys inv t ++ pending := by
    rcases hy with old | next
    · exact .inl (List.mem_cons_of_mem _ old)
    rcases List.mem_cons.mp next with rfl | tail
    · exact .inl List.mem_cons_self
    · exact .inr (List.mem_append_right _ tail)
  refine ⟨keep _ h.first, ?_, ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with edge | tail
    · exact extend (h.reached t List.mem_cons_self) edge
    · exact h.reached y (List.mem_cons_of_mem _ tail)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | old
    · exact ⟨miss, fun _ edge => .inr (List.mem_append_left _ edge)⟩
    · exact ⟨(h.visited y old).1, fun z hz => keep z ((h.visited y old).2 z hz)⟩

theorem Frontier.empty (h : Frontier inv ctx root seen []) :
    ¬ ReleaseWorks inv ctx root := by
  rintro ⟨x, path, hit⟩
  have closed (a b : Ty) (p : Reach (holdingStepTys inv) a b) (ha : a ∈ seen) : b ∈ seen := by
    induction p with
    | refl => exact ha
    | step y z _ edge _ ih => exact ih (((h.visited y ha).2 z edge).resolve_right (by simp))
  exact (h.visited x (closed root x path (h.first.resolve_right (by simp)))).1 hit

/-- Each call removes a fresh type from the finite cover, even when the
pending list gets longer or contains the type again. -/
private theorem finish (left : List Ty) {seen pending : List Ty}
    (h : Frontier inv ctx root seen pending)
    (cover : ∀ x, OwnedPart inv root x → x ∉ seen → x ∈ left) :
    ∃ b, releaseSearch inv ctx seen pending = some b ∧ (b = true ↔ ReleaseWorks inv ctx root) := by
  obtain ⟨trimmed, fresh⟩ := h.trim
  rw [releaseSearch]
  cases eq : pending.dropWhile seen.contains with
  | nil =>
    rw [eq] at trimmed
    exact ⟨false, rfl, by simp [trimmed.empty]⟩
  | cons x xs =>
    rw [eq] at trimmed
    have path := trimmed.reached x List.mem_cons_self
    have mem := cover x (owned path) (fresh x xs eq)
    by_cases hit : releaseAction inv ctx x = true
    · exact ⟨true, ite_eq_left hit, ⟨fun _ => ⟨x, path, hit⟩, fun _ => rfl⟩⟩
    · simp only [ite_eq_right hit]
      refine finish (left.erase x) (trimmed.advance hit) ?_
      intro y part hy
      simp only [List.mem_cons, not_or] at hy
      exact (List.mem_erase_of_ne hy.1).mpr (cover y part hy.2)
termination_by left.length
decreasing_by
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

theorem search (ctx : List Bound) (finite : FiniteSet (OwnedPart inv root)) :
    ∃ b, releaseSearch inv ctx [] [root] = some b ∧ (b = true ↔ ReleaseWorks inv ctx root) := by
  obtain ⟨xs, _, mem⟩ := finite
  refine finish xs ⟨.inr List.mem_cons_self, ?_, by simp⟩ (fun x p _ => (mem x).mpr p)
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact .refl _

end ReleaseParts

theorem releasePartsDecides_of (parts : PartTypesFinite) : ReleasePartsDecides := by
  intro inv reg
  constructor
  · intro ctx nc t ok
    obtain ⟨b, result, answer⟩ := ReleaseParts.search ctx (parts inv t reg ok.1)
    simpa [decideReleaseWorks, result] using answer
  · intro t σ ρ φ u elems
    constructor
    · simp [holdingStepTys, hasZeroElementCapacity, elems]
    · intro e edge
      exact List.mem_append_left _ edge

end Kernel
