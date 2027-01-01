module

public import Whitefoot.StateProof.Basics

/-! # The captured range and the target selected for it [REF-1] -/

@[expose] public section

namespace Kernel.DescribeProof.HeldReferences

variable {σ : StateSetting}

/-- A run's target gives the run the valuation gives the name. -/
theorem given_run {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name : String} {g h : Held} (run : t.capture.isRun = true) (own : v.own name = some g)
    (given : t.given σ v memo tyOf name = some h) : h = g := by
  unfold RefTarget.given at given
  rw [ite_eq_left run, own] at given
  split at given
  · next b es ks e =>
    obtain rfl := Option.some.inj e
    split at given
    · exact (Option.some.inj given).symm
    · cases given
  · cases given

/-! ## Selection among targets that an act changes -/

/-- Where a change of each target keeps whether it is selected, the selected ones after it
are the changed ones selected before. -/
theorem filter_changed {α : Type} {f : α → Option α} {g : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, ∀ y, f x = some y → g y = g x) → (l.filterMap f).filter g = (l.filter g).filterMap f
  | [], _ => rfl
  | x :: l, h => by
    have ih := filter_changed fun y hy => h y (List.mem_cons_of_mem x hy)
    cases e : f x with
    | none =>
      rw [List.filterMap_cons_none e, ih]
      cases c : g x with
      | true => rw [List.filter_cons_of_pos c, List.filterMap_cons_none e]
      | false => rw [List.filter_cons_of_neg (Bool.eq_false_iff.1 c)]
    | some y =>
      have same := h x List.mem_cons_self y e
      rw [List.filterMap_cons_some e]
      cases c : g x with
      | true => rw [List.filter_cons_of_pos (same.trans c), List.filter_cons_of_pos c, List.filterMap_cons_some e, ih]
      | false =>
        rw [List.filter_cons_of_neg (Bool.eq_false_iff.1 (same.trans c)), List.filter_cons_of_neg (Bool.eq_false_iff.1 c), ih]

end Kernel.DescribeProof.HeldReferences
