module

public import Whitefoot.StateProof.Extend.Base
public import Whitefoot.StateProof.Selections

/-! # Reference targets shared by states containing the same nodes [REF-1]

Target membership depends on older nodes alone. It can be used to
locate a capture before comparing the values observed at a header.
-/

@[expose] public section

namespace Kernel.ClauseReads

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting}

/-- A list without repetition is no longer than one that has its members. -/
theorem length_le_of_nodup {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, hn, hs => by
    obtain ⟨a, b, hm⟩ := List.append_of_mem (hs x List.mem_cons_self)
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    have h := length_le_of_nodup (m := a ++ b) hn fun y hy => by
      have h1 := hs y (List.mem_cons_of_mem _ hy)
      rw [hm] at h1
      rcases List.mem_append.1 h1 with h1 | h1
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.1 h1 with h1 | h1
        · rw [h1] at hy
          exact absurd hy hx
        · exact List.mem_append_right _ h1
    rw [hm]
    simp only [List.length_append, List.length_cons] at h ⊢
    omega

/-- A version of a state has the paths it has there in every state that has
the state's nodes. -/
theorem targets_in {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) {x : String} (hx : S.has x = true) :
    T.targetsOf T.nodes.length x = S.targetsOf S.nodes.length x := by
  have cS : S.canon x = x := canon_of_has wS hx
  have cT : ∀ y, S.has y = true → T.canon y = y := fun y hy => canon_of_has wT (has_of_sub sub hy)
  refine targets_grow wS (fun y hy => node?_cases wS wT sub (Or.inl hy)) cT ?_ (by rw [cS]; exact hx)
    ((cT x hx).trans cS.symm)
  have h := length_le_of_nodup (l := S.nodes.map (·.name)) (m := T.nodes.map (·.name))
    (noRepeat_iff.1 (wellFormed_iff.1 wS).nodup) fun y hy => by
      obtain ⟨n, hn, e⟩ := List.mem_map.1 hy
      exact List.mem_map.2 ⟨n, sub n hn, e⟩
  simpa only [List.length_map] using h

end Kernel.ClauseReads
