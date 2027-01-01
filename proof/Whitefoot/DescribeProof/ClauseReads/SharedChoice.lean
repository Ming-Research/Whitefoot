module

public import Whitefoot.DescribeProof.ClauseReads.TargetNodes
public import Whitefoot.StateProof.Extend.Reads
public import Whitefoot.StateProof.Header

/-! # Target selection through a state extension [REF-1] -/

@[expose] public section

namespace Kernel.ClauseReads

open StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting}

theorem content_shared {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes) {u w : SValuation}
    (keeps : KeepsInputs S u w) {y : String} (hy : S.has y = true) :
    contentIn (evalAll σ w B) y = contentIn (evalAll σ u A) y := by
  obtain ⟨n, hn, e⟩ := node_of_has hy
  rw [← e, content_sub w wS wB sB n hn, content_sub u wS wA sA n hn]
  exact (keeps n hn).symm

/-- A target of names of a state is selected alike in two states that share it. -/
theorem selected_alike {S A B : State σ} (wS : S.WellFormed = true) (wA : A.WellFormed = true)
    (wB : B.WellFormed = true) (sA : ∀ n ∈ S.nodes, n ∈ A.nodes) (sB : ∀ n ∈ S.nodes, n ∈ B.nodes) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took) {x : RefTarget} (ok : TargetOk S x) :
    x.selected w (evalAll σ w B) = x.selected u (evalAll σ u A) := by
  have e1 : w.holds x.cond = u.holds x.cond := holds_of_took x.cond fun c _ => by rw [took]
  have e2 : choiceHolds (evalAll σ w B) x.choice = choiceHolds (evalAll σ u A) x.choice := by
    cases hc : x.choice with
    | none => rfl
    | some c =>
      have hm : S.has c = true := ok.operands c (List.mem_append_right _ (by
        rw [hc]
        exact List.mem_singleton.2 rfl))
      show (contentIn (evalAll σ w B) c).isSome = (contentIn (evalAll σ u A) c).isSome
      rw [content_shared wS wA wB sA sB keeps hm]
  unfold RefTarget.selected
  rw [e1, e2]

end Kernel.ClauseReads
