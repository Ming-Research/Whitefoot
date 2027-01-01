module

public import Whitefoot.Derive

/-! # Equality of syntax trees including token positions -/

@[expose] public section

namespace Kernel

mutual
theorem sameTree_eq : ∀ {x y : Tree}, Tree.same x y = true → x = y
  | .leaf ⟨_, _, _, _⟩, .leaf ⟨_, _, _, _⟩, h => by
    simp only [Tree.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    rfl
  | .node _ _, .node _ _, h => by
    rw [Tree.same] at h
    obtain ⟨name, kids⟩ := Bool.and_eq_true_iff.mp h
    rw [eq_of_beq name, sameTrees_eq kids]
  | .leaf _, .node _ _, h | .node _ _, .leaf _, h => by cases h

theorem sameTrees_eq : ∀ {xs ys : List Tree}, Tree.sameList xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [Tree.sameList] at h
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    rw [sameTree_eq head, sameTrees_eq tail]
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

end Kernel
