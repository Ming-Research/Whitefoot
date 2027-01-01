module

public import Whitefoot.Places
public import Whitefoot.Sparse

/-! # Concrete and symbolic map entry comparisons [OWN-7] -/

@[expose] public section

namespace Kernel

theorem Place.entry_covers (p : Place) (a b : Prelude.MapKey) :
    (p.entry a).covers (p.entry b) = true ↔ a = b := by
  simp only [Place.entry, Place.below, Place.covers, beq_self_eq_true, Bool.true_and,
    List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    have eq := h.eq_of_length_le (by simp)
    exact Sparse.index_injective (by simpa using eq)
  · rintro rfl
    exact List.prefix_refl _

theorem Place.entry_overlap (p : Place) (a b : Prelude.MapKey) :
    (p.entry a).overlaps (p.entry b) = true ↔ a = b := by
  simp only [Place.overlaps, Bool.or_eq_true, entry_covers, eq_comm (a := b), or_self]

theorem Place.selected_apart (p : Place) (ks : Prelude.KeySet) (valid : ks.valid = true)
    {i j : Nat} (hi : i < ks.keys.length) (hj : j < ks.keys.length) (ne : i ≠ j) :
    (p.entry ks.keys[i]).overlaps (p.entry ks.keys[j]) = false := by
  have distinct := (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2
  exact Bool.eq_false_iff.mpr fun h =>
    ne ((List.Nodup.getElem_inj distinct).mp ((entry_overlap _ _ _).mp h))

variable {T : Type} [DecidableEq T] (tc : TypeCells T) (pr : Query T → Bool)
  (base : RPlace T)

/-- Different symbols need not hold different strings. -/
theorem byte_keys_overlap (a b : Sym) :
    judgeSteps tc pr base [.key a] [.key b] true ≠ .disjoint := by
  by_cases same : a = b <;> simp [judgeSteps, stepJudge, typesDiffer, StepR.baseTy?, same]

theorem other_selection_overlap {a b : Sym} (different : a ≠ b) (left right : List (StepR T)) :
    judgeSteps tc pr base (.keys a :: left) (.keys b :: right) true = .overlap := by
  simp [judgeSteps, stepJudge, typesDiffer, StepR.baseTy?, different]

theorem selection_byte_overlap (a b : Sym) (left right : List (StepR T)) :
    judgeSteps tc pr base (.keys a :: left) (.key b :: right) true = .overlap := by
  simp [judgeSteps, stepJudge, typesDiffer, StepR.baseTy?]

theorem same_selection_apart (a i j : Sym) (ty : T) (distinct : base.elemsDistinct tc = true)
    (inj : (tc.subscript ty).injective = true) (ne : i ≠ j) (proved : provedNe pr i j = true) :
    judgeSteps tc pr base [.keys a, .index ty i] [.keys a, .index ty j] true = .disjoint := by
  have ext : (base.extend [.keys a]).elemsDistinct tc = true := by
    unfold RPlace.elemsDistinct at distinct ⊢
    simp only [RPlace.extend, List.all_append, distinct, Bool.true_and]
    rfl
  simp [judgeSteps, stepJudge, typesDiffer, StepR.baseTy?, StepR.isSlot, StepR.injectiveIn,
    ext, indexPair, inj, ne, proved]

end Kernel
