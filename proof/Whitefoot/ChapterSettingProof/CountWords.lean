import Whitefoot.ChapterSettingProof.Values

/-!
# A count as a value of its type

Lengths, offsets and endpoints are values of `u64`. A value of any type that is
written as such a number is not negative, and a number the type's range admits is a
value of the type.
-/

namespace Kernel

/-- What finding a place needs of the numbers it counts by [TYPE-12, STATE-5]. -/
structure CountWords (σ : StateSetting) : Prop where
  counts : ∀ (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → 0 ≤ z
  sized : ∀ z : Int, inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true →
    σ.typed (.int 64 false z) (σ.int 64 false) = true

theorem ChapterInput.count_words (I : ChapterInput) : CountWords I.chapterSetting where
  counts := by
    intro z ty typed
    cases ty with
    | owned t =>
      have fit := ChapterInput.proper_of_typed (I := I) (w := .int 64 false z) (t := t) typed
      unfold ChapterInput.proper at fit
      dsimp only at fit
      have within := (Bool.and_eq_true_iff.1 fit).2
      unfold inRange at within
      rw [ite_eq_right (by decide)] at within
      exact (of_decide_eq_true within).1
    | _ => exact absurd (show false = true from typed) (by decide)
  sized := by
    intro z h
    change (decide (0 ≤ z) && decide (z ≤ (2 : Int)^64 - 1)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have scalar : I.cells.scalar (.int 64 false) (.int 64 false z) = true := by
      change Owned.isInt 64 false (.int 64 false z) = true
      simp [Owned.isInt, inRange] <;> omega
    have prim : I.cells.primitive (.int 64 false) = true := rfl
    change fitsTy I.cells (.int 64 false) (.int 64 false z) = true
    simp [fitsTy, fitsF, prim, scalar]

end Kernel
