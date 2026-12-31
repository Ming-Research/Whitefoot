module

public import Whitefoot.ChapterSettingProof.Values
public import Whitefoot.TypeProof.Storage

/-!
# A count as a value of its type

Lengths, offsets and endpoints are values of `u64`. A value of any type that is
written as such a number is not negative, and a number the type's range admits is a
value of the type. An integer itself has no measure, and only a type with elements has
slots to count.
-/

@[expose] public section


namespace Kernel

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
  whole := by
    intro z h
    have scalar : I.cells.scalar (.int 64 false) (.int 64 false z) = true := by
      change Owned.isInt 64 false (.int 64 false z) = true
      simp [Owned.isInt, h]
    have prim : I.cells.primitive (.int 64 false) = true := rfl
    change fitsTy I.cells (.int 64 false) (.int 64 false z) = true
    simp [fitsTy, fitsF, prim, scalar]
  unmeasured := by
    intro b g z ty m typed
    cases ty with
    | owned t =>
      have fit := ChapterInput.proper_of_typed (I := I) (w := .int b g z) (t := t) typed
      unfold ChapterInput.proper at fit
      dsimp only at fit
      have same : t = .int b g := (Ty.beq_iff t (.int b g)).1 (Bool.and_eq_true_iff.1 fit).1
      subst same
      have none_ : measuresOf I.inv (.int b g) = [] := by
        unfold measuresOf rowOf
        split <;> first | rfl | (rename_i no; cases no)
      show (I.measureNat (.owned (.int b g)) m (.int b g z)).map Int.ofNat = none
      unfold ChapterInput.measureNat ChapterInput.measureCell
      dsimp only
      rw [none_]
      rfl
    | _ => exact absurd (show false = true from typed) (by decide)
  slotted := by
    intro ty w z k h
    cases ty with
    | owned t =>
      have h : I.slot (.owned t) w z = some k := h
      show (I.element (.owned t)).isSome = true
      unfold ChapterInput.slot at h
      dsimp only at h
      cases element : I.element (.owned t) with
      | some _ => rfl
      | none =>
        rw [element] at h
        simp at h
    | _ =>
      have h : (none : Option Nat) = some k := h
      cases h

end Kernel
