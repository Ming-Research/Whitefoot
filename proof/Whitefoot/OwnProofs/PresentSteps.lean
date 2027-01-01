module

public import Whitefoot.PresentWalks
public import Whitefoot.OwnProofs.Overlap

/-!
# One step of a path, read now

A step within its bounds and shape selects now what it selects
(`now_of_formed`). Of the other steps, a range is cut at the length, and a step
below a window's `last` or `next` is taken from one of the slots a call reaches
by it (`now_slot`).
-/

@[expose] public section


namespace Kernel

variable {T : Type} {tc : TypeCells T} {val : Valuation} {st : Store} {a : StepR T} {x y : Sel} {more : Bool}

theorem now_plain (range : ∀ t lo hi, a ≠ .range t lo hi) (part : ∀ t p, a ≠ .part t p) :
    StepNow tc val st more x a y ↔ formationStep tc val st x a = some y := by
  cases a with
  | range t lo hi => exact absurd rfl (range t lo hi)
  | part t p => exact absurd rfl (part t p)
  | _ => exact Iff.rfl

/-- A step within its bounds and shape selects now what it selects, where no
path goes on below it at a window's end. -/
theorem now_of_formed (alone : ∀ t p, a = .part t p → (more && p.oneSlot) = false)
    (h : formationStep tc val st x a = some y) : StepNow tc val st more x a y := by
  cases a with
  | part t p =>
    show if (more && p.oneSlot) = true then
        ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val st x (.part t p) = some y
    rw [alone t p rfl, ite_eq_right Bool.false_ne_true]
    exact h
  | range t lo hi =>
    show x.rangeBelow tc st t (val lo) (val hi) = some y
    unfold formationStep at h
    split at h
    · rename_i ok
      obtain ⟨bound, shaped⟩ := Bool.and_eq_true_iff.mp ok
      cases x with
      | elems => exact h
      | one q =>
        have shape : (Sel.one q).lenShaped tc st t = true :=
          (Bool.and_eq_true_iff.mp
            (show ((Sel.one q).lenShaped tc st t && decide (val lo ≤ val hi)) = true from shaped)).1
        cases hd : descriptor st q with
        | none => simp [selStep, hd] at h
        | some d =>
          obtain ⟨n, head, c⟩ := d
          have top : val hi ≤ n := by
            have ok : (wordAt st q Layout.len).any (fun n => decide (val hi ≤ n)) = true := bound
            rw [(ov_desc_words hd).1] at ok
            exact of_decide_eq_true ok
          have valid : (!tc.segmented t && decide (n ≤ c)) = true := by
            simpa only [Sel.lenShaped, hd, Option.any_some] using shape
          simp only [Sel.rangeBelow, hd, Option.bind_some, valid, ↓reduceIte, Nat.min_eq_left top]
          simpa only [selStep, hd, Option.map_some] using h
    · cases h
  | _ => exact (now_plain (by intro _ _ _ e; cases e) (by intro _ _ e; cases e)).mpr h

/-- A step of an ordered run does not depend on whether the path goes on. -/
theorem now_ordered {m m' : Bool} (ordered : a.ordered = true ∨ m' = m) (h : StepNow tc val st m x a y) :
    StepNow tc val st m' x a y := by
  rcases ordered with ordered | rfl
  · cases a with
    | part t p =>
      have one : p.oneSlot = false := by simpa [StepR.ordered] using ordered
      have h : if (m && p.oneSlot) = true then
          ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
        else formationStep tc val st x (.part t p) = some y := h
      show if (m' && p.oneSlot) = true then
          ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
        else formationStep tc val st x (.part t p) = some y
      rw [one, Bool.and_false, ite_eq_right Bool.false_ne_true] at h ⊢
      exact h
    | _ => exact h
  · exact h

/-- A path that goes on below a window's `last` or `next` goes on in any slot a call
reaches by it. -/
theorem now_slot {t : T} {p : WinPart} {z : Sel} {e : Place} (one : p.oneSlot = true)
    (h : formationStep tc val st x (.part t p.duringCall) = some z) (he : e ∈ z.places) :
    StepNow tc val st true x (.part t p) (.one e) := by
  show if (true && p.oneSlot) = true then
      ∃ z, formationStep tc val st x (.part t p.duringCall) = some z ∧ ∃ q ∈ z.places, (Sel.one e) = .one q
    else formationStep tc val st x (.part t p) = some (.one e)
  rw [one]
  exact ⟨z, h, e, he, rfl⟩

/-- A step selects where it meets its bounds and shape. -/
theorem formed_of (bound : x.stepBound tc val st a = true) (shaped : x.stepShaped tc val st a = true)
    (h : selStep tc val st x a = some y) : formationStep tc val st x a = some y := by
  unfold formationStep
  rw [bound, shaped]
  exact h

end Kernel
