module

public import Whitefoot.ChapterSettingProof.Inside

/-! # Scalar bounds, measure paths and private projections -/

@[expose] public section


namespace Kernel.ChapterInput

variable {I : ChapterInput}

theorem int_value {b : Nat} {s : Bool} {w : Owned}
    (h : I.typed w (.owned (.int b s)) = true) :
    ∃ z, w = .int b s z ∧ inRange b s z = true := by
  have fit : fitsTy I.cells (.int b s) w = true := h
  cases w with
  | agg _ _ _ => exact Bool.noConfusion (show true = false from fitsTy_agg_steps fit)
  | handle o =>
    have no := ((cells_lawful (I := I)).2.2.2.2.2.1 (.int b s) rfl).1
    exact absurd (show I.cells.handle (.int b s) = true from fit) (by rw [no]; decide)
  | int b' s' z =>
    have ok : (b' == b && s' == s && inRange b s z) = true := fit
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨z, by rw [ok.1.1, ok.1.2], ok.2⟩
  | _ => cases fit

theorem ranges (w : Owned) (ty : MT) (lo hi : Int) (typed : I.typed w ty = true)
    (range : ty.range = some (lo, hi)) :
    ∃ b s z, w = .int b s z ∧ lo ≤ z ∧ z ≤ hi := by
  cases ty with
  | owned t =>
    cases t with
    | int b s =>
      obtain ⟨z, rfl, ok⟩ := int_value typed
      refine ⟨b, s, z, rfl, ?_⟩
      cases s <;> simp [MT.range, inRange] at range ok <;> omega
    | _ => cases range
  | _ => cases range

theorem measure_inside (ty : MT) (_ : Owned) (m : String) : I.measurePath ty m ≠ some [] := by
  intro h
  obtain ⟨_, bad, _⟩ := measurePath_word h
  cases bad

theorem projection_row_slots (ty el : MT) (a b : Owned) (sel : SRowSelection) idx
    (elem : I.element ty = some el) (same : a.partCount = b.partCount) :
    I.rowSlots (I.projectionTy ty) a sel idx = I.rowSlots (I.projectionTy ty) b sel idx := by
  cases ty with
  | owned t =>
    obtain ⟨_, e, _, hm⟩ := element_spec elem
    obtain ⟨rfl, _⟩ := partMode_some hm
    have proj : I.projectionTy (.owned t) = .owned (.run false e) := by
      unfold projectionTy
      rw [elem]
    have child : I.element (.owned (.run false e)) = some (.owned e) := hm
    rw [proj]
    cases sel <;> simp only [rowSlots, child, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, show (MT.owned (.run false e)).isRun = true from rfl, same]
  | _ => cases elem

end Kernel.ChapterInput
