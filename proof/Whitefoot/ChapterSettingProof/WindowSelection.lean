module

public import Whitefoot.ChapterSettingProof.Stored
public import Whitefoot.OpProof.WindowFacts

/-! # Element lookup for an evaluated window row

A zero-capacity window exposes no stored element. Use the concrete
operand types, including the content of the box for both growth rows.
The exclusion of nested runs is a type formation obligation. -/

@[expose] public section


namespace Kernel.ChapterInput
open WinFacts

variable {I : ChapterInput}

private theorem element_at_shape {w : Ty} {shape : WinShape}
    (sh : shapeOf w = some shape) (legal : ∀ pg e, winElem w ≠ some (.run pg e)) :
    (I.element (.owned w)).isSome = true := by
  have facts : ∃ e, winElem w = some e ∧ I.element (.owned w) = partMode e := by
    unfold shapeOf at sh
    split at sh <;> cases sh <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨e, elem, read⟩ := facts
  rw [read]
  cases e <;> first | rfl | exact (legal _ _ elem).elim

/-- Recover each operand's shape from its own row. In a transfer the
two shapes may differ, and split_off skips the offset argument. -/
theorem selectable_of_eval {row : WindowRow} {ts : List Ty} {vs : List Owned} {out : WinResult}
    (member : row ∈ windowRows) (admitted : (row.admits ts).isSome = true)
    (evaluated : row.eval Layouts.machine ts vs = some out)
    (legal : ∀ t ∈ ts, ∀ w, w = t ∨ boxContent t = some w →
      ∀ pg e, winElem w ≠ some (.run pg e)) :
    I.selectableWindows row ts = true := by
  have plain : ∀ t ∈ ts, ∀ s, shapeOf t = some s → (I.element (.owned t)).isSome = true :=
    fun t mem _ sh => element_at_shape sh (legal t mem t (.inl rfl))
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, _, s, rfl, sh⟩ := placeBack_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨t, s, rfl, sh⟩ := takeBack_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨t, _, _, s, rfl, sh⟩ := insertAt_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨t, _, s, rfl, sh⟩ := removeAt_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨x, y, sx, sy, rfl, hx, hy⟩ := append_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain x (by simp) sx hx,
      Bool.and_eq_true_iff.mpr ⟨plain y (by simp) sy hy, rfl⟩⟩
  · obtain ⟨x, y, sx, sy, rfl, hx, hy⟩ := splitOff_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain x (by simp) sx hx,
      Bool.and_eq_true_iff.mpr ⟨plain y (by simp) sy hy, rfl⟩⟩
  · obtain ⟨t, _, _, _, _, rfl, _, _, grown⟩ := grow_eval evaluated
    obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
    have sh : shapeOf u = some .slots := by
      simp only [winGrow, box] at admitted
      split at admitted
      · rename_i h
        rw [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      · cases admitted
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true := by
      rw [box]
      exact element_at_shape sh (legal t (by simp) u (.inr box))
    exact Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩
  · obtain ⟨t, _, _, _, _, rfl, _, _, grown⟩ :=
      grow_eval (lay := Layouts.machine) (tys := ts) (vs := vs) (res := out) evaluated
    obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
    have sh : shapeOf u = some .paged := by
      simp only [winGrowPaged, box] at admitted
      split at admitted
      · rename_i h
        rw [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1
      · cases admitted
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true := by
      rw [box]
      exact element_at_shape sh (legal t (by simp) u (.inr box))
    exact Bool.and_eq_true_iff.mpr ⟨ok, rfl⟩
  · obtain ⟨t, _, s, rfl, sh, _⟩ := placeFront_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨t, s, rfl, sh, _⟩ := takeFront_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · obtain ⟨t, s, rfl, sh⟩ := clear_admits admitted
    exact Bool.and_eq_true_iff.mpr ⟨plain t (by simp) s sh, rfl⟩
  · rfl

end Kernel.ChapterInput
