import Whitefoot.ChapterSettingProof.WindowSpare
import Whitefoot.ChapterSettingProof.WindowOperands

/-! # Preservation at each window operand of the operation table -/

namespace Kernel.ChapterInput
open WindowRecords WinFacts StateProof.WindowChanges

variable {I : ChapterInput}

/-- Fix the operation before reading the record's operands. -/
private def Leaves (I : ChapterInput) (op : WinOp) : Prop :=
  ∀ (x : String) (os : List (MT × Owned)) (ws : List Owned) (r a b : Owned) (k i : Nat) (ty : MT),
    I.rowStored op.spelling os = some (ws, r) → (windowRefs op)[k]? = some (x, i) →
    os[i]? = some (ty, a) → ws[k]? = some b → LeavesAt I.chapterSetting op x a b ty

private theorem append_kept (v : View) (xs : List Owned) (i : Nat) (low : i < v.len)
    (_ : i < (v.elems ++ xs).length) : v.elems[i]? = (v.elems ++ xs)[i]? :=
  (List.getElem?_append_left low).symm

private theorem placeBack_leaves : Leaves I .placeBack := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winPlaceBack) rfl stored
  obtain ⟨t, e, s, rfl, shape⟩ := placeBack_admits adm
  obtain ⟨w, y, L, v, w', vs, view, room, store, result⟩ := placeBack_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .placeBack) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inr (append_kept v [y])) (.inl rfl)
  simpa [View.len] using room

private theorem takeBack_leaves : Leaves I .takeBack := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winTakeBack) rfl stored
  obtain ⟨t, s, rfl, shape⟩ := takeBack_admits adm
  obtain ⟨w, L, v, _, w', vs, view, _, store, result⟩ := takeBack_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .takeBack) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inr ?_) (.inr (.inl rfl))
  · have le := (view_wf (viewOf_some view).2).1
    simp only [View.len] at le
    rw [List.length_dropLast]
    omega
  · intro j _ high
    rw [List.length_dropLast] at high
    rw [List.dropLast_eq_take, List.getElem?_take_of_lt high]

private theorem insertAt_leaves : Leaves I .insertAt := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winInsertAt) rfl stored
  obtain ⟨t, u, e, s, rfl, shape⟩ := insertAt_admits adm
  obtain ⟨w, _, _, L, v, j, w', vs, view, _, _, room, store, result⟩ := insertAt_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .insertAt) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inr rfl))
  simp only [View.len] at room
  simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]
  omega

private theorem removeAt_leaves : Leaves I .removeAt := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winRemoveAt) rfl stored
  obtain ⟨t, u, s, rfl, shape⟩ := removeAt_admits adm
  obtain ⟨w, _, L, v, j, _, w', vs, view, _, _, store, result⟩ := removeAt_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  refine partial_window (op := .removeAt) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))
  have le := (view_wf (viewOf_some view).2).1
  simp only [View.len] at le
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

private theorem clear_leaves : Leaves I .clear := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winClear) rfl stored
  obtain ⟨t, s, rfl, shape⟩ := clear_admits adm
  obtain ⟨w, L, v, w', vs, view, store, result⟩ := clear_eval ev
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  rw [vs] at atW
  rw [result] at output
  cases atW
  cases output
  exact partial_window (op := .clear) (x := "window") shape (Bool.and_eq_true_iff.mp sel).1 fit
    view store (Nat.zero_le _) (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))

end Kernel.ChapterInput
