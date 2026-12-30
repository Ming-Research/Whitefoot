import Whitefoot.ChapterSettingProof.WindowSpare
import Whitefoot.ChapterSettingProof.WindowOperands

/-! # Preservation at each window operand of the operation table -/

namespace Kernel.ChapterInput
open WindowRecords WinFacts StateProof.WindowChanges

variable {I : ChapterInput}

/-- Both calls must succeed at the same window type. The second call
uses the first call's stored window, including its new logical length. -/
theorem stored_takeBack_after_placeBack {t e : Ty} {before placed after unit result : Owned}
    {windows : List Owned}
    (put : I.rowStored WinOp.placeBack.spelling [(.owned t, before), (.owned e, placed)] = some ([after], unit))
    (take : I.rowStored WinOp.takeBack.spelling [(.owned t, after)] = some (windows, result)) :
    result = placed := by
  obtain ⟨_, ts, putOut, types, _, _, write, stored, _⟩ := stored_some (row := winPlaceBack) rfl put
  obtain ⟨_, us, takeOut, more, _, _, read, _, returned⟩ := stored_some (row := winTakeBack) rfl take
  have pair : [t, e] = ts := Option.some.inj types
  have single : [t] = us := Option.some.inj more
  subst ts
  subst us
  exact returned.symm.trans (takeBack_after_placeBack machine_headsFollowShapes machine_readsBack
    (t := t) (e := e) (before := before) (placed := placed) write stored read)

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
  simpa [View.len] using Nat.succ_le_of_lt room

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


private theorem append_leaves : Leaves I .append := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winAppend) rfl stored
  obtain ⟨td, ts, sd, ss, rfl, dest, src⟩ := append_admits adm
  obtain ⟨d, w, _, vd, _, v, d', w', vs, hd, hw, room, dst, st, result⟩ := append_eval ev
  rw [result] at output
  rcases k with _ | _ | k <;> cases ref
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := td) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    refine partial_window (op := .append) (x := "destination") dest (Bool.and_eq_true_iff.mp sel).1 fit
      hd dst ?_ (by decide +kernel) (.inr (append_kept vd v.elems)) (.inr (.inl rfl))
    rw [List.length_append, Nat.add_comm]
    exact room
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := ts) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    have elem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sel).2).1
    exact partial_window (op := .append) (x := "source") src elem fit
      hw st (Nat.zero_le _) (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))

private theorem splitOff_leaves : Leaves I .splitOff := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winSplitOff) rfl stored
  obtain ⟨ts, td, ss, sd, rfl, src, dest⟩ := splitOff_admits adm
  obtain ⟨w, _, d, _, v, j, _, vd, w', d', vs, hw, _, hd, _, room, st, dst, result⟩ := splitOff_eval ev
  rw [result] at output
  rcases k with _ | _ | k <;> cases ref
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := ts) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    refine partial_window (op := .splitOff) (x := "source") src (Bool.and_eq_true_iff.mp sel).1 fit
      hw st ?_ (by decide +kernel) (.inl (by decide +kernel)) (.inr (.inl rfl))
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_right _ _) (view_wf (viewOf_some hw).2).1
  · obtain ⟨rfl, fit, atW⟩ := operand_at (t := td) typed types input rfl
    rw [vs] at atW
    cases atW
    cases output
    have elem := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sel).2).1
    refine partial_window (op := .splitOff) (x := "destination") dest elem fit
      hd dst ?_ (by decide +kernel) (.inr (append_kept vd (v.elems.drop j))) (.inr (.inl rfl))
    rw [List.length_append, List.length_drop, Nat.add_comm]
    exact room

private theorem whole_leaves {op : WinOp} {x : String} {a b : Owned} {ty : MT}
    (whole : { path := [], selection := .whole : RowRegion } ∈ writes op x)
    (eq : changes op x = argumentChanges op.spelling)
    (overlay : headerOverlay I.chapterSetting false a b ty (argumentChanges op.spelling) = b) :
    LeavesAt I.chapterSetting op x a b ty :=
  ⟨eq.symm ▸ overlay, fun no => absurd rfl (no _ whole)⟩

private theorem first_value {os : List (MT × Owned)} {w : Owned}
    (h : (os.map (·.2))[0]? = some w) : (os.map (·.2)).head? = some w := by
  cases os <;> exact h

private theorem placeFront_leaves : Leaves I .placeFront := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winPlaceFront) rfl stored
  obtain ⟨t, _, s, rfl, shape, ring⟩ := placeFront_admits adm
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells (I := I) shape (Bool.and_eq_true_iff.mp sel).1
  obtain ⟨w, w', before, after, overlay⟩ := placeFront_changes cells.layout (cells.head ring) adm ev
    (fun w h => by cases h.symm.trans (first_value atW); exact (window_words cells fit).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .placeFront) (x := "window") (by decide +kernel) rfl overlay

private theorem takeFront_leaves : Leaves I .takeFront := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winTakeFront) rfl stored
  obtain ⟨t, s, rfl, shape, ring⟩ := takeFront_admits adm
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells (I := I) shape (Bool.and_eq_true_iff.mp sel).1
  obtain ⟨w, w', before, after, overlay⟩ := takeFront_changes cells.layout (cells.head ring) adm ev
    (fun w h => by cases h.symm.trans (first_value atW); exact (window_words cells fit).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .takeFront) (x := "window") (by decide +kernel) rfl overlay

private theorem grow_leaves (program : L3.ProgramInventory I.inv) : Leaves I .grow := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winGrow) rfl stored
  obtain ⟨t, c, _, _, _, rfl, _, _, grown⟩ := grow_eval ev
  obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
  have shape : shapeOf u = some .slots := by
    simp only [winGrow, box] at adm
    split at adm
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    · cases adm
  have elem : (I.element (.owned u)).isSome = true := by
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true :=
      (Bool.and_eq_true_iff.mp sel).1
    rw [box] at ok
    exact ok
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells shape elem
  obtain ⟨w, w', before, after, overlay⟩ := grow_changes cells.layout (box_inner program box shape) adm ev
    (fun w inner h un => by
      cases h.symm.trans (first_value atW)
      exact (window_words cells (box_typed box fit un)).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .grow) (x := "cell") (by decide +kernel) rfl overlay

private theorem growPaged_leaves (program : L3.ProgramInventory I.inv) : Leaves I .growPaged := by
  intro x os ws r a b k i ty stored ref input output
  obtain ⟨typed, ts, out, types, adm, sel, ev, rfl, _⟩ := stored_some (row := winGrowPaged) rfl stored
  obtain ⟨t, c, _, _, _, rfl, _, _, grown⟩ := grow_eval (lay := Layouts.machine) (tys := ts)
    (vs := os.map (fun x : MT × Owned => x.2)) (res := out) ev
  obtain ⟨u, _, _, _, _, box, _⟩ := growTo_some grown
  have shape : shapeOf u = some .paged := by
    simp only [winGrowPaged, box] at adm
    split at adm
    · rename_i h
      rw [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    · cases adm
  have elem : (I.element (.owned u)).isSome = true := by
    have ok : (boxContent t).any (fun v => (I.element (.owned v)).isSome) = true :=
      (Bool.and_eq_true_iff.mp sel).1
    rw [box] at ok
    exact ok
  cases k <;> cases ref
  obtain ⟨rfl, fit, atW⟩ := operand_at (t := t) typed types input rfl
  have cells := window_cells shape elem
  obtain ⟨w, w', before, after, overlay⟩ := growPaged_changes cells.layout (box_inner program box shape) adm ev
    (fun w inner h un => by
      cases h.symm.trans (first_value atW)
      exact (window_words cells (box_typed box fit un)).stored)
  cases before.symm.trans (first_value atW)
  rw [after] at output
  cases output
  exact whole_leaves (I := I) (op := .grow) (x := "cell") (by decide +kernel) rfl overlay

/-- The window part of the input laws, before the program supplies the
names of the records that invoke the operations. -/
theorem stored_leaves (program : L3.ProgramInventory I.inv) : StoredLeaves I.chapterSetting := by
  intro op
  change Leaves I op
  cases op with
  | placeBack => exact placeBack_leaves
  | takeBack => exact takeBack_leaves
  | insertAt => exact insertAt_leaves
  | removeAt => exact removeAt_leaves
  | append => exact append_leaves
  | splitOff => exact splitOff_leaves
  | grow => exact grow_leaves program
  | growPaged => exact growPaged_leaves program
  | placeFront => exact placeFront_leaves
  | takeFront => exact takeFront_leaves
  | clear => exact clear_leaves
  | freeEmpty =>
    intro _ _ _ _ _ _ k _ _ _ ref
    simp [windowRefs] at ref

theorem row_keeps (program : L3.ProgramInventory I.inv) (records : RecordRows I.chapterSetting) :
    RowKeeps I.chapterSetting := rowKeeps_of records (stored_leaves program)

theorem row_changes (program : L3.ProgramInventory I.inv) (records : RecordRows I.chapterSetting) :
    RowChanges I.chapterSetting := rowChanges_of records (stored_leaves program)

end Kernel.ChapterInput
