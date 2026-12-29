import Whitefoot.ChapterSetting
import Whitefoot.Prelude.Storage

/-! # What the state reads from a supplied operation -/

namespace Kernel.ChapterInput

variable {I : ChapterInput} {op : String} {os : List (MT × Owned)} {row : WindowRow} {ts : List Ty}

theorem stored_untyped (bad : ∃ p ∈ os, I.typed p.2 p.1 = false) :
    I.rowStored op os = none := by
  obtain ⟨p, mem, h⟩ := bad
  have no : os.all (fun x => I.typed x.2 x.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    exact Bool.false_ne_true (h.symm.trans (List.all_eq_true.mp all p mem))
  simp [rowStored, no]

theorem stored_no_types (found : windowRows.find? (·.op.spelling == op) = some row)
    (bad : os.mapM (fun x => MT.ownedTy? x.1) = none) : I.rowStored op os = none := by
  cases typed : os.all (fun x => I.typed x.2 x.1) <;> simp [rowStored, typed, found, bad]

theorem stored_rejected (found : windowRows.find? (·.op.spelling == op) = some row)
    (types : os.mapM (fun x => MT.ownedTy? x.1) = some ts)
    (bad : (row.admits ts).isSome = false ∨ I.selectableWindows row ts = false) :
    I.rowStored op os = none := by
  have no : ((row.admits ts).isSome && I.selectableWindows row ts) = false := by
    rcases bad with h | h <;> simp [h]
  cases typed : os.all (fun x => I.typed x.2 x.1) <;>
    simp [rowStored, typed, found, types, storedWindow, no]

/-- The windows and return value of the evaluation used by Prelude.window.
A failed evaluation gives the state no value either. -/
theorem stored_eval (found : windowRows.find? (·.op.spelling == op) = some row)
    (typed : os.all (fun x => I.typed x.2 x.1) = true)
    (types : os.mapM (fun x => MT.ownedTy? x.1) = some ts)
    (admits : (row.admits ts).isSome = true) (elements : I.selectableWindows row ts = true) :
    I.rowStored op os = (row.eval Layouts.machine ts (os.map (·.2))).map fun r => (r.windows, r.result) := by
  simp [rowStored, typed, found, types, storedWindow, admits, elements]

/-- An answer exposes the hypotheses for the row's layout and evaluation lemmas. -/
theorem stored_some {ws : List Owned} {r : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (h : I.rowStored op os = some (ws, r)) :
    os.all (fun x => I.typed x.2 x.1) = true ∧
    ∃ ts out, os.mapM (fun x => MT.ownedTy? x.1) = some ts ∧
      (row.admits ts).isSome = true ∧ I.selectableWindows row ts = true ∧
      row.eval Layouts.machine ts (os.map (·.2)) = some out ∧ out.windows = ws ∧ out.result = r := by
  cases typed : os.all (fun x => I.typed x.2 x.1) with
  | false => simp [rowStored, typed] at h
  | true =>
    refine ⟨rfl, ?_⟩
    cases types : os.mapM (fun x => MT.ownedTy? x.1) with
    | none => rw [stored_no_types found types] at h; cases h
    | some ts =>
      cases adm : (row.admits ts).isSome with
      | false => rw [stored_rejected found types (.inl adm)] at h; cases h
      | true =>
        cases sel : I.selectableWindows row ts with
        | false => rw [stored_rejected found types (.inr sel)] at h; cases h
        | true =>
          rw [stored_eval found typed types adm sel] at h
          obtain ⟨out, ev, eq⟩ := Option.map_eq_some_iff.mp h
          exact ⟨ts, out, rfl, adm, sel, ev, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2⟩

/-- The test that starts the scope exit in Prelude.freeEmpty after reading
the owner. Consumption returns no updated window. -/
theorem stored_free_empty {t : Ty} {v : Owned} (typed : I.typed v (.owned t) = true)
    (admits : (winFreeEmpty.admits [t]).isSome = true) :
    I.rowStored "free_empty" [(.owned t, v)] =
      if (winFreeEmpty.eval Layouts.machine [t] [v]).isSome then some ([], Owned.unit) else none := by
  rw [stored_eval (row := winFreeEmpty) (ts := [t]) rfl (by simp [typed]) rfl admits rfl]
  simp only [List.map_cons, List.map_nil]
  cases read : freeEmptyView Layouts.machine t v with
  | none => simp [winFreeEmpty, read]
  | some view =>
    by_cases empty : view.len == 0 <;> simp [winFreeEmpty, read, empty]

end Kernel.ChapterInput
