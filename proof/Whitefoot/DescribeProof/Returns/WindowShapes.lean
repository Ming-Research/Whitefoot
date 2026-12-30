import Whitefoot.DescribeProof.Returns.WindowStorage
import Whitefoot.DescribeProof.Returns.WindowElements
import Whitefoot.ChapterSettingProof.WindowOperands

/-! # The aggregate shape of every returned window -/

namespace Kernel.DescribeProof.Returns

open ChapterInput WinFacts

private theorem stored_shape {I : ChapterInput} {t : Ty} {a b : Owned}
    {L : WindowLayout} {v next : View}
    (typed : I.typed a (.owned t) = true) (el : (I.element (.owned t)).isSome = true)
    (read : viewOf Layouts.machine t a = some (L, v)) (put : L.store a next = some b) :
    b.shape.isSome = true := by
  obtain ⟨layout, view⟩ := viewOf_some read
  unfold Layouts.machine at layout
  obtain ⟨s, shape, rfl⟩ := Option.map_eq_some_iff.mp layout
  obtain ⟨xs, _, _, rfl, _⟩ := typed_window_storage (window_cells shape el) typed view
  have form : (WindowLayout.machine s.isRing).store
      (.agg false 0 (.full (u64V v.len) (.full (u64V v.cap)
        (.full (u64V v.head) (.full (.agg false 0 xs) .nil))))) next =
      some (.agg false 0 (.full (u64V next.len) (.full (u64V next.cap)
        (.full (if s.isRing then u64V next.head else u64V v.head)
          (.full (.agg false 0 (Parts.ofList next.slots)) .nil))))) := by
    cases s.isRing <;> rfl
  rw [Option.some.inj (put.symm.trans form)]
  rfl

private theorem grown_shapes {ts : List Ty} {vs : List Owned} {out : WinResult}
    (ran : winGrow.eval Layouts.machine ts vs = some out) :
    out.windows.all (fun w => w.shape.isSome) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, grow⟩ := grow_eval ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, windows⟩ := growTo_some grow
  rw [windows]
  rfl

private theorem evaluated_shapes {I : ChapterInput} {row : WindowRow} {ts : List Ty}
    {vs : List Owned} {out : WinResult} (listed : row ∈ windowRows)
    (admits : (row.admits ts).isSome = true) (selects : I.selectableWindows row ts = true)
    (typed : ∀ (i : Nat) t a, ts[i]? = some t → vs[i]? = some a → I.typed a (.owned t) = true)
    (ran : row.eval Layouts.machine ts vs = some out) :
    out.windows.all (fun w => w.shape.isSome) = true := by
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, _, _, rfl, _⟩ := placeBack_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, put, windows⟩ := placeBack_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, _, rfl, _⟩ := takeBack_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, put, windows⟩ := takeBack_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, _, _, _, rfl, _⟩ := insertAt_admits admits
    obtain ⟨_, _, _, _, _, _, _, rfl, view, _, _, _, put, windows⟩ := insertAt_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, _, _, rfl, _⟩ := removeAt_admits admits
    obtain ⟨_, _, _, _, _, _, _, rfl, view, _, _, put, windows⟩ := removeAt_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, u, _, _, rfl, _, _⟩ := append_admits admits
    obtain ⟨_, _, _, _, _, _, _, _, rfl, dst, src, _, putD, putS, windows⟩ := append_eval ran
    change ((I.element (.owned t)).isSome && ((I.element (.owned u)).isSome && true)) = true at selects
    rw [Bool.and_true, Bool.and_eq_true] at selects
    rw [windows, List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨stored_shape (typed 0 t _ rfl rfl) selects.1 dst putD,
      stored_shape (typed 1 u _ rfl rfl) selects.2 src putS⟩
  · obtain ⟨t, u, _, _, rfl, _, _⟩ := splitOff_admits admits
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, src, _, dst, _, _, putS, putD, windows⟩ := splitOff_eval ran
    change ((I.element (.owned t)).isSome && ((I.element (.owned u)).isSome && true)) = true at selects
    rw [Bool.and_true, Bool.and_eq_true] at selects
    rw [windows, List.all_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨stored_shape (typed 0 t _ rfl rfl) selects.1 src putS,
      stored_shape (typed 2 u _ rfl rfl) selects.2 dst putD⟩
  · exact grown_shapes (ts := ts) (vs := vs) ran
  · exact grown_shapes (ts := ts) (vs := vs) ran
  · obtain ⟨t, _, _, rfl, _, _⟩ := placeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, put, windows⟩ := placeFront_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, _, rfl, _, _⟩ := takeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, put, windows⟩ := takeFront_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · obtain ⟨t, _, rfl, _⟩ := clear_admits admits
    obtain ⟨_, _, _, _, rfl, view, put, windows⟩ := clear_eval ran
    change ((I.element (.owned t)).isSome && true) = true at selects
    rw [windows, List.all_cons, List.all_nil, Bool.and_true]
    exact stored_shape (typed 0 t _ rfl rfl) (Bool.and_eq_true_iff.mp selects).1 view put
  · simp only [winFreeEmpty] at ran
    split at ran <;> try contradiction
    obtain ⟨v, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    split at rest <;> try contradiction
    cases Option.some.inj rest
    rfl

theorem chapter_window_shapes {I : ChapterInput} {row : WindowRow} {op : String}
    {os : List (MT × Owned)} {ws : List Owned} {r : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (ran : I.rowStored op os = some (ws, r)) : ∀ w ∈ ws, w.shape.isSome = true := by
  obtain ⟨typed, ts, out, types, admits, selects, evaluated, rfl, _⟩ := ChapterInput.stored_some found ran
  refine List.all_eq_true.mp (evaluated_shapes (List.mem_of_find?_eq_some found) admits selects ?_ evaluated)
  intro i t a ht ha
  obtain ⟨⟨ty, x⟩, hx, _⟩ := Kernel.mapM_get types ht
  obtain ⟨_, fits, read⟩ := operand_at typed types hx ht
  cases Option.some.inj (read.symm.trans ha)
  exact fits

/-- The shape obligation at both comparison sites, for the caller's
ordered arguments and store. -/
theorem chapter_store_shapes (I : ChapterInput) {row : WindowRow} {op : String}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (s : Store) (params : List (RootEntry I.chapterSetting.toRelSetting))
    (ws : List Owned) (r : Owned) (ran : storeGives I.chapterSetting op s params = some (ws, r)) :
    ∀ w ∈ ws, w.shape.isSome = true := by
  obtain ⟨os, _, answer⟩ := Option.bind_eq_some_iff.mp ran
  exact chapter_window_shapes (I := I) (os := os) found answer

end Kernel.DescribeProof.Returns
