module

public import Whitefoot.DescribeProof.Returns.WindowElements

/-! # Which input observation determines the result of a window operation -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WinFacts WindowRecords

/-- Only three rows hand an element to the caller. Read that element
in logical order, including across a wrapped ring. -/
def returnedSlot : WinOp → List Ty → List Owned → Option Owned
  | .takeBack, [t], [w] => (viewOf Layouts.machine t w).bind fun p => p.2.elems.getLast?
  | .takeFront, [t], [w] => (viewOf Layouts.machine t w).bind fun p => p.2.elems.head?
  | .removeAt, [t, _], [w, i] => do
    let (_, v) ← viewOf Layouts.machine t w
    let k ← u64Of? i
    v.elems[k]?
  | _, _, _ => some .unit

private theorem grown_result {ts : List Ty} {vs : List Owned} {out : WinResult}
    (ran : winGrow.eval Layouts.machine ts vs = some out) :
    out.result = .unit ∧ out.windows.length = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, grow⟩ := grow_eval ran
  obtain ⟨_, _, _, _, _, box, inner, view, room, put, _⟩ := growTo_some grow
  simp [growTo, box, inner, view, room, put] at grow
  subst out
  exact ⟨rfl, rfl⟩

theorem evaluated_result {row : WindowRow} {ts : List Ty} {vs : List Owned} {out : WinResult}
    (listed : row ∈ windowRows) (admits : (row.admits ts).isSome = true)
    (ran : row.eval Layouts.machine ts vs = some out) :
    returnedSlot row.op ts vs = some out.result ∧ out.windows.length = (windowRefs row.op).length := by
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_, _, _, rfl, _⟩ := placeBack_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, room, put, _⟩ := placeBack_eval ran
    simp [winPlaceBack, view, room, put] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl, _⟩ := takeBack_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, last, put, _⟩ := takeBack_eval ran
    simp [winTakeBack, view, last, put] at ran
    subst out
    exact ⟨by simp [winTakeBack, returnedSlot, view, last], rfl⟩
  · obtain ⟨_, _, _, _, rfl, _⟩ := insertAt_admits admits
    obtain ⟨_, _, _, _, _, _, _, rfl, view, idx, bound, room, put, _⟩ := insertAt_eval ran
    simp only [List.append_assoc, List.singleton_append] at put
    simp [winInsertAt, view, idx, bound, room, put] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, rfl, _⟩ := removeAt_admits admits
    obtain ⟨_, _, _, _, _, _, _, rfl, view, idx, atSlot, put, _⟩ := removeAt_eval ran
    simp [winRemoveAt, view, idx, atSlot, put] at ran
    subst out
    exact ⟨by simp [winRemoveAt, returnedSlot, view, idx, atSlot], rfl⟩
  · obtain ⟨_, _, _, _, rfl, _, _⟩ := append_admits admits
    obtain ⟨_, _, _, _, _, _, _, _, rfl, dst, src, room, putD, putS, _⟩ := append_eval ran
    simp [winAppend, dst, src, room, putD, putS] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, rfl, _, _⟩ := splitOff_admits admits
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, src, idx, dst, bound, room, putS, putD, _⟩ := splitOff_eval ran
    simp [winSplitOff, src, idx, dst, bound, room, putS, putD] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨unit, count⟩ := grown_result (ts := ts) (vs := vs) ran
    exact ⟨congrArg some unit.symm, count⟩
  · obtain ⟨unit, count⟩ := grown_result (ts := ts) (vs := vs) ran
    exact ⟨congrArg some unit.symm, count⟩
  · obtain ⟨_, _, _, rfl, _, _⟩ := placeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, room, put, _⟩ := placeFront_eval ran
    simp [winPlaceFront, view, room, put] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, rfl, _, _⟩ := takeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, first, put, _⟩ := takeFront_eval ran
    simp [winTakeFront, view, first, put] at ran
    subst out
    exact ⟨by simp [winTakeFront, returnedSlot, view, first], rfl⟩
  · obtain ⟨_, _, rfl, _⟩ := clear_admits admits
    obtain ⟨_, _, _, _, rfl, view, put, _⟩ := clear_eval ran
    simp [winClear, view, put] at ran
    subst out
    exact ⟨rfl, rfl⟩
  · simp only [winFreeEmpty] at ran
    split at ran <;> try contradiction
    obtain ⟨v, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    split at rest <;> try contradiction
    cases Option.some.inj rest
    exact ⟨rfl, rfl⟩

/-- Extract the observation and the complete count separately for
each successful evaluation. No equality of retained prefixes is used. -/
theorem stored_result {I : ChapterInput} {op : String} {row : WindowRow}
    {os : List (MT × Owned)} {ws : List Owned} {r : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (gives : I.rowStored op os = some (ws, r)) :
    ((os.mapM fun x => MT.ownedTy? x.1).bind fun ts =>
      returnedSlot row.op ts (os.map Prod.snd)) = some r ∧
    ws.length = (windowRefs row.op).length := by
  obtain ⟨_, ts, out, types, admits, _, ran, rfl, rfl⟩ := ChapterInput.stored_some found gives
  rw [types]
  exact evaluated_result (List.mem_of_find?_eq_some found) admits ran

end Kernel.DescribeProof.Returns
