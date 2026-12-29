import Whitefoot.DescribeProof.Returns.WindowResults
import Whitefoot.ChapterSettingProof.WindowLayout

/-! # Comparing the physical reads that determine a row's return value -/

namespace Kernel.DescribeProof.Returns

open WinFacts WindowRecords

def resultIndex (op : WinOp) (vs : List Owned) (len : Nat) : Option Nat :=
  match op with
  | .takeBack => some (len - 1)
  | .takeFront => some 0
  | .removeAt => vs[1]?.bind u64Of?
  | _ => none

/-- The result comes from one slot of the first operand, or is unit
for operations with no result index. -/
private def ResultRead (op : WinOp) (vs : List Owned) (r : Owned) : Prop :=
  ((∀ n, resultIndex op vs n = none) ∧ r = .unit) ∨
  ∃ w ring v k, vs[0]? = some w ∧ (WindowLayout.machine ring).view w = some v ∧
    resultIndex op vs v.len = some k ∧ k < v.len ∧
    w.at? [Layout.slots, (v.head + k) % v.cap] = some r

private theorem from_view {op : WinOp} {vs : List Owned} {t : Ty} {w r : Owned}
    {L : WindowLayout} {v : View} {k : Nat}
    (first : vs[0]? = some w) (read : viewOf Layouts.machine t w = some (L, v))
    (index : resultIndex op vs v.len = some k) (slot : v.elems[k]? = some r) :
    ResultRead op vs r := by
  obtain ⟨layout, view⟩ := viewOf_some read
  unfold Layouts.machine at layout
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.mp layout
  have inside : k < v.len := (List.getElem?_eq_some_iff.mp slot).1
  exact .inr ⟨w, s.isRing, v, k, first, view, index, inside,
    (ChapterInput.view_at view k inside).trans slot⟩

private theorem result_read {row : WindowRow} {ts : List Ty} {vs : List Owned} {out : WinResult}
    (listed : row ∈ windowRows) (admits : (row.admits ts).isSome = true)
    (ran : row.eval Layouts.machine ts vs = some out) :
    ResultRead row.op vs out.result := by
  have ret := (evaluated_result listed admits ran).1
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact .inl ⟨fun _ => rfl, (Option.some.inj ret).symm⟩
  · obtain ⟨_, _, rfl, _⟩ := takeBack_admits admits
    obtain ⟨_, _, v, _, _, rfl, view, _, _, _⟩ := takeBack_eval ran
    simp [winTakeBack, returnedSlot, view] at ret
    rw [List.getLast?_eq_getElem?] at ret
    exact from_view rfl view (k := v.len - 1) rfl ret
  · obtain ⟨_, _, _, rfl, _⟩ := removeAt_admits admits
    obtain ⟨_, _, _, _, k, _, _, rfl, view, idx, _, _, _⟩ := removeAt_eval ran
    simp [winRemoveAt, returnedSlot, view, idx] at ret
    exact from_view rfl view (k := k) idx ret
  · obtain ⟨_, _, rfl, _, _⟩ := takeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, _, _⟩ := takeFront_eval ran
    simp [winTakeFront, returnedSlot, view] at ret
    rw [List.head?_eq_getElem?] at ret
    exact from_view rfl view (k := 0) rfl ret

/-- For a result read, compare the descriptor and just the physical
slot selected by the operation. Other elements may differ. -/
structure ResultObservations (op : WinOp) (xs ys : List Owned) : Prop where
  index : op = .removeAt → xs[1]? = ys[1]?
  window : ∀ a b ra rb va vb k, xs[0]? = some a → ys[0]? = some b →
    (WindowLayout.machine ra).view a = some va → (WindowLayout.machine rb).view b = some vb →
    resultIndex op xs va.len = some k → k < va.len →
    va.len = vb.len ∧ va.head = vb.head ∧ va.cap = vb.cap ∧
    a.at? [Layout.slots, (va.head + k) % va.cap] = b.at? [Layout.slots, (va.head + k) % va.cap]

private theorem same_result {op : WinOp} {xs ys : List Owned} {x y : Owned}
    (obs : ResultObservations op xs ys) (left : ResultRead op xs x) (right : ResultRead op ys y) :
    x = y := by
  have equal (n : Nat) : resultIndex op xs n = resultIndex op ys n := by
    cases op <;> try rfl
    exact congrArg (fun o : Option Owned => o.bind u64Of?) (obs.index rfl)
  rcases left with ⟨noneX, rfl⟩ | ⟨a, ra, va, k, ax, readA, ki, inside, atA⟩
  · rcases right with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, ij, _⟩
    · rfl
    rw [← equal, noneX] at ij
    contradiction
  rcases right with ⟨noneY, _⟩ | ⟨b, rb, vb, j, bys, readB, ji, _, atB⟩
  · rw [equal, noneY] at ki
    contradiction
  obtain ⟨len, head, cap, slot⟩ := obs.window a b ra rb va vb k ax bys readA readB ki inside
  rw [equal, len, ji] at ki
  cases ki
  rw [← head, ← cap] at atB
  rw [atB] at slot
  exact Option.some.inj (atA.symm.trans slot)

theorem stored_results_agree {I : ChapterInput} {op : String} {row : WindowRow}
    {xs ys : List (MT × Owned)} {ws us : List Owned} {x y : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (left : I.rowStored op xs = some (ws, x)) (right : I.rowStored op ys = some (us, y))
    (obs : ResultObservations row.op (xs.map Prod.snd) (ys.map Prod.snd)) :
    x = y ∧ ws.length = us.length := by
  refine ⟨?_, (stored_result found left).2.trans (stored_result found right).2.symm⟩
  obtain ⟨_, _, _, _, admX, _, ranX, _, rfl⟩ := ChapterInput.stored_some found left
  obtain ⟨_, _, _, _, admY, _, ranY, _, rfl⟩ := ChapterInput.stored_some found right
  have listed := List.mem_of_find?_eq_some found
  exact same_result obs (result_read listed admX ranX) (result_read listed admY ranY)

end Kernel.DescribeProof.Returns
