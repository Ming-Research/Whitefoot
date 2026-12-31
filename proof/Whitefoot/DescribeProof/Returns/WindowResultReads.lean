module

public import Whitefoot.DescribeProof.Returns.WindowResults
public import Whitefoot.ChapterSettingProof.WindowLayout

/-! # Comparing the physical reads that determine a row's return value -/

@[expose] public section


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
def ResultRead (ts : List Ty) (op : WinOp) (vs : List Owned) (r : Owned) : Prop :=
  ((∀ n, resultIndex op vs n = none) ∧ r = .unit) ∨
  ∃ w ring v k, (ts[0]?.bind shapeOf).map WinShape.isRing = some ring ∧
    vs[0]? = some w ∧ (WindowLayout.machine ring).view w = some v ∧
    resultIndex op vs v.len = some k ∧ k < v.len ∧
    w.at? [Layout.slots, (v.head + k) % v.cap] = some r

private theorem from_view {ts : List Ty} {op : WinOp} {vs : List Owned} {t : Ty} {w r : Owned}
    {L : WindowLayout} {v : View} {k : Nat}
    (ty : ts[0]? = some t) (first : vs[0]? = some w) (read : viewOf Layouts.machine t w = some (L, v))
    (index : resultIndex op vs v.len = some k) (slot : v.elems[k]? = some r) :
    ResultRead ts op vs r := by
  obtain ⟨layout, view⟩ := viewOf_some read
  unfold Layouts.machine at layout
  obtain ⟨s, shape, rfl⟩ := Option.map_eq_some_iff.mp layout
  have inside : k < v.len := (List.getElem?_eq_some_iff.mp slot).1
  exact .inr ⟨w, s.isRing, v, k, by simp [ty, shape], first, view, index, inside,
    (ChapterInput.view_at view k inside).trans slot⟩

private theorem result_read {row : WindowRow} {ts : List Ty} {vs : List Owned} {out : WinResult}
    (listed : row ∈ windowRows) (admits : (row.admits ts).isSome = true)
    (ran : row.eval Layouts.machine ts vs = some out) :
    ResultRead ts row.op vs out.result := by
  have ret := (evaluated_result listed admits ran).1
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact .inl ⟨fun _ => rfl, (Option.some.inj ret).symm⟩
  · obtain ⟨_, _, rfl, _⟩ := takeBack_admits admits
    obtain ⟨_, _, v, _, _, rfl, view, _, _, _⟩ := takeBack_eval ran
    simp [winTakeBack, returnedSlot, view] at ret
    rw [List.getLast?_eq_getElem?] at ret
    exact from_view rfl rfl view (k := v.len - 1) rfl ret
  · obtain ⟨_, _, _, rfl, _⟩ := removeAt_admits admits
    obtain ⟨_, _, _, _, k, _, _, rfl, view, idx, _, _, _⟩ := removeAt_eval ran
    simp [winRemoveAt, returnedSlot, view, idx] at ret
    exact from_view rfl rfl view (k := k) idx ret
  · obtain ⟨_, _, rfl, _, _⟩ := takeFront_admits admits
    obtain ⟨_, _, _, _, _, rfl, view, _, _, _⟩ := takeFront_eval ran
    simp [winTakeFront, returnedSlot, view] at ret
    rw [List.head?_eq_getElem?] at ret
    exact from_view rfl rfl view (k := 0) rfl ret

/-- Descriptor observations at a common operand layout. A linear
view ignores the origin word. -/
structure DescriptorReads (a b : Owned) (ring : Bool) : Prop where
  len : a.at? [Layout.len] = b.at? [Layout.len]
  cap : a.at? [Layout.cap] = b.at? [Layout.cap]
  head : ring = true → a.at? [Layout.head] = b.at? [Layout.head]

private theorem read_head {a : Owned} {v : View} {ring : Bool}
    (view : (WindowLayout.machine ring).view a = some v) :
    headAt (WindowLayout.machine ring) a = some v.head := by
  rw [view_split] at view
  obtain ⟨_, _, view⟩ := bind_some view
  obtain ⟨_, _, view⟩ := bind_some view
  obtain ⟨_, hd, view⟩ := bind_some view
  obtain ⟨_, _, core⟩ := bind_some view
  rw [(viewCore_wf core).2.2]
  exact hd

theorem DescriptorReads.views {a b : Owned} {ring : Bool} {va vb : View}
    (obs : DescriptorReads a b ring) (left : (WindowLayout.machine ring).view a = some va)
    (right : (WindowLayout.machine ring).view b = some vb) :
    va.len = vb.len ∧ va.head = vb.head ∧ va.cap = vb.cap := by
  obtain ⟨la, ca, _⟩ := StateProof.WindowChanges.machine_view left
  obtain ⟨lb, cb, _⟩ := StateProof.WindowChanges.machine_view right
  have number (i : Nat) (eq : a.at? [i] = b.at? [i]) : natAt? a [i] = natAt? b [i] := by
    unfold natAt?
    rw [eq]
  have hd : headAt (WindowLayout.machine ring) a = headAt (WindowLayout.machine ring) b := by
    cases ring
    · rfl
    · exact number _ (obs.head rfl)
  exact ⟨Option.some.inj (la.symm.trans ((number _ obs.len).trans lb)),
    Option.some.inj ((read_head left).symm.trans (hd.trans (read_head right))),
    Option.some.inj (ca.symm.trans ((number _ obs.cap).trans cb))⟩

/-- Only the shape of the first operand picks the layout. No
observation of any other filled slot is needed for the result. -/
structure ResultObservations (op : WinOp) (ts : List Ty) (xs ys : List Owned) : Prop where
  index : op = .removeAt → xs[1]? = ys[1]?
  window : ∀ a b ring va k, (ts[0]?.bind shapeOf).map WinShape.isRing = some ring →
    xs[0]? = some a → ys[0]? = some b →
    (WindowLayout.machine ring).view a = some va →
    resultIndex op xs va.len = some k → k < va.len →
    DescriptorReads a b ring ∧
    a.at? [Layout.slots, (va.head + k) % va.cap] = b.at? [Layout.slots, (va.head + k) % va.cap]

private theorem same_result {ts : List Ty} {op : WinOp} {xs ys : List Owned} {x y : Owned}
    (obs : ResultObservations op ts xs ys) (left : ResultRead ts op xs x) (right : ResultRead ts op ys y) :
    x = y := by
  have equal (n : Nat) : resultIndex op xs n = resultIndex op ys n := by
    cases op <;> try rfl
    exact congrArg (fun o : Option Owned => o.bind u64Of?) (obs.index rfl)
  rcases left with ⟨noneX, rfl⟩ | ⟨a, ra, va, k, shapeA, ax, readA, ki, inside, atA⟩
  · rcases right with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ij, _⟩
    · rfl
    rw [← equal, noneX] at ij
    contradiction
  rcases right with ⟨noneY, _⟩ | ⟨b, rb, vb, j, shapeB, bys, readB, ji, _, atB⟩
  · rw [equal, noneY] at ki
    contradiction
  obtain rfl := Option.some.inj (shapeA.symm.trans shapeB)
  obtain ⟨words, slot⟩ := obs.window a b _ va k shapeA ax bys readA ki inside
  obtain ⟨len, head, cap⟩ := words.views readA readB
  rw [equal, len, ji] at ki
  cases ki
  rw [← head, ← cap] at atB
  rw [atB] at slot
  exact Option.some.inj (atA.symm.trans slot)

theorem operand_types (os : List (MT × Owned)) :
    os.mapM (fun x => MT.ownedTy? x.1) = (os.map Prod.fst).mapM MT.ownedTy? := by
  induction os with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.mapM_cons, List.mapM_cons, ih]

theorem stored_results_agree {I : ChapterInput} {op : String} {row : WindowRow}
    {xs ys : List (MT × Owned)} {ws us : List Owned} {x y : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (left : I.rowStored op xs = some (ws, x)) (right : I.rowStored op ys = some (us, y))
    (types : xs.map Prod.fst = ys.map Prod.fst)
    (obs : ∀ ts, (xs.map Prod.fst).mapM MT.ownedTy? = some ts →
      ResultObservations row.op ts (xs.map Prod.snd) (ys.map Prod.snd)) :
    x = y ∧ ws.length = us.length := by
  refine ⟨?_, (stored_result found left).2.trans (stored_result found right).2.symm⟩
  obtain ⟨_, _, _, tx, admX, _, ranX, _, rfl⟩ := ChapterInput.stored_some found left
  obtain ⟨_, _, _, ty, admY, _, ranY, _, rfl⟩ := ChapterInput.stored_some found right
  rw [operand_types] at tx
  have reads := obs _ tx
  rw [types, ← operand_types, ty] at tx
  cases tx
  have listed := List.mem_of_find?_eq_some found
  exact same_result reads (result_read listed admX ranX) (result_read listed admY ranY)

end Kernel.DescribeProof.Returns
