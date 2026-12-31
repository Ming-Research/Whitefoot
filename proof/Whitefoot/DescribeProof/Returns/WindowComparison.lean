module

public import Whitefoot.DescribeProof.Returns.WindowOperations

/-! # The window comparison at the chapter evaluator -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WindowRecords

/-- A back removal reads only the final logical element. -/
def LastRead (t : Ty) (a b : Owned) : Prop :=
  ∀ L v, viewOf Layouts.machine t a = some (L, v) → 0 < v.len →
    a.at? [Layout.slots, (v.head + (v.len - 1)) % v.cap] =
      b.at? [Layout.slots, (v.head + (v.len - 1)) % v.cap]

/-- The value operands are shared. Only a selected filled region
requires equality of the logical elements. Whole observations and
all-value calls use the identical vector case. -/
inductive ComparedOperands (I : ChapterInput) :
    WinOp → List Ty → List Owned → List Owned → Prop where
  | same {op ts xs} : ComparedOperands I op ts xs xs
  | placeBack {t s a b el z} (pair : WindowPair I t s a b) :
      ComparedOperands I .placeBack [t, el] [a, z] [b, z]
  | takeBack {t s a b} (pair : WindowPair I t s a b) (last : LastRead t a b) :
      ComparedOperands I .takeBack [t] [a] [b]
  | insertAt {t s a b idx el i z} (pair : WindowPair I t s a b) (filled : FilledReads t a b) :
      ComparedOperands I .insertAt [t, idx, el] [a, i, z] [b, i, z]
  | removeAt {t s a b idx i} (pair : WindowPair I t s a b) (filled : FilledReads t a b) :
      ComparedOperands I .removeAt [t, idx] [a, i] [b, i]
  | clear {t s a b} (pair : WindowPair I t s a b) :
      ComparedOperands I .clear [t] [a] [b]
  | append {t s a b td sd d e} (src : WindowPair I t s a b) (dst : WindowPair I td sd d e)
      (filled : FilledReads t a b) :
      ComparedOperands I .append [td, t] [d, a] [e, b]
  | splitOff {t s a b td sd d e i} (src : WindowPair I t s a b) (dst : WindowPair I td sd d e)
      (filled : FilledReads t a b) :
      ComparedOperands I .splitOff [t, Ty.u64, td] [a, i, d] [b, i, e]

private theorem no_result_index {op : WinOp} {ts : List Ty} {xs ys : List Owned}
    (noneAt : ∀ n, resultIndex op xs n = none) (other : op ≠ .removeAt) :
    ResultObservations op ts xs ys := by
  refine ⟨fun h => (other h).elim, ?_⟩
  intro _ _ _ _ _ _ _ _ _ atIndex _
  rw [noneAt] at atIndex
  contradiction

theorem ComparedOperands.observations {I : ChapterInput} {op : WinOp} {ts : List Ty}
    {xs ys : List Owned} (paired : ComparedOperands I op ts xs ys) :
    ResultObservations op ts xs ys := by
  cases paired
  all_goals try exact no_result_index (fun _ => rfl) (by intro h; cases h)
  case same =>
    refine ⟨fun _ => rfl, ?_⟩
    intro _ _ _ _ _ _ left right _ _ _
    cases Option.some.inj (left.symm.trans right)
    exact ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl⟩
  case takeBack t s _ _ pair last =>
    constructor
    · intro h
      cases h
    intro a b ring v k layout ha hb view idx inside
    cases ha
    cases hb
    simp [pair.shape] at layout
    subst ring
    cases Option.some.inj (show some (v.len - 1) = some k from idx)
    exact ⟨pair.reads, last (WindowLayout.machine s.isRing) v (by simp [viewOf, Layouts.machine, pair.shape, view]) (by omega)⟩
  case removeAt t s _ _ _ _ pair filled =>
    refine ⟨fun _ => rfl, ?_⟩
    intro a b ring v k layout ha hb view _ inside
    cases ha
    cases hb
    simp [pair.shape] at layout
    subst ring
    exact ⟨pair.reads, filled (WindowLayout.machine s.isRing) v (by simp [viewOf, Layouts.machine, pair.shape, view]) k inside⟩

/-- Output ordinals count references. The old version is at the
operand index recorded alongside the parameter name. -/
def ComparedOutputs (op : WinOp) (inputs ws us : List Owned) : Prop :=
  ∀ (k : Nat) (name : String) (i : Nat), (windowRefs op)[k]? = some (name, i) →
    ws[k]? = us[k]? ∨ ∃ old actual out, inputs[i]? = some old ∧
      us[k]? = some actual ∧ ws[k]? = some out ∧ PartialOutputs old actual out

/-- A selected version output has an actual partner at the same
ordinal, including when both vectors contain an identical window. -/
theorem ComparedOutputs.partner {op : WinOp} {inputs ws us : List Owned}
    {k i : Nat} {name : String} {old out : Owned}
    (outputs : ComparedOutputs op inputs ws us)
    (ref : (windowRefs op)[k]? = some (name, i)) (input : inputs[i]? = some old)
    (selected : ws[k]? = some out) :
    ∃ actual, us[k]? = some actual ∧ (out = actual ∨ PartialOutputs old actual out) := by
  rcases outputs k name i ref with same | ⟨_, actual, _, first, second, third, partialWrite⟩
  · exact ⟨out, same.symm.trans selected, .inl rfl⟩
  cases Option.some.inj (first.symm.trans input)
  cases Option.some.inj (third.symm.trans selected)
  exact ⟨actual, second, .inr partialWrite⟩

private theorem identical {op : WinOp} {inputs ws us : List Owned} (eq : ws = us) :
    ComparedOutputs op inputs ws us := by
  subst us
  exact fun _ _ _ _ => .inl rfl

private theorem single {op : WinOp} {inputs : List Owned} {p q a : Owned}
    (ref : windowRefs op = [("window", 0)]) (first : inputs[0]? = some a)
    (written : PartialOutputs a q p) : ComparedOutputs op inputs [p] [q] := by
  intro k name i atRef
  rw [ref] at atRef
  cases k <;> cases atRef
  exact .inr ⟨a, q, p, first, rfl, rfl, written⟩

theorem ComparedOperands.outputs {I : ChapterInput} {row : WindowRow} {ts : List Ty}
    {xs ys : List Owned} {x y : WinResult} (compared : ComparedOperands I row.op ts xs ys)
    (listed : row ∈ windowRows)
    (left : row.eval Layouts.machine ts xs = some x)
    (right : row.eval Layouts.machine ts ys = some y) :
    ComparedOutputs row.op xs x.windows y.windows := by
  simp only [windowRows, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases compared
  all_goals try exact identical (congrArg WinResult.windows (Option.some.inj (left.symm.trans right)))
  case placeBack pair =>
    obtain ⟨_, _, hx, hy, written⟩ := pair.place_back left right
    rw [hx, hy]
    exact single rfl rfl written
  case takeBack pair _ =>
    obtain ⟨_, _, hx, hy, written⟩ := pair.take_back left right
    rw [hx, hy]
    exact single rfl rfl written
  case insertAt pair filled => exact identical (pair.insert_at filled left right)
  case removeAt pair filled => exact identical (pair.remove_at filled left right)
  case clear pair => exact identical (pair.clear left right)
  case append src dst filled =>
    obtain ⟨_, _, _, hx, hy, written⟩ := src.append dst filled left right
    rw [hx, hy]
    intro k name i atRef
    rcases k with _ | _ | k <;> cases atRef
    · exact .inr ⟨_, _, _, rfl, rfl, rfl, written⟩
    · exact .inl rfl
  case splitOff src dst filled =>
    obtain ⟨_, _, _, hx, hy, written⟩ := src.split_off dst filled left right
    rw [hx, hy]
    intro k name i atRef
    rcases k with _ | _ | k <;> cases atRef
    · exact .inl rfl
    · exact .inr ⟨_, _, _, rfl, rfl, rfl, written⟩

theorem stored_comparison {I : ChapterInput} {op : String} {row : WindowRow}
    {xs ys : List (MT × Owned)} {ws us : List Owned} {x y : Owned}
    (found : windowRows.find? (·.op.spelling == op) = some row)
    (left : I.rowStored op xs = some (ws, x)) (right : I.rowStored op ys = some (us, y))
    (types : xs.map Prod.fst = ys.map Prod.fst)
    (inputs : ∀ ts, (xs.map Prod.fst).mapM MT.ownedTy? = some ts →
      ComparedOperands I row.op ts (xs.map Prod.snd) (ys.map Prod.snd)) :
    x = y ∧ ws.length = (windowRefs row.op).length ∧ us.length = (windowRefs row.op).length ∧
      ComparedOutputs row.op (xs.map Prod.snd) ws us := by
  have eq := stored_results_agree found left right types (fun ts h => (inputs ts h).observations)
  refine ⟨eq.1, (stored_result found left).2, (stored_result found right).2, ?_⟩
  obtain ⟨_, _, _, tx, _, _, ranX, rfl, _⟩ := ChapterInput.stored_some found left
  obtain ⟨_, _, _, ty, _, _, ranY, rfl, _⟩ := ChapterInput.stored_some found right
  rw [operand_types] at tx
  have paired := inputs _ tx
  rw [types, ← operand_types, ty] at tx
  cases tx
  exact paired.outputs (List.mem_of_find?_eq_some found) ranX ranY

end Kernel.DescribeProof.Returns
