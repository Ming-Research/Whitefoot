import Whitefoot.DescribeProof.FirstReads
import Whitefoot.DescribeProof.Forms.Following
import Whitefoot.DescribeProof.Forms.Returning.Several

/-!
# Values written for a later return row (#2124)

The row numbers the slots in the same order as the result fields. A single
result fills its slot directly. With several results the symbolic name holds
the aggregate, and the slot comparison reads its corresponding part.
-/

namespace Kernel.FormsProof

open DescribeProof

private theorem written_parts : ∀ ws : List Owned,
    partsOf.partsList (Parts.ofList (ws.map some)) = ws.map some
  | [] => rfl
  | w :: ws => congrArg (some w :: ·) (written_parts ws)

/-- The converse of `packed_of` for each occupied slot. -/
theorem packed_slot {memo : List (String × Option Held)} {x : String} {ws : List Owned}
    (value : contentIn memo x = some (.owned (packResults ws))) {i : Nat} {w : Owned}
    (at_ : ws[i]? = some w) :
    slotContent memo x (if ws.length = 1 then none else some (i, ws.length)) = some (.owned w) := by
  by_cases one : ws.length = 1
  · rw [ite_eq_left one]
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 one
    have eq := List.mem_singleton.1 (List.mem_of_getElem? at_)
    subst w
    exact value
  rw [ite_eq_right one]
  rw [pack_many one] at value
  have content := StateProof.Growing.contentValue_of value
  unfold slotContent
  dsimp only
  rw [content, Option.bind_some]
  change (if (partsOf.partsList (Parts.ofList (ws.map some))).length = ws.length then
      ((partsOf.partsList (Parts.ofList (ws.map some)))[i]?.join).map Held.owned else none) = _
  rw [written_parts, List.length_map, ite_eq_left rfl, List.getElem?_map, at_]
  rfl

private theorem ret_index {i j : Nat} {pos : SPos}
    (eq : hiddenName s!"ret{i}" pos = hiddenName s!"ret{j}" pos) : i = j :=
  Nat.repr_inj.mp (Formed.append_cancel "ret" (Formed.append_cancel "#" (RootTypes.binder_name eq)))

/-- The write at ordinal `i` reaches the end of the sequence. -/
theorem SlotWrites.returned {act : ActId} {pos : SPos} {n : Nat} {hs : List Held} {t u : Store}
    (writes : SlotWrites act (((List.range n).zip hs).map fun q => (hiddenName s!"ret{q.1}" pos, q.2)) t u)
    {i : Nat} (lt : i < n) {h : Held} (at_ : hs[i]? = some h) :
    u.get? (returnedSlot act pos i) = some h := by
  apply writes (hiddenName s!"ret{i}" pos) h
  · intro p mem eq
    obtain ⟨⟨j, v⟩, there, rfl⟩ := List.mem_map.1 mem
    have same : j = i := ret_index eq
    subst j
    obtain ⟨k, hk⟩ := List.getElem?_of_mem there
    obtain ⟨index, held⟩ := List.getElem?_zip_eq_some.1 hk
    have bound := (List.getElem?_eq_some_iff.1 index).1
    rw [List.length_range] at bound
    rw [List.getElem?_range bound] at index
    obtain rfl := Option.some.inj index
    exact Option.some.inj (held.symm.trans at_)
  · exact .inl (List.mem_map.2 ⟨(i, h), List.mem_of_getElem? (i := i)
      (List.getElem?_zip_eq_some.2 ⟨List.getElem?_range lt, at_⟩), rfl⟩)

/-- Everything a later row can read back for an exit at this position. -/
def ReturnedSlots (memo : List (String × Option Held)) (x : String) (act : ActId) (pos : SPos)
    (n : Nat) (store : Store) : Prop :=
  ∀ i, i < n → ∀ h, store.get? (returnedSlot act pos i) = some h →
    slotContent memo x (if n = 1 then none else some (i, n)) = some h

theorem SlotWrites.filled {act : ActId} {pos : SPos} {n : Nat} {ws : List Owned} {t u : Store}
    (writes : SlotWrites act (((List.range n).zip (ws.map Held.owned)).map fun q =>
      (hiddenName s!"ret{q.1}" pos, q.2)) t u) (count : ws.length = n)
    {memo : List (String × Option Held)} {x : String}
    (value : contentIn memo x = some (.owned (packResults ws))) :
    ReturnedSlots memo x act pos n u := by
  subst n
  intro i lt h got
  have at_ := List.getElem?_eq_getElem lt
  have put := writes.returned lt (h := .owned ws[i]) (by rw [List.getElem?_map, at_]; rfl)
  rw [← Option.some.inj (put.symm.trans got)]
  exact packed_slot value at_

variable {σ : StateSetting} {prm : RowParams} {src : Source} {c : SrcCode σ} {fn : SourceFn}
  {pt : SourcePt} {row : Row SourcePt} {act : ActId} {st : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- At a later return point the return slots are the entire comparison.
The list has already been packed and the row takes no call result. -/
theorem returned_agree (found : src.fn? pt.fn = some fn)
    (late : [4, 9, 12, 13, 14].contains pt.phase = true)
    (begins : FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row)
    (values : ∀ y ∈ c.exits, y.point.fn = pt.fn → y.point.pos = pt.pos →
      ReturnedSlots (evalAll σ v st) (st.canon y.value) act pt.pos fn.results.length a.store) :
    slotsAgree σ st v a act (hiddenSlots prm src c row pt act) = true := by
  have low : pt.phase < 17 := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at late
    omega
  unfold hiddenSlots
  dsimp only
  rw [ite_eq_left late, found]
  simp only [Option.map_some, Option.getD_some, Option.bind_some]
  unfold slotsAgree
  refine List.all_eq_true.2 fun z mem => ?_
  rcases List.mem_append.1 mem with mem | listed
  · rcases List.mem_append.1 mem with result | mem
    · exfalso
      apply List.ne_nil_of_mem result
      cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
    obtain ⟨y, inside, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨there, near⟩ := List.mem_filter.1 inside
    obtain ⟨name, pos⟩ := Bool.and_eq_true_iff.1 near
    obtain ⟨i, lt, rfl⟩ := List.mem_map.1 mem
    dsimp only
    cases got : a.store.get? (Place.binding act (hiddenName s!"ret{i}" pt.pos)) with
    | none => rfl
    | some h =>
      have item := values y there (beq_iff_eq.1 name) (beq_iff_eq.1 pos) i (List.mem_range.1 lt) h got
      rw [item]
      exact held_itself _
  · split at listed
    · split at listed
      · rw [ite_eq_right (by omega), show pt.phase - 20 = 0 by omega] at listed
        simp at listed
      · cases listed
    · cases listed

end Kernel.FormsProof
