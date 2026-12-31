module

public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Returning.Slots
public import Whitefoot.DescribeProof.Forms.Returning.Values
public import Whitefoot.DescribeProof.Forms.NamesKept
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.StateProof.Values

/-!
# Values written for a later return row (#2124)

The row numbers the slots in the same order as the result fields. A single
result fills its slot directly. With several results the symbolic name holds
the aggregate, and the slot comparison reads its corresponding part.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

theorem pack_many {ws : List Owned} (many : ws.length ≠ 1) :
    packResults ws = .agg false 0 (Parts.ofList (ws.map some)) := by
  rcases ws with _ | ⟨_, _ | ⟨_, _⟩⟩
  · rfl
  · exact absurd rfl many
  · rfl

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

/-- Before a join or release the machine has written held values but has
not yet checked ownership at the last row. A single slot holds exactly the
expression's result. A list has already been packed from owned fields. -/
inductive ReturnContents (memo : List (String × Option Held)) (x : String) : List Held → Prop where
  | single {h : Held} (value : contentIn memo x = some h) : ReturnContents memo x [h]
  | packed {hs : List Held} {ws : List Owned} (values : hs = ws.map Held.owned)
      (value : contentIn memo x = some (.owned (packResults ws))) : ReturnContents memo x hs

theorem ReturnContents.owned {memo : List (String × Option Held)} {x : String} {hs : List Held}
    (contents : ReturnContents memo x hs) {rs : List Owned} (values : hs = rs.map Held.owned) :
    contentIn memo x = some (.owned (packResults rs)) := by
  cases contents with
  | single value =>
    rcases rs with _ | ⟨r, _ | ⟨_, _⟩⟩
    · cases values
    · rw [(List.cons.inj values).1] at value
      exact value
    · cases values
  | packed eq value =>
    have same := (List.map_inj_right (fun _ _ h => Held.owned.inj h)).1 (values.symm.trans eq)
    rwa [same]

theorem ReturnContents.filled {memo : List (String × Option Held)} {x : String} {hs : List Held}
    (contents : ReturnContents memo x hs) {act : ActId} {pos : SPos} {n : Nat} {t u : Store}
    (writes : SlotWrites act (((List.range n).zip hs).map fun q => (hiddenName s!"ret{q.1}" pos, q.2)) t u)
    (count : hs.length = n) : ReturnedSlots memo x act pos n u := by
  cases contents with
  | single value =>
    subst n
    intro i lt h got
    have zero : i = 0 := by change i < 1 at lt; omega
    subst i
    have put := writes.returned lt rfl
    rw [← Option.some.inj (put.symm.trans got)]
    exact value
  | packed eq value =>
    subst hs
    rw [List.length_map] at count
    exact writes.filled count value

theorem saved_before {r : Root} {h : Held} : ∀ (ps : List Place) {t : Store},
    (∀ p ∈ ps, p.path = []) → (t.emptied ps).root? r = some h → t.root? r = some h
  | [], _, _, got => got
  | p :: ps, t, whole, got => by
    have was := saved_before ps (t := (t.put p none).getD t)
      (fun q mem => whole q (List.mem_cons_of_mem _ mem)) got
    obtain ⟨x, path⟩ := p
    have empty : path = [] := whole _ List.mem_cons_self
    subst path
    change (t.setRoot x none).root? r = some h at was
    by_cases same : r = x
    · rw [same, Store.root?_setRoot_self] at was
      cases was
    · rwa [Store.root?_setRoot_other _ _ same] at was

theorem saved_content {before after : List (String × Option Held)} {x y : String} {part : Option (Nat × Nat)}
    {h : Held} (keep : ∀ w, contentIn before x = some w → contentIn after y = some w)
    (got : slotContent before x part = some h) : slotContent after y part = some h := by
  cases part with
  | none => exact keep _ got
  | some p =>
    unfold slotContent contentValue at got ⊢
    cases value : contentIn before x with
    | none => simp [value] at got
    | some w => rwa [keep w value, ← value]

/-- A slot may name only one part of an aggregate. The whole need not
have the same value under all the valuations before the act. -/
theorem slot_kept {σ : StateSetting} (laws : StateLaws σ) {st : State σ} {a b : ArrivalAt σ}
    {acts : List (Act σ)} {inputs out : SValuation → Prop} (taken : ActsTaken σ st acts a b inputs out)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true) {x : String} {part : Option (Nat × Nat)}
    {h : Held} (value : ∀ v, inputs v → CoversUnder σ st a v →
      slotContent (evalAll σ v st) (st.canon x) part = some h) :
    ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      slotContent (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) part = some h := by
  induction acts generalizing st a inputs with
  | nil =>
    cases taken
    exact value
  | cons act rest ih =>
    obtain ⟨mid, held, one, tail⟩ := taken_split [act] (ys := rest) taken
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨more, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    refine ih (st := st.perform act) tail wf' formed.2 ?_
    intro w hw _
    obtain ⟨v, hv, covered, kept⟩ := fromAct_keeps (from_one one w hw)
    refine saved_content (fun old content => ?_) (value v hv covered)
    obtain ⟨n, mem, eq⟩ := StateProof.node_of_content content
    rw [(keepsNames_act laws wf formed.1).canon (known_of_content content), ← eq,
      StateProof.content_sub w wf wf' more.1.1 n mem, ← kept n mem, eq]
    exact content

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {c : SrcCode σ} {fn : SourceFn}
  {pt : SourcePt} {row : Row SourcePt} {act : ActId} {st : State σ} {v : SValuation} {a : ArrivalAt σ}

/-- At a later return point the return slots are the entire comparison.
The list has already been packed and the row takes no call result. -/
theorem returned_agree (found : src.fn? pt.fn = some fn)
    (late : [4, 9, 12, 13, 14].contains pt.phase = true)
    (begins : FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row)
    (values : ∀ y ∈ c.exits, y.point.fn = pt.fn → y.point.pos = pt.pos →
      ReturnedSlots (evalAll σ v st) (st.canon y.value) act pt.pos fn.results.length a.store) :
    slotsAgree σ st v a act (hiddenSlots prm sp src c row pt act) = true := by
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
