import Whitefoot.CoverCheck
import Whitefoot.DescribeProof.ClauseReads.InPlace
import Whitefoot.DescribeProof.Forms.Returning.Ends
import Whitefoot.DescribeProof.Forms.Returning.Releasing

/-!
# The row that gives back the returned values (part L8, #2124)

A return that releases a binding, joins a call or leaves an atomic block keeps
its values in hidden slots, one for each result, and its last row, phase 4,
takes them and returns them [GRAM-13, STOR-3]. That row goes on by no edge: its
one edge ends the activation and has no act (`back_edges`). The slots held the
parts of the value the edge names (`Reader.SlotsHold`), so the row returns that
value (`packed_of`), and the run stands at the end (`gives_back`).
-/

namespace Kernel

namespace FormsProof

open DescribeProof

/-! ## The value the slots hold together -/

theorem content_value {memo : List (String × Option Held)} {x : String} {w : Owned}
    (h : contentValue memo x = some w) : contentIn memo x = some (.owned w) := by
  unfold contentValue at h
  split at h
  · rename_i u at_
    rw [at_, Option.some.inj h]
  · cases h

/-- The parts of a value, made parts again, are its parts. -/
theorem parts_back : ∀ ps : Parts, Parts.ofList (partsOf.partsList ps) = ps
  | .nil => by simp only [partsOf.partsList, Parts.ofList]
  | .vacant r => by simp only [partsOf.partsList, Parts.ofList, parts_back r]
  | .full _ r => by simp only [partsOf.partsList, Parts.ofList, parts_back r]

/-- A slot of one of several results holds a part of a list. -/
theorem slot_part {memo : List (String × Option Held)} {x : String} {i n : Nat} {w : Owned}
    (h : slotContent memo x (some (i, n)) = some (.owned w)) :
    ∃ ps, contentIn memo x = some (.owned (.agg false 0 ps)) ∧ (partsOf.partsList ps).length = n ∧
      (partsOf.partsList ps)[i]? = some (some w) := by
  unfold slotContent at h
  dsimp only at h
  cases value : contentValue memo x with
  | none =>
    rw [value] at h
    cases h
  | some u =>
    rw [value, Option.bind_some] at h
    split at h
    · rename_i ps
      split at h
      · rename_i len
        refine ⟨ps, content_value value, len, ?_⟩
        have h : ((partsOf.partsList ps)[i]?.join).map Held.owned = some (.owned w) := h
        cases at_ : (partsOf.partsList ps)[i]? with
        | none =>
          rw [at_] at h
          cases h
        | some o =>
          rw [at_] at h
          cases o with
          | none => cases h
          | some y =>
            cases h
            rfl
      · cases h
    · cases h

/-- Where each of as many slots as a function has results holds what it is to
hold of one name, that name's content is the one value of the results. -/
theorem packed_of {memo : List (String × Option Held)} {x : String} {l : List Owned} (some_ : l ≠ [])
    (each : ∀ i w, l[i]? = some w →
      slotContent memo x (if l.length = 1 then none else some (i, l.length)) = some (.owned w)) :
    contentIn memo x = some (.owned (packResults l)) := by
  match l, some_, each with
  | [w], _, each => exact each 0 w rfl
  | w :: w' :: rest, _, each =>
    have several : ¬(w :: w' :: rest).length = 1 := by simp
    simp only [several, ↓reduceIte] at each
    obtain ⟨ps, content, len, _⟩ := slot_part (each 0 w rfl)
    have parts : partsOf.partsList ps = (w :: w' :: rest).map some := by
      refine List.ext_getElem? fun i => ?_
      cases at_ : (w :: w' :: rest)[i]? with
      | none =>
        have past : (w :: w' :: rest).length ≤ i := List.getElem?_eq_none_iff.1 at_
        rw [List.getElem?_eq_none_iff.2 (by rw [len]; exact past), List.getElem?_map, at_]
        rfl
      | some u =>
        obtain ⟨ps', content', _, part⟩ := slot_part (each i u at_)
        have same : ps' = ps := by
          have eq := content'.symm.trans content
          simpa using eq
        rw [← same, part, List.getElem?_map, at_]
        rfl
    rw [content]
    show _ = some (Held.owned (.agg false 0 (Parts.ofList ((w :: w' :: rest).map some))))
    rw [← parts, parts_back]

/-! ## Taking the slots -/

section Taking

variable {P : Type} {r : StrandReach} {t' : Store} {events : List RowEvent} {c : Control P}

/-- A row that took a value out of a whole binding found it there, and changed
no other root. -/
theorem takes_one (plain : r.redirect = []) {p : Place} (whole : p.path = []) {copy : Option Bool} {k : Held → Row P}
    {t : Store} {acc : List RowEvent} (ran : execRow r (takeOne p copy k) t acc = .ok t' events c) :
    ∃ h t1 a, execRow r (k h) t1 (acc ++ [.access a none]) = .ok t' events c ∧ a.place = p ∧ t.get? p = some h ∧
      (∀ q : Place, q.root ≠ p.root → t1.get? q = t.get? q) ∧
      ∀ q : Place, q.path = [] → ∀ h', t1.get? q = some h' → t.get? q = some h' := by
  have here : p.redirectBy r.redirect = p := by
    rw [plain]
    rfl
  cases copy with
  | none => simp [takeOne, execRow] at ran
  | some copies =>
    cases copies with
    | true =>
      simp only [takeOne, execRow, here] at ran
      split at ran
      · rename_i h _ found
        exact ⟨h, t, _, ran, rfl, found, fun _ _ => rfl, fun _ _ _ got => got⟩
      · cases ran
    | false =>
      simp only [takeOne, execRow, here, Bool.false_eq_true, ↓reduceIte] at ran
      split at ran
      · rename_i h t1 _ found put
        have put : t1 = t.setRoot p.root none := by
          rw [put_eq, whole] at put
          exact (Option.some.inj put).symm
        refine ⟨h, t1, _, ran, rfl, found, fun q ne => ?_, fun q wholeq h' got => ?_⟩
        · rw [put]
          exact RowLastBinding.get?_setRoot_other t p.root none ne
        · by_cases same : q.root = p.root
          · obtain ⟨root, path⟩ := q
            dsimp only at same wholeq
            subst same wholeq
            rw [put, Store.get?_root, Store.root?_setRoot_self] at got
            cases got
          · rw [put, RowLastBinding.get?_setRoot_other t p.root none same] at got
            exact got
      · cases ran

/-- A row that took the values out of whole bindings found each there, and
changed no other root. -/
theorem takes_held (plain : r.redirect = []) : ∀ (ps : List (Place × Option Bool)) {k : List Held → Row P}
    {t : Store} {acc : List RowEvent}, (∀ p ∈ ps, p.1.path = []) →
    execRow r (takeHeld ps k) t acc = .ok t' events c →
    ∃ hs t1 more, execRow r (k hs) t1 (acc ++ more) = .ok t' events c ∧ hs.length = ps.length ∧
      (∀ (i : Nat) (p : Place × Option Bool) (h : Held), ps[i]? = some p → hs[i]? = some h → t.get? p.1 = some h) ∧
      (∀ q : Place, (∀ p ∈ ps, q.root ≠ p.1.root) → t1.get? q = t.get? q) ∧
      ∀ ev ∈ more, ∃ a : Access, ev = .access a none ∧ ∃ p ∈ ps, a.place = p.1
  | [], _, t, acc, _, ran =>
    ⟨[], t, [], by rw [List.append_nil]; exact ran, rfl, fun _ _ _ at_ => by simp at at_, fun _ _ => rfl,
      fun _ mem => by cases mem⟩
  | p :: rest, k, t, acc, whole, ran => by
    obtain ⟨h, t1, a, ran, place, found, others, back⟩ := takes_one plain (whole p List.mem_cons_self) ran
    obtain ⟨hs, t2, more, ran, len, got, away, accesses⟩ :=
      takes_held plain rest (fun q mem => whole q (List.mem_cons_of_mem _ mem)) ran
    refine ⟨h :: hs, t2, .access a none :: more, ?_, by rw [List.length_cons, List.length_cons, len],
      fun i q x atq atx => ?_, fun q off => ?_, fun ev mem => ?_⟩
    · rw [List.append_assoc] at ran
      exact ran
    · cases i with
      | zero =>
        cases atq
        cases atx
        exact found
      | succ i =>
        have atq : rest[i]? = some q := by simpa using atq
        have atx : hs[i]? = some x := by simpa using atx
        exact back q.1 (whole q (List.mem_cons_of_mem _ (List.mem_of_getElem? atq))) x (got i q x atq atx)
    · exact (away q fun p' mem => off p' (List.mem_cons_of_mem _ mem)).trans (others q (off p List.mem_cons_self))
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨a, rfl, p, List.mem_cons_self, place⟩
      · obtain ⟨a', eq, p', mem', at_⟩ := accesses ev mem
        exact ⟨a', eq, p', List.mem_cons_of_mem _ mem', at_⟩

end Taking

/-- Accesses at roots no reference selects a place of change the validity of no
reference. -/
theorem valid_unread {P : Type} {m : Machine P} {s : StrandId} {r : Root} {acc : List RowEvent} :
    ∀ more : List RowEvent,
      (∀ ev ∈ more, ∃ a v, ev = .access a v ∧
        Unreferred (m.emit s (acc.map RowEvent.toEvKind)).trace a.place.root) →
      refValid (m.emit s ((acc ++ more).map RowEvent.toEvKind)).trace r =
        refValid (m.emit s (acc.map RowEvent.toEvKind)).trace r
  | [], _ => by rw [List.append_nil]
  | ev :: more, each => by
    obtain ⟨a, v, rfl, un⟩ := each ev List.mem_cons_self
    refine (valid_between rfl un fun ev' mem => ?_).trans
      (valid_unread more fun ev' mem => each ev' (List.mem_cons_of_mem _ mem))
    obtain ⟨a', v', eq, _⟩ := each ev' (List.mem_cons_of_mem _ mem)
    exact ⟨a', v', eq⟩

theorem emit_none {P : Type} (m : Machine P) (s : StrandId) :
    (m.emit s (([] : List RowEvent).map RowEvent.toEvKind)).trace = m.trace := by
  unfold Machine.emit
  split
  · simp
  · rfl

/-! ## The row and its edge -/

theorem early4 : (leavePhase 0 ≤ 4) = False := eq_false (by decide)

/-- The slot of one of the values a return gives back. -/
abbrev returnedSlot (act : ActId) (pos : SPos) (i : Nat) : Place := Place.binding act (hiddenName s!"ret{i}" pos)

/-- What a list is paired with that is made of it. -/
theorem zip_own {α β γ : Type} (h : α → β) (g : β × α → γ) :
    ∀ l : List α, ((l.map h).zip l).map g = l.map fun i => g (h i, i)
  | [] => rfl
  | a :: l => congrArg (g (h a, a) :: ·) (zip_own h g l)

theorem back_row {Q : Type} {mk : SourcePt → List Passed → Q} {prm : RowParams} {source : Source} {info : PosLookup}
    {pt : SourcePt} {act : ActId} {fn : SourceFn} {pi : PosInfo} (four : pt.phase = 4) :
    stmtRow mk prm source info pt act fn pi =
      takeHeld ((((List.range fn.results.length).map (returnedSlot act pt.pos)).zip
          (List.range fn.results.length)).map fun (p, i) => (p, prm.copyResult fn i)) fun hs =>
        match ownedAll hs with
        | some vs => .finish (.ret vs)
        | none => .outside whyReturnRef := by
  first
    | (simp only [stmtRow, four, early4, ↓reduceIte]; done)
    | (simp only [stmtRow, four, early4, ↓reduceIte]; rfl)

theorem back_edges {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {source : Source} {fn : SourceFn}
    {pt : SourcePt} {s : Tree} {rd : ActReads σ} {fuel : Nat} (four : pt.phase = 4) {e : SymEdge σ}
    (mem : e ∈ stmtEdges prm sp source fn pt s rd fuel) :
    ∃ x, e.exit = some x ∧ e.call = none ∧ e.acts = [] := by
  simp only [stmtEdges, four, early4, ↓reduceIte] at mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact ⟨x, rfl, rfl, rfl⟩

/-- At a point where a return holds its values, each slot is one of the hidden
slots, with the name an end there gives the value. -/
theorem slot_listed {σ : StateSetting} {prm : RowParams} {source : Source} {c : SrcCode σ} {row : Row SourcePt}
    {pt : SourcePt} {act : ActId} {fn : SourceFn} (fn_ : source.fn? pt.fn = some fn)
    (holds : [4, 9, 12, 13, 14].contains pt.phase = true) {y : ExitPoint σ} (there : y ∈ c.exits)
    (name : y.point.fn = pt.fn) (pos : y.point.pos = pt.pos) {i : Nat} (lt : i < fn.results.length) :
    (hiddenName s!"ret{i}" pt.pos, y.value, if fn.results.length = 1 then none else some (i, fn.results.length)) ∈
      hiddenSlots prm source c row pt act := by
  unfold hiddenSlots
  dsimp only
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [ite_eq_left holds, fn_]
  refine List.mem_flatMap.2 ⟨y, List.mem_filter.2 ⟨there, ?_⟩, List.mem_map.2 ⟨i, List.mem_range.2 lt, rfl⟩⟩
  rw [name, pos]
  simp

/-- The first read or consumption of a call's result identifies its whole
value by the name assigned on the first row. -/
theorem result_slot_listed {σ : StateSetting} {prm : RowParams} {source : Source} {c : SrcCode σ}
    {row : Row SourcePt} {pt : SourcePt} {act : ActId} {copy : Bool} {k : Held → Row SourcePt}
    (take : row = takeOne (Place.binding act (hiddenName "result" pt.pos)) (some copy) k) :
    (hiddenName "result" pt.pos, s!"{pt.pos}.0 result", none) ∈ hiddenSlots prm source c row pt act := by
  unfold hiddenSlots
  dsimp only
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  cases copy <;> simp [take, takeOne]

section Back

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- Every occupied slot has the content its symbolic name records, under every
valuation of the run. A slot can hold the whole value or one part of it. -/
theorem Here.slot_content (h : Here R src m prior s f strand fn s0 st0 inputs)
    {slot x : String} {part : Option (Nat × Nat)}
    (mem : (slot, x, part) ∈ hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value)
    (v : SValuation) (hold : inputs v) (covers : CoversUnder (R.setting src) st0 (R.reading src m prior s f) v) :
    slotContent (evalAll (R.setting src) v st0) (st0.canon x) part = some value := by
  have agree := h.slots st0 h.state v hold covers
  unfold slotsAgree at agree
  have one := List.all_eq_true.1 agree _ mem
  dsimp only at one
  rw [got] at one
  exact (sameHeld_eq one).symm

/-- For a whole value, the type of the recorded content suffices to type
the slot. One valuation admitted at this point witnesses the comparison. -/
theorem Here.slot_typed (h : Here R src m prior s f strand fn s0 st0 inputs)
    {slot x : String}
    (mem : (slot, x, none) ∈ hiddenSlots (R.params src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct)
    (typed : ∀ v, inputs v → CoversUnder (R.setting src) st0 (R.reading src m prior s f) v → ValueTyped st0 v x)
    {ty : (R.setting src).Ty} (type : st0.tyOf (st0.canon x) = some ty)
    {value : Held} (got : (R.reading src m prior s f).store.get? (Place.binding f.readAct slot) = some value) :
    typedHeld (R.setting src) value ty = true := by
  obtain ⟨v, hold, covers⟩ := h.admits
  exact typed v hold covers value ty (h.slot_content mem got v hold covers) type

/-- **The row that gives back the values a return kept ends the activation as
the symbolic code does.**

- `results`: the function has a result, as every declaration has [GRAM-2].
- `unread`: no reference in the trace selects a place of a slot.
- `outer`: no reference a parameter was given does. -/
theorem gives_back (h : Here R src m prior s f strand fn s0 st0 inputs) (laws : StateLaws (R.setting src))
    (accepts : R.Accepts src) (reads : R.Reads src) (history : ReadsTrace (R.setting src) (R.history src))
    {pi : PosInfo}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (some_ : symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point ≠ [])
    (four : f.point.phase = 4) (results : fn.results ≠ [])
    (unread : ∀ i, Unreferred m.trace (returnedSlot f.act f.point.pos i).root)
    (outer : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), ∀ p held, (R.reading src m prior s f).place x = some p →
        (R.reading src m prior s f).entry.get? p = some held → (∀ w, held ≠ .owned w) →
          ∀ q ∈ heldPlaces held, ∀ i, q.root ≠ (returnedSlot f.act f.point.pos i).root)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs)) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  -- The row.
  have row : execRow strand.reach (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo f.point f.act fn pi)
      m.store [] = .ok store events (.ret rs) := by
    rcases h.row with row | row
    · rw [row, read.row] at ran
      exact ran
    · rw [row] at ran
      cases ran
  rw [back_row four, zip_own] at row
  obtain ⟨hs, t1, more, gave, len, got, away, accesses⟩ := takes_held h.reach_plain _ (fun p mem => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    rfl) row
  cases values : ownedAll hs with
  | none => simp [values, execRow] at gave
  | some l =>
    simp only [values, execRow, RowResult.ok.injEq, Control.ret.injEq, List.nil_append] at gave
    obtain ⟨rfl, rfl, rfl⟩ := gave
    have all_ : hs = l.map Held.owned := ownedAll_eq values
    have count : l.length = fn.results.length := by
      rw [all_, List.length_map, List.length_map, List.length_range] at len
      exact len
    have within : ∀ i w, l[i]? = some w → i < fn.results.length := fun i w at_ => by
      rw [← count]
      exact (List.getElem?_eq_some_iff.1 at_).1
    have held : ∀ i w, l[i]? = some w → m.store.get? (returnedSlot f.act f.point.pos i) = some (.owned w) := by
      intro i w at_
      refine got i (returnedSlot f.act f.point.pos i, (R.params src).copyResult fn i) (.owned w) ?_ ?_
      · rw [List.getElem?_map, List.getElem?_range (within i w at_)]
        rfl
      · rw [all_, List.getElem?_map, at_]
        rfl
    -- The end its edge gives the code.
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨x, exit, call, acts⟩ := back_edges four (by rw [← read.edges]; exact mem)
    obtain ⟨y, there, at_, _, into⟩ := exit_end h accepts reads mem exit call
    rw [acts] at into
    have name : y.point.fn = f.point.fn := congrArg SPt.fn at_
    have pos : y.point.pos = f.point.pos := congrArg SPt.pos at_
    refine ends_at h laws accepts reads there at_ into (.nil _ _ _) rfl
      (fun start sig begins same x param => ⟨fun _ mem => (by cases mem), fun p held' place value refers =>
        ⟨fun q mem => ?_, ?_⟩⟩) fun v hold covers => ?_
    · rw [Machine.afterRow_store]
      refine (away q fun p' mem' => ?_).symm
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem'
      exact outer start sig begins same x param p held' place value refers q mem i
    · refine (history m.trace _).1.trans (Eq.trans ?_ (history _ _).1.symm)
      rw [afterRow_events]
      have same := valid_unread (m := m) (s := s) (r := .binding f.act (entryName x)) (acc := []) more fun ev mem => by
        obtain ⟨a, eq, p', mem', place⟩ := accesses ev mem
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem'
        refine ⟨a, none, eq, ?_⟩
        rw [place]
        exact unreferred_emit (unread i) fun _ _ _ none_ => by cases none_
      rw [emit_none, List.nil_append] at same
      exact same.symm
    · refine packed_of (x := st0.canon y.value) (fun none_ => results ?_) fun i w at_ => ?_
      · rw [none_] at count
        exact List.eq_nil_of_length_eq_zero count.symm
      · have stored : (R.reading src m prior s f).store.get?
            (Place.binding f.readAct (hiddenName s!"ret{i}" f.point.pos)) = some (.owned w) := by
          rw [h.own]
          exact held i w at_
        rw [count]
        exact h.slot_content (slot_listed h.fn_ (by rw [four]; rfl) there name pos (within i w at_))
          stored v hold covers

end Back

end FormsProof

end Kernel
