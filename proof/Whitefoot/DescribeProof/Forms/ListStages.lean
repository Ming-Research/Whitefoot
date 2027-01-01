module

public import Whitefoot.DescribeProof.FirstReads
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Forms.RootsApart
public import Whitefoot.DescribeProof.Forms.Start

/-!
# Hidden results between rows of a return list (part L8, #2122)

A stage starts with the earlier expressions' names and slots paired by
ordinal. Holding parts leaves this prefix alone. Finishing an expression
adds one pair, including when the machine's control wrote a handle.
The return at phase 17 reads all the pairs.
-/

@[expose] public section


namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn} {pt : SourcePt}
  {s0 : Tree} {es : List Tree} {i : Nat} {second : Bool} {act : ActId}

/-- How many entries the point can read. The two rows of a part move
start with the same number of finished expressions. -/
def count (n ph : Nat) : Nat := if ph = 17 then n else (ph - 20) / 2

theorem stage (at_ : listStage? prm src pt.fn s0.stmt pt.phase = some (es, i, second)) :
    s0.stmt.prod = "return_stmt" ∧ s0.stmt.kids.filter (·.prod == "expr") = es ∧
    count es.length pt.phase = i ∧
    (pt.phase = 0 ∧ i = 0 ∧ second = false ∨ pt.phase = 20 + 2 * i + (if second then 1 else 0)) := by
  unfold listStage? at at_
  split at at_
  · next ret =>
    refine ⟨beq_iff_eq.1 ret, ?_⟩
    dsimp only at at_
    split at at_
    · split at at_
      · next zero =>
        cases at_
        exact ⟨rfl, by rw [zero]; rfl, .inl ⟨zero, rfl, rfl⟩⟩
      · split at at_
        · next late =>
          cases at_
          refine ⟨rfl, by rw [count, ite_eq_right (by omega)], .inr ?_⟩
          simp only [beq_iff_eq]
          split <;> omega
        · cases at_
    · cases at_
  · cases at_

theorem held_count (n i : Nat) : count n (20 + 2 * i + 1) = i := by
  unfold count
  split <;> omega

theorem finished_count {n : Nat} (lt : i < n) : count n (afterListed n i) = i + 1 := by
  unfold afterListed count
  split <;> split <;> omega

theorem listed_length (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (pos : SPos) (scope : List (String × String)) (es : List Tree) :
    (listedValues prm sp src caller pos scope es).length = es.length := by
  simp [listedValues]

/-- An expression that uses held operands gets the name of its second row.
For the first expression without a move the point has phase 0. -/
theorem listed_name (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (caller : String) (pos : SPos) (scope : List (String × String))
    {e : Tree} (at_ : es[i]? = some e) :
    (listedValues prm sp src caller pos scope es)[i]? =
      some (let phase := if (partMove? scope (.node "return_stmt" [e])).isSome then 20 + 2 * i + 1
        else if i = 0 then 0 else 20 + 2 * i;
        s!"{pos}.{phase} {if (declaredCall? prm sp src caller e).isSome then "result" else if (objectOf prm src e).isSome then "object" else "value"}") := by
  simp [listedValues, List.getElem?_zipIdx, at_]

/-- The part of the slot comparison about the first `n` expressions.
An unoccupied slot imposes no condition, as in `slotsAgree`. -/
def Recorded (st : State σ) (v : SValuation) (store : Store) (act : ActId) (names : List String) (n : Nat) : Prop :=
  ∀ j, j < n → ∀ x, names[j]? = some x → ∀ h, store.get? (listSlot act j) = some h →
    contentIn (evalAll σ v st) (st.canon x) = some h

variable {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {names : List String} {n : Nat}

/-- Extract the old slots from the hypothesis at the current point. The
row may also have other slots. -/
theorem of_slots {c : SrcCode σ} {row : Row SourcePt}
    (found : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (ret : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (slots : slotsAgree σ st v a act (hiddenSlots prm sp src c row pt act) = true) :
    Recorded st v a.store act (listedValues prm sp src fn.name pt.pos (scopeAt fn pt.pos) es) (count es.length pt.phase) := by
  intro j lt x at_ h got
  have mem : (s!"#list{j}", x, none) ∈ hiddenSlots prm sp src c row pt act := by
    unfold hiddenSlots
    dsimp only
    refine List.mem_append_right _ ?_
    rw [found, Option.bind_some, stands]
    simp only [Option.map_some, ret, beq_self_eq_true, ↓reduceIte, exprs, listed_length]
    refine List.mem_map.2 ⟨(x, j), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
    change ((listedValues prm sp src fn.name pt.pos (scopeAt fn pt.pos) es).take (count es.length pt.phase))[j]? = some x
    rw [List.getElem?_take_of_lt lt]
    exact at_
  unfold slotsAgree at slots
  have one := List.all_eq_true.1 slots _ mem
  dsimp only at one
  unfold listSlot at got
  rw [got] at one
  exact (sameHeld_eq one).symm

/-- At the next list point, there are no slots of a passed-on return or a
resumed single result. Thus the prefix gives the entire comparison. -/
theorem to_slots {c : SrcCode σ} {row : Row SourcePt}
    (found : src.fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some s0)
    (ret : s0.stmt.prod = "return_stmt") (exprs : s0.stmt.kids.filter (·.prod == "expr") = es)
    (late : 17 ≤ pt.phase)
    (begins : FirstReads.Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) row)
    (values : Recorded st v a.store act (listedValues prm sp src fn.name pt.pos (scopeAt fn pt.pos) es)
      (count es.length pt.phase)) :
    slotsAgree σ st v a act (hiddenSlots prm sp src c row pt act) = true := by
  have no : [4, 9, 12, 13, 14].contains pt.phase = false := by
    simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_false_iff_not]
    omega
  unfold hiddenSlots
  dsimp only
  rw [no, found, Option.bind_some, stands]
  simp only [Option.map_some, ret, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, exprs, listed_length,
    List.append_nil]
  unfold slotsAgree
  refine List.all_eq_true.2 fun z mem => ?_
  rcases List.mem_append.1 mem with result | mem
  · exfalso
    apply List.ne_nil_of_mem result
    cases row <;> first | rfl | exact ite_eq_right fun e => begins (congrArg Place.root e)
  obtain ⟨⟨x, j⟩, there, rfl⟩ := List.mem_map.1 mem
  have at_ : ((listedValues prm sp src fn.name pt.pos (scopeAt fn pt.pos) es).take (count es.length pt.phase))[j]? =
      some x := List.mem_zipIdx_iff_getElem?.1 there
  rw [List.getElem?_take] at at_
  split at at_
  · next lt =>
    dsimp only [slotContent]
    cases got : a.store.get? (Place.binding act s!"#list{j}") with
    | none => rfl
    | some h =>
      rw [values j lt x at_ h got]
      exact held_itself _
  · cases at_

/-- All values already returned survive later acts, even with different
stores in the row and the arrival. Only earlier list slots must agree. -/
theorem keep (laws : StateLaws σ) {prior out : SValuation → Prop} {acts : List (Act σ)}
    (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (named : ∀ op ∈ acts, naming op = true)
    (old : ∀ u, prior u → CoversUnder σ st a u → Recorded st u a.store act names n)
    {store : Store} (same : ∀ j, j < n → store.get? (listSlot act j) = a.store.get? (listSlot act j))
    (holds : out v) (covers : CoversUnder σ (st.applyAll acts) b v) :
    Recorded (st.applyAll acts) v store act names n := by
  intro j lt x at_ h got
  rw [same j lt] at got
  exact value_kept laws taken wf formed named (fun u hu cu => old u hu cu j lt x at_ h got) v holds covers

/-- The ordinary write or the control has filled exactly the current slot. -/
theorem Recorded.finish {store : Store} (earlier : Recorded st v store act names i)
    {x : String} (name : names[i]? = some x) {h : Held} (put : store.get? (listSlot act i) = some h)
    (value : contentIn (evalAll σ v st) (st.canon x) = some h) :
    Recorded st v store act names (i + 1) := by
  intro j lt y at_ w got
  by_cases eq : j = i
  · subst j
    rw [name] at at_
    rw [put] at got
    cases at_
    cases got
    exact value
  · exact earlier j (by omega) y at_ w got

/-- The slot premise used here is precisely the one at the beginning of
this row, including the earlier expressions of a returning list. -/
theorem before {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {st0 : State (R.setting program)}
    {inputs : SValuation → Prop} (here : Here R program m prior s f strand fn s0 st0 inputs)
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (u : SValuation) (holds : inputs u) (covers : CoversUnder (R.setting program) st0 (R.reading program m prior s f) u) :
    Recorded st0 u (R.reading program m prior s f).store f.readAct
      (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es) i := by
  obtain ⟨ret, exprs, size, _⟩ := stage (pt := f.point) (s0 := s0) at_
  rw [← size]
  exact of_slots here.fn_ here.stands ret exprs (here.slots st0 here.state u holds covers)

open FirstReads RootTypes

theorem slot_ne_result (act : ActId) (pos : SPos) (j : Nat) :
    (listSlot act j).root ≠ .binding act (hiddenName "result" pos) := by
  intro eq
  have same : "#list" ++ toString j = hiddenName "result" pos := (Root.binding.inj eq).2
  have chars := congrArg String.toList same
  rw [String.toList_append, hiddenName, binder_chars, show "#list".toList = ['#', 'l', 'i', 's', 't'] by decide,
    show ("#" ++ "result").toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] by decide] at chars
  exact absurd (congrArg (fun l => l[1]?) chars) (by simp)

/-- A stage can use a held operand in addition to the source's names.
At phase 17 it takes the whole list, even if the statement moves parts. -/
theorem next_begins {R : Reader} {program : SourceProgram} {ph : Nat}
    (reads : R.Reads program) (hf : fn ∈ (R.source program).fns)
    (found : (R.source program).fn? pt.fn = some fn) (named : pt.fn = fn.name)
    (plain : pt.caller = none) (stands : stmtAt fn.body pt.pos = some s0)
    (earlier : listStage? (R.params program) (R.source program) pt.fn s0.stmt ph = some (es, i, second))
    (late : pt.phase = 17 ∨ 20 ≤ pt.phase) (act : ActId) :
    Begins (fun r => r ≠ .binding act (hiddenName "result" pt.pos)) (Code.rowAt (R.code program) pt act) := by
  refine row_begins reads plain (by omega) (by unfold runLeavePhase; omega) (by unfold loopLaunchPhase; omega) ?_
  obtain ⟨pi, hi, stmt, scope⟩ : ∃ pi, posInfo fn pt.pos = some pi ∧ pi.stmt = s0.stmt ∧
      pi.scope = scopeAt fn pt.pos := by
    simp only [posInfo, stands, Option.map_some]
    exact ⟨_, rfl, rfl, rfl⟩
  simp only [sourceRowOf, sourceRowWith, plain, found, hi]
  rcases late with last | late
  · have none_ : listStage? (R.params program) (R.source program) pt.fn pi.stmt pt.phase = none := by
      simp [listStage?, last]
    have ret := (stage_return earlier).1
    have kind : pi.stmt.prod = "return_stmt" := by rw [stmt, ret]
    rw [none_]
    cases moved : partMove? pi.scope pi.stmt with
    | none => exact begins_listReturn kind last (slot_ne_result act pt.pos)
    | some m =>
      have ret' : m.stmt.prod = "return_stmt" := (Formed.partMove_prod moved).trans kind
      simp only [last, afterPartMove, show ¬ (17 : Nat) = 0 by decide, show ¬ (17 : Nat) = 11 by decide, ↓reduceIte]
      exact begins_listReturn ret' rfl (slot_ne_result act pt.pos)
  · have now := (stage_next earlier).2 pt.phase late
    dsimp only at now
    rw [stmt, now]
    have clean := SourceNames.scopeAt (reads_unhashed reads hf) pt.pos
    refine begins_list ?_ ?_
    · refine ⟨?_, fun _ h => nomatch h⟩
      intro x r get eq
      cases eq
      rw [scope] at get
      exact hidden_hashed "result" pt.pos (clean.lookup get)
    · intro _ e item m moved
      refine ⟨?_, fun _ h => nomatch h⟩
      intro x r get eq
      cases eq
      rw [scope] at get moved
      obtain ⟨b, mem, same⟩ := SourceNames.lookup_mem get
      rcases List.mem_append.1 mem with held | source
      · rw [named] at now
        have hm : m ∈ heldMoves (R.params program) (R.source program) fn pt.pos pt.phase := by
          rw [stage_held stands now]
          exact Option.mem_toList.2 (Option.bind_eq_some_iff.2 ⟨e, item, moved⟩)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 held
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hz
        have slot : Slot (binderName z.1 pt.pos) := ⟨j, pt.pos, by rw [held_numbered reads hf hm j z hj]⟩
        exact (root_apart reads hf (.inl slot)).2 pt.pos same
      · exact hidden_hashed "result" pt.pos (same ▸ clean b source)

/-- The successor of a hold, an ordinary value or an object event has
exactly the comparison required by the end of the edge. -/
theorem after {R : Reader} {program : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {st0 next : State (R.setting program)}
    {inputs : SValuation → Prop} {ph : Nat} {b : ArrivalAt (R.setting program)}
    (here : Here R program m prior s f strand fn s0 st0 inputs) (reads : R.Reads program)
    (at_ : listStage? (R.params program) (R.source program) f.point.fn s0.stmt f.point.phase = some (es, i, second))
    (late : ph = 17 ∨ 20 ≤ ph)
    (values : Recorded next v b.store f.readAct
      (listedValues (R.params program) (R.stateParams program) (R.source program) fn.name f.point.pos (scopeAt fn f.point.pos) es)
      (count es.length ph)) :
    slotsAgree (R.setting program) next v b f.readAct
      (hiddenSlots (R.params program) (R.stateParams program) (R.source program) (R.symbolic program)
        (Code.rowAt (R.code program) { f.point with phase := ph } f.act) { f.point with phase := ph } f.readAct) = true := by
  obtain ⟨ret, exprs, _⟩ := stage (pt := f.point) (s0 := s0) at_
  refine to_slots here.fn_ here.stands ret exprs (by change 17 ≤ ph; omega) ?_ values
  rw [here.own]
  exact next_begins (pt := { f.point with phase := ph }) reads here.mem here.fn_ here.named here.caller here.stands at_ late f.act

end Kernel.FormsProof.ListStage
