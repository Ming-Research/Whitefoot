import Whitefoot.DescribeProof.FirstReads
import Whitefoot.DescribeProof.Forms.Following
import Whitefoot.DescribeProof.Forms.Names
import Whitefoot.DescribeProof.Forms.Start

/-!
# Hidden results between rows of a return list (part L8, #2122)

A stage starts with the earlier expressions' names and slots paired by
ordinal. Holding parts leaves this prefix alone. Finishing an expression
adds one pair, including when the machine's control wrote a handle.
The return at phase 17 reads all the pairs.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof

variable {σ : StateSetting} {prm : RowParams} {src : Source} {fn : SourceFn} {pt : SourcePt}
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
          refine ⟨rfl, by rw [count, if_neg (by omega)], .inr ?_⟩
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

theorem listed_length (prm : RowParams) (src : Source) (pos : SPos) (scope : List (String × String)) (es : List Tree) :
    (listedValues prm src pos scope es).length = es.length := by
  simp [listedValues]

/-- An expression that uses held operands gets the name of its second row.
For the first expression without a move the point has phase 0. -/
theorem listed_name (prm : RowParams) (src : Source) (pos : SPos) (scope : List (String × String))
    {e : Tree} (at_ : es[i]? = some e) :
    (listedValues prm src pos scope es)[i]? =
      some (let phase := if (partMove? scope (.node "return_stmt" [e])).isSome then 20 + 2 * i + 1
        else if i = 0 then 0 else 20 + 2 * i;
        s!"{pos}.{phase} {if (objectOf prm src e).isSome then "object" else "value"}") := by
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
    (slots : slotsAgree σ st v a act (hiddenSlots prm src c row pt act) = true) :
    Recorded st v a.store act (listedValues prm src pt.pos (scopeAt fn pt.pos) es) (count es.length pt.phase) := by
  intro j lt x at_ h got
  have mem : (s!"#list{j}", x, none) ∈ hiddenSlots prm src c row pt act := by
    unfold hiddenSlots
    dsimp only
    refine List.mem_append_right _ ?_
    rw [found, Option.bind_some, stands]
    simp only [Option.map_some, ret, beq_self_eq_true, ↓reduceIte, exprs, listed_length]
    refine List.mem_map.2 ⟨(x, j), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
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
    (values : Recorded st v a.store act (listedValues prm src pt.pos (scopeAt fn pt.pos) es)
      (count es.length pt.phase)) :
    slotsAgree σ st v a act (hiddenSlots prm src c row pt act) = true := by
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
  · cases row <;> first
      | cases result
      | (split at result
         · next eq => exact absurd (congrArg Place.root eq) begins
         · cases result)
  obtain ⟨⟨x, j⟩, there, rfl⟩ := List.mem_map.1 mem
  have at_ := List.mem_zipIdx_iff_getElem?.1 there
  rw [List.getElem?_take] at at_
  split at at_
  · next lt =>
    dsimp only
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
      (listedValues (R.params program) (R.source program) f.point.pos (scopeAt fn f.point.pos) es) i := by
  obtain ⟨ret, exprs, size, _⟩ := stage (pt := f.point) (s0 := s0) at_
  rw [← size]
  exact of_slots here.fn_ here.stands ret exprs (here.slots st0 here.state u holds covers)

end Kernel.FormsProof.ListStage
