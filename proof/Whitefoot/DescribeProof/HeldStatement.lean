module

public import Whitefoot.DescribeProof.BodyEdges
public import Whitefoot.DescribeProof.Forms.Hidden
public import Whitefoot.DescribeProof.HeldCalls
public import Whitefoot.DescribeProof.ResumedSlots
public import Whitefoot.DescribeProof.TupleArity
public import Whitefoot.DescribeProof.RootTypes.Wants

/-! # Held operands consumed by ordinary and host calls -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof
open _root_.Kernel.DescribeProof.Formed (liveEdges)

/-! ## The names a statement keeps its results under -/

/-- A slot a statement keeps a result in until its next row takes it. -/
def ResultName (x : String) : Prop := ∃ w pos, x = hiddenName w pos ∧ "#result".toList <+: ("#" ++ w).toList

theorem ResultName.reserved {x : String} (h : ResultName x) : ¬ OpenName x := by
  obtain ⟨w, pos, rfl, first⟩ := h
  exact hidden_reserved (w := "#result") (by decide +kernel) first pos

open RootTypes in
/-- No root of a state has such a name. -/
theorem ResultName.unnamed {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {f : SourceFn} (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    {r x : String} (h : ResultName x) (known : Slot r ∨ Kinds f r) : r ≠ x := by
  obtain ⟨w, pos, rfl, more, first⟩ := h
  have chars : ("#" ++ w).toList = '#' :: 'r' :: (['e', 's', 'u', 'l', 't'] ++ more) := by
    rw [← first, show "#result".toList = ['#', 'r', 'e', 's', 'u', 'l', 't'] by decide +kernel]
    rfl
  have word : ∀ {y : String} {q : SPos}, y ≠ "#" ++ w → binderName y q ≠ hiddenName w pos :=
    fun ne e => ne (binder_name e)
  have off : ∀ y : String, y.toList[1]? ≠ some 'r' → y ≠ "#" ++ w := fun y ne e => ne (by
    rw [e, chars]
    rfl)
  rcases known with ⟨n, q, _, held, rfl⟩ | bind | ⟨y, _, rfl⟩ | ⟨v, hv, q, rfl⟩
  · exact word (off _ (held.apart (by decide) (by decide)))
  · rcases binding_root reads hf bind with param | ⟨y, q, rfl, kind⟩
    · exact param_binder reads hf param _ _
    · refine word ?_
      rcases kind with free | capture
      · intro e
        refine free.1 ?_
        rw [e, chars]
        rfl
      · refine off _ ?_
        simp only [captureWords, List.mem_cons, List.not_mem_nil, or_false] at capture
        rcases capture with rfl | rfl <;> decide +kernel
  · exact fun e => binder_no_referent _ _ _ e.symm
  · refine word fun e => ?_
    have head : v.toList[0]? = some '#' := by
      rw [e, chars]
      rfl
    simp only [machineWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> exact absurd head (by decide +kernel)

/-- Each slot in which a call leaves its results for a later row has one. -/
theorem held_names {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {s : Tree} {l : CallLanding.Landing}
    (landed : CallLanding.Landed prm src f pos s l) {slots : List String} {next : Option Arrival}
    (is : l = .held slots next) : ∀ x ∈ slots, ResultName x := by
  intro x mem
  have one : ∀ y ∈ [hiddenName "result" pos], ResultName y := fun y hy => by
    rw [List.mem_singleton.1 hy]
    exact ⟨"result", pos, rfl, by decide +kernel⟩
  cases landed with
  | tuple | bound | updated | given => cases is
  | packed | value | passed | tested | returned | assigned | discarded =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    exact one x mem
  | released =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 mem
    refine ⟨s!"result{i}", pos, rfl, ?_⟩
    rw [String.toList_append]
    show _ <+: "#".toList ++ ("result" ++ toString i).toList
    rw [String.toList_append, ← List.append_assoc,
      show "#".toList ++ "result".toList = "#result".toList by decide +kernel]
    exact List.prefix_append _ _
  | alone =>
    have eq := (CallLanding.Landing.held.inj is).1
    rw [← eq] at mem
    cases mem

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt} {strand : Strand SourcePt}
  {fn : SourceFn} {t : Tree} {st : State (R.setting src)} {inputs args : SValuation → Prop}

theorem statement_straight (here : Here R src made earlier s g strand fn t st inputs) : strand.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact here.plain

/-- The roots the acts after a statement's call end are bindings that held a
moved operand or an offset. The row that made the call consumed each operand, and
no reference is formed of an offset's. -/
theorem part_unselected (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (here : Here R src made earlier s g strand fn t st inputs) {stmt : Tree}
    (rowed : CallEdges.Rowed fn g.point t stmt) {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] =
      .ok store events ctl) (calls : ctl.Calls)
    {root : String} (part : CallLanding.HeldPart fn g.point.pos root) :
    ∃ y pos, root = binderName y pos ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.act (binderName y pos)) := by
  obtain ⟨t', move, stands, moved, name, mem⟩ := part
  obtain rfl := Option.some.inj (here.stands.symm.trans stands)
  rcases rowed with ⟨_, none_, _⟩ | ⟨second, _⟩
  · rw [none_] at moved
    cases moved
  have stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = none := by
    cases stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase with
    | none => rfl
    | some x =>
      have := (RootTypes.stage_return stage).2.1
      have : afterPartMove = 11 := rfl
      omega
  have own := here.source_of_non_goto ran fun _ eq => by rw [eq] at calls; cases calls
  have hidden : ∀ x, ¬ OpenName x → Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.act x) :=
    fun _ closed => by
      rw [← after_trace]
      exact (row_unreferred h.static (reached_plain h free reach) ran closed).unselected
  rw [own] at ran
  have off := held_unselected h.reads here.mem here.fn_ here.named here.caller here.stands stage second moved
    (M := made) (s := s) (ExitHistory.recording (h.runsAt free reach).source) (statement_straight here) ran calls hidden _ mem
  obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
  cases eq
  exact ⟨_, _, rfl, off⟩

/-- A single destination excludes tuple destructuring, even on a
second row whose moved operands have already been replaced. -/
theorem single_landing (reads : R.Reads src) (here : Here R src made earlier s g strand fn t st inputs)
    {stmt : Tree} {l : CallLanding.Landing} (rowed : CallEdges.Rowed fn g.point t stmt)
    (landed : CallLanding.Landed (R.params src) (R.source src) fn g.point.pos stmt l)
    {dest : Place} (places : l.Dests g.act g.point.pos stmt [dest])
    {e : SymEdge (R.setting src)} {c : SymCall (R.setting src)}
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (source : e.src = g.point) (called : e.call = some c) :
    (∃ names q, l = .held names q) ∨ (∃ x root q, l = .bound x root q) ∨
      ∃ param place q, l = .updated param place q := by
  cases l with
  | held => exact .inl ⟨_, _, rfl⟩
  | bound => exact .inr (.inl ⟨_, _, _, rfl⟩)
  | updated => exact .inr (.inr ⟨_, _, _, rfl⟩)
  | listed callee next =>
    obtain ⟨_, _, kind, form, call, calls⟩ := landed.list rfl
    obtain ⟨ds, length⟩ := places
    have edge := (Formed.edge_from (R := R) (src := src) (.inl live)).1
    rw [source] at edge
    have many := (CallLanding.tuple_call reads here.mem here.stands rowed kind form call calls edge called length).1
    have one := congrArg List.length ds
    rw [List.length_map, length] at one
    simp only [List.length_cons, List.length_nil] at one
    omega

end Kernel.DescribeProof
