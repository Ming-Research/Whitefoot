module

public import Whitefoot.DescribeProof.BodyEdges
public import Whitefoot.DescribeProof.HeldCalls
public import Whitefoot.DescribeProof.ResumedSlots

/-! # Held operands consumed by ordinary and host calls -/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt} {strand : Strand SourcePt}
  {fn : SourceFn} {t : Tree} {st : State (R.setting src)} {inputs args : SValuation → Prop}

theorem statement_straight (here : Here R src made earlier s g strand fn t st inputs) : strand.reach.redirect = [] := by
  unfold Strand.reach
  split <;> exact here.plain

/-- The roots the acts after a statement's call end are bindings that held a
moved operand, and the row that made the call consumed each. -/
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
  rw [own] at ran
  have off := held_unselected h.reads here.mem here.fn_ here.named here.caller here.stands stage second moved
    (M := made) (s := s) (ExitHistory.recording (h.runsAt free reach).source) (statement_straight here) ran calls _ mem
  obtain ⟨z, _, eq⟩ := List.mem_map.1 mem
  cases eq
  exact ⟨_, _, rfl, off⟩

end Kernel.DescribeProof
