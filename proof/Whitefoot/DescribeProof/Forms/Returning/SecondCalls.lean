module

public import Whitefoot.DescribeProof.Forms.FirstForms
public import Whitefoot.DescribeProof.Forms.SecondRow
public import Whitefoot.DescribeProof.Forms.Returning.CallReturn
public import Whitefoot.RowActsStatements.SecondRows

/-!
# Calls after a partial move (#2124)

At phase 11 a listed edge witnesses the move. The statement reading for
the argument walk is the rewritten opening, including its original target
when an in-place call succeeds before an assignment stops.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.taking_second (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    (group : R.rowGroup src f.point = .taking) (second : f.point.phase = afterPartMove) :
    listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none ∧
    ∃ move, partMove? (scopeAt fn f.point.pos) s0.stmt = some move ∧
      (openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .plain ∨
       openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt = .taking) := by
  have stage : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    simp [listStage?, second, afterPartMove]
  refine ⟨stage, ?_⟩
  rcases CallEdges.symEdges_later h.stands (h.listed accepts reads).1 (by rw [← h.named]; exact stage) with
    (first | joined) | later | ⟨_, moved⟩
  · rw [second] at first
    cases first
  · have joined := joined.1
    rw [second] at joined
    cases joined
  · simp [laterAt, second, afterPartMove] at later
  obtain ⟨move, moves⟩ := Option.isSome_iff_exists.1 moved
  refine ⟨move, moves, ?_⟩
  obtain ⟨pi, info, stmt, scope, _⟩ := position_info h.stands
  have nonzero : f.point.phase ≠ 0 := by rw [second]; decide
  have chosen := second_choice h.stands h.named second stage moves (h.listed accepts reads).1
  simp only [Reader.rowGroup, pointGroup, h.fn_, Option.bind_some, info, stmt, stage, scope, chosen,
    ite_eq_right nonzero, ite_eq_left second] at group
  rw [h.named] at group
  cases opening : openingGroup (R.params src) (R.stateParams src) (R.source src) fn.name move.stmt <;>
    first | exact .inl rfl | exact .inr rfl | (rw [opening] at group; cases group)

theorem Here.second_call_stops (h : Here R src m prior s f strand fn s0 st0 inputs)
    (H : CallTaken.Known w permits src env start received m prior)
    (targets : InPlaceTargetsReach R src env start m prior)
    (now : R.Described src env start (m :: prior)) (source : R.InSource src f.point)
    (group : R.rowGroup src f.point = .taking) (second : f.point.phase = afterPartMove)
    (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    (why : String) (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .stuck why)
    (owner : stuckOwner why = some .operations) : R.SiteReached src := by
  refine CallTaken.call_stops argumentBorrowsPresent targets H now h.ready source h.at_ passes
    (by rw [second]; decide) h.state h.walked.stands ?_ ran owner
  intro g tree rd fuel written at_
  obtain rfl := Option.some.inj (h.fn_.symm.trans at_.found)
  obtain ⟨_, move, moves, opening⟩ := h.taking_second H.base.accepts H.base.reads group second
  rw [← h.call_tree at_, RootTypes.rowStmt_some moves]
  rcases opening with plain | taking
  · obtain ⟨_, passed, kinds⟩ := plain_opening plain
    refine ⟨?_, passed⟩
    intro ret
    simp [ret] at kinds
  · obtain ⟨_, ret, passed, _⟩ := taking_opening taking
    exact ⟨ret, passed⟩

end Kernel.FormsProof
