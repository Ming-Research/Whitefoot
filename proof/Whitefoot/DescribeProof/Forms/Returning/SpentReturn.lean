module

public import Whitefoot.DescribeProof.Forms.Returning.SecondRow
public import Whitefoot.DescribeProof.Forms.SpentRows

/-!
# A return leaves its held bindings unselected (part L8, #2124)

The second row of a return over held values evaluates its one expression and
then returns the value at once, or writes it to the slot that keeps it until
the activation ends. In the first case nothing after the evaluation is
recorded. In the second the write closes the row (`ClosesOff`). Either way no
valid reference goes into a binding that held an operand
(`Here.spent_return`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes

section Rest

variable {P : Type} {r : StrandReach} {X : Root}

theorem quiet_leaves {next : Row P} (leaves : LeavesRow next) : Quiet r next := by
  rcases leaves with ⟨why, rfl⟩ | ⟨ctl, rfl, _⟩
  · exact quiet_outside why
  · exact quiet_finish ctl

/-- The rest of a return of one value binds nothing, or it is the write of the
slot that keeps the value. -/
theorem returning_closes (straight : r.redirect = []) (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (act : ActId) (s : Tree) :
    (∀ h, Quiet r (returningRow prm src fn pt act s [h])) ∨
      (∀ h, ClosesOff r X (returningRow prm src fn pt act s [h])) ∧
        ∀ v, Quiet r (returningRow prm src fn pt act s [.owned v]) := by
  by_cases one : fn.results.length = 1
  case neg =>
    left
    intro h
    unfold returningRow
    rw [ite_eq_left (by rw [List.length_map, List.length_range]; exact bne_iff_ne.2 (Ne.symm one))]
    exact quiet_outside _
  have slots : (List.range fn.results.length).map (returnedSlot act pt.pos) = [returnedSlot act pt.pos 0] := by
    rw [one]
    rfl
  have write : ∀ next : Row SourcePt, LeavesRow next →
      (∀ h, returningRow prm src fn pt act s [h] = .write (returnedSlot act pt.pos 0) h next) →
      (∀ h, Quiet r (returningRow prm src fn pt act s [h])) ∨
        (∀ h, ClosesOff r X (returningRow prm src fn pt act s [h])) ∧
          ∀ v, Quiet r (returningRow prm src fn pt act s [.owned v]) := by
    intro next leaves row
    refine .inr ⟨fun h => ?_, fun v => ?_⟩
    · rw [row h]
      exact closes_write straight leaves
    · rw [row]
      exact quiet_owned_write _ _ (quiet_leaves leaves)
  by_cases atomic : (atomicAround fn.body pt.pos).isSome = true
  · refine write ((if pt.phase == 1 then
        edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (takenNames prm src pt.fn s pt.pos)
      else edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase []) (some ((pt.pos, 12), []))) ?_ fun h => ?_
    · by_cases once : (pt.phase == 1) = true
      · rw [ite_eq_left once]
        exact leaves_edge
      · rw [ite_eq_right once]
        exact leaves_edge
    · unfold returningRow
      rw [slots, ite_eq_right (by simp), ite_eq_left atomic]
      rfl
  by_cases starts : startsWhole fn.body = true
  · refine write (.finish (.goto { pt with phase := 14 })) (.inr ⟨_, rfl, fun _ => rfl, rfl⟩) fun h => ?_
    unfold returningRow
    rw [slots, ite_eq_right (by simp), ite_eq_right atomic, ite_eq_left starts]
    rfl
  by_cases empty : (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
      (takenAt prm src pt.fn fn.body s pt.pos pt.phase))).isEmpty = true
  · left
    intro h
    unfold returningRow
    rw [slots, ite_eq_right (by simp), ite_eq_right atomic, ite_eq_right starts, ite_eq_left empty]
    split
    · exact quiet_finish _
    · exact quiet_outside _
  · refine write (.finish (.scopeExit (returnScope posInfo fn s pt.pos pt.phase
        (takenAt prm src pt.fn fn.body s pt.pos pt.phase))
      (prm.release pt act (returnScope posInfo fn s pt.pos pt.phase
        (takenAt prm src pt.fn fn.body s pt.pos pt.phase))) { pt with phase := 4 }))
      (.inr ⟨_, rfl, fun _ => rfl, rfl⟩) fun h => ?_
    unfold returningRow
    rw [slots, ite_eq_right (by simp), ite_eq_right atomic, ite_eq_right starts, ite_eq_right empty]
    rfl

end Rest

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop} {move : PartMove}

/-- Of a second row that evaluates its one expression and then binds nothing, or
closes with a write, no valid reference goes into a held binding. -/
theorem Here.spent_value (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) {e : Tree}
    (kids : RowKids (move.written e) s0.stmt) (exprs : rowExprs move.stmt = [e]) {fuel : Nat} {tag : String}
    {found : List (Act (R.setting src)) × String}
    (gives : exprActs (R.params src) (R.stateParams src) (R.source src) (secondReads R src fn f.point move)
      (R.setting src).truth fuel tag e = some found) {k : Held → Row SourcePt}
    (holds : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names fuel e k)
    (rest : ∀ X, (∀ h, Quiet strand.reach (k h)) ∨
      (∀ h, ClosesOff strand.reach X (k h)) ∧ ∀ v, Quiet strand.reach (k (.owned v)))
    {t : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c) :
    ∀ x ∈ heldNames move f.point.pos, Unselected (m.afterRow s t events).trace (.binding f.readAct x) := by
  intro x mem
  have written : DescribeProof.RootTypes.Written (move.written e) :=
    row_written (root_of (stmt_derived premises.reads h.mem h.stands))
      (by rw [kids.rows]; exact List.mem_singleton.2 rfl)
  have first : (rowExprs move.stmt).headD (move.written e) = e := by
    rw [exprs]
    rfl
  obtain ⟨z, there, rfl⟩ := held_name mem
  rw [after_trace]
  have gives' := gives
  rw [← first] at gives'
  obtain ⟨used, noExchange⟩ := second_value moves kids written gives'
  rw [first] at used noExchange
  have named : (secondReads R src fn f.point move).names.lookup z.1 = some (binderName z.1 f.point.pos) :=
    held_lookup _ there
  rcases rest (.binding f.readAct (binderName z.1 f.point.pos)) with quiet | ⟨closes, quiet⟩
  · have spends : Spends strand.reach (.binding f.readAct (binderName z.1 f.point.pos))
        (withExpr (R.params src) (R.source src) f.readAct (secondReads R src fn f.point move).names fuel e k) := by
      refine spends_expression h.reach_plain named (used z there) noExchange (fun v => quiet _) fun ak atom => ?_
      have operands : operandsOf e = [.node "atom" ak] := by simp only [operandsOf, atom]
      obtain ⟨a, inside, uses⟩ := used z there
      rw [operands] at inside
      rw [List.mem_singleton.1 inside] at uses
      exact spends_slot h.reach_plain named uses quiet
    have ran' := ran
    rw [holds] at ran'
    obtain ⟨pre, v, more, rfl, silent⟩ := spends _ _ _ _ _ ran'
    exact unselected_emit (ExitHistory.recording (row_runs (premises.runsAt free reach) h.ready h.at_).1) rfl rfl rfl rfl silent
  · exact spent_expression premises free reach h.ready h.at_ h.reach_plain named (used z there) noExchange quiet
      closes holds ran

/-- **A return of one expression over held values, which is no call, leaves no
valid reference into a held binding.** -/
theorem Here.spent_return (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (expressions : ExpressionsTake R src env start m prior) (writes : WritesTake R src env start m prior)
    (none_ : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none)
    (moves : partMove? (scopeAt fn f.point.pos) s0.stmt = some move) (second : f.point.phase = afterPartMove)
    (kind : s0.stmt.prod = "return_stmt") {e : Tree} (one : move.stmt.kids.filter (·.prod == "expr") = [e])
    (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (object : objectOf (R.params src) (R.source src) e = none) (jumps : PlainJump R src m f strand) :
    HeldSpent R src m s f strand move := by
  intro t events c ran
  have ordinary : f.point.phase ≠ 2 ∧ f.point.phase ≠ runLeavePhase := by
    rw [second]
    decide
  obtain ⟨role, source⟩ := (h.source_or_blocked ordinary jumps).resolve_right fun blocked =>
    ((blocked (fun _ _ _ => False) False).1 _ _ _ ran).elim
  obtain ⟨pi, fuel, stmt, _, rowEq, row, _⟩ := h.second_row role premises expressions writes none_ moves second
  have prod : move.stmt.prod = "return_stmt" := (partMove_prod moves).trans kind
  have ret : pi.stmt.prod = "return_stmt" := by rw [stmt, prod]
  have only : pi.stmt.kids.filter (·.prod == "expr") = [e] := by rw [stmt, one]
  have root := root_of (stmt_derived premises.reads h.mem h.stands)
  have restored := second_exprs moves (fun e he => row_written root he) kind one
  obtain ⟨ks, shape⟩ := node_of_prod (by decide) kind
  have kids : RowKids (move.written e) s0.stmt := by
    rw [shape] at restored ⊢
    exact .returns ks restored.symm
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) (secondReads R src fn f.point move)
      (R.setting src).truth fuel s!"{f.point.pos}.{0} {"value"}" e with
  | none =>
    have test : testKind? pi.stmt = none := by simp [testKind?, valueForm?, ret]
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, ret, only, declared, object, gives, Option.getD_none, ↓reduceIte]
  | some found =>
    refine h.spent_value premises free reach moves kids (by simp [rowExprs, prod, one]) gives
      (k := fun h =>
        returningRow (R.params src) (R.source src) fn ⟨fn.name, f.point.pos, 0, none⟩ f.readAct pi.stmt [h]) ?_
      (fun _ => returning_closes h.reach_plain _ _ _ _ _ _) ran
    rw [source, rowEq f.act, ← h.own,
      one_row ret only (no_tail gives fn) call object (no_instance gives fn.name none), row.scope, row.fuels]

end Kernel.FormsProof
