import Whitefoot.DescribeProof.InPlaceCondition

/-!
# Propagation after holding operands

The local success edge binds the payload. Its outcome temporary leaves
before the scope names and the operands held for the second row.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 : Tree}
  {initial : State (R.setting src)} {inputs args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {move : PartMove} {ed e : SymEdge (R.setting src)}
  {c actual : SymCall (R.setting src)} {before : List (Act (R.setting src))}

theorem second_success_receives {x : String} {expr : Tree} {scope : List (String × String)} {fuel : Nat}
    {callee : String} {ts : List String} {u : Store} {own : List RowEvent} {r value : Owned}
    (op : CalledInPlace R src made s g callee ts u own r)
    (spent : SecondSpent made s g move own)
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, scope, fuel))
    (item : (rowExprs move.stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr
        (settling (R.params src) (R.source src) fn (opening g.point) g.readAct move.stmt x
          (followingWith fn.body g.point.pos)))
    (steps : c.after = succeeding g.point.pos 0 x c.info.result)
    (read : OutcomeRead (R.setting src) (R.params src) (R.source src) c.info.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params src).outcome (R.source src) r = .ok (true, value))
    (plain : made.Plain)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (mem : ed ∈ mkEdge fn (opening g.point) [] 0 (followingWith fn.body g.point.pos) before (some c) [])
    (lift : e = leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) ed)
    (live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn)
    (call : e.call = some actual)
    (at_ : ArgumentsAt R src made earlier s g e.callPoint e.acts actual.info
      (walkLeaves e actual.after).2 initial inputs a args)
    (empty : hiddenSlots (R.params src) (R.stateParams src) (R.source src) (R.symbolic src)
      (Code.rowAt (R.code src) f.point f.act) f.point f.readAct = [])
    : Receives R src m prior s f made earlier g e actual initial a args := by
  refine second_receives h free known ex ready arrives row here kept writes mem lift live call at_ empty ?_
  intro ev result targs called b S vs origin entry typed held _
  obtain ⟨_, _, _, same⟩ := called.same op
  subst result
  have off := spent.after_operation here.at_ row.row here.fn_ statement item shape op
    (quiet_settling _ _ _ _ _ _ _ _ _)
  obtain ⟨info, taken, arg⟩ := second_arguments_before_leaves
    (first := successPrefix g.point.pos 0 x c.info.result) (extra := [outcomeName g.point.pos])
    mem lift call at_ (steps.trans (succeeding_split _ _ _ _)) (success_within _ _ _)
  have outcome : OutcomeRead (R.setting src) (R.params src) (R.source src) actual.info.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r := by rw [info]; exact read
  rw [← info] at arg
  refine ⟨off, successPrefix g.point.pos 0 x actual.info.result, [outcomeName g.point.pos],
    success_within _ _ _, success_closed _ _ _, ?_⟩
  rw [steps, ← info]
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_
    statement item shape called
  have ran := row.row
  rw [exec] at ran
  have notResume : ((opening g.point).phase == 1) = false := rfl
  simp only [settling, propagateCont, decoded, notResume, Bool.false_eq_true, ↓reduceIte] at ran stood
  exact (operation_success (ph := 0) (x := x) h known plain here kept writes outcome decoded arg
    (WaysKept.call_operands h.reads at_.into).operands typed held origin stood).1 _ _ _ ran

/-- The phase-zero edge is selected by the decoded payload, then lifted to
the actual call point. Only the lifted edge supplies the input valuation. -/
theorem second_success_returns {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    {x : String} {expr : Tree} {scope : List (String × String)} {n : Nat}
    {dc : DeclaredCall (R.setting src)} {ts : List String} {u : Store} {own : List RowEvent} {r value : Owned}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (phase : g.point.phase = afterPartMove)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel move.written
      (move.held.map fun x => binderName x.1 g.point.pos))
    (stmt : pi.stmt = move.stmt)
    (plain : made.Plain) (kept : OthersKeep R src env made earlier)
    (writes : WritesTake R src env start made earlier)
    (kind : move.stmt.prod = "let_stmt") (form : formOf move.stmt = none)
    (noValue : valueForm? move.stmt = none) (passed : propagated? move.stmt = some expr)
    (binds : bindsAfter move.stmt = [x])
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    (op : CalledInPlace R src made s g dc.callee ts u own r)
    (spent : SecondSpent made s g move own)
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (move.stmt, scope, n))
    (item : (rowExprs move.stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope n expr
        (settling (R.params src) (R.source src) fn (opening g.point) g.readAct move.stmt x
          (followingWith fn.body g.point.pos)))
    (outcome : OutcomeRead (R.setting src) (R.params src) (R.source src) dc.decl.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params src).outcome (R.source src) r = .ok (true, value)) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have ran := operation_continuation here.at_ row.row here.fn_ statement item shape op
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [stmt] at nonempty
  obtain ⟨acts, info, ty, edges⟩ := propagation_edges (pt := opening g.point) rfl kind form noValue
    passed binds decl inside nonempty
  conv at edges => lhs; rw [← stmt]
  have lifted := opened.edges _ edges (by
    intro d member
    rcases List.mem_append.1 member with mem | mem
    · obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp mem
      rw [← eq]
    · simp only [failureEdges] at mem
      split at mem
      · obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
        rw [← eq]
      · obtain ⟨⟨⟨pos, ph⟩, pass⟩, _, eq⟩ := List.mem_map.mp mem
        rw [← eq])
  rcases settled_continues (pt := opening g.point) h.reads.places.releases here.named rfl
      here.reach_plain (continuing_control (h.lands free so.execution) so.execution ready arrives row).1 ran with
    ⟨payload, ok, ⟨q, found⟩, write⟩ | ⟨_, _, failed, _⟩
  · obtain ⟨d, mem, c, call, _, noExit, _⟩ := continuing_call (fn := fn) (pt := opening g.point)
      (k := 0) (q := q) (acts := acts) (info := info) (applies := dc.applies)
      (after := succeeding g.point.pos 0 x info.result)
    rw [← found] at mem
    let edge := leaving g.point (move.held.map fun z => binderName z.1 g.point.pos) d
    have member : edge ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point := by
      rw [lifted]
      exact List.mem_map.2 ⟨d, List.mem_append_left _ mem, rfl⟩
    have dest : edge.dst = d.dst := by simp only [edge, leaving, call]
    have next : FollowsAt edge.dst ctl := by
      rw [dest]
      refine own_execRow_finishes strand.reach (.write _ _ _ ?_) write
      exact following_finishes (pt := opening g.point) here.named rfl mem g.readAct []
    have location : edge.dst.fn = g.point.fn ∧ edge.dst.caller = none ∧
        SiteTargets.Came fn.body (edge.dst.pos, edge.dst.phase) := by
      rw [dest]
      unfold mkEdge at mem
      obtain ⟨target, member, eq⟩ := List.mem_map.mp mem
      obtain ⟨a, hit, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 (Option.mem_toList.1 member))
      rw [Formed.stays (pos := (opening g.point).pos) here.stands (.inl hit)] at eq
      obtain ⟨⟨pos, ph⟩, rest⟩ := a
      rw [← eq]
      exact ⟨rfl, rfl, following_came hit⟩
    have empty := came_slots h.reads (d := edge.dst) location.2.1 (fn := fn)
      (by rw [location.1]; exact here.fn_) location.2.2 f.act
    obtain ⟨actual, called⟩ : ∃ actual, edge.call = some actual := by simp [edge, leaving, call]
    refine following_arrival h covered formed free known parts so reads ready arrives row here member called
      (by simp only [edge, leaving, call, noExit]) location.2.1 (by simp [phase, afterPartMove]) empty next ?_
    intro live domain b vs at_ current slots
    rw [← ty] at outcome
    exact second_success_receives
      (c := { info, after := succeeding g.point.pos 0 x info.result, applies := dc.applies })
      op spent statement item shape rfl outcome
      decoded plain h free known so.execution ready arrives row current kept writes mem rfl live called at_ slots
  · rw [decoded] at failed
    cases failed

end Kernel.DescribeProof.InPlaceCalls
