module

public import Whitefoot.DescribeProof.Expressions.StageRows
public import Whitefoot.DescribeProof.Expressions.OperationTaken
public import Whitefoot.DescribeProof.Expressions.InstanceGiven

/-!
# Arguments of a call in a result list (#2154)

Each stage of a return evaluates one item over the list's reading. A function
of the source, an instance or an operation takes its arguments from the same
walk as at a statement, and writes its result to the item's own slot.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {store : Store} {events : List RowEvent} {c : Control SourcePt} {dc : DeclaredCall (R.setting src)} {e : Tree}

/-- The row at a stage with no overlap site is the list's. -/
theorem stage_at (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (phase : f.point.phase = 0 ∨ 20 ≤ f.point.phase) (site : (R.code src).siteAt f.point = none) :
    Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.readAct := by
  rw [H.own ready found]
  show (R.code src).rowAt f.point f.act = sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
  have fn_ : (R.code src).base.source.fn? f.point.fn = some fn := fn_
  have two : (f.point.phase == 2) = false := beq_eq_false_iff_ne.2 (by omega)
  have launch : (f.point.phase == loopLaunchPhase) = false := beq_eq_false_iff_ne.2 (by unfold loopLaunchPhase; omega)
  have leave : (f.point.phase == runLeavePhase) = false := beq_eq_false_iff_ne.2 (by unfold runLeavePhase; omega)
  simp only [SiteCode.rowAt, site, Others.ready_plain H.runs ready]
  unfold SiteCode.plainRow
  rw [fn_]
  simp only [two, launch, leave, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem stage_taken (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (call : StageCall R src f.point fn rd fuel written e dc before info)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨pi, es, i, second, stmt, next, pos, stage, item, stmtRead, first, rows⟩ := call.row
  obtain ⟨whole, shape⟩ := rows f.readAct
  have row := (stage_at H ready found call.found call.phase (siteless ran evaluates)).trans whole
  obtain ⟨tree, reading, source⟩ := call.reading
  have origin : RowOrigin R src f fn rd f.point.pos written e := source.origin reading
  obtain ⟨nm, result, site, args⟩ := call.args
  have declared := call.declared
  have made := CallEdges.given_of (CallEdges.rowReads_measure reading) (CallEdges.declared_of declared) args
  rcases declared_direct (H.base.reads.direct _ _) declared with ⟨g, as, d, called, _, eq⟩ | ⟨t, ts, _, none_, inst, _, _⟩ |
      ⟨ck, op, d, as, none_, inst, kids, _, resolved, _, eq⟩
  · have callee : dc.callee = g.name := by rw [eq]
    have asEq : dc.args = as := by rw [eq]
    obtain ⟨hg, ck, kids, sub⟩ := callOf_args called
    have typed := call_typed H.base.reads mem reading kids call.inside
    rw [← asEq] at sub
    have full : Code.rowAt (R.code src) f.point f.act = callRow (fun q _ => q) (R.params src) (R.source src) f.readAct
        rd.names pi.fuel g dc.args [listSlot f.readAct i] (some next) := by
      rw [row, shape, asEq]
      simp only [stageRow, called]
    obtain ⟨fuel', fin, walk, rest⟩ := callRow_evaluates (R := R) (src := src) (r := strand.reach) (rd := rd)
      (act := f.readAct) (fuel' := pi.fuel) (g := g) (as := dc.args) (dests := [listSlot f.readAct i])
      (resume := some next)
    have ends := (arguments_read H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found call.found reading state stands listed
      (fun n hn => typed n (sub n hn)) (fun n hn => call_origins origin kids n (sub n hn)) args (full.trans walk) rest
      (entered_present H ready found ran fuel' fin (full.trans walk) rest)).ok ran
    exact entered_arguments H ready found state listed hg ⟨_, _, _, _, dc, made⟩ (made.callee.trans callee) ran ends
  · have inst' := inst
    rw [← call.name] at inst'
    have count : ts.length = t.params.length := H.base.reads.instanceArguments call.found pos (by
      unfold InstanceExpression
      rw [stage]
      exact ⟨rfl, item⟩) inst'
    refine instance_read borrows matchHost H described ready found mem call.found reading state stands listed call.inside origin
      declared inst count args stmtRead ⟨pi, pos, ?_⟩ (dest := listSlot f.readAct i) (resume := some next) ?_ ran evaluates
    · rw [stage]
      exact ⟨rfl, rfl, e, item, .target none_ inst'⟩
    · rw [row, shape]
      simp only [stageRow, none_, inst']
  · have callee : dc.callee = op := by rw [eq]
    have runs : dc.endsRow = false := by rw [eq]; rfl
    have inst' := inst
    rw [← call.name] at inst'
    have obj : objectOf (R.params src) (R.source src) e = none := by simp [objectOf, kids, resolved]
    have full : Code.rowAt (R.code src) f.point f.act = withExpr (R.params src) (R.source src) f.readAct rd.names pi.fuel e
        fun h => .write (listSlot f.readAct i) h (.finish (.goto next)) := by
      rw [row, shape]
      simp only [stageRow, none_, inst', obj]
    have fired := by
      have ended := ran
      rw [row] at ended
      exact own_execRow_finishes strand.reach (listRow_called (prm := R.params src) (src := R.source src)) ended
    have same : ∀ {e'}, listedExpr pi.scope es i second = some e' → e' = e := fun h =>
      Option.some.inj (h.symm.trans item)
    have ends : (∀ entry args dest resume, c ≠ .call entry args dest resume) ∧
        (∀ entry args dest next walk, c ≠ .start entry args dest next walk) ∧
        (∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next) ∧
        (∀ fn args status dest, c ≠ .endExecution fn args status dest) ∧
        (∀ entry args rel, c ≠ .tail entry args rel) := by
      have noTail : ∀ entry args rel, c ≠ .tail entry args rel := by
        rintro entry args rel rfl
        exact fired
      refine ⟨?_, ?_, ?_, ?_, noTail⟩
      · rintro entry args dest resume rfl
        obtain ⟨e', is, enters, _⟩ := fired
        obtain rfl := same is
        exact CallShape.not_entered kids resolved enters
      · rintro entry args dest next walk rfl
        exact fired
      · rintro fn args waits dest writes next rfl
        obtain ⟨e', is, host, _⟩ := fired
        obtain rfl := same is
        exact CallShape.not_hosted kids resolved host.calls
      · rintro fn args status dest rfl
        obtain ⟨e', is, host⟩ := fired
        obtain rfl := same is
        exact CallShape.not_hosted kids resolved host.calls
    exact operation_read H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found mem call.found reading state stands listed stmtRead first call.inside origin
      (by rw [call.name]; exact declared) runs kids (by rw [callee]; exact resolved) args full ends ran

end Kernel.DescribeProof.CallTaken
