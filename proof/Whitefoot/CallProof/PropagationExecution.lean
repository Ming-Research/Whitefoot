import Whitefoot.SafetyProof.Ownership
import Whitefoot.CallProof.SavedFailureSource
import Whitefoot.DescribeProof.Forms.Walks

namespace Kernel.CallProof

open ReadBodies (ReadBodies)

/-- The two operand handoffs of a propagation statement. A call or object
creation has already placed its value in the phase-1 temporary. -/
def propagationOperand (p : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (pi : PosInfo) (e : Tree) : (Held → Row SourcePt) → Row SourcePt :=
  if pt.phase == 0 then withExpr p src act pi.scope pi.fuel e
  else
    let ev := (rowExprs pi.stmt).head?
    let copy := match ev.bind (callOf p src), ev.bind (instanceOf? p src pt.fn none) with
      | some (g, _), _ => p.copyResult g 0
      | none, some (t, _) => some t.copy
      | none, none => some false
    takeOne (.binding act (hiddenName "result" pt.pos)) copy

private theorem operandEnds (p : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (pi : PosInfo) (e : Tree) (r : StrandReach) :
    FormsProof.Ends r (propagationOperand p src pt act pi e) := by
  unfold propagationOperand
  split
  · exact FormsProof.ends_expr p src act pi.scope pi.fuel e
  · dsimp only
    generalize (match (rowExprs pi.stmt).head?.bind (callOf p src),
        (rowExprs pi.stmt).head?.bind (instanceOf? p src pt.fn none) with
      | some (g, _), _ => p.copyResult g 0
      | none, some (t, _) => some t.copy
      | none, none => some false) = copy
    cases copy with
    | none => exact FormsProof.Ends.outside _
    | some b =>
      cases b
      · exact FormsProof.Ends.consume _ _
      · exact FormsProof.Ends.read _

/-- The distinguishing continuation records the entire held operand.
The walk supplies the instruction prefix and delivery identifies its value. -/
private theorem deliveredCut {ev : (Held → Row SourcePt) → Row SourcePt} {r : StrandReach}
    {s : Store} {h : Held} (ends : FormsProof.Ends r ev) (passed : Passes ev r s h)
    (k : Held → Row SourcePt) : ∃ mid events, RowPrefix r (ev k) s (k h) mid events := by
  obtain ⟨mid, events, delivery⟩ := passed
  let mark : Held → Row SourcePt := fun x => .finish (FormsProof.heldMark x)
  obtain ⟨fin, walk, cut⟩ := ends s
  cases fin with
  | stops why =>
    have bad := (walk mark []).symm.trans (delivery mark)
    cases bad
  | gives t more x =>
    have same : RowResult.ok t more (FormsProof.heldMark (P := SourcePt) x) =
        .ok mid events (FormsProof.heldMark h) := (walk mark []).symm.trans (delivery mark)
    obtain rfl := FormsProof.heldMark_names _ _ (RowResult.ok.inj same).2.2
    exact ⟨_, _, cut k⟩

/-- The syntax and source lookups selecting the propagation dispatch.
Phase zero here evaluates a local expression. A call hands off at phase one. -/
structure PropagationPoint (c : Started SiteCode) (p : RowParams) (src : Source) (pt : SourcePt)
    (fn : SourceFn) (pi : PosInfo) (rhs e : Tree) : Prop where
  plain : pt.caller = none
  ordinary : c.code.siteAt pt = none
  found : src.fn? pt.fn = some fn
  pos : posInfo fn pt.pos = some pi
  kind : pi.stmt.prod = "let_stmt"
  noMove : partMove? pi.scope pi.stmt = none
  single : formOf pi.stmt = none
  simple : valueForm? pi.stmt = none
  binding : pi.stmt.kids.find? (·.prod == "ordinary_let_rhs") = none
  propagates : pi.stmt.kids.find? (·.prod == "propagate_let_rhs") = some rhs
  expr : rhs.kids.find? (·.prod == "expr") = some e
  phase : (pt.phase = 0 ∧ callOf p src e = none ∧ objectOf p src e = none ∧
    instanceOf? p src pt.fn none e = none) ∨ pt.phase = 1

private def atomicControl (p : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (fn : SourceFn) (pi : PosInfo) : Control SourcePt :=
  let atPhase (phase : Nat) : SourcePt := { fn := fn.name, pos := pt.pos, phase }
  let ends := leavingRootsBy posInfo fn pt.pos pt.phase pt.pos 12
    (if pt.phase == 1 then takenNames p src pt.fn pi.stmt pt.pos else [])
  forwardingEdge ends (p.release (atPhase pt.phase) act ends) (atPhase 12)

private def endingNames (p : RowParams) (src : Source) (pt : SourcePt) (fn : SourceFn) (pi : PosInfo) :=
  returnScope posInfo fn pi.stmt pt.pos pt.phase (takenAt p src pt.fn fn.body pi.stmt pt.pos pt.phase)

private def failureTail (p : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (fn : SourceFn) (pi : PosInfo) (v : Owned) : Row SourcePt :=
  let q := Place.binding act (hiddenName "ret0" pt.pos)
  let ends := endingNames p src pt fn pi
  let owed := p.release pt act ends
  if (atomicAround fn.body pt.pos).isSome then
    .write q (.owned v) (.finish (atomicControl p src pt act fn pi))
  else if startsWhole fn.body then .write q (.owned v) (.finish (.join { pt with phase := 9 }))
  else if owed.isEmpty then .finish (.ret [v])
  else .write q (.owned v) (.finish (.scopeExit ends owed { pt with phase := 4 }))

private theorem atomicJump (p : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (fn : SourceFn) (pi : PosInfo) :
    (if pt.phase == 1 then
      edge (fun q _ => q) p posInfo fn act pt.pos pt.phase (takenNames p src pt.fn pi.stmt pt.pos)
    else edge (fun q _ => q) p posInfo fn act pt.pos pt.phase []) (some ((pt.pos, 12), [])) =
      .finish (atomicControl p src pt act fn pi) := by
  have same : throughCompletion fn.body pt.pos pt.phase ((pt.pos, 12), []) = ((pt.pos, 12), []) := by
    simp [throughCompletion]
  have finish (ends : List String) (rel : List (Place × (Owned → List ObjId))) (next : SourcePt) :
      (match ends, rel with
       | [], [] => Row.finish (.goto next)
       | _, rs => .finish (.scopeExit ends rs next)) = .finish (forwardingEdge ends rel next) := by
    cases ends <;> cases rel <;> rfl
  unfold atomicControl
  split <;> simp only [edge, Option.map_some, List.nil_append, *] <;> exact finish _ _ _

set_option maxHeartbeats 1500000 in
private theorem dispatchRow {c : Started SiteCode} {p : RowParams} {src : Source}
    {pt : SourcePt} {fn : SourceFn} {pi : PosInfo} {rhs e : Tree} {w v : Owned}
    (act : ActId) (base : c.code.base = ⟨src, p⟩)
    (point : PropagationPoint c p src pt fn pi rhs e) (failure : p.outcome src w = .ok (false, v)) :
    ∃ k, Code.rowAt c pt act = propagationOperand p src pt act pi e k ∧
      k (.owned w) = if 1 != fn.results.length then
        .outside "a return of another number of values than its function declares"
        else failureTail p src pt act fn pi v := by
  have stage : listStage? p src pt.fn pi.stmt pt.phase = none := by simp [listStage?, point.kind]
  have jump := atomicJump p src pt act fn pi
  have name : (toString "ret" ++ toString (0 : Nat)) = "ret0" := by decide
  have kept : ((List.range 1).map fun i => Place.binding act (hiddenName s!"ret{i}" pt.pos)) =
      [Place.binding act (hiddenName "ret0" pt.pos)] := by
    change [Place.binding act (hiddenName (toString "ret" ++ toString (0 : Nat)) pt.pos)] = _
    rw [name]
  rw [show Code.rowAt c pt act = c.code.rowAt pt act from rfl]
  simp only [SiteCode.rowAt, point.ordinary, point.plain, SiteCode.plainRow, base, point.found]
  rcases point.phase with ⟨ph, localExpr, noObject, noInstance⟩ | ph
  all_goals
    have early : ¬ leavePhase 0 ≤ pt.phase := by rw [ph]; decide
    rw [ph] at early
    rw [ph] at stage jump
    simp only [ph, loopLaunchPhase, runLeavePhase, sourceRowOf, sourceRowWith, point.plain,
      point.found, point.pos, stage, point.noMove, Nat.reduceBEq, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
    simp only [stmtRow, point.kind, ph, early, point.single, point.simple, point.binding,
      point.propagates, point.expr, propagationOperand, Bool.false_eq_true, Nat.reduceBEq, ↓reduceIte]
  · simp only [localExpr, noObject, noInstance]
    refine ⟨_, rfl, ?_⟩
    simp only [propagateCont, failure, List.length_cons, List.length_nil, List.length_map,
      List.length_range, Bool.false_eq_true, Nat.reduceBEq, ↓reduceIte] at jump ⊢
    by_cases one : fn.results.length = 1
    · simp only [one, failureTail, endingNames, ph, jump, kept, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp [Ne.symm one]
  · refine ⟨_, rfl, ?_⟩
    simp only [propagateCont, failure, List.length_cons, List.length_nil, List.length_map,
      List.length_range, Nat.reduceBEq, ↓reduceIte] at jump ⊢
    by_cases one : fn.results.length = 1
    · simp only [one, failureTail, endingNames, ph, jump, kept, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp [Ne.symm one]

private theorem writeAdvance {r : StrandReach} {s out : Store} {q : Place} {v : Owned}
    {ctl result : Control SourcePt} {events more : List RowEvent}
    (ok : execRow r (.write q (.owned v) (.finish ctl)) s events = .ok out more result) :
    ∃ a added, RowAdvance r (.write q (.owned v) (.finish ctl)) s a added (.finish ctl) out := by
  simp only [execRow] at ok
  split at ok
  · rename_i t hd hp
    cases ok
    exact ⟨_, _, .write rfl hd hp⟩
  · cases ok

/-- The interval may stop anywhere. If it reaches the take, split there. -/
def SavedInterval (c : Started SiteCode) (env : Env) (saved last : Machine SourcePt)
    (sources : List StepSource) (s : StrandId) (f : Frame SourcePt) (v : Owned) : Prop :=
  let q := Place.binding f.act (hiddenName "ret0" f.point.pos)
  (ResultUntouched c env saved sources last q ∧ last.store.get? q = some (.owned v)) ∨
    ∃ pre post ready after sink y host, sources = pre ++ .strand s :: post ∧
      Confluence.Path (stepAt c env) saved pre ready ∧ ResultUntouched c env saved pre ready q ∧
      stepAt c env ready (.strand s) = some after ∧ Confluence.Path (stepAt c env) after post last ∧
      ready.strand? s = some y ∧
      (∃ store evs, execRow y.reach (Code.rowAt c sink f.act) ready.store [] = .ok store evs (.ret [v])) ∧
      CallerReceives host f v after

set_option maxHeartbeats 1500000 in
/-- ERR-3 on the accepted program's own machine, from operand handoff.
A successful dispatch fixes the result count. Only the branches that
actually save the value have a protected interval. -/
theorem acceptedPropagationExecution {R : Reader} {program : SourceProgram} {witness : Witness R}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (accepts : R.Accepts program) (ownership : OwnershipPremises witness program env start received)
    (free : RaceFreeRuns (R.started program start received) env)
    (r : ReadBodies R.BodyTy) (prm : RowParams)
    (params : R.params program = r.params (R.cells program) prm)
    {m saved last : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
    {fn : SourceFn} {pi : PosInfo} {rhs e : Tree} {w v : Owned} {sources : List StepSource}
    {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
    (names : FnNames fn) (context : st.member = false) (caller : start.CallerPlain)
    (ty : R.BodyTy) :
    let c := R.started program start received
    let src := R.source program
    let cells := R.cells program
    let p := r.params cells prm
    let q := Place.binding f.act (hiddenName "ret0" f.point.pos)
    (∀ u, Reaches c env (Machine.start c) u → MemberFacts c env J V den T u) →
    (∀ u, Reaches c env (Machine.start c) u → RowsStayLocalIn c env u) →
    ReaderNames c.code.base.params c.code.base.source →
    p.copyResult fn 0 = some (cells.copy ty) →
    PropagationPoint c p src f.point fn pi rhs e →
    RunningFrame c env m s st f → stepAt c env m (.strand s) = some saved →
    Passes (propagationOperand p src f.point f.act pi e) st.reach m.store (.owned w) →
    p.outcome src w = .ok (false, v) →
    Confluence.Path (stepAt c env) saved sources last →
    fn.results.length = 1 ∧
    ((∃ store evs, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs (.ret [v])) ∧
      CallerReceives st f v saved ∨
     (∃ ctl mid events a added out,
       RowPrefix st.reach (Code.rowAt c f.point f.act) m.store (.write q (.owned v) (.finish ctl)) mid events ∧
       RowAdvance st.reach (.write q (.owned v) (.finish ctl)) mid a added (.finish ctl) out) ∧
     (∀ root h, m.store.root? root = some h → ∀ target ∈ h.places, target.overlaps q = false) ∧
     SavedInterval c env saved last sources s f v) := by
  intro c src cells p q facts rows readerNames copies point run step passed failure path
  have base : c.code.base = ⟨src, p⟩ := by
    change (⟨src, R.params program⟩ : SourceCodeK) = _
    rw [params]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, realization, _⟩ := codeRealizes accepts ownership free
  have realized : ∀ u, Reaches c env (Machine.start c) u →
      RowsRealizeAt c env cells (R.answers program) (R.bodies program) witness.nodeOf witness.ownVal u :=
    fun u _ => realization u trivial
  obtain ⟨k, shape, dispatch⟩ := dispatchRow f.act base point failure
  obtain ⟨mid, events, cut⟩ := deliveredCut (operandEnds p src f.point f.act pi e st.reach) passed k
  rw [← shape, dispatch] at cut
  obtain ⟨reach, _, here, pending, mode, rest, frames⟩ := And.intro run.1 run.2
  obtain ⟨out, more, result, raw, _, ran, control, done⟩ := ReplaySteps.rowNext step here pending mode frames
  have ok := (runsAtCut cut).symm.trans ran
  have one : fn.results.length = 1 := by
    apply Classical.byContradiction
    intro wrong
    rw [ite_eq_left (by simp [Ne.symm wrong])] at ok
    cases ok
  rw [ite_eq_right (by simp [one])] at cut ok
  refine ⟨one, ?_⟩
  have refs := (savedFailureSourceReferences readerNames caller reach (rows m reach) f.act f.point.pos).1
  have straight := (((SerialJoins.preserves (facts m reach) run.2.1).state
    ⟨reach, .refl _⟩).get here).within context
  have named : fn.name = f.point.fn := by
    have found := point.found
    unfold Source.fn? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  simp only [failureTail] at cut ok
  by_cases atomic : (atomicAround fn.body f.point.pos).isSome = true
  · rw [ite_eq_left atomic] at cut ok
    obtain ⟨a, added, write⟩ := writeAdvance ok
    refine .inr ⟨⟨_, _, _, _, _, _, cut, write⟩, refs, ?_⟩
    have found : src.fn? fn.name = some fn := by rw [named]; exact point.found
    exact startedSavedFailureAtomicExecution r cells prm src base facts realized rows readerNames caller
      names context found point.pos point.kind point.noMove one ty copies run step cut write path
  rw [ite_eq_right atomic] at cut ok
  by_cases starts : startsWhole fn.body = true
  · rw [ite_eq_left starts] at cut ok
    obtain ⟨a, added, write⟩ := writeAdvance ok
    exact .inr ⟨⟨_, _, _, _, _, _, cut, write⟩, refs,
      (startedSavedFailureJoinExecution r cells prm src base facts (realized m reach) rows readerNames caller
        names context point.plain point.found point.pos point.kind point.noMove one ty copies run step cut write path).2.2⟩
  rw [ite_eq_right starts] at cut ok
  let ends := endingNames p src f.point fn pi
  by_cases empty : (p.release f.point f.act ends).isEmpty = true
  · rw [ite_eq_left empty] at ok
    have eq : RowResult.ok mid events (.ret [v]) = (RowResult.ok out more result : RowResult SourcePt) := ok
    cases eq
    refine .inl ⟨⟨_, _, ran⟩, ?_⟩
    rw [done]
    have tail : st.frames.tail = rest := by rw [frames]; rfl
    exact return_receives (env := env) (accs := _) (t := { st with steps := st.steps + 1 })
      rfl rfl (by rw [tail]; exact control)
  rw [ite_eq_right empty] at cut ok
  obtain ⟨a, added, write⟩ := writeAdvance ok
  refine .inr ⟨⟨_, _, _, _, _, _, cut, write⟩, refs, ?_⟩
  let four := { f.point with phase := 4 }
  have apart : ∀ d walk, (d, walk) ∈ p.release f.point f.act ends →
      (st.reached d).overlaps (st.reached q) = false :=
    fun _ _ mem => savedFailureSourceReleases r cells prm f.point f.act ends st straight.2
      (savedFailureReturnScope names p src f.point.fn pi.stmt f.point.pos f.point.phase) mem
  obtain ⟨stored, sink, releases⟩ := savedFailureSaveExitState (next := four)
    run step q rfl cut write (.inr ⟨ends, rfl⟩) apart
  have root : (st.reached q).root = .binding f.act (hiddenName "ret0" f.point.pos) := by
    rw [Strand.reached_nil straight.2]
    rfl
  rcases savedFailureUntilNextRow root (reach.tail step) sink stored releases
      (startedForwardingStartArgsAreValues c) rows path with
    ⟨kept, held, _⟩ | ⟨pre, post, u, n, y, labels, prior, kept, held, atFour, hereY, clear, take, later⟩
  · rw [Strand.reached_nil straight.2] at kept held
    exact .inl ⟨kept, held⟩
  · have picks : TakesToReturn cells.copy [(q, ty)] [] (Code.rowAt c four f.act) := by
      rw [startedForwardingRow c four f.act point.plain (by simp [four]), base]
      exact savedFailureSourceTake _ four f.act fn pi point.plain point.found point.pos point.kind
        point.noMove one copies (.inl rfl)
    have never {holds : Machine SourcePt → StepSource → Machine SourcePt → Prop} :
        OnReturnPath c env u [] u holds := by
      intro before src after first last eq
      cases before <;> cases eq
    have reached := (reach.tail step).trans (reaches_iff_path.mpr ⟨pre, prior⟩)
    obtain ⟨_, x, found, _, _, _, _, delivers⟩ := failure_at_sink reached atFour held picks [] u (.nil u) never
    cases Option.some.inj (found.symm.trans hereY)
    rw [Strand.reached_nil straight.2] at kept
    exact .inr ⟨pre, post, u, n, four, y, st, labels, prior, kept, take, later, hereY,
      (delivers never).2 n clear take⟩

#print axioms acceptedPropagationExecution

end Kernel.CallProof
