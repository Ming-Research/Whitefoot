module

public import Whitefoot.DescribeProof.Expressions.CallTaken
public import Whitefoot.DescribeProof.Expressions.OperationShape
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# Arguments of a declared operation in the caller's row (#2154)

The operation runs at the end of the argument walk. The row continues from
there, possibly evaluating a target and assigning the result. The store and
validity at the call belong to the walk alone.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open StateProof CallEdges Arguments CallPoints

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {store : Store} {events : List RowEvent} {c : Control SourcePt}

/-- The store at the end of a walk agrees with the final store off the
writes of the row [EXEC-3]. -/
private theorem after_walk {r : StrandReach} {initial mid : Store} {own : List RowEvent}
    {W : (Held → Row SourcePt) → Row SourcePt} {h : Held} {k : Held → Row SourcePt}
    (bound : FrameStep.Bound initial) (walk : Walks r initial W (.gives mid own h))
    (ran : execRow r (W k) initial [] = .ok store events c) (q : Place)
    (apart : ∀ x ∈ RowEvent.accesses events, x.writes = true → x.place.overlaps q = false) :
    mid.get? q = store.get? q := by
  have part := walk (fun v => .finish (.endExecution "" [] v)) []
  simp only [List.nil_append, execRow] at part
  have held := (FrameStep.execRow_frame _ _ _ _ _ _ part bound).1
  rw [walk k [], List.nil_append] at ran
  apply Classical.byContradiction
  intro changed
  have edits := (FrameStep.execRow_frame _ _ _ _ _ _ ran held).2.2 q.root
  obtain ⟨_, _, ⟨x, _, mem, writes, rfl, _⟩, hits⟩ := edits.changes rfl (Ne.symm changed)
  have no := apart x (List.mem_filterMap.2 ⟨_, mem, rfl⟩) writes
  rw [hits] at no
  cases no

private theorem completed {r : StrandReach} {row : Row SourcePt} {initial : Store} {P site : Prop}
    (ran : execRow r row initial [] = .ok store events c)
    (does : FormsProof.Does r (fun _ _ _ => P) site row initial []) : P :=
  does.ok ran

/-- Successful application of an operation gives one result on the same
operands for every valuation, before the row goes on with the result. The
reading may be the statement's own or the one of a stage of a result list. -/
theorem operation_read {q : SPos} (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (ordinary : (R.code src).preparationNames f.point = none)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, q, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {stmt e : Tree} {fuel' : Nat} {k : Held → Row SourcePt}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (first : (rowExprs stmt).head? = some e) (inside : (q, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written e)
    {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (runs : dc.endsRow = false) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall (R.params src) (R.source src) (.node "call" ck) = .operation dc.callee)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (full : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel' e k)
    (ends : (∀ entry args dest resume, c ≠ .call entry args dest resume) ∧
      (∀ entry args dest next walk, c ≠ .start entry args dest next walk) ∧
      (∀ fn args waits dest writes next, c ≠ .host fn args waits dest writes next) ∧
      (∀ fn args status dest, c ≠ .endExecution fn args status dest) ∧
      (∀ entry args rel, c ≠ .tail entry args rel))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨_, _, operands, _⟩ := H.base.reads.rows.inPlace fn mem f.point stmt rd.names fuel' e dc ck
    stmtRead first declared runs kids
  have argRow := full.trans (operation_arguments kids resolved operands _ _ _ k)
  have ok := ran
  rw [argRow] at ok
  have callee := (given_of (rowReads_measure reading) (declared_of declared) read).callee
  have ctx : info.ctx = dc.decl.ctx := by
    unfold callInfoOf callInfoBy at read
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 read
    cases eq
    rfl
  obtain ⟨ps, made, rfl, values, refs⟩ := info_made read
  have edge : FormsProof.OnEdge R src f st (ps.flatMap (·.2.1)) :=
    ⟨[], by simpa using EntryRows.listed_transfer H.base.reads listed state⟩
  have given := H.for_reading (s := s) fn_ reading
    (rowWalking H.runs H.tries ready found (H.straight ready found) H.writes True)
    ready (fun e => e) (fun stands => RowAt.valid stands) (fun no => absurd trivial no)
  have typed := call_typed H.base.reads mem reading kids inside
  have origins := call_origins origin kids
  rw [← operands.operands] at typed origins
  refine completed (site := R.SiteReached src) ran ?_
  refine arguments_done ordinary rfl given (fun n => (operands_taken H.places H.forms H.entries H.selections given n).2)
    (made.parts fun _ _ _ h => h) typed origins (H.begin_walk state stands) edge argRow ?_
    fun b out own args done => ?_
  · refine arguments_present (fun walk => walk) dc.args ok ?_
    intro args t acc run x p keys mem
    cases owned : ownedAll (args.map (·.2)) with
    | none => simp [operated, owned, execRow] at run
    | some ws =>
      have no := ownedAll_plain (hs := args.map (·.2)) (by rw [owned]; rfl) (.ref p keys)
        (List.mem_map.2 ⟨_, mem, rfl⟩)
      cases no
  · rw [done.walk _ [], List.nil_append] at ok
    refine ⟨fun _ _ _ _ => ?_, fun _ stuck => by rw [ok] at stuck; cases stuck⟩
    unfold operated at ok
    split at ok
    case h_2 => cases ok
    rename_i ws owned
    unfold fromResult at ok
    split at ok
    case h_2 => cases ok
    rename_i r resultEq
    have walk : Walks (Q := SourcePt) strand.reach m.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel' e) (.gives b.store own (.owned r)) := by
      intro next acc
      rw [operation_arguments kids resolved operands, done.walk _ acc]
      simp only [operated, owned, resultEq, fromResult]
    have bound := (FrameStep.inv_reaches H.reach (FrameStep.inv_start (R.started src start received))).bound
    rw [full] at ran
    have same := after_walk bound walk (k := k) ran
    have here : CalledInPlace R src m s f info.callee (callTargs ck) b.store own r :=
      ⟨strand, fn, stmt, rd.names, fuel', e, k, found, fn_, stmtRead, first,
        ⟨dc, declared, runs, callee.symm, ck, kids, rfl⟩, full, walk⟩
    have result : (R.params src).operation info.callee (callTargs ck) ws = .ok r := by
      rw [callee]
      exact resultEq
    have each := done.operands H.base.laws made values refs
      (EntryRows.listed_formed H.base.accepts listed state) ctx operands owned
    refine ⟨b, out, done.along.taken, done.entry, done.place, done.took, ?_⟩
    cases c <;> first
      | exact absurd rfl (ends.1 _ _ _ _)
      | exact absurd rfl (ends.2.1 _ _ _ _ _)
      | exact absurd rfl (ends.2.2.1 _ _ _ _ _ _)
      | exact absurd rfl (ends.2.2.2.1 _ _ _ _)
      | exact absurd rfl (ends.2.2.2.2 _ _ _)
      | exact ⟨same, own, r, callTargs ck, ws, here, done.valid, result, each⟩

/-- The first row of a statement that makes a call of an operation. -/
theorem operation_taken (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e) {dc : DeclaredCall (R.setting src)}
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) f.point.fn e = some dc)
    (runs : dc.endsRow = false)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨ck, kids, resolved⟩ := CallShape.operation_of declared runs
  obtain ⟨pi, rfl, scope, stmt, row⟩ := row_stmt H ready found at_ (siteless ran evaluates)
    (at_.unguarded_call call (by rw [← at_.name]; exact declared) runs)
  have ended := ran
  rw [row] at ended
  have ends := CallShape.operation_end at_.one call kids resolved ended
  have first := CallShape.first_expression at_.one call (by
    intro kind
    simp [stmtRow, leavePhase, kind, execRow] at ended)
  have shape := CallShape.stmtRow_operates (mk := fun q _ => q) (info := posInfo)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) at_.one call kids resolved
  obtain ⟨k, expr⟩ := shape.resolve_right (by
    rintro ⟨_, stop, _⟩
    rw [stop] at ended
    cases ended)
  rw [scope] at expr
  exact operation_read H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found at_.mem at_.found at_.listed state stands listed stmt first
    (at_.inside e ck call kids) (at_.rowOrigin e ck call kids) declared runs kids resolved read (row.trans expr) ends ran

end Kernel.DescribeProof.CallTaken
