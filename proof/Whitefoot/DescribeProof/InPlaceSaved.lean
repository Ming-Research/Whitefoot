module

public import Whitefoot.DescribeProof.InPlaceDeferred
public import Whitefoot.DescribeProof.Forms.Returning.OutcomeNames

/-!
# Rows that save an operation's result

A returned operation saves its value as it is. A failed propagation
first makes the enclosing error. Each reaches the common walk of a saved
result, on the row as written and on the row after a part move.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof Arrivals
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {w : Witness R} {permits : HostPermits} {fn : SourceFn} {s0 stmt expr : Tree}
  {initial : State (R.setting src)} {inputs args : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {q : SPt} {before tail : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {own : List RowEvent} {r failed : Owned}
  {entry : RootEntry (R.setting src).toRelSetting} {scope : List (String × String)} {fuel : Nat}
  {callee : String} {targs : List String}

/-- A returned operation saves its own result, on the arrival where the
call left it. -/
theorem return_saved
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src) (plain : made.Plain)
    (here : Here R src made earlier s g strand fn s0 initial inputs) (others : OthersKeep R src env made earlier)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr fun value =>
        returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct stmt [value])
    (at_ : ArgumentsAt R src made earlier s g q before info tail initial inputs a args)
    (called : CalledInPlace R src made s g callee targs a.store own r)
    (typed : ResultEntry (R.setting src) info entry) (held : entry.held = .owned r) :
    let b := { a with history := R.history src (made.afterRow s a.store own).trace }
    let S := callContinuation (R.setting src) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned r) args
    EdgeFrom R src made earlier s g S b vs →
    ∃ x held u temps v, Saving R src made earlier s g S vs b [] x held u own temps info.result v ∧
      execRow strand.reach
        (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct stmt [.owned v]) u own =
          .ok store events ctl := by
  intro b S vs origin
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ statement item shape called
  obtain ⟨_, along, _, content, _⟩ := temporary_at_call (tmp := "%outcome") (by decide +kernel) h known plain here
    others at_ (WaysKept.call_operands h.reads at_.into).operands typed held origin stood
  refine ⟨b, vs, a.store, [], r, ?_, exec.symm.trans row⟩
  exact {
    along := along
    valid := stood.valid
    beside := .refl _
    names := fun x => ⟨fun has => ⟨List.not_mem_nil, has⟩, fun has => has.2⟩
    reserved := fun _ mem => nomatch mem
    places := fun root => congrFun at_.place root
    early := fun _ mem => nomatch mem
    own := fun _ mem => nomatch mem
    closed := Opening.closed_nil
    content := content }

/-- The acts that make the enclosing error let only the outcome leave. -/
theorem failing_leaves {σ : StateSetting} {pos : SPos} {outer : σ.Ty} {tag : Nat} {result root : String}
    (mem : (.leave root : Act σ) ∈ failing pos 0 (some (outer, tag)) result) : root = outcomeName pos := by
  unfold failing at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
  rcases List.mem_cons.1 mem with eq | mem
  · exact Act.leave.inj eq
  · cases List.mem_singleton.1 mem

theorem failing_closed {σ : StateSetting} (pos : SPos) (outer : σ.Ty) (tag : Nat) (result : String) :
    Opening.Closed (failing (σ := σ) pos 0 (some (outer, tag)) result) :=
  Opening.closed_cons rfl (Opening.closed_cons (Opening.opening_binder _ _ _ _ _)
    (Opening.closed_cons rfl (Opening.closed_cons rfl (Opening.closed_cons rfl Opening.closed_nil))))

/-- A failed propagation saves the error it makes from the outcome. Only
the state has the outcome's temporary, which leaves again. -/
theorem failure_saved {outer : (R.setting src).Ty} {tag : Nat} {x : String} {target : Option Arrival}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src) (plain : made.Plain)
    (here : Here R src made earlier s g strand fn s0 initial inputs) (others : OthersKeep R src env made earlier)
    (writes : WritesTake R src env start made earlier) (later : ∀ rs, ctl ≠ .ret rs)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events ctl)
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope fuel expr
        (settling (R.params src) (R.source src) fn (opening g.point) g.readAct stmt x target))
    (selected : failureOf (R.stateParams src) fn = some (outer, tag))
    (read : OutcomeRead (R.setting src) (R.params src) (R.source src) info.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params src).outcome (R.source src) r = .ok (false, failed))
    (at_ : ArgumentsAt R src made earlier s g q before info
      (failing g.point.pos 0 (some (outer, tag)) info.result ++ tail) initial inputs a args)
    (called : CalledInPlace R src made s g callee targs a.store own r)
    (typed : ResultEntry (R.setting src) info entry) (held : entry.held = .owned r) :
    let b := { a with history := R.history src (made.afterRow s a.store own).trace }
    let S := callContinuation (R.setting src) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned r) args
    EdgeFrom R src made earlier s g S b vs →
    ∃ x held u temps v, Saving R src made earlier s g S vs b
        (failing g.point.pos 0 (some (outer, tag)) info.result) x held u own temps
        s!"{g.point.pos}.0 {"failed"}" v ∧
      execRow strand.reach
        (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct stmt [.owned v]) u own =
          .ok store events ctl := by
  intro b S vs origin
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_ statement item shape called
  have operands := (WaysKept.call_operands h.reads at_.into).operands
  obtain ⟨wf, _⟩ := temporary_at_call (tmp := "%outcome") (by decide +kernel) h known plain here
    others at_ operands typed held origin stood
  obtain ⟨d, out, along, place, stored, history, content⟩ :=
    operation_failure h known plain here others writes selected read decoded at_ operands typed held origin stood
  have ran := exec.symm.trans row
  have delivery : execRow strand.reach
      (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct stmt [.owned failed]) a.store own =
        .ok store events ctl := by
    rcases settled_continues (pt := opening g.point) h.reads.places.releases here.named rfl here.reach_plain later ran
      with ⟨_, ok, _⟩ | ⟨other, _, bad, _, _, saved⟩
    · rw [decoded] at ok
      cases ok
    · rw [decoded] at bad
      cases bad
      exact saved
  refine ⟨d, out, a.store, [outcomeName g.point.pos], failed, ?_, delivery⟩
  exact {
    along := along
    valid := fun root _ => by
      rw [history]
      exact (h.validity _ (.binding _ root.1)).1
    beside := by
      rw [stored]
      exact beside_set (.refl _) _ _
    names := failing_names h.laws wf (after_prefix h.accepts h.reads at_)
    reserved := fun y mem => by
      rw [List.mem_singleton.1 mem]
      exact (show ActsOnly _ from ⟨g.point.pos, .inr (.inl rfl)⟩).reserved
    places := fun root => (congrFun place root).trans (congrFun at_.place root)
    early := fun root mem other found pos => by
      cases here.fn_.symm.trans found
      rw [failing_leaves mem]
      exact machine_before h.reads here.mem ⟨"%outcome", by decide +kernel, g.point.pos, rfl⟩ pos
    own := fun root mem => by
      rw [failing_leaves mem]
      exact binder_own _ _
    closed := failing_closed _ _ _ _
    content := content }

/-- Every exit at a return names the operation's result. -/
theorem return_exits
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (same : RootTypes.rowStmt fn g.point.pos s0 = stmt)
    (kind : stmt.prod = "return_stmt") (one : stmt.kids.filter (·.prod == "expr") = [expr])
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc) :
    ∀ y ∈ (R.symbolic src).exits, y.point.fn = g.point.fn → y.point.pos = g.point.pos →
      y.value = s!"{g.point.pos}.0 {"result"}" := by
  intro y mem named posEq
  obtain ⟨x, is, value⟩ := exit_name h.reads here.mem here.stands mem (named.trans here.named) posEq
  rw [same] at is
  simp only [statementExit, kind, beq_self_eq_true, ↓reduceIte, one, decl, Option.isSome_some, Bool.true_or,
    Option.some.injEq] at is
  subst is
  exact value

/-- Every exit at a propagation names the error it makes. -/
theorem failure_exits
    (h : DescribePremises w permits src env start received)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (same : RootTypes.rowStmt fn g.point.pos s0 = stmt)
    (kind : stmt.prod = "let_stmt") (passed : propagated? stmt = some expr) :
    ∀ y ∈ (R.symbolic src).exits, y.point.fn = g.point.fn → y.point.pos = g.point.pos →
      y.value = s!"{g.point.pos}.0 {"failed"}" := by
  intro y mem named posEq
  obtain ⟨x, is, value⟩ := exit_name h.reads here.mem here.stands mem (named.trans here.named) posEq
  rw [same] at is
  unfold statementExit at is
  dsimp only at is
  rw [ite_eq_right (by simp [kind]), ite_eq_left (by rw [passed]; rfl)] at is
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.1 is
  exact value

/-- The statement read at a row is the one its exits are read from. -/
theorem OpenAt.row_statement {pi : PosInfo} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    {gone : List String}
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel written gone) :
    RootTypes.rowStmt fn g.point.pos s0 = pi.stmt := by
  rcases opened.either with ⟨_, _, _, stmt, moved⟩ | ⟨move, _, moved, _, _, stmt, _⟩
  · rw [RootTypes.rowStmt_none moved, stmt]
  · rw [RootTypes.rowStmt_some moved, stmt]

/-- Each edge of the statement read at a row starts at that statement. -/
theorem OpenAt.edge_sources {pi : PosInfo} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    {gone : List String}
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel written gone)
    (stands : stmtAt fn.body g.point.pos = some s0) :
    ∀ e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn (opening g.point) pi.stmt rd fuel,
      e.src = opening g.point := by
  have prod : Formed.prodAt fn.body (opening g.point).pos = some pi.stmt.prod := by
    simp [Formed.prodAt, opening, stands, opened.kind]
  have binds : ∀ t x ck, stmtAt fn.body (opening g.point).pos = some t → spawnBinding? t = some (x, ck) →
      ∃ ck', spawnBinding? pi.stmt = some (x, ck') := by
    rcases opened.either with ⟨_, _, _, stmt, _⟩ | ⟨move, _, moved, _, _, stmt, _⟩
    · intro t x ck at1 bound
      cases stands.symm.trans at1
      rw [stmt]
      refine ⟨ck, ?_⟩
      obtain ⟨a, y, b, c, shape, rfl, form, marked⟩ := SourceStarts.binding_shape bound
      rw [shape] at form ⊢
      exact SourceStarts.letCall_binding form marked
    · rw [stmt]
      exact Formed.partMove_binds (f := fn) stands moved
  intro e mem
  exact ((Formed.stmtEdges_fine (f := fn) (pt := opening g.point) (R.params src) (R.stateParams src)
    (R.source src) pi.stmt rd fuel prod binds).2.1 e mem).1

/-- A row that saves the value of its operation goes on where the return
is completed. Its edge and its exits all come from the statement the row
reads, with the names a part move held leaving last. -/
theorem deferred_returns {pi : PosInfo} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    {gone : List String}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel written gone)
    (kind : s0.stmt.prod = "return_stmt" ∨ s0.stmt.prod = "let_stmt" ∧ hasNode s0.stmt.kids "propagate_let_rhs" = true)
    {u : Store} {v : Owned} {p k : Nat} {name : String}
    (delivery : execRow strand.reach
      (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct pi.stmt [.owned v]) u own =
        .ok store events ctl)
    (via : leavesVia (R.params src) fn pi.stmt (opening g.point)
      (takenAt (R.params src) (R.source src) fn.name fn.body pi.stmt g.point.pos (opening g.point).phase) = some p)
    {ed : SymEdge (R.setting src)} {c : SymCall (R.setting src)} {done : List (Act (R.setting src))}
    (mem : ed ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn (opening g.point) pi.stmt rd fuel)
    (built : ed ∈ mkEdge fn (opening g.point) [] k (some ((g.point.pos, p), [])) ed.acts (some c) [])
    (noExit : ed.exit = none)
    (steps : c.after = done ++ returnRest (R.setting src) (R.params src) fn (opening g.point) pi.stmt p)
    (off : ∀ x ∈ gone, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x))
    (exits : ∀ y ∈ (R.symbolic src).exits, y.point.fn = g.point.fn → y.point.pos = g.point.pos → y.value = name)
    (resume : ∀ {start_ before tail domain a args},
      ArgumentsAt R src made earlier s g start_ before c.info (done ++ tail) initial domain a args →
      Here R src made earlier s g strand fn s0 initial domain →
      ∀ own r targs, CalledInPlace R src made s g c.info.callee targs a.store own r →
        let b := { a with history := R.history src (made.afterRow s a.store own).trace }
        let S := callContinuation (R.setting src) (initial.applyAll before) c.info
        let vs := FromCall (initial.applyAll before) c.info a b (.owned r) args
        EdgeFrom R src made earlier s g S b vs →
        ∀ result, ResultEntry (R.setting src) c.info result → result.held = .owned r →
        ∃ x held u temps v, Saving R src made earlier s g S vs b done x held u own temps name v ∧
          execRow strand.reach
            (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct pi.stmt [.owned v]) u own =
              .ok store events ctl) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have later := (continuing_control (h.lands free so.execution) so.execution ready arrives row).1
  obtain ⟨left, shape, _⟩ := resumed_edge built
  have dst : ed.dst = { fn := g.point.fn, pos := g.point.pos, phase := p } := by
    have at0 := built
    simp only [mkEdge, opening, Option.map_some, Formed.stays_here here.stands, Option.toList_some,
      List.map_cons, List.map_nil, List.mem_singleton] at at0
    rw [at0]
  have lifted : (leaving g.point gone ed).dst = ed.dst := by simp only [leaving, shape]
  have live : (leaving g.point gone ed).exit = none := by
    simp only [leaving, shape]
    exact noExit
  have member : leaving g.point gone ed ∈
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn g.point := by
    refine opened.calls ed mem (OpenAt.edge_sources opened here.stands ed mem) ?_
    rw [shape]
    exact Option.some_ne_none _
  obtain ⟨actual, called⟩ : ∃ actual, (leaving g.point gone ed).call = some actual := by
    simp [leaving, shape]
  have phase : g.point.phase = 0 ∨ g.point.phase = afterPartMove := by
    rcases opened.either with ⟨first, _⟩ | ⟨_, second, _⟩
    · exact .inl first
    · exact .inr second
  have binds : bindsAfter pi.stmt = bindsAfter s0 := by
    rw [← OpenAt.row_statement opened]
    exact (Scope.row_binds h.reads here.mem here.stands).after
  have next : FollowsAt (leaving g.point gone ed).dst ctl := by
    rw [lifted, dst]
    exact deferred_follows (pt := opening g.point) here.stands here.caller h.reads.places.releases here.named
      here.reach_plain rfl later delivery via
  refine saving_arrival h covered formed free known parts so reads ready arrives row here member called live
    (by rw [lifted, dst]) ?_ next ?_
  · intro atomic
    have prod : some s0.stmt.prod = some "atomic_stmt" := by
      rw [← atomic]
      simp [Formed.prodAt, here.stands]
    have prod := Option.some.inj prod
    rcases kind with is | ⟨is, _⟩ <;> rw [is] at prod <;> exact absurd prod (by decide)
  intro inside domain b vs at_ current
  obtain ⟨info, _, more, walk⟩ := deferred_arguments here.stands built rfl called steps
  refine deferred_receives h free known so.execution ready arrives row current kept writes later via phase kind
    binds built rfl steps rfl inside called at_ off exits ?_
  rw [walk, info] at at_
  rw [info]
  exact resume at_ current

/-- A return of an operation saves its result for a later row. -/
theorem saved_return {pi : PosInfo} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    {gone : List String} {dc : DeclaredCall (R.setting src)} {u : Store}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs) (plain : made.Plain)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel written gone)
    (kind : pi.stmt.prod = "return_stmt") (one : pi.stmt.kids.filter (·.prod == "expr") = [expr])
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    (op : CalledInPlace R src made s g dc.callee targs u own r) {n : Nat}
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (pi.stmt, scope, n))
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope n expr fun value =>
        returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct pi.stmt [value])
    (off : ∀ x ∈ gone, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x)) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have item : (rowExprs pi.stmt).head? = some expr := by simp [rowExprs, kind, one]
  have later := (continuing_control (h.lands free so.execution) so.execution ready arrives row).1
  have ran := operation_continuation here.at_ row.row here.fn_ statement item shape op
  obtain ⟨⟨p, via⟩, _⟩ := deferred_written (pt := opening g.point) h.reads.places.releases here.named
    here.reach_plain rfl later ran
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  obtain ⟨ed, mem, c, _, noExit, name, _, built⟩ :=
    deferred_edge (pt := opening g.point) rfl kind one decl inside nonempty via
  refine deferred_returns (done := []) h covered formed free known parts so reads ready arrives row here kept writes
    opened (.inl (opened.kind.symm.trans kind)) ran via mem built noExit rfl off
    (return_exits h here (OpenAt.row_statement opened) kind one decl) ?_
  intro _ _ _ _ _ _ at_ current ev val ts called b S vs origin result typed held
  have saved := return_saved (info := c.info) h known plain current kept row.row statement item shape at_ called
    typed held origin
  rw [name] at saved
  exact saved

/-- A failed propagation saves the enclosing error for a later row. -/
theorem saved_failure {pi : PosInfo} {rd : ActReads (R.setting src)} {written : Tree → Tree}
    {gone : List String} {dc : DeclaredCall (R.setting src)} {u : Store} {x : String}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (here : Here R src made earlier s g strand fn s0 initial inputs) (plain : made.Plain)
    (kept : OthersKeep R src env made earlier) (writes : WritesTake R src env start made earlier)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn g.point s0 pi rd fuel written gone)
    (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none)
    (passed : propagated? pi.stmt = some expr) (item : (rowExprs pi.stmt).head? = some expr)
    (binds : bindsAfter pi.stmt = [x])
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    (op : CalledInPlace R src made s g dc.callee targs u own r)
    (outcome : OutcomeRead (R.setting src) (R.params src) (R.source src) dc.decl.resultTy
      (((R.stateParams src).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params src).outcome (R.source src) r = .ok (false, failed)) {n : Nat}
    (statement : statementRead (R.params src) (R.source src) fn g.point = some (pi.stmt, scope, n))
    (shape : Code.rowAt (R.code src) g.point g.act =
      withExpr (R.params src) (R.source src) g.readAct scope n expr
        (settling (R.params src) (R.source src) fn (opening g.point) g.readAct pi.stmt x
          (followingWith fn.body g.point.pos)))
    (off : ∀ x ∈ gone, referentBinding x = none ∧
      Unselected (made.emit s (events.map RowEvent.toEvKind)).trace (.binding g.readAct x)) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  have later := (continuing_control (h.lands free so.execution) so.execution ready arrives row).1
  have ran := operation_continuation here.at_ row.row here.fn_ statement item shape op
  obtain ⟨p, via, delivery⟩ : ∃ p, leavesVia (R.params src) fn pi.stmt (opening g.point)
      (takenAt (R.params src) (R.source src) fn.name fn.body pi.stmt g.point.pos (opening g.point).phase) = some p ∧
      execRow strand.reach
        (returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct pi.stmt [.owned failed]) u own =
          .ok store events ctl := by
    rcases settled_continues (pt := opening g.point) h.reads.places.releases here.named rfl here.reach_plain later ran
      with ⟨_, ok, _⟩ | ⟨_, p, bad, via, _, saved⟩
    · rw [decoded] at ok
      cases ok
    · rw [decoded] at bad
      cases bad
      exact ⟨p, via, saved⟩
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  obtain ⟨ed, mem, c, outer, tag, _, _, ty, noExit, built, selected, _⟩ :=
    delayed_failure_edge (pt := opening g.point) rfl kind form noValue passed binds decl inside nonempty via
      outcome decoded
  have same := OpenAt.row_statement opened
  have propagates := row_propagation h.reads here.mem here.stands (by rw [same, passed]; rfl)
  refine deferred_returns h covered formed free known parts so reads ready arrives row here kept writes
    opened (.inr propagates) delivery via mem built noExit rfl off
    (failure_exits h here same kind passed) ?_
  intro _ _ _ _ _ _ at_ current ev val ts called b S vs origin result typed held
  obtain ⟨_, _, _, value⟩ := called.same op
  subst val
  exact failure_saved h known plain current kept writes later row.row statement item shape selected
    (by rw [ty]; exact outcome) decoded at_ called typed held origin

end Kernel.DescribeProof.InPlaceCalls
