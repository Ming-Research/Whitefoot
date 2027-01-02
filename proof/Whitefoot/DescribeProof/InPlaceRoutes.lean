module

public import Whitefoot.DescribeProof.InPlaceSaved

/-!
# Continuing rows with an operation

The statement may run as written, in a staged list, or after holding
operands. Keep the witnesses of the calling row through that choice.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

/-- Keep the exact operation and reading for the remaining return and
held-operand routes. Successful propagation uses the decoded payload. -/
theorem continuing_routes {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : EveryDescribed ExpressionsTake) (writes : WritesTake R src env start made earlier)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    OperationReturns R src m prior s f made earlier g store events ctl ∨
      ((∀ q, ctl = .goto q → q.caller = none) ∧
       ∃ stmt rd fuel written e dc targs u own r,
         CallPoints.At R src g.point fn stmt rd fuel written ∧
         RowCall stmt e ∧ (rowExprs stmt).head? = some e ∧
         declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc ∧
         dc.endsRow = false ∧ CalledInPlace R src made s g dc.callee targs u own r ∧
         (R.setting src).typed r dc.decl.resultTy = true ∧
         (stmt.prod = "let_stmt" → formOf stmt = none) ∧
         ((g.point.phase = afterPartMove ∧ ∃ move, partMove? (scopeAt fn g.point.pos) s0.stmt = some move ∧
             stmt = move.stmt ∧ (none, move) ∈ heldRows (R.params src) (R.source src) fn g.point.pos ∧
             (∃ x, RowKids x s0.stmt) ∧
             SecondSpent made s g move own ∧ HeldRemainder R src stmt e r) ∨
          (g.point.phase = 0 ∧ partMove? (scopeAt fn g.point.pos) s0.stmt = none ∧ stmt = s0.stmt ∧
            ((stmt.prod = "return_stmt" ∧ stmt.kids.filter (·.prod == "expr") = [e]) ∨
             (stmt.prod = "let_stmt" ∧ propagated? stmt = some e ∧
               ∃ failed, (R.params src).outcome (R.source src) r = .ok (false, failed)))))) := by
  rcases continuing_cases h covered formed free known parts expressions so reads ready arrives row
    noCall noJoin noHost here passes others with done |
    ⟨ordinary, stmt, rd, fuel, written, e, dc, targs, u, own, r, point, called, item, decl, inside, op, typed, form⟩
  · exact .inl done
  rcases opening_source h.accepts h.reads h.laws here passes point with ⟨phase, moved, rfl⟩ | second
  · by_cases ret : s0.stmt.prod = "return_stmt"
    · refine .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
        .inr ⟨phase, moved, rfl, .inl ⟨ret, ?_⟩⟩⟩
      obtain ⟨x, one⟩ := ObjectRows.call_exprs called ret
      have eq : x = e := by simpa [rowExprs, ret, one] using item
      exact eq ▸ one
    cases passed : propagated? s0.stmt with
    | none =>
      have take := expressions R w permits src env start received h free made earlier (soFar_before so row.before)
      exact .inl (ordinary_opening h covered formed free known parts so reads ready arrives row here plain others
        take writes phase moved called item form ret passed decl inside op typed ordinary)
    | some x =>
      have kind : s0.stmt.prod = "let_stmt" := by
        refine Classical.byContradiction fun other => ?_
        have no := row_unpropagated h.reads here.mem here.stands other
        rw [RootTypes.rowStmt_none moved, passed] at no
        cases no
      have first := (propagation_shape (grown_at h.reads here.mem here.stands) kind (form kind) passed).2.1
      obtain rfl := Option.some.inj (first.symm.trans item)
      obtain ⟨_, _, _, _, _, outcome⟩ := propagation_outcome h.reads here.mem
        (here.listed h.accepts h.reads).2.2 here.stands kind passed decl typed
      rcases outcome with ⟨_, _, value, _, _, decoded⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, decoded⟩
      · exact .inl (success_returns h covered formed free known parts so reads ready arrives row here plain
          others writes phase kind (form kind) passed moved decl inside op typed decoded ordinary passes)
      · exact .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
          .inr ⟨phase, moved, rfl, .inr ⟨kind, passed, _, decoded⟩⟩⟩
  · obtain ⟨phase, move, moved, rfl, held⟩ := second
    obtain ⟨x, kids⟩ := second_operation_kids h.reads here.mem here.stands moved called form
    have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt g.point.phase = none := by
      rw [phase]
      exact RootTypes.second_unstaged _ _ _ _
    have spent : SecondSpent made s g move own := by
      intro name member suffix quiet
      have recording := ExitHistory.recording (h.runsAt free (newest_reached (soFar_before so row.before).execution)).source
      exact second_operation_spent h here listed op moved kids member recording quiet
    rw [← here.named] at listed
    have take := expressions R w permits src env start received h free made earlier (soFar_before so row.before)
    rcases second_routes h covered formed free known parts so reads ready arrives row here others take writes
      ordinary phase listed moved held plain called kids item decl inside op typed spent with done | remaining
    · exact .inl done
    · exact .inr ⟨ordinary, _, _, _, _, _, _, _, _, _, _, point, called, item, decl, inside, op, typed, form,
        .inl ⟨phase, move, moved, rfl, held, ⟨x, kids⟩, spent, remaining⟩⟩

/-- At phase 0 the statement is read where the row is. -/
theorem opening_first {pt : SourcePt} (phase : pt.phase = 0) : opening pt = pt := by
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  rfl

/-- Every row that goes on after an operation reaches the next arrival. A
return or a failed propagation saves its value first, on either row. -/
theorem continuing_calls {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
    {f g : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    (known : CodeKnown R src) (parts : ∀ p q, PartsFollow (R.symbolic src) (R.derives src) p q)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    (here : Here R src made earlier s g strand fn s0 st inputs)
    (plain : made.Plain) (others : OthersKeep R src env made earlier)
    (expressions : EveryDescribed ExpressionsTake) (writes : WritesTake R src env start made earlier)
    (passes : PassesCall (R.symbolic src) (SPt.of g.point)) :
    OperationReturns R src m prior s f made earlier g store events ctl := by
  rcases continuing_routes h covered formed free known parts so reads ready arrives row noCall noJoin noHost here
    plain others expressions writes passes with done |
    ⟨ordinary, stmt, _, _, _, e, dc, targs, u, own, r, _, _, item, decl, inside, op, typed, form, rest⟩
  · exact done
  rcases rest with ⟨phase, move, moved, rfl, _, ⟨x, kids⟩, spent, remaining⟩ | ⟨phase, moved, rfl, remaining⟩
  · have listed : listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = none := by
      rw [phase, here.named]
      exact RootTypes.second_unstaged _ _ _ _
    rcases remaining with ⟨ret, one⟩ | ⟨passed, failed, decoded⟩
    · obtain ⟨pi, rd, fuel, opened, stmt, scope, read⟩ :=
        open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
          (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
      have path := decl
      rw [← here.named] at path
      have atRow := (here.row row.row ordinary).resolve_right (by simp [phase, afterPartMove])
      have shape : Code.rowAt (R.code src) g.point g.act =
          withExpr (R.params src) (R.source src) g.readAct (move.names g.point.pos ++ scopeAt fn g.point.pos)
            fuel e fun v => returningRow (R.params src) (R.source src) fn (opening g.point) g.readAct move.stmt [v] := by
        rw [atRow, opened.row, here.own, single_statement (pt := opening g.point) (pi := pi) rfl
          (by rw [stmt, ret]) (by rw [stmt, one]) path inside, stmt, scope, opened.fuels]
      have off := second_spent_names (spent.after_operation here.at_ row.row here.fn_ read item shape op
        (quiet_returning _ _ _ _ _ _ _))
      exact saved_return h covered formed free known parts so reads ready arrives row here plain others writes
        opened (by rw [stmt]; exact ret) (by rw [stmt]; exact one) decl inside op (by rw [stmt]; exact read)
        (by rw [stmt]; exact shape) off
    · obtain ⟨pi, rd, fuel, name, opened, stmt, isLet, form, noValue, current, binds, outcome, read, shape⟩ :=
        second_propagation_source h row.row here ordinary phase listed moved kids passed item decl inside typed
      have off := second_spent_names (spent.after_operation here.at_ row.row here.fn_ read item shape op
        (quiet_settling _ _ _ _ _ _ _ _ _))
      exact saved_failure h covered formed free known parts so reads ready arrives row here plain others writes
        opened (by rw [stmt]; exact isLet) (by rw [stmt]; exact form) (by rw [stmt]; exact noValue)
        (by rw [stmt]; exact current) (by rw [stmt]; exact item) (by rw [stmt]; exact binds) decl inside op
        outcome decoded (by rw [stmt]; exact read) (by rw [stmt]; exact shape) off
  have startRow : Code.rowAt (R.code src) g.point g.act =
      sourceRowOf (R.params src) (R.source src) posInfo g.point g.readAct := by
    rw [here.own]
    exact (here.row row.row ordinary).resolve_right (by simp [phase])
  rcases remaining with ⟨kind, one⟩ | ⟨kind, passed, failed, decoded⟩
  · obtain ⟨_, read, shape⟩ :=
      single_row here.caller here.fn_ here.stands phase moved kind one decl inside g.readAct
    obtain ⟨pi, opened⟩ := open_first (prm := R.params src) (sp := R.stateParams src) here.caller here.fn_
      here.stands phase (by simp [listStage_eq, kind, one]) moved
    have stmt := (opened.first phase).1
    exact saved_return h covered formed free known parts so reads ready arrives row here plain others writes
      opened (by rw [stmt]; exact kind) (by rw [stmt]; exact one) decl inside op (by rw [stmt]; exact read)
      (by rw [stmt, opening_first phase]; exact startRow.trans shape) (fun _ mem => nomatch mem)
  · obtain ⟨noValue, _, _, _, _, children, other, binds⟩ :=
      propagation_shape (grown_at h.reads here.mem here.stands) kind (form kind) passed
    obtain ⟨_, read, shape⟩ := propagating_source here.caller here.fn_ here.stands phase moved kind
      (form kind) noValue children other passed decl inside g.readAct
    obtain ⟨pi, opened⟩ := open_first (prm := R.params src) (sp := R.stateParams src) here.caller here.fn_
      here.stands phase (by simp [listStage_eq, kind]) moved
    have stmt := (opened.first phase).1
    have outcome := propagation_outcome h.reads here.mem (here.listed h.accepts h.reads).2.2
      here.stands kind passed decl typed
    exact saved_failure h covered formed free known parts so reads ready arrives row here plain others writes
      opened (by rw [stmt]; exact kind) (by rw [stmt]; exact form kind) (by rw [stmt]; exact noValue)
      (by rw [stmt]; exact passed) (by rw [stmt]; exact item) (by rw [stmt]; exact binds) decl inside op
      outcome decoded (by rw [stmt]; exact read)
      (by rw [stmt, opening_first phase]; exact startRow.trans shape) (fun _ mem => nomatch mem)

private theorem second_edge_member {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    {move : PartMove} {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat}
    (here : Here R src m prior s f strand fn s0 st inputs)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (opened : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel move.written
      (move.held.map fun x => binderName x.1 f.point.pos))
    (stmt : pi.stmt = move.stmt) {d : SymEdge (R.setting src)}
    (mem : d ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn (opening f.point) move.stmt rd fuel)
    (called : d.call ≠ none) :
    leaving f.point (move.held.map fun z => binderName z.1 f.point.pos) d ∈
      symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point := by
  have fine := Formed.stmtEdges_fine (f := fn) (pt := opening f.point) (R.params src)
    (R.stateParams src) (R.source src) move.stmt rd fuel
    (by simp [Formed.prodAt, opening, here.stands, Formed.partMove_prod moved])
    (Formed.partMove_binds (f := fn) here.stands moved)
  have source := (fine.2.1 d mem).1
  rw [← stmt] at mem
  exact opened.calls d mem source called

/-- A return on the held-operand row has the same machine result as the
local return. Its symbolic call appends the leaves of the held names. -/
theorem second_return_ends {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 expr : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st inputs)
    (others : OthersKeep R src env m prior)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {move : PartMove} (phase : f.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    (kind : move.stmt.prod = "return_stmt") (one : move.stmt.kids.filter (·.prod == "expr") = [expr])
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R src m s f dc.callee ts u own r)
    (spent : SecondSpent m s f move own) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, opened, stmt, scope, read⟩ :=
    open_second_read (sp := R.stateParams src) here.caller here.fn_ here.stands phase listed
      (second_choice here.stands here.named phase listed moved (here.listed h.accepts h.reads).1)
  have path := decl
  rw [← here.named] at path
  have atRow := (here.row row (fun _ eq => nomatch eq)).resolve_right (by simp [phase, afterPartMove])
  have shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct (move.names f.point.pos ++ scopeAt fn f.point.pos)
        fuel expr fun v => returningRow (R.params src) (R.source src) fn (opening f.point) f.readAct move.stmt [v] := by
    rw [atRow, opened.row, here.own, single_statement (pt := opening f.point) (pi := pi) rfl
      (by rw [stmt, kind]) (by rw [stmt, one]) path inside, stmt, scope, opened.fuels]
  have ran := row
  rw [shape] at ran
  obtain ⟨direct, returns⟩ := immediate_of_ret (pt := opening f.point) h.reads.places.releases here.named rfl ran
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [stmt] at nonempty
  have selected := single_edge (pt := opening f.point) rfl kind one decl inside nonempty
  rw [direct] at selected
  obtain ⟨d, mem, x, c, exit, called, empty, result⟩ := selected
  let gone := move.held.map fun z => binderName z.1 f.point.pos
  have member := second_edge_member here moved opened stmt mem
    (by rw [called]; exact Option.some_ne_none _)
  have item : (rowExprs move.stmt).head? = some expr := by simp [rowExprs, kind, one]
  have same := single_walk here.at_ row here.fn_ read item shape returns
  have eq := (same _ _ _ _ _ op).2.1
  have logged := row_logged (h.runsAt free (newest_reached ex)) here.ready here.at_ row
  refine single_ends_with_leaves (gone := gone) (c := { c with after := gone.map Act.leave })
    h covered formed known ex described walks here row member (x := x)
    (by simp only [leaving, called, exit]) (by simp [gone, leaving, called, empty]) rfl ?_ result same
  intro y hy
  have off := second_spent_names (f := f) (move := move) (m := m) (s := s) (events := events)
    (fun z hz => by rw [← eq]; simpa only [List.append_nil] using spent z hz [] (fun _ h => nomatch h)) y hy
  exact ⟨off.1, off.2, others, logged⟩

/-- The failed operation returns the enclosing error on this very row.
The saved operands leave after the error has been constructed. -/
theorem second_failure_ends {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 expr : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (plain : m.Plain)
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st inputs)
    (others : OthersKeep R src env m prior)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {move : PartMove} (phase : f.point.phase = afterPartMove)
    (moved : partMove? (scopeAt fn f.point.pos) s0.stmt = some move)
    {x rhs : Tree} (kids : RowKids x s0.stmt) (passed : propagated? move.stmt = some rhs)
    (item : (rowExprs move.stmt).head? = some expr)
    {dc : DeclaredCall (R.setting src)}
    (decl : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R src m s f dc.callee ts u own r)
    (typed : (R.setting src).typed r dc.decl.resultTy = true)
    (spent : SecondSpent m s f move own) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  have listed : listStage? (R.params src) (R.source src) f.point.fn s0.stmt f.point.phase = none := by
    rw [phase, here.named]
    exact RootTypes.second_unstaged _ _ _ _
  obtain ⟨pi, rd, fuel, name, opened, stmt, kind, form, noValue, current, binds, outcome, read, shape⟩ :=
    second_propagation_source h row here (fun _ eq => nomatch eq) phase listed moved kids passed item decl inside typed
  have ran := operation_continuation here.at_ row here.fn_ read item shape op
  obtain ⟨direct, failed, decoded, storeEq, eventsEq, result⟩ :=
    settled_failure (pt := opening f.point) h.reads.places.releases here.named rfl ran
  have nonempty := opened.some_ (here.listed h.accepts h.reads).1
  rw [stmt] at nonempty
  obtain ⟨d, mem, c, ty, tag, _, exit, called, typeEq, after, selected, _⟩ :=
    decoded_edge (pt := opening f.point) rfl kind form noValue current binds decl inside nonempty direct outcome decoded
  let gone := move.held.map fun z => binderName z.1 f.point.pos
  have member := second_edge_member here moved opened stmt mem
    (by rw [called]; exact Option.some_ne_none _)
  refine failure_ends (gone := gone) (c := { c with after := c.after ++ gone.map Act.leave })
    (x := { value := s!"{f.point.pos}.0 {"failed"}", info := .propagated tag })
    h covered formed known free so plain described walks others here row member
    (by simp only [leaving, called]; exact exit) (by simp only [gone, leaving, called])
    selected (congrArg (fun xs => xs ++ gone.map Act.leave) after) ?_ rfl ?_
  · refine second_spent_names (f := f) (move := move) (m := m) (s := s) (events := events) ?_
    intro z hz
    rw [← eventsEq]
    simpa only [List.append_nil] using spent z hz [] (fun _ h => nomatch h)
  · intro ts u' ev val called' _
    obtain ⟨_, sameStore, sameEvents, sameValue⟩ := called'.same op
    dsimp only
    rw [sameValue, typeEq]
    exact ⟨outcome, failed, decoded, sameStore.trans storeEq, sameEvents.trans eventsEq, result⟩

/-- A returning operation cannot be a join or a list item. The latter
writes a slot and jumps even when it is the last item. -/
theorem return_opening {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    (passes : PassesCall (R.symbolic src) (SPt.of f.point)) :
    ∃ stmt rd fuel written expr, CallPoints.At R src f.point fn stmt rd fuel written ∧ RowCall stmt expr := by
  obtain ⟨q, before, info, after, into⟩ := passes
  rcases CallPoints.call_at h.reads here.caller into with five | listed | transfer | opening
  · have no := returning_not_join here row
    rw [SPt.of_plain here.caller] at no
    exact (no five).elim
  · obtain ⟨other, mem, _, ⟨named, _, t, xs, i, second, at_, stage⟩, _⟩ := listed
    have eq := Formed.same_of_nodup_map h.reads.functionKeys other mem fn here.mem (named.symm.trans here.named)
    subst other
    cases here.stands.symm.trans at_
    have pass : PassesCall (R.symbolic src) (SPt.of f.point) := ⟨q, before, info, after, into⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, read, head, decl, inside, _⟩ :=
      return_operation h covered formed so.execution described walks here pass row
    have jump := (stage_operation h here pass stage row (fun _ eq => nomatch eq) read head decl inside).1
    cases jump
  · obtain ⟨other, _, _, _, _, _, _, call⟩ := transfer
    have eq := Option.some.inj (call.found.symm.trans here.fn_)
    subst other
    obtain ⟨_, _, _, _, _, _, _, _, _, read, head, decl, _⟩ :=
      return_operation h covered formed so.execution described walks here ⟨q, before, info, after, into⟩ row
    exact (call.no_operation read head decl).elim
  · obtain ⟨other, stmt, rd, fuel, written, point, x, _, called, _⟩ := opening
    have eq := Option.some.inj (point.found.symm.trans here.fn_)
    subst other
    exact ⟨stmt, rd, fuel, written, x, point, called⟩

/-- Recover the operation from the returning row itself. Both kinds of
exit use that row, including when the operands were held earlier. -/
theorem opening_ends {R : Reader} {src : SourceProgram}
    {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
    {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 stmt expr : Tree}
    {st : State (R.setting src)} {inputs : SValuation → Prop}
    (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R src)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (plain : m.Plain)
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (here : Here R src m prior s f strand fn s0 st inputs)
    (others : OthersKeep R src env m prior)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    (passes : PassesCall (R.symbolic src) (SPt.of f.point))
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (point : CallPoints.At R src f.point fn stmt rd fuel written) (called : RowCall stmt expr)
    (kind : stmt.prod = "return_stmt" ∨ ∃ rhs, propagated? stmt = some rhs) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  obtain ⟨_, _, _, read, _⟩ := point.row
  obtain ⟨tree, scope, n, e, dc, ts, u, own, r, actual, item, decl, inside, op, typed⟩ :=
    return_operation h covered formed so.execution described walks here passes row
  have same := congrArg Prod.fst (Option.some.inj (actual.symm.trans read))
  change tree = stmt at same
  subst tree
  obtain ⟨_, callKids, _⟩ := RootTypes.declared_decl decl
  have matched := HeldReferences.row_first point.one called item callKids
  subst expr
  have form := fun k => opening_let_form here point k called decl inside row (fun _ eq => nomatch eq)
  have route : (stmt.prod = "return_stmt" ∧ stmt.kids.filter (·.prod == "expr") = [e]) ∨
      ∃ rhs, propagated? stmt = some rhs := by
    rcases kind with ret | prop
    · obtain ⟨x, one⟩ := ObjectRows.call_exprs called ret
      have eq : x = e := by simpa [rowExprs, ret, one] using item
      exact .inl ⟨ret, eq ▸ one⟩
    · exact .inr prop
  rcases opening_source h.accepts h.reads h.laws here passes point with ⟨phase, moved, rfl⟩ |
    ⟨phase, move, moved, rfl, _⟩
  · rcases route with ⟨ret, one⟩ | ⟨rhs, passed⟩
    · exact ordinary_return_ends h covered formed known so.execution described walks here row phase
        ret one decl inside moved
    have isLet : s0.stmt.prod = "let_stmt" := by
      refine Classical.byContradiction fun other => ?_
      have no := row_unpropagated h.reads here.mem here.stands other
      rw [RootTypes.rowStmt_none moved, passed] at no
      cases no
    have first := (propagation_shape (grown_at h.reads here.mem here.stands) isLet (form isLet) passed).2.1
    obtain rfl := Option.some.inj (first.symm.trans item)
    exact propagation_return_ends h covered formed known free so plain described walks others here row passes
      phase isLet (form isLet) passed decl inside moved
  · obtain ⟨x, kids⟩ := second_operation_kids h.reads here.mem here.stands moved called form
    have listed : listStage? (R.params src) (R.source src) fn.name s0.stmt f.point.phase = none := by
      rw [phase]
      exact RootTypes.second_unstaged _ _ _ _
    have spent : SecondSpent m s f move own := by
      intro name member suffix quiet
      have recording := ExitHistory.recording (h.runsAt free (newest_reached so.execution)).source
      exact second_operation_spent h here listed op moved kids member recording quiet
    rcases route with ⟨ret, one⟩ | ⟨rhs, passed⟩
    · exact second_return_ends h covered formed known free so.execution described walks here others row
        phase moved ret one decl inside op spent
    · exact second_failure_ends h covered formed known free so plain described walks here others row
        phase moved kids passed item decl inside op typed spent

end Kernel.DescribeProof.InPlaceCalls
