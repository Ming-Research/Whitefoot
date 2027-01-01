module

public import Whitefoot.DescribeProof.WaysKept.CallActs
public import Whitefoot.DescribeProof.InPlaceStore
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.ClauseReads.Joined
public import Whitefoot.DescribeProof.Forms.Params
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.DescribeProof.ClauseReads.RootsLeft
public import Whitefoot.DescribeProof.InPlaceWay
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.InPlaceSteps
public import Whitefoot.DescribeProof.Forms.Routes
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.StateProof.MeasuresBack

/-!
# The exit of a row that calls an operation (#2192)

A call on an exit edge has two transfers. The first stops at the
operation result. The second takes the remaining acts to the exit,
including the construction of a propagated failure when present.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st : State (R.setting src)} {inputs : SValuation → Prop}

theorem operation_exit (h : Here R src m prior s f strand fn s0 st inputs)
    (accepts : R.Accepts src) (reads : R.Reads src)
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c) :
    SymCode.into (R.symbolic src) e.callPoint = .continuation (SPt.of f.point) e.acts c.info [] ∧
    ∃ y ∈ (R.symbolic src).exits, { y.point with tag := "" } = SPt.of f.point ∧ y.value = x.value ∧
      SymCode.into (R.symbolic src) y.point = .step e.callPoint c.after := by
  obtain ⟨hf, source, listed, live⟩ := edge_reached accepts reads h.caller h.state h.fn_ mem
  have ending : e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) fn := by
    refine List.mem_filter.2 ⟨?_, live⟩
    rw [fnEdges_eq]
    exact List.mem_filter.2 ⟨listed, by rw [leaves]; rfl⟩
  let y : ExitPoint (R.setting src) :=
    { point := { SPt.of e.src with tag := s!"exit {e.k}" }, value := x.value, info := x.info,
      arrive := e.arrive none }
  let steps : List (SPt × Into (R.setting src) SPt) :=
    [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info []), (y.point, .step e.callPoint c.after)]
  have made : e.exitPoints = some (steps, y) := by
    unfold SymEdge.exitPoints
    rw [leaves, called]
    rfl
  have into : ∀ p i, (p, i) ∈ steps → SymCode.into (R.symbolic src) p = i := by
    intro p i step
    refine into_entry (table_nodup R src reads) ?_
    rw [symbolic_table]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).table
    obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads fn hf
    rw [table, buildFn_table _ _ _ fn settled entry]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, step⟩)
  rw [← source]
  refine ⟨into _ _ List.mem_cons_self, y, ?_, ?_, rfl, into _ _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rw [symbolic_exits]
    refine List.mem_flatMap.2 ⟨fn, hf, ?_⟩
    show _ ∈ (partOf R src fn).exits
    obtain ⟨settled, exits⟩ := part_exits R src fn
    obtain ⟨sig, entry, _⟩ := reads.entry fn hf
    rw [exits]
    unfold buildFn
    rw [entry]
    exact List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, rfl⟩
  · have plain : e.src.caller = none := by rw [source]; exact h.caller
    dsimp only [y]
    rw [SPt.of_plain plain]

theorem returning_not_join (h : Here R src m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs)) :
    (SPt.of f.point).phase ≠ 5 := by
  intro five
  rw [SPt.of_plain h.caller] at five
  have ran := row
  rw [source_at_join h.caller five] at ran
  unfold sourceRowOf at ran
  obtain ⟨_, _, eq⟩ := sourceRow_joins five ran
  cases eq

/-- At the last row the operation has only owned operands. Its clauses
can therefore be read directly, without the later machine required by
ReturnReadsOf. The current row is last in the history through itself. -/
theorem direct_arguments {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ex : Execution (R.started src start received) env (m :: prior))
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (h : Here R src m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of f.point) before info after) :
    ∃ a1 : ArrivalAt (R.setting src), ∃ args own r targs params result,
      let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
      ArgumentsAt R src m prior s f q before info after st inputs a1 args ∧
      CalledInPlace R src m s f info.callee targs a1.store own r ∧
      EdgeFrom R src m prior s f (callContinuation (R.setting src) (st.applyAll before) info) a2
        (FromCall (st.applyAll before) info a1 a2 (.owned r) args) ∧
      ResultGiven R src info a1 a2 params result ∧ result.held = .owned r ∧
      (∃ d, (R.stateParams src).declared info.callee = some d ∧ (R.setting src).typed r d.resultTy = true) ∧
      ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
        CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result ∧
        ReturnArgs (R.setting src) (st.applyAll before) info v params := by
  have five := returning_not_join h row
  have current : CallRow R src (m :: prior) s f.readAct m prior f strand store events (.ret rs) := by
    refine ⟨⟨[], rfl⟩, h.ready, rfl, ?_, h.at_, row⟩
    intro n later sub longer
    have le := sub.length_le
    simp only [List.length_cons] at le
    omega
  obtain ⟨_, a1, args, given⟩ := walks.calls.calls described s f strand h.ready h.at_ q before info after
    st inputs into h.state h.walked store events (.ret rs) row rfl
  obtain ⟨a1, args, unmarked, given⟩ := FormsProof.arguments_unmarked given rfl
  have at_ : ArgumentsAt R src m prior s f q before info after st inputs a1 args :=
    ⟨into, h.state, h.walked, given.1, given.2.1, given.2.2.1, given.2.2.2.1, h.started, unmarked⟩
  obtain ⟨own, r, targs, ws, op, valid, ran, each⟩ := given.2.2.2.2.2
  obtain ⟨listed, owed⟩ := continuation_given pr.accepts pr.reads into five
  obtain ⟨refs, params, result, kept, held, post⟩ :=
    kept_with_refs (prior := m :: prior) pr.static covered ex ⟨[], rfl⟩ current
      (fun _ _ _ _ eq => nomatch eq) (fun _ _ eq => nomatch eq)
      at_ listed owed op ran each
  refine ⟨a1, args, own, r, targs, params, result, at_, op,
    .called q before after info st inputs args a1 targs own r into h.state
      ⟨_, h.walked.traced, .inl rfl⟩ at_.taken op valid refs, post, held, ?_, ?_⟩
  · obtain ⟨d, decl, _, _, ty⟩ := listed.contract
    obtain ⟨value, isValue, typed⟩ := post.typed.2.2
    cases held.symm.trans isValue
    exact ⟨d, decl, ty ▸ typed⟩
  intro v hv cov
  have passed := kept.given v hv cov
  refine ⟨kept.call v hv cov ?_, passed⟩
  have good := ClauseReads.continuation_formed (formed R src pr.accepts pr.reads) into h.state
  let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
  have stand := ClauseReads.constants_after pr.reads ex (made := m) List.mem_cons_self
    (a := R.reading src m prior s f) (a2 := a2) rfl at_.taken hv kept.same.2.2.2
  refine ClauseReads.return_available_values pr.laws (fun x ty k hk => (pr.reads.constants x ty k hk).1)
    (ClauseReads.returnShape_of good) good passed post.typed stand ?_
  cases kept.ended <;> assumption

/-- Resolve the expression in the source frame independently of whether
the operation exits the frame or continues to another row. -/
private theorem operation_read (h : Here R src m prior s f strand fn s0 st inputs)
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (op : CalledInPlace R src m s f callee targs u own r)
    (typedAt : ∃ d, (R.stateParams src).declared callee = some d ∧ (R.setting src).typed r d.resultTy = true) :
    ∃ stmt scope fuel expr dc targs u own r,
      statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel) ∧
      (rowExprs stmt).head? = some expr ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc ∧
      dc.endsRow = false ∧ CalledInPlace R src m s f dc.callee targs u own r ∧
      (R.setting src).typed r dc.decl.resultTy = true := by
  obtain ⟨d, declared, typed⟩ := typedAt
  have actual := op
  obtain ⟨_, _, stmt, scope, fuel, expr, _, _, named, read, item, ⟨dc, decl, inside, same, _⟩, _⟩ := actual
  cases h.fn_.symm.trans named
  rw [h.named] at decl
  rw [← same] at declared op
  cases declared.symm.trans (CallEdges.declared_of decl)
  exact ⟨stmt, scope, fuel, expr, dc, targs, u, own, r, read, item, decl, inside, op, typed⟩

open RootsLive ReadyArrivalsProof in
/-- An arrival in the activation of this call excludes an immediate
return and a self-tail transfer. The strand can have run other rows
between these machines, so use retirement through the entire suffix. -/
theorem continuing_control {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl) :
    (∀ rs, ctl ≠ .ret rs) ∧ ∀ entry args rel, ctl ≠ .tail entry args rel := by
  obtain ⟨n, sub, step, _, changed⟩ := left_by h ex ready arrives row
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have from_ := RootsLive.step_from (R := w.realized src env start received) (h.suffix ex sub).landed reach row.running step
  have own : g.act = f.act :=
    ((Others.read_ready (h.earlier ex row.before).toLandsAt row.ready).symm.trans row.own).trans
      (Others.read_ready h ready)
  have acts : Acts m s g.act := by
    obtain ⟨_, now, at_, _, _, mode, callers, top⟩ := ready
    exact ⟨now, f, callers, at_, mode, top, own.symm⟩
  have live := ready.1
  have alive : ¬ Retired n s g.act := fun gone =>
    Retired.apart (R := w.realized src env start received) h.landed.arrived (newest_reached ex)
      (Retired.since (R := w.realized src env start received) gone prior m ex h.landed sub live) acts
  obtain ⟨_, old, found, _, pending, mode, callers, frames⟩ := id row.ready
  have same := Option.some.inj (row.running.symm.trans found)
  subst old
  have numbered : FrameStep.Allocated n g.act := by
    refine allocated_step (R := w.realized src env start received) (from_ := .strand s) reach step
      ((FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))).acts _ ?_)
    exact frameActivationsExist _ _ (R.started src start received) env made s strand reach row.running g
      (by rw [frames]; exact List.mem_cons_self)
  have res : (w.realized src env start received).result made strand g = .ok store events ctl := row.row
  constructor
  · rintro rs rfl
    exact alive ((LeftNode.row_returns from_ pending mode frames res changed).imp_right
      fun gone => ⟨numbered, .inl gone⟩)
  · rintro entry args rel rfl
    exact alive (.inr ⟨numbered, .inr (LeftNode.row_tails from_ pending mode frames res)⟩)

/-- Read the actual result before choosing a continuing branch. The
witness of PassesCall is used only for the arguments. The chosen edge
will supply its own continuation to operation_goes_on. -/
theorem continuing_operation {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (expressions : EveryDescribed ExpressionsTake)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (noCall : ∀ entry given dests resume, ctl ≠ .call entry given dests resume)
    (noJoin : ∀ dest next, ctl ≠ .joinOne dest next)
    (noHost : ∀ host args waits dest writes next, ctl ≠ .host host args waits dest writes next)
    (h : Here R src made earlier s g strand fn s0 st inputs)
    (call : PassesCall (R.symbolic src) (SPt.of g.point)) :
    ∃ stmt scope fuel expr dc targs u own r,
      statementRead (R.params src) (R.source src) fn g.point = some (stmt, scope, fuel) ∧
      (rowExprs stmt).head? = some expr ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc ∧
      dc.endsRow = false ∧ CalledInPlace R src made s g dc.callee targs u own r ∧
      (R.setting src).typed r dc.decl.resultTy = true := by
  have landed := pr.lands free so.execution
  obtain ⟨five, evaluates, _⟩ := row_in_place landed covered so ready arrives row noJoin call
  obtain ⟨q, before, info, after, into⟩ := call
  obtain ⟨_, _, _, _, _, take⟩ := ListCalls.call_inputs pr free covered expressions so row
  obtain ⟨_, _, at_, given⟩ := take q before info after into evaluates
  have noEnd := ListCalls.not_ended pr free so.execution ready arrives row
  obtain ⟨_, _, _, op, _, _, _, _, _, _, held, post⟩ :=
    returned landed covered so row noCall noJoin noHost noEnd at_ given
  apply operation_read h op
  obtain ⟨d, decl, _, _, ty⟩ := (continuation_given pr.accepts pr.reads into five).1.contract
  obtain ⟨value, isValue, typed⟩ := post.typed.2.2
  cases held.symm.trans isValue
  exact ⟨d, decl, ty ▸ typed⟩

/-- Obtain the operation's typed value before choosing an exit edge.
In particular a propagation can use this value to determine its tag. -/
theorem return_operation {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (ex : Execution (R.started src start received) env (m :: prior))
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (h : Here R src m prior s f strand fn s0 st inputs)
    (call : PassesCall (R.symbolic src) (SPt.of f.point))
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs)) :
    ∃ stmt scope fuel expr dc targs u own r,
      statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel) ∧
      (rowExprs stmt).head? = some expr ∧
      declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name expr = some dc ∧
      dc.endsRow = false ∧ CalledInPlace R src m s f dc.callee targs u own r ∧
      (R.setting src).typed r dc.decl.resultTy = true := by
  obtain ⟨q, before, info, after, into⟩ := call
  obtain ⟨_, _, _, _, _, _, _, _, op, _, _, _, typed, _⟩ :=
    direct_arguments pr covered formed ex described walks h row into
  exact operation_read h op typed

/-- The symbolic outcome binding is the only extra store root on a
direct failure. References held at entry reach outside this activation,
including every element of a range. The history is the actual row's. -/
theorem failure_end_reads {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed}
    (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) {last : ArrivalAt (R.setting src)} {store : Store}
    {events : List RowEvent} {tmp : String} {r : Owned}
    (entry : last.entry = (R.reading src m prior s f).entry)
    (places : last.place = (R.reading src m prior s f).place)
    (saved : last.store = store.setRoot (.binding f.readAct tmp) (some (.owned r)))
    (history : last.history = R.history src (m.emit s (events.map RowEvent.toEvKind)).trace) :
    R.EndReads src f.act f.point.fn last (R.reading src m prior s f) (m.afterRow s store events) := by
  have lands := pr.lands free so.execution
  have outside := EntryRecords.reading_outside lands (EntryRows.noTransfer_before lands covered so)
    so.execution ready
  refine ⟨entry, fun q sig into _ x param => ⟨congrFun places x, ?_⟩⟩
  intro p held loc got refers
  obtain ⟨g, mem, _, declared⟩ := ClauseReads.entry_declared pr.reads into
  obtain ⟨sig', found, _, params, _⟩ := pr.reads.entry g mem
  obtain rfl := Option.some.inj (declared.symm.trans found)
  have own := (FormsProof.params_own pr.reads mem x (params ▸ param)).1
  rw [places, reading_place own] at loc
  cases loc
  rw [entry] at got
  have targets : held.targets = some (heldPlaces held) := by
    cases held with
    | owned v => exact absurd rfl (refers v)
    | ref | range => rfl
  have apart := (outside x held _ got targets).1
  refine ⟨fun target selected => ?_, by rw [history, afterRow_events]⟩
  have off := outside_root (List.all_eq_true.1 apart target selected) tmp
  rw [saved, Machine.afterRow_store]
  unfold Store.get?
  rw [Store.root?_setRoot_other _ _ off]

/-- An exit places the suffix on a step from the call point. Formation
there uses the state recorded at that point, including readMeasures.
The continuation itself has an empty suffix. -/
theorem exit_suffix_formed (accepts : R.Accepts src) (reads : R.Reads src)
    {q p : SPt} {acts : List (Act (R.setting src))} {state : State (R.setting src)}
    (step : SymCode.into (R.symbolic src) p = .step q acts)
    (atCall : R.stateAt src q = some state) :
    state.actsFormed acts = true := by
  by_cases empty : acts = []
  · subst acts
    rfl
  have mem := HeaderCounters.into_mem step (fun eq => empty (Into.step.inj eq).2)
  have listed := listed_transfer (R.symbolic src) (R.derives src) (p := q) (acts := acts)
    (.inl ⟨_, mem, List.mem_singleton.2 rfl⟩)
  have found : (statesOf (R.symbolic src) (R.derives src)).lookup q = some state := atCall
  rw [found] at listed
  exact transfers_formed R src accepts reads q state acts listed

/-- The operation and the remaining acts share a row. The continuation
receives the prefix history, while the exit reads the whole row. -/
theorem direct_ends (h : Here R src m prior s f strand fn s0 st inputs)
    (laws : StateLaws (R.setting src)) (accepts : R.Accepts src) (reads : R.Reads src)
    {store : Store} {events own : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c)
    {a1 last : ArrivalAt (R.setting src)} {args out : SValuation → Prop} {targs : List String} {r : Owned}
    (taken : ActsTaken (R.setting src) st e.acts (R.reading src m prior s f) a1 inputs args)
    (op : CalledInPlace R src m s f c.info.callee targs a1.store own r)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (held : result.held = .owned r)
    {state : State (R.setting src)} (atCall : R.stateAt src e.callPoint = some state)
    (wf : state.WellFormed = true) :
    let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
    ResultGiven R src c.info a1 a2 params result →
    (∀ v, args v → CoversUnder (R.setting src) (st.applyAll e.acts) a1 v →
      CallReturned (R.setting src) (st.applyAll e.acts) c.info v a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll e.acts) c.info v params) →
    ActsTaken (R.setting src) state c.after a2 last (FromCall (st.applyAll e.acts) c.info a1 a2 (.owned r) args) out →
    R.EndReads src f.act f.point.fn last (R.reading src m prior s f) (m.afterRow s store events) →
    (∀ v, out v → CoversUnder (R.setting src) (state.applyAll c.after) last v →
      contentIn (evalAll (R.setting src) v (state.applyAll c.after)) ((state.applyAll c.after).canon x.value) =
        some (.owned (packResults rs))) →
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  intro a2 given returned suffix kept value
  obtain ⟨into, y, there, point, same, step⟩ := operation_exit h accepts reads mem leaves called
  refine ⟨y, there, point, last, out, .inr ?_, kept, ?_⟩
  · refine ⟨strand, store, events, h.ready, h.at_, row, rfl, inputs, e.callPoint, e.acts, c.info,
      st, a1, args, targs, own, r, h.walked.traced, into, h.state, taken, op, op.first h.at_ row, ?_,
      c.after, state, step, atCall, suffix⟩
    refine .mk _ _ _ [] _ _ _ _ _ _ _ _ _ params result into h.state taken returned
      given.typed given.posts given.invariants ?_
    rw [held]
    exact .nil _ _ _
  · intro final atExit v holds covers
    have made := state_made (Formed.ordered R src accepts reads) atExit
    rw [step] at made
    have made : ((R.stateAt src e.callPoint).map (·.applyAll c.after)).map State.readMeasures = some final := made
    rw [atCall] at made
    obtain rfl : (state.applyAll c.after).readMeasures = final := Option.some.inj made
    rw [same]
    have formed := exit_suffix_formed accepts reads step atCall
    have good := (StateProof.Identities.acts_ok laws c.after state wf formed).2
    exact (Grows.measures laws good).holds (fun _ _ => rfl)
      (value v holds (StateProof.Extend.measured_covers laws good covers))

/-- Replay the same operation at a continuation selected by its row.
This does not require a successor machine, so the direct exit uses it too. -/
theorem operation_continuation {stmt e : Tree} {fuel : Nat}
    {store : Store}
    {events : List RowEvent} {ctl : Control SourcePt} {scope : List (String × String)}
    {resume : Held → Row SourcePt} (found : m.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events ctl)
    (resolved : (R.source src).fn? f.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some e)
    (shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel e resume)
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R src m s f callee targs u own r) :
    execRow strand.reach (resume (.owned r)) u own = .ok store events ctl := by
  obtain ⟨_, _, _, _, _, _, _, found', resolved', read', item', _, _, walk⟩ := called
  cases found.symm.trans found'
  cases resolved.symm.trans resolved'
  cases read.symm.trans read'
  cases item.symm.trans item'
  rw [shape, walk _ [], List.nil_append] at row
  exact row

/-- If the continuation returns the operation's value immediately, the
operation's events and store already account for the whole row. -/
theorem single_walk {store : Store} {events : List RowEvent} {rs : List Owned}
    (found : m.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {stmt expr : Tree} {scope : List (String × String)} {fuel : Nat} {k : Held → Row SourcePt}
    (named : (R.source src).fn? f.point.fn = some fn)
    (read : statementRead (R.params src) (R.source src) fn f.point = some (stmt, scope, fuel))
    (item : (rowExprs stmt).head? = some expr)
    (shape : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct scope fuel expr k)
    (returns : ∀ r, k (.owned r) = .finish (.ret [r])) :
    ∀ callee targs u own r, CalledInPlace R src m s f callee targs u own r →
      u = store ∧ own = events ∧ rs = [r] := by
  intro callee targs u own r called
  have done := operation_continuation found row named read item shape called
  rw [returns, execRow] at done
  cases done
  exact ⟨rfl, rfl, rfl⟩

open StateProof in
/-- The exit suffix removes only roots. No further machine history
is needed when each leave already agrees with the return trace. -/
theorem direct_leaves {σ : StateSetting} {S : State σ} {b : ArrivalAt σ} (gone : List String)
    (each : ∀ x ∈ gone, historyLeft S b b x = true) (prior : SValuation → Prop) :
    ∃ out, ActsTaken σ S (gone.map Act.leave) b b prior out := by
  induction gone generalizing S prior with
  | nil => exact ⟨prior, .nil _ _ _⟩
  | cons x xs ih =>
    obtain ⟨out, rest⟩ := ih (S := S.leave x) (fun y mem =>
      List.all_eq_true.2 fun r hr => List.all_eq_true.1 (each y (List.mem_cons_of_mem _ mem))
        r (mem_leave.1 hr).1) (FromAct S (.leave x) b b prior)
    refine ⟨out, .cons _ _ _ b b b prior out (permit := .ordinary trivial) ?_ rest⟩
    refine fun v _ _ => ⟨[], fun _ _ => rfl, rfl, fun n mem absent => ?_, each x List.mem_cons_self⟩
    have known : S.has n.name = true := has_of_mem (show n ∈ S.nodes from mem)
    rw [known] at absent
    cases absent

/-- A symbolic temporary may have been written since the operation.
Only references read from the store at the cut need a trace record. -/
theorem exit_spent_history {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (known : CodeKnown R src) (h : Here R src m prior s f strand fn s0 st inputs)
    (others : OthersKeep R src env m prior)
    {a b : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    {q : SPt} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (at_ : ArgumentsAt R src m prior s f q before info [] st inputs a args)
    {events : List RowEvent}
    (logged : ExitHistory.Logged a.store (m.afterRow s a.store events).trace)
    (place : b.place = a.place) (history : b.history = R.history src (m.afterRow s a.store events).trace)
    (kept : ∀ p v, b.store.get? p = some v → v.targets.isNone = false → a.store.get? p = some v)
    {T : State (R.setting src)}
    (roots : RootsFrom (callContinuation (R.setting src) (st.applyAll before) info).readMeasures T)
    {y : String} (plain : referentBinding y = none)
    (off : Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct y)) :
    historyLeft T b b y = true := by
  obtain ⟨_, pre, good, _⟩ := Arrivals.continuation_formed pr.accepts pr.reads known at_
  have operands := (WaysKept.call_operands pr.reads at_.into).operands
  have cov := acts_covered pr.laws at_.taken h.wellFormed pre h.admits
  have refs := eaten_references at_.taken operands cov.2
  have bound : RefsLast st f.readAct (m.afterRow s a.store events).trace a := by
    refine Arrivals.placed_refs_of_get logged (fun _ _ _ _ => rfl) ?_
    intro z member p loc v get ref
    rw [at_.place] at loc
    exact others.placed s f h.ready st h.state z member p loc (.inr ⟨v, refs p v get ref, ref⟩)
  have current : RefsLast st f.readAct (m.afterRow s a.store events).trace b := by
    intro z member p loc v get ref
    rw [place] at loc
    exact bound z member p loc v (kept p v get ref) ref
  refine spent_history_left ?_ current (fun _ => by rw [history]; exact (pr.validity _ _).1) ?_ ?_
  · exact (caller_roots pr.laws operands.rootless cov.1 good).trans
      ((FormsProof.RootsFrom.same (readMeasures_kept
        (callContinuation (R.setting src) (st.applyAll before) info)).roots).trans roots)
  · rw [place, at_.place]
    exact reading_place plain
  · rw [afterRow_events]
    exact off

/-- A direct return removes held operands after the measured call.
Their reference exclusions are checked against the actual row events. -/
theorem single_ends_with_leaves {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (h : Here R src m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c)
    {gone : List String} (suffix : c.after = gone.map Act.leave)
    (spent : ∀ x ∈ gone, referentBinding x = none ∧
      Unselected (m.emit s (events.map RowEvent.toEvKind)).trace (.binding f.readAct x) ∧
      OthersKeep R src env m prior ∧ ExitHistory.Logged store (m.afterRow s store events).trace)
    (name : x.value = c.info.result)
    (same : ∀ callee targs u own r, CalledInPlace R src m s f callee targs u own r →
      u = store ∧ own = events ∧ rs = [r]) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  obtain ⟨into, _, _, _, _, step⟩ := operation_exit h pr.accepts pr.reads mem leaves called
  obtain ⟨a1, args, own, r, targs, params, result, at_, op, _, post, held, _, returned⟩ :=
    direct_arguments pr covered formed ex described walks h row into
  obtain ⟨eqStore, eqEvents, eqResult⟩ := same _ _ _ _ _ op
  subst store events rs
  obtain ⟨state, before, good, _⟩ := Arrivals.continuation_formed pr.accepts pr.reads known at_
  have wf := (StateProof.Identities.acts_ok pr.laws e.acts st h.wellFormed before).2
  have well := (StateProof.Extend.callContinuation_wf pr.laws (StateProof.Extend.wellFormed_iff.1 wf) good).2.wellFormed
  have more := Grows.measures pr.laws well
  let a2 := { a1 with history := R.history src (m.afterRow s a1.store own).trace }
  let vs := FromCall (st.applyAll e.acts) c.info a1 a2 (.owned r) args
  let S := callContinuation (R.setting src) (st.applyAll e.acts) c.info
  have full := exit_suffix_formed pr.accepts pr.reads step state
  have each : ∀ x ∈ gone, historyLeft S.readMeasures a2 a2 x = true := by
    intro y hy
    obtain ⟨plain, off, others, logged⟩ := spent y hy
    exact exit_spent_history (b := a2) pr known h others at_ logged rfl rfl
      (fun _ _ get _ => get) (.same rfl) plain off
  obtain ⟨out, taken⟩ := direct_leaves gone each vs
  rw [← suffix] at taken
  refine direct_ends h pr.laws pr.accepts pr.reads row mem leaves called at_.taken op held state more.two
    (last := a2) (out := out) post returned taken ?_ ?_
  · refine ⟨at_.entry, fun _ _ _ _ x _ => ⟨congrFun at_.place x, fun _ _ _ _ _ => ⟨?_, rfl⟩⟩⟩
    intro q _
    exact congrArg (fun t : Store => t.get? q) (Machine.afterRow_store m s a1.store own).symm
  · rw [name]
    refine FormsProof.value_kept pr.laws taken more.two full ?_ ?_
    · intro act member
      rw [suffix] at member
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 member
      rfl
    intro v hv _
    have val := hv.2.1
    rw [← (ResultDeclaration.result_type pr.laws wf good).1] at val
    exact more.holds (fun _ _ => rfl) val

/-- A sole returned operation with no cleanup. Reading measures at the
continuation preserves the result node, and the last arrival reads the
same entry and parameter places as the row that called the operation. -/
theorem single_ends {w : Witness R} {permits : HostPermits} {env : Env}
    {start : EntryStart} {received : start.Formed} (pr : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R src)
    (ex : Execution (R.started src start received) env (m :: prior))
    (described : R.Described src env start (m :: prior)) (walks : ExpressionsTake R src env start m prior)
    (h : Here R src m prior s f strand fn s0 st inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs))
    {e : SymEdge (R.setting src)} {x : SymExit} {c : SymCall (R.setting src)}
    (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c)
    (empty : c.after = []) (name : x.value = c.info.result)
    (same : ∀ callee targs u own r, CalledInPlace R src m s f callee targs u own r →
      u = store ∧ own = events ∧ rs = [r]) :
    R.EndsAt src m prior s f rs (m.afterRow s store events) := by
  exact single_ends_with_leaves (gone := []) pr covered formed known ex described walks h row mem leaves
    called empty (fun _ mem => nomatch mem) name same

end Kernel.DescribeProof.InPlaceCalls
