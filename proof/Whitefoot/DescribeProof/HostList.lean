module

public import Whitefoot.DescribeProof.HeldCalls
public import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
public import Whitefoot.DescribeProof.HostResultHistory
public import Whitefoot.DescribeProof.ListCallsFill
public import Whitefoot.DescribeProof.ReturnSlots

/-! # Receiving a host result as one item of a return list -/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof
open _root_.Kernel.DescribeProof.Formed (liveEdges walkLeaves)

private theorem production_log {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd) :
    let t := (made.emit s (events.map RowEvent.toEvKind)).trace
    FrameSteps.Quiet act t atEnd.trace ∧ t.toList <+: atEnd.trace.toList := by
  have sub := List.suffix_cons m prior
  have reach := newest_reached (execution_suffix (m :: prior) made earlier ex (row.before.trans sub))
  have reached := (h.runsAt free reach).owned.1
  have quiet := WaysKept.host_quiet h free ex sub row host wrote
  have calls : (Control.host fn args waits dest writes next).Calls := trivial
  have first := FrameSteps.row_unbound (R := (w.realized src env start received).run) (u := store)
    reached s (WaysKept.calls_bind_none calls row.row) act
  obtain ⟨new, eq⟩ := HeldReferences.host_logs h free ex (List.suffix_refl _) row
    (ExitHistory.recording reached) wrote
  rw [afterRow_events] at first eq
  exact ⟨fun y => (quiet y).trans (first y).symm, new, eq⟩

/-- The host adds no binding for the caller. Transport the exclusion
of spent operands from the end of the row through the actual production. -/
theorem host_operand_left {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd)
    {S : State (R.setting src)} {b : ArrivalAt (R.setting src)} {x : String}
    (placed : b.place x = some (.binding act x))
    (history : b.history = R.history src atEnd.trace)
    (refs : RefsLast S act atEnd.trace b)
    (spent : ∀ r i ts base, lastBind (made.emit s (events.map RowEvent.toEvKind)).trace r = some (i, ts, base) →
      refValid (made.emit s (events.map RowEvent.toEvKind)).trace r = true →
      ∀ q : Place, q ∈ ts ∨ q ∈ base.places → q.root ≠ .binding act x) :
    historyLeft S b b x = true := by
  obtain ⟨quiet, new, eq⟩ := production_log h free ex row host wrote
  refine held_history_after_call (made := made) (s := s) (events := events) (new := new)
    h.validity placed history refs quiet spent ?_
  rw [← FrameStep.trace_toList_append] at eq
  have roundtrip (a : Array Event) : a.toList.toArray = a := by simp
  simpa only [roundtrip] using congrArg List.toArray eq.symm

/-- The caller can release a spent operand after delivery. A wait
and the result write cannot rebind a reference to that operand. -/
theorem host_unselected {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd)
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    (mine : act.1 = s) {x : Root}
    (away : Unselected (made.emit s (events.map RowEvent.toEvKind)).trace x) :
    OwnUnselected m.trace act x := by
  obtain ⟨quiet, logs⟩ := production_log h free ex row host wrote
  intro y i ts base last valid q sel
  have read : Readable id s strand.holding (.binding act y) := mine
  rw [delivery.last read, quiet y] at last
  exact away _ i ts base last (WaysKept.valid_prefix logs (quiet y) (delivery.before read valid)) q sel

/-- A result slot is absent from every reference event, including events
before the write. The two disjoint intervals preserve the binding. -/
theorem slot_valid {Z : Root → Prop} {t u : History} {p : Place} {r : Root}
    (write : Arrivals.JoinWrite Z t u p) (hidden : Unreferred u p.root) (reads : Z r)
    (near : refValid t r = true → ∀ i ts b, lastBind t r = some (i, ts, b) →
      ∀ q, q ∈ ts ∨ q ∈ b.places → Z q.root) :
    refValid t r = refValid u r := by
  rw [Bool.eq_iff_iff]
  refine ⟨?_, write.before reads⟩
  intro valid
  obtain ⟨i, ts, b, last⟩ := ConsumeKeeps.lastBind_of_valid valid
  have targets := fun q hq => near valid i ts b last q (.inl hq)
  have support := fun q hq => near valid i ts b last q (.inr hq)
  obtain ⟨before, after, e, rfl, kind, prior, later⟩ := write
  obtain ⟨bound, ok⟩ := valid_extend targets support reads before last valid prior
  have off : Unreferred (t ++ before.toArray) p.root := by
    intro j a get
    have lt := (Array.getElem?_eq_some_iff.mp get).1
    apply hidden j a
    rw [Array.getElem?_append_left (by simp only [Array.size_push]; omega), Array.getElem?_push]
    split
    · omega
    · exact get
  have quiet : OtherSteps.Unbinding e := fun _ _ _ eq => by rw [kind] at eq; cases eq
  have kept := (valid_access_apart (r := r) kind (fun _ => off)).trans ok
  exact (valid_extend targets support reads after ((OtherSteps.last_unbinding quiet).trans bound) kept later).2

/-- A slot write leaves the other readable roots as they were in
the replay. The frame and its callers survive both waiting intervals. -/
theorem host_list_delivery {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (known : CodeKnown R src)
    (covered : RunsCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt}
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {fn : SourceFn} {t : Tree} {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? (R.params src) (R.source src) fn.name t.stmt g.point.phase = some (xs, i, second))
    {store : Store} {events : List RowEvent} {host : HostFn} {owned : List Owned}
    {waits : Bool} {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host host owned waits (listSlot f.readAct i) writes next))
    (resumes : next = { g.point with phase := afterListed xs.length i })
    {c : SymCall (R.setting src)} {ed : SymEdge (R.setting src)}
    (live : ed ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn) (source : ed.src = g.point)
    (listed : CallLanding.ListName (R.params src) (R.stateParams src) (R.source src) fn g.point xs i ed c)
    (land : CallLanding.ListLanding fn g.point xs i ed c)
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g ed.callPoint ed.acts c.info (walkLeaves ed c.after).2 st inputs a1 args)
    (here : Here R src made earlier s g strand fn t st inputs)
    (given : ArgumentsGiven R src made s g st ed.acts c.info (R.reading src made earlier s g) inputs store events
      (.host host owned waits (listSlot f.readAct i) writes next) a1 args)
    {result : RootEntry (R.setting src).toRelSetting}
    (typed : ResultEntry (R.setting src) c.info result)
    (answer : env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls = result.held)
    (replay : a2.store = hostWritten a1.store
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)))
    (places : a2.place = a1.place)
    (called : ed.call = some c)
    {atEnd : Machine SourcePt} {params : List (RootEntry (R.setting src).toRelSetting)}
    (granted : HostGives R src made g strand store host owned writes params result.held
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls))
    (wrote : HostWrote (m :: prior) s made earlier g strand store events host owned waits
      (listSlot f.readAct i) writes next result.held (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd)
    (history : a2.history = R.history src atEnd.trace)
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace (listSlot f.readAct i)) :
    ReceivesDelivery R src m prior s f ed c st a1 args a2 result := by
  unfold ReceivesDelivery
  intro S vs follow
  have refs := host_refs h covered free so row granted wrote at_ land.arguments places replay
  have before := soFar_before so row.before
  have reach := newest_reached before.execution
  have straight := here.plain
  have caller : next.caller = g.point.caller := by rw [resumes]
  obtain ⟨frame, _, ⟨now, callers, found, stack, resumed, holding⟩, _, _, _, _, first, puts, last, _, _, put⟩ :=
    host_arrived h free so.execution ready arrives row caller
  have direct : strand.reach.redirect = [] := by unfold Strand.reach; split <;> exact straight
  have clean := (machine_plain h.static (fun u src prev step =>
    h.contexts.places u _ src prev (free u prev) step) reach).store
  have edge := (Formed.edge_from (R := R) (src := src) (.inl live)).1
  rw [source] at edge
  obtain ⟨value, dc, listedAt, declared, _⟩ :=
    (CallEdges.symEdges_stage here.stands stage edge).2.1 c called
  obtain ⟨pi, pos, scope, stmt⟩ : ∃ pi, posInfo fn g.point.pos = some pi ∧
      pi.scope = scopeAt fn g.point.pos ∧ pi.stmt = t.stmt := by
    unfold posInfo
    rw [here.stands, Option.map_some]
    exact ⟨_, rfl, rfl, rfl⟩
  rw [← scope] at listedAt
  rw [← here.named] at declared
  have staged : listStage? (R.params src) (R.source src) g.point.fn pi.stmt g.point.phase =
      some (xs, i, second) := by rw [stmt, here.named]; exact stage
  have shape := here.source_of_non_goto row.row fun _ eq => by cases eq
  unfold sourceRowOf sourceRowWith at shape
  simp only [here.caller, here.fn_, pos, staged] at shape
  have actual : Code.rowAt (R.code src) g.point g.act =
      listRow (fun q _ => q) (R.params src) (R.source src) g.point g.readAct pi xs i second := by
    rw [here.own]
    exact shape
  have extracted := listedAt
  unfold listedExpr at extracted
  obtain ⟨e, item, _⟩ := Option.bind_eq_some_iff.mp extracted
  have plain := ListCalls.stage_scope (pt := g.point)
    (SourceNames.posInfo_plain (h.contexts.names.source _ here.mem) pos) staged item
  have ran := row.row
  rw [actual] at ran
  rcases ListCalls.delivery_row (pt := g.point) (pi := pi) item listedAt declared g.readAct with
    ⟨_, _, body⟩ | other
  · rw [body] at ran
    exact False.elim (own_execRow_finishes (Q := fun x =>
      Control.host host owned waits (listSlot f.readAct i) writes next ≠ x) strand.reach
      (OwedRows.callRow_ends_at (fun _ _ _ _ _ _ eq => by cases eq)) ran rfl)
  rcases other with hostShape | op
  case inr =>
    rw [op] at ran
    have jump := own_execRow_finishes
      (Q := fun x => x = .goto { g.point with phase := afterListed xs.length i }) strand.reach
      (RowFinishes.of_withExpr fun _ => .write _ _ _ (.finish _ rfl)) ran
    cases jump
  obtain ⟨_, _, _, targetAt, _, hostRow, tidy⟩ := hostShape
  rw [hostRow] at ran
  obtain ⟨_, _, _, slots, apart⟩ := ListStage.host_slots (h.contexts.names.target _ _ _ targetAt)
    ⟨plain, tidy (ListCalls.listed_clean (pt := g.point)
      (SourceNames.posInfo_plain (h.contexts.names.source _ here.mem) pos) staged listedAt)⟩ direct clean ran
  rw [row.own] at slots apart
  obtain ⟨old, written⟩ := ListCalls.host_slot_values h free so.execution ready arrives row caller straight
    (fun j _ => slots j) (fun j _ => apart j)
  rw [answer] at written
  obtain ⟨v, value, _⟩ := typed.2.2
  rw [Strand.reached_nil straight, answer, value] at put
  rw [show strand.reached = id from funext (Strand.reached_nil straight), List.map_id] at puts
  obtain ⟨b, saved, same⟩ := delivery_store h free reach row given.2.2.2.2.1 first puts last put
  rw [← replay] at saved
  have eq : a2.store.setRoot (listSlot f.readAct i).root (some (.owned v)) = b := Option.some.inj saved
  rw [← eq] at same
  have others := Others.keeps_arrivals (h.lands free before.execution) covered before
  have current := newest_reached so.execution
  have references := caller_reference h covered free before row.running stack current ready found resumed here.state
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free current).toLandsAt ready]
    exact ready_own (h.runsAt free current).toLandsAt ready
  obtain ⟨none_, roots, out, took, versions⟩ :=
    listed_leaves (a2 := a2) (value := result.held) h known stage at_ here land
      (fun x move name found moves held _ => by
        have sourceRow := row.row
        rw [here.source_of_non_goto row.row (fun _ eq => by cases eq)] at sourceRow
        have off := listed_unselected h.reads here.mem here.fn_ here.named here.caller here.stands stage
          found moves (M := made) (s := s) (ExitHistory.recording (h.runsAt free reach).source)
          direct sourceRow trivial (fun _ closed => by
            rw [← after_trace]
            exact (row_unreferred h.static (FormsProof.reached_plain h free reach) row.row closed).unselected) name held
        rw [← here.own, row.own] at off
        refine host_operand_left (x := name.2) h free so.execution row granted wrote ?_ history refs off
        obtain ⟨⟨y, _⟩, _, rfl⟩ := List.mem_map.1 held
        rw [places, at_.place, ← row.own]
        exact reading_place (binder_own _ _)) follow
  rw [none_]
  refine ⟨a2, out, took, ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  refine Arrivals.taken_result h.validity ?_ (ExitHistory.recordedAt (h.runsAt free current).source)
    (result_beside same) (fun _ => ⟨trivial, fun eq => nomatch eq⟩) ?_ ?_ ?_
    (fun _ mem => absurd mem List.not_mem_nil) versions ?_
  · intro r _
    rw [history, (h.validity _ _).1]
    exact slot_valid delivery (reserved_unreferred (BoundRoots.reached_plain h free current)
      (list_name_reserved i)) mine (host_bound_readable h free so.execution row granted wrote r.1)
  · intro r mem p loc
    obtain ⟨r', prev, name⟩ := roots r mem
    rw [places, at_.place, ← name] at loc
    have off := ListStage.slot_unplaced h others here i r' prev p loc
    rw [row.own] at off
    refine ⟨?_, off⟩
    exact Arrivals.placed_readable (R := R) (src := src) (f := g) (state := st)
      (Arrivals.stores_within (h.lands free before.execution) before.execution) (by rw [row.own]; exact mine)
      (fun o no => others.apart s g strand callers o row.running stack no st here.state) r' prev p loc
  · intro r mem p loc u get ref
    obtain ⟨r', prev, name⟩ := roots r mem
    rw [places, at_.place, ← name] at loc
    rw [← row.own, ← name]
    exact references r' prev p loc u get ref
  · intro x u get ok q mem
    have member : q ∈ u.places := List.mem_append_left _ (by cases u <;> exact mem)
    have near := Arrivals.stores_within (h.lands free so.execution) so.execution m List.mem_cons_self
      f.readAct x u get q member
    have obj := ready_held h free current ready found x u get ok q member
    rw [holding] at obj
    have plain := (BoundRoots.reached_plain h free current).store (.binding f.readAct x) u get q member
    exact ⟨readable_of_accessible mine q.root near obj, fun eq => list_name_reserved i (plain.named f.readAct _ eq)⟩
  · intro val hv _
    exact delivered_list_slots h known row.own stage (by rw [frame, resumes]) live source listed at_ typed
      here old written took hv

end Kernel.DescribeProof.HostCalls
