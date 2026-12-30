import Whitefoot.DescribeProof.HeldCalls
import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
import Whitefoot.DescribeProof.HostParts
import Whitefoot.DescribeProof.ListCallsFill
import Whitefoot.DescribeProof.ReturnSlots

/-! # Receiving a host result as one item of a return list -/

namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof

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
  refine held_history_after_call (made := made) (s := s) (events := events) (new := new)
    h.validity placed history refs (fun y => (quiet y).trans (first y).symm) spent ?_
  rw [← FrameStep.trace_toList_append] at eq
  have roundtrip (a : Array Event) : a.toList.toArray = a := by simp
  simpa only [roundtrip] using congrArg List.toArray eq.symm

/-- A host reply writes only owned values. Every surviving reference
therefore comes from a caller binding, and the host leaves its last
binding event unchanged even when production waits. -/
theorem host_refs {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {act : ActId} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned}
    {waits : Bool} {dest : Place} {writes : List Place} {next : SourcePt}
    {params : List (RootEntry (R.setting src).toRelSetting)} {v : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn args waits dest writes next))
    (host : HostGives R src made g strand store fn args writes params v values)
    (wrote : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next v values atEnd)
    {q : SPt} {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    (at_ : ArgumentsAt R src made earlier s g q pre info post st inputs a1 out)
    (acts : Formed.ArgumentActs pre) (places : a2.place = a1.place)
    (replay : a2.store = hostWritten a1.store (writes.zip values)) :
    RefsLast (callContinuation (R.setting src) (st.applyAll pre) info) act atEnd.trace a2 := by
  have before := soFar_before so row.before
  have others := Others.keeps_arrivals (h.lands free before.execution) covered before
  have logged := ExitHistory.recordedAt (h.runsAt free (newest_reached before.execution)).source
  have quiet := WaysKept.host_quiet h free so.execution (List.suffix_cons m prior) row host wrote
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  obtain ⟨wf, _, admitted⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) at_.taken
  have original := caller_roots h.laws acts.rootless wf formed
  obtain ⟨_, _, _, targets, _, passed, fit, _⟩ := host
  intro r mem p loc u get ref
  obtain ⟨r', earlierRoot, name⟩ := original r mem
  rw [places, at_.place, ← name] at loc
  rw [replay, ← passed.2.2.2.2] at get
  have first : made.store.get? p = some u := eaten_references at_.taken acts.operands admitted p u
    (reference_before_answer targets values fit get ref) ref
  have binding := others.placed s g row.ready st at_.state r' earlierRoot p loc (.inr ⟨u, first, ref⟩)
  rw [name, row.own] at binding
  refine ⟨binding, fun _ => ?_⟩
  rw [binding] at first
  cases ts : u.targets with
  | none => rw [ts] at ref; cases ref
  | some ps =>
    obtain ⟨i, _, last, _⟩ := logged (.binding act r.1) u ps first ts
    exact ⟨i, (quiet r.1).trans last⟩

/-- Reachability of a valid reference's targets and support at production.
Use the running caller's holding, even if another strand ran during the wait. -/
theorem host_bound_readable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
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
    (x : String) (valid : refValid atEnd.trace (.binding act x) = true)
    (i : Nat) (ts : List Place) (b : RefSupport) (last : lastBind atEnd.trace (.binding act x) = some (i, ts, b))
    (q : Place) (mem : q ∈ ts ∨ q ∈ b.places) : Readable id s strand.holding q.root := by
  have sub := List.suffix_cons m prior
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans sub))
  have source := (h.runsAt free reach).source
  have quiet := WaysKept.host_quiet h free ex sub row host wrote
  have record := ExitHistory.recording source
  have logs := HeldReferences.host_logs h free ex (List.suffix_refl _) row record wrote
  rw [RowKept.trace_after made record] at logs
  have pre : made.trace.toList <+: atEnd.trace.toList := by
    refine List.IsPrefix.trans ?_ logs
    simp [Creation.appendEvents]
  have old := WaysKept.valid_prefix pre (quiet x) valid
  have bound := (quiet x).symm.trans last
  have own := Others.read_ready (h.runsAt free reach).toLandsAt row.ready
  have eq := row.own.symm.trans own
  rw [eq] at old bound
  have mine := ready_own (h.runsAt free reach).toLandsAt row.ready
  obtain ⟨live, st, found, _, _, mode, _, frames⟩ := row.ready
  obtain rfl := Option.some.inj (found.symm.trans row.running)
  have near := BoundRoots.of_frame (R := w.realized src env start received) source live found mode
    g (by rw [frames]; exact List.mem_cons_self) x i ts b bound
  refine readable_of_accessible (ord := .machine) mine q.root (mem.elim (near.1 q) (near.2 q)) ?_
  cases root : q.root with
  | state o =>
    exact BoundStates.held_running (R := w.realized src env start received) source BoundStates.bound live
      (by rw [mine]; exact found) mode
      ⟨old, i, ts, b, bound, BoundStates.uses_iff.mpr ⟨q, List.mem_append.mpr mem, root⟩⟩
  | _ => trivial

/-- A result slot is absent from every reference event, including events
before the write. The two disjoint intervals preserve the binding. -/
private theorem slot_valid {Z : Root → Prop} {t u : History} {p : Place} {r : Root}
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
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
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
  obtain ⟨_, _, _, targetAt, _, hostRow⟩ := hostShape
  rw [hostRow] at ran
  obtain ⟨_, _, _, slots, apart⟩ := ListStage.host_slots (h.contexts.names.target _ _ _ targetAt) plain direct clean ran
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
          direct sourceRow trivial name held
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
