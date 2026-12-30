import Whitefoot.DescribeProof.HeldCalls
import Whitefoot.DescribeProof.HeldReferences.ReturnedValid
import Whitefoot.DescribeProof.HostParts
import Whitefoot.DescribeProof.ListCallsFill
import Whitefoot.DescribeProof.ReturnSlots

/-! # Tracking references through a host answer and its result write -/

namespace Kernel.DescribeProof.HostCalls

open FormsProof StrandLocal StateProof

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

/-- Apply the host write-back judgment only at the post-parameter
arrival. The separation proof uses that same store and result. -/
theorem host_update {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    {m made atEnd : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {next : SourcePt}
    {q : SPt} {pre rest : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs out : SValuation → Prop} {a1 a2 b : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {put : Act (R.setting src)} {ver : String}
    (wf : (st.applyAll pre).WellFormed = true)
    (formed : info.formedIn (st.applyAll pre) = true)
    (writesBack : HostCallWritesBack R src env start m prior)
    (apart : CallWriteApart R src env start m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.host fn args waits dest writes next))
    (at_ : ArgumentsAt R src made earlier s g q pre info (put :: rest) st inputs a1 out)
    (given : ArgumentsGiven R src made s g st pre info (R.reading src made earlier s g) inputs store events
      (.host fn args waits dest writes next) a1 out)
    (kept : StoreKept R src (m :: prior) s made earlier g store events (.host fn args waits dest writes next)
      (st.applyAll pre) info a1 out a2 params result atEnd)
    (post : ResultGiven R src info a1 a2 params result)
    (acts : Formed.ArgumentActs pre)
    (host : HostGives R src made g strand store fn args writes params result.held
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls))
    (production : HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
      result.held (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd)
    (replay : a2.store = hostWritten a1.store
      (writes.zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)))
    (delivery : Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest)
    (after : b.history = R.history src m.trace)
    (shape : (∃ root path, put = .write root path (.value info.result) ver) ∨
      ∃ ref path, put = .through ref path (.value info.result) ver)
    (wrote : a2.store.put dest (some result.held) = some b.store) (same : a2.sameBut b) :
    let S := callContinuation (R.setting src) (st.applyAll pre) info
    let vs := FromCall (st.applyAll pre) info a1 a2 result.held out
    put.formedIn S = true → FormsProof.FormalsNamed S →
    ActsTaken (R.setting src) S [put] a2 b vs (FromAct S put a2 b vs) := by
  intro S vs ok named
  have refs := host_refs h covered free so row host production at_ acts kept.same.2.1 replay
  have current := newest_reached so.execution
  have mine : f.readAct.1 = s := by
    rw [Others.read_ready (h.runsAt free current).toLandsAt ready]
    exact ready_own (h.runsAt free current).toLandsAt ready
  have history : historyAfter S a2 b dest (some result.held) (.write dest) = true := by
    obtain ⟨v, owned, _⟩ := post.typed.2.2
    rw [owned]
    refine delivery.history_at h.validity kept.history after refs (fun _ => mine) ?_ v
    intro r _ held _ last valid q mem
    obtain ⟨i, bound⟩ := last valid
    exact host_bound_readable h free so.execution row host production r.1 valid i _ _ bound q
      (List.mem_append.mp mem)
  obtain ⟨typed, resolves⟩ := writesBack s f ready arrives made earlier g strand store events
    fn args waits dest writes next row q pre info put rest st inputs a1 out at_ given a2 params result atEnd kept post
  refine update_taken h.laws wf formed shape ok typed named post.typed wrote same history ?_
  exact fun v hv cov => ⟨resolves v hv cov,
    write_back_apart apart reads ready arrives row at_ given kept post rfl hv cov⟩

end Kernel.DescribeProof.HostCalls
