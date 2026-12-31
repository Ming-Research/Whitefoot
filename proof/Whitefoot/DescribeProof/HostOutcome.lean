module

public import Whitefoot.DescribeProof.JoinWrite
public import Whitefoot.ConcurrencyProof.SerialRowStore
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.DescribeProof.Moments
public import Whitefoot.OwnProofs.HostCalls
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.StepSharesReturns
public import Whitefoot.OwnProofs.ExitStoreSame

/-!
# The host has answered a call before its caller's next arrival (part L8, #2192)

A row that calls the host leaves the caller at the point the call goes on at.
Before the activation comes to that point the host has given its outcome and
written through the call's arguments (`host_delivered`):

- a call that does not wait does all of it in the step of its row (`now_wrote`);
- a call that waits leaves the strand waiting for the outcome, no step of
  another strand changes that, and the strand cannot step before the host
  produces it (`produced_since`).

The outcome and the values are the inputs' for the call's number.
-/

@[expose] public section


namespace Kernel.DescribeProof.HostCalls

open ReadyArrivalsProof Others StrandLocal
open SerialMemberCalls (Puts puts_writes logs_writes)

section Store

/-- Writes made in turn leave the store `hostWritten` gives. -/
theorem puts_written : ∀ (ws : List (Place × Held)) {a b : Store}, Puts a ws b → b = hostWritten a ws
  | [], _, _, h => h
  | x :: ws, a, _, ⟨_, _, put, rest⟩ => by
    rw [puts_written ws rest]
    show _ = hostWritten ((a.put x.1 (some x.2)).getD a) ws
    rw [put]
    rfl

theorem produced_puts {P : Type} {m n : Machine P} {s : StrandId} {hs : List ObjId} {k : Nat} {v : Held}
    {ws : List (Place × Held)} (ok : produce m s hs k v ws = .ok n) : Puts m.store ws n.store := by
  obtain ⟨u, wrote, rfl⟩ := Kernel.HostCalls.produce_step ok
  have puts := puts_writes _ wrote
  rw [Machine.emit_store] at puts
  exact puts

end Store

/-! ## A call that waits -/

section Waits

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {k : Nat} {dest : Place} {writes : List Place} {next : P}

/-- A strand that waits for the host stays as it is until the host's own step. -/
theorem awaits_step (reach : R.run.Reached m) (found : m.strand? s = some st) (going : st.completed = false)
    (idle : st.pending = []) (mode : st.mode = .host k dest writes next none) {from_ : StepSource}
    (step : stepAt R.code R.env m from_ = some m') (live : m'.ended = none) :
    from_ = .host s ∨ m'.strand? s = some st := by
  by_cases host : from_ = .host s
  · exact .inl host
  by_cases mine : from_ = .strand s
  · subst mine
    obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env m s = some m' from step)
    obtain ⟨open_, _, more⟩ := stepStrand_next_shape raw
    obtain ⟨_, _, no, _⟩ := Kernel.HostCalls.resume_step open_ found going more idle mode raw
    cases no
  · exact .inr ((record_kept reach found mine host step live).trans found)

/-- On either side of the host's production, the first step changing the
strand starts with the same readable store as at the start of the wait. -/
theorem first_change (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Landed n)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (busy : st.frames ≠ []) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      Arrivals.Waiting x later s st y before ∨
      ∃ (e b : Machine P) (l : List (Machine P)) (from_ : StepSource),
        (e :: b :: l) <:+ (y :: before) ∧ later.length ≤ l.length ∧ Arrivals.Waiting x later s st b l ∧
        stepAt R.code R.env b from_ = some e ∧ e.ended = none ∧ e.strand? s ≠ some st := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same tail
      rw [← same, ← tail]
      exact .inl (Arrivals.Waiting.first found0)
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same tail
      rw [← same, ← tail]
      exact .inl (Arrivals.Waiting.first found0)
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    rcases ih y0 earlier shorter (running_of_stepAt step) with waited | ⟨e, b, l, z, sub', rest⟩
    · have found := waited.found
      by_cases same : y.strand? s = some st
      · obtain ⟨_, reach, run, edge⟩ := (good y (newest_reached ex)).back (newest_reached earlier) step
        obtain ⟨mine, away⟩ := source_other (StrandSteps.steady (newest_reached earlier)) step live found
          (same.trans found.symm)
        obtain ⟨new, trace, apart⟩ := waited.trace
        obtain ⟨more, trace', apart'⟩ := source_apart reach run edge step live mine away found busy
        refine .inl ⟨same, ?_, waited.same.trans (source_keeps reach run edge step mine away found busy),
          new ++ more, ?_, fun e he => (List.mem_append.mp he).elim (apart e) (apart' e)⟩
        · intro n rest sub size
          rcases List.suffix_cons_iff.mp sub with eq | short
          · rw [(List.cons.inj eq).1]
            exact same
          · exact waited.during n rest short size
        · rw [trace', trace, Array.append_assoc]
          simp
      · refine .inr ⟨y, y0, before, from_, List.suffix_refl _, ?_, waited, step, live, same⟩
        have := shorter.length_le
        simp only [List.length_cons] at this
        omega
    · exact .inr ⟨e, b, l, z, sub'.trans (List.suffix_cons _ _), rest⟩

/-- Until the host's own step the strand waits as it did, and that step is in
the execution once it does not. -/
theorem produced_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Landed n)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (busy : st.frames ≠ [])
    (going : st.completed = false) (idle : st.pending = []) (mode : st.mode = .host k dest writes next none)
    (before : List (Machine P)) (y : Machine P) (ex : Execution R.code R.env (y :: before))
    (sub : (x :: later) <:+ (y :: before)) (live : y.ended = none) :
    y.strand? s = some st ∨ ∃ (e b : Machine P) (l : List (Machine P)) (n : Machine P),
      (e :: b :: l) <:+ (y :: before) ∧ later.length ≤ l.length ∧ Arrivals.Waiting x later s st b l ∧
      produce b s st.writes k (R.env.inputs.hostOutcome st.origin k)
        ((writes.map st.reached).zip (R.env.inputs.hostWrites st.origin k)) = .ok n ∧
      e = commit (n.setStrand
        { st with mode := .host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) }) [.host] := by
  rcases first_change good found0 busy before y ex sub live with same |
    ⟨e, b, l, z, inside, size, waited, step, running, changed⟩
  · exact .inl same.1
  have found := waited.found
  obtain ⟨_, reach, _, _⟩ := (good e (newest_reached (execution_suffix _ e (b :: l) ex inside))).back
    (newest_reached (execution_suffix _ b l ex ((List.suffix_cons _ _).trans inside))) step
  have host := (awaits_step (R := R) reach found going idle mode step running).resolve_right changed
  subst z
  obtain ⟨_, _, _, _, _, n, _, hz, _, mode', made, eq⟩ := Strands.stepAt_host step
  obtain rfl := Option.some.inj (found.symm.trans hz)
  rw [mode] at mode'
  cases mode'
  exact .inr ⟨e, b, l, n, inside, size, waited, made, eq⟩

/-- Once the outcome is present, the next change to the strand delivers it
to the saved destination. No other source can supply a second outcome. -/
theorem resumed_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Landed n)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (busy : st.frames ≠ [])
    (going : st.completed = false) (idle : st.pending = []) {v : Held}
    (mode : st.mode = .host k dest writes next (some v))
    (before : List (Machine P)) (y : Machine P) (ex : Execution R.code R.env (y :: before))
    (sub : (x :: later) <:+ (y :: before)) {f : Frame P} (ready : Ready y s f) :
    ∃ (e b : Machine P) (l : List (Machine P)) (last : Machine P) (effects : List Effect),
      (e :: b :: l) <:+ (y :: before) ∧ later.length ≤ l.length ∧ Arrivals.Waiting x later s st b l ∧ e.ended = none ∧
      lifecycleWrite (b.emit s [.hostResume k]) s st.writes (st.reached dest) v = .ok last ∧
      e = commit (last.setStrand (Strand.goto { { st with steps := st.steps + 1 } with mode := .run } next)) effects := by
  rcases first_change good found0 busy before y ex sub ready.1 with same |
    ⟨e, b, l, z, inside, size, waited, step, running, changed⟩
  · exact absurd ⟨_, _, _, _, _, mode⟩ (ready_away ready same.1)
  have found := waited.found
  obtain ⟨_, reach, _, _⟩ := (good e (newest_reached (execution_suffix _ e (b :: l) ex inside))).back
    (newest_reached (execution_suffix _ b l ex ((List.suffix_cons _ _).trans inside))) step
  have mine : z = .strand s := by
    apply Classical.byContradiction
    intro other
    have away : z ≠ .host s := by
      rintro rfl
      obtain ⟨_, _, _, _, _, _, _, hz, _, waiting, _⟩ := Strands.stepAt_host step
      obtain rfl := Option.some.inj (found.symm.trans hz)
      rw [mode] at waiting
      cases waiting
    exact changed ((record_kept reach found other away step running).trans found)
  subst z
  obtain ⟨_, effects, raw, eq⟩ := ConsumeKeeps.stepBy_commit (show stepBy R.code R.env b s = some e from step)
  obtain ⟨open_, _, more⟩ := stepStrand_next_shape raw
  obtain ⟨_, last, same, put, after⟩ := Kernel.HostCalls.resume_step open_ found going more idle mode raw
  cases same
  rw [after] at eq
  exact ⟨e, b, l, last, effects, inside, size, waited, running, put, eq⟩

end Waits

/-! ## The step of the row -/

/-- Neither production nor delivery pushes or drops a caller frame. -/
def Resumed (m : Machine SourcePt) (s : StrandId) (strand : Strand SourcePt)
    (g f : Frame SourcePt) : Prop :=
  ∃ now callers, m.strand? s = some now ∧ strand.frames = g :: callers ∧
    now.frames = f :: callers ∧ now.holding = strand.holding

private theorem resumed_ready {m : Machine SourcePt} {s : StrandId} {strand : Strand SourcePt}
    {g f : Frame SourcePt} {callers : List (Frame SourcePt)}
    (now : Strand SourcePt) (live : m.ended = none) (stack : strand.frames = g :: callers)
    (going : now.completed = false) (idle : now.pending = []) (run : now.mode = .run)
    (frames : now.frames = f :: callers) (holding : now.holding = strand.holding)
    (found : m.strand? s = some now) : Ready m s f ∧ Resumed m s strand g f :=
  ⟨⟨live, now, found, going, idle, run, callers, frames⟩, now, callers, found, stack, frames, holding⟩

section Row

private theorem committed {a b : Machine SourcePt} {s : StrandId} {z st : Strand SourcePt}
    {effects : List Effect} (found : a.strand? s = some z) (same : b.strands = a.strands)
    (sid : z.id = st.id) : (commit (b.setStrand st) effects).strand? s = some st := by
  show Strands.strandAt (Strands.setL b.strands st) s = some st
  rw [same]
  exact Strands.strandAt_setL_self found sid

private theorem waiting_store (m : Machine SourcePt) (s : StrandId) (es : List EvKind)
    (st : Strand SourcePt) (effects : List Effect) :
    (commit ((m.emit s es).setStrand st) effects).store = m.store := Machine.emit_store _ _ _

variable {C : Type} [Code C SourcePt] {c : C} {env : Env} {made n1 : Machine SourcePt} {s : StrandId}
  {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {fn : HostFn}
  {args : List Owned} {dest : Place} {writes : List Place} {next : SourcePt}

/-- After the row of a call that waits the strand waits for the outcome of the
call the row counted. -/
theorem waits_after (ready : Ready made s g) (running : made.strand? s = some strand)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) made.store [] =
      .ok store events (.host fn args true dest writes next))
    (step : stepBy c env made s = some n1) :
    ∃ st, n1.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
      st.mode = .host (made.counts g.origin).hostCalls dest writes next none ∧ st.origin = g.origin ∧
      st.writes = strand.writes ∧ st.reached = strand.reached ∧ st.holding = strand.holding ∧
      (∃ callers, strand.frames = g :: callers ∧ st.frames = { g with point := next } :: callers) ∧ n1.store = store := by
  obtain ⟨_, z, hz, going, _⟩ := id ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  obtain ⟨sid, _, idle, callers, _, N, es, stack, raw, rfl⟩ := row_step_stack ready running row step
  have set_ : ∀ {X : Strand SourcePt}, N.strands = Strands.setL (made.afterRow s store events).strands X →
      X.id = s → (commit N es).strand? s = some X := by
    intro X strands id_
    show Strands.strandAt N.strands s = some X
    rw [strands, Machine.afterRow_strands]
    exact Strands.strandAt_setL_self running (sid.trans id_.symm)
  rw [← Machine.afterRow_counts made s store events g.origin]
  simp only [applyControl, ↓reduceIte] at raw
  split at raw
  · cases raw
  · cases raw
    refine ⟨Kernel.HostCalls.waiting strand g callers
      ((made.afterRow s store events).counts g.origin).hostCalls dest writes next none,
      set_ ?_ sid, going, idle, rfl, rfl, rfl, rfl, rfl, ⟨callers, stack, rfl⟩, ?_⟩
    · rw [Strands.setStrand_strands, Machine.emit_strands, Strands.setCounts_strands]
      rfl
    · rw [waiting_store]
      exact Machine.afterRow_store _ _ _ _

/-- The step of a call that does not wait records the outcome where the row's
records end, writes the values the host gives, and then the result at its
destination. -/
theorem now_wrote (ready : Ready made s g) (running : made.strand? s = some strand) (record : made.record = true)
    (row : execRow strand.reach (Code.rowAt c g.point g.act) made.store [] =
      .ok store events (.host fn args false dest writes next))
    (step : stepBy c env made s = some n1) :
    ∃ atEnd last, hostNowEnd? (made.afterRow s store events) n1 s g.origin strand events fn args
        (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)
        ((writes.map strand.reached).zip (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)) =
          some atEnd ∧
      lifecycleWrite atEnd s strand.writes (strand.reached dest)
        (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls) = .ok last ∧
      n1.store = last.store ∧ n1.trace = last.trace ∧ atEnd.record = true ∧
      Puts store ((writes.map strand.reached).zip (env.inputs.hostWrites g.origin
        (made.counts g.origin).hostCalls)) atEnd.store ∧
      (n1.ended = none → Ready n1 s { g with point := next } ∧
        Resumed n1 s strand g { g with point := next }) := by
  obtain ⟨_, z, hz, going, idle, run, _, frames⟩ := id ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  obtain ⟨sid, _, _, callers, _, N, es, stack, raw, rfl⟩ := row_step_stack ready running row step
  subst sid
  rw [← Machine.afterRow_counts made strand.id store events g.origin]
  have look : (made.afterRow strand.id store events).strand? strand.id = some strand :=
    (ExitOthers.afterRow_strand? made strand.id store events strand.id).trans running
  have recorded : (made.afterRow strand.id store events).record = true :=
    (Machine.afterRow_record _ _ _ _).trans record
  have original := Machine.afterRow_store made strand.id store events
  generalize made.afterRow strand.id store events = after at raw look recorded original ⊢
  have origin : ∀ counts, (after.setCounts g.origin counts).originOf strand.id = g.origin := by
    intro counts
    show after.originOf strand.id = g.origin
    unfold Machine.originOf
    rw [look]
    show strand.origin = g.origin
    unfold Strand.origin
    rw [frames]
  have first : ∀ counts ev, ((after.setCounts g.origin counts).emit strand.id [ev]).trace.toList =
      after.trace.toList ++ [({ strand := strand.id, kind := ev, origin := g.origin } : Event)] := by
    intro counts ev
    have rec_ : (after.setCounts g.origin counts).record = true := recorded
    unfold Machine.emit
    rw [ite_eq_left rec_]
    simp only [origin, List.map_cons, List.map_nil, Array.toList_append]
    rfl
  simp only [applyControl, Bool.false_eq_true, ↓reduceIte] at raw
  split at raw
  · cases raw
  · rename_i u wrote
    split at raw
    · rename_i last put
      cases raw
      have rec1 := (Machine.emit_record (after.setCounts g.origin { after.counts g.origin with
        hostCalls := (after.counts g.origin).hostCalls + 1 }) strand.id
          [.hostNow fn args (after.counts g.origin).hostCalls
            (env.inputs.hostOutcome g.origin (after.counts g.origin).hostCalls)
            (((writes.map strand.reached).zip
              (env.inputs.hostWrites g.origin (after.counts g.origin).hostCalls)).map Prod.snd)
            (RowEvent.accesses events)]).trans recorded
      obtain ⟨es1, trace1, _⟩ := logs_writes _ rec1 wrote
      have rec2 := (SerialRowStore.wrote_writes rec1 wrote).record.trans rec1
      obtain ⟨es2, trace2, _⟩ := (SerialRowStore.wrote_write rec2 put).logs
      refine ⟨u, last, ?_, put, rfl, rfl, rec2, ?_, ?_⟩
      case refine_2 =>
        have puts := puts_writes _ wrote
        rw [Machine.emit_store] at puts
        rw [← original]
        exact puts
      case refine_3 =>
        intro live
        let now := { strand with steps := strand.steps + 1, frames := { g with point := next } :: callers }
        refine resumed_ready now live stack going idle run rfl rfl ?_
        refine committed look ?_ rfl
        rw [lifecycleWrite_strands put, writePairs_strands wrote, Machine.emit_strands, Strands.setCounts_strands]
      unfold hostNowEnd?
      refine (ite_eq_left ?_).trans (congrArg Except.toOption wrote)
      show last.trace[after.trace.size]? = some _
      rw [← Array.getElem?_toList, trace2, trace1, first, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by simp)]
      simp
    · cases raw

end Row

/-! ## The host has written before the next arrival -/

/-- Between a row that called the host and the activation's next arrival the
host gave its outcome and wrote what the inputs say. -/
theorem host_delivered {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits dest writes next)) :
    ∃ atEnd, HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
      (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd ∧
      ∃ before after delivered rest,
        SameOn (Readable id s strand.holding) store before ∧
        Puts before ((writes.map strand.reached).zip
          (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)) atEnd.store ∧
        SameOn (Readable id s strand.holding) atEnd.store after ∧
        (delivered :: rest) <:+ (m :: prior) ∧ earlier.length < rest.length ∧
        (Ready delivered s { g with point := next } ∧ Resumed delivered s strand g { g with point := next }) ∧
        (∀ x between, (x :: between) <:+ (m :: prior) → earlier.length < between.length →
          between.length < rest.length → ¬ Reader.RunsIn x s f.readAct) ∧
        (∀ c, (strand.reached dest).root ≠ .constant c) ∧
        (∀ v, env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls = .owned v →
          Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace delivered.trace (strand.reached dest)) ∧
        after.put (strand.reached dest) (some (env.inputs.hostOutcome g.origin
          (made.counts g.origin).hostCalls)) = some delivered.store := by
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n →
      (w.realized src env start received).Landed n :=
    fun n reach => (h.runsAt free reach).landed
  obtain ⟨n1, sub, step, live1, _⟩ := left_by (h.lands free ex) ex ready arrives row
  cases waits with
  | false =>
    have reach := newest_reached (execution_suffix (m :: prior) made earlier ex
      (row.before.trans (List.suffix_cons _ _)))
    obtain ⟨atEnd, last, done, put, storeEq, traceEq, rec2, puts, runs⟩ :=
      now_wrote row.ready row.running (ExitHistory.recording (h.runsAt free reach).source) row.row step
    refine ⟨atEnd, ?_, store, atEnd.store, n1, made :: earlier, .refl _, puts, .refl _, sub,
      Nat.lt_succ_self _, runs live1, fun _ _ _ lo hi => absurd hi (Nat.not_lt.mpr lo), StepShares.written_fixed put, ?_, ?_⟩
    case refine_2 =>
      rw [traceEq]
      exact Arrivals.lifecycle_join_write rec2 ⟨[], by simp, by simp⟩ put
    case refine_3 =>
      rw [storeEq]
      exact StoreSame.lifecycleWrite_put put
    simp only [HostWrote, Bool.false_eq_true, ↓reduceIte]
    exact ⟨n1, sub, done⟩
  | true =>
    obtain ⟨st, found, going, idle, mode, origin, holds, reached, holding, ⟨callers, stack, frames⟩, store1⟩ :=
      waits_after row.ready row.running row.row step
    have busy : st.frames ≠ [] := by rw [frames]; exact List.cons_ne_nil _ _
    obtain ⟨live, z, hz, _, _, run, _⟩ := id ready
    rcases produced_since (R := w.realized src env start received) good found busy going idle mode prior m ex sub
        live with same | ⟨e, b, l, n, sub', size, wait1, made_, eq⟩
    · obtain rfl := Option.some.inj (hz.symm.trans same)
      rw [run] at mode
      cases mode
    · obtain ⟨there, waiting, first, _⟩ := wait1
      rw [origin, reached] at made_
      rw [origin] at eq
      have at_ : e.strand? s = some { st with
          mode := .host (made.counts g.origin).hostCalls dest writes next
            (some (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)) } := by
        rw [eq]
        show Strands.strandAt (Strands.setL n.strands _) s = _
        rw [Strands.produce_strands made_]
        exact Strands.strandAt_setL_self there rfl
      have inside : (e :: b :: l) <:+ prior := by
        rcases List.suffix_cons_iff.mp sub' with same | shorter
        · injection same with same _
          rw [same, hz] at at_
          obtain rfl := Option.some.inj at_
          cases run
        · exact shorter
      have puts := produced_puts made_
      have storeEq : e.store = n.store := by rw [eq]; rfl
      rw [← storeEq] at puts
      rw [holding, store1] at first
      obtain ⟨d, u, l', last, effects, subD, sizeD, wait2, liveD, put, delivered⟩ :=
        resumed_since (R := w.realized src env start received) good at_ busy going idle rfl prior m ex sub' ready
      obtain ⟨foundD, produced, kept, waitedTrace⟩ := wait2
      change SameOn (Readable id s st.holding) e.store u.store at kept
      change ∃ new : List Event, u.trace = e.trace ++ new.toArray ∧
        ∀ x ∈ new, EvApart (Readable id s st.holding) x at waitedTrace
      rw [holding] at kept waitedTrace
      refine ⟨e, ?_, b.store, u.store, d, u :: l', first, puts, kept, subD, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [HostWrote, ↓reduceIte]
        exact ⟨b, l, st, n, inside, Nat.lt_of_succ_le size, there, mode, origin, made_, eq, puts_written _ puts⟩
      · simp only [List.length_cons] at size sizeD ⊢
        omega
      · rw [delivered] at liveD ⊢
        simp only [Strand.goto, frames] at liveD ⊢
        let now := { st with
          steps := st.steps + 1
          mode := .run
          frames := { g with point := next } :: callers }
        refine resumed_ready now liveD stack going idle rfl rfl holding ?_
        refine committed foundD ?_ rfl
        rw [lifecycleWrite_strands put, Machine.emit_strands]
      · rintro x between subX lo hi ⟨z, _, _, seen, runs, _⟩
        by_cases early : between.length ≤ l.length
        · have foundX := waiting x between (List.suffix_of_suffix_length_le subX
            ((List.suffix_cons _ _).trans sub') (by simp only [List.length_cons]; omega)) lo
          obtain rfl := Option.some.inj (seen.symm.trans foundX)
          rw [mode] at runs
          cases runs
        · have foundX := produced x between (List.suffix_of_suffix_length_le subX
            ((List.suffix_cons _ _).trans subD) (by simp only [List.length_cons] at hi ⊢; omega))
            (by simp only [List.length_cons]; omega)
          rw [foundX] at seen
          cases seen
          cases runs
      · rw [← reached]
        exact StepShares.written_fixed put
      · have reach := newest_reached (execution_suffix _ u l' ex ((List.suffix_cons _ _).trans subD))
        have record := ExitHistory.recording (h.runsAt free reach).source
        rw [delivered, ← reached]
        change ∀ v, _ = Held.owned v → Arrivals.JoinWrite _ _ last.trace _
        refine Arrivals.lifecycle_join_write ((Machine.emit_record _ _ _).trans record) ?_ put
        obtain ⟨new, trace, apart⟩ := waitedTrace
        let resume : Event := ⟨s, .hostResume (made.counts g.origin).hostCalls, u.originOf s, false⟩
        refine ⟨new ++ [resume], ?_, ?_⟩
        · unfold Machine.emit
          simp [record, trace, resume, Array.append_assoc]
        · intro x hx
          rcases List.mem_append.mp hx with old | lastEvent
          · exact apart x old
          obtain rfl := List.mem_singleton.mp lastEvent
          simp [EvApart, resume]
      · have saved := StoreSame.lifecycleWrite_put put
        rw [Machine.emit_store] at saved
        rw [delivered, ← reached]
        exact saved

/-- The host may write fewer values than the row selects. At any place
apart from the selected destinations, every such prefix keeps the old read. -/
theorem puts_apart {q : Place} : ∀ (ps : List Place) (vs : List Held) {a b : Store},
    Puts a (ps.zip vs) b → (∀ p ∈ ps, p.overlaps q = false) → b.get? q = a.get? q
  | [], _, _, _, puts, _ => by
    obtain rfl := puts
    rfl
  | _ :: _, [], _, _, puts, _ => by
    obtain rfl := puts
    rfl
  | p :: ps, _ :: vs, _, _, ⟨_, _, put, rest⟩, away =>
    (puts_apart ps vs rest fun x hx => away x (List.mem_cons_of_mem _ hx)).trans
      (StateProof.get?_put_apart put (away p List.mem_cons_self))

/-- Read back a host response in destination order. The response may
end inside a range. Each remaining element then retains its own old value.
An excess value has no pair and contributes no write. -/
theorem puts_readback : ∀ (ps : List Place) (vs : List Held) {a b : Store},
    Puts a (ps.zip vs) b → ps.Pairwise (fun p q => p.overlaps q = false) →
    (∀ pair ∈ ps.zip vs, b.get? pair.1 = some pair.2) ∧
    (∀ q ∈ ps.drop vs.length, b.get? q = a.get? q)
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], _, _, puts, _ => by
    obtain rfl := puts
    simp
  | p :: ps, v :: vs, _, _, ⟨_, _, put, rest⟩, apart => by
    obtain ⟨first, later⟩ := List.pairwise_cons.mp apart
    obtain ⟨written, kept⟩ := puts_readback ps vs rest later
    constructor
    · intro pair mem
      rcases List.mem_cons.mp mem with rfl | tail
      · have same := puts_apart (q := p) ps vs rest (fun q h => by
          rw [Place.overlaps, Bool.or_comm]
          exact first q h)
        exact same.trans (StateProof.get?_put_self put)
      · exact written pair tail
    · intro q mem
      have tail : q ∈ ps.drop vs.length := mem
      exact (kept q tail).trans (StateProof.get?_put_apart put (first q (List.mem_of_mem_drop tail)))

/-- Replay just the returned prefix in the argument store. Agreement
includes whether a destination is a map entry, so each put succeeds
even though hostWritten itself defaults to the old store on failure. -/
theorem replay_prefix : ∀ (ps : List Place) (vs : List Held) {a u v : Store},
    Puts u (ps.zip vs) v → (∀ p ∈ ps, StorePut.Agrees a u p) →
    Puts a (ps.zip vs) (hostWritten a (ps.zip vs))
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | p :: ps, x :: xs, a, _, _, ⟨t, live, put, rest⟩, same => by
    have here := same p List.mem_cons_self
    have exists_ := here.1.1.trans live
    obtain ⟨b, written⟩ := here.putDefined live put
    have next : hostWritten a ((p :: ps).zip (x :: xs)) = hostWritten b (ps.zip xs) := by
      simp only [hostWritten, List.zip_cons_cons, List.foldl_cons, written, Option.getD_some]
    rw [next]
    exact ⟨b, exists_, written, replay_prefix ps xs (a := b) rest fun q hq =>
      (same q (List.mem_cons_of_mem _ hq)).put written put exists_ live⟩

/-- Two executions of the same prefix agree at every listed destination
if they agreed there initially. The suffix may include a whole range. -/
theorem puts_agree : ∀ (ps : List Place) (vs : List Held) {a b u v : Store},
    Puts a (ps.zip vs) b → Puts u (ps.zip vs) v →
    ps.Pairwise (fun p q => p.overlaps q = false) →
    (∀ p ∈ ps, a.get? p = u.get? p) → ∀ p ∈ ps, b.get? p = v.get? p
  | [], _, _, _, _, _, _, _, _, _, _, mem => absurd mem List.not_mem_nil
  | _ :: _, [], _, _, _, _, one, two, _, same, _, mem => by
    obtain rfl := one
    obtain rfl := two
    exact same _ mem
  | p :: ps, x :: xs, _, _, _, _, one, two, apart, same, q, mem => by
    rcases List.mem_cons.mp mem with eq | tail
    · subst q
      have here : (p, x) ∈ (p :: ps).zip (x :: xs) := List.mem_cons_self
      exact ((puts_readback _ _ one apart).1 _ here).trans ((puts_readback _ _ two apart).1 _ here).symm
    · obtain ⟨_, _, put, rest⟩ := one
      obtain ⟨_, _, put', rest'⟩ := two
      obtain ⟨first, later⟩ := List.pairwise_cons.mp apart
      refine puts_agree ps xs rest rest' later (fun z hz => ?_) q tail
      rw [StateProof.get?_put_apart put (first z hz), StateProof.get?_put_apart put' (first z hz)]
      exact same z (List.mem_cons_of_mem _ hz)

/-- A change of point with the same caller keeps the activation that
supplies the frame's reads, including the base of a member. -/
theorem readAct_after (g : Frame SourcePt) {next : SourcePt} (same : next.caller = g.point.caller) :
    ({ g with point := next } : Frame SourcePt).readAct = g.readAct := by
  change next.callAct?.getD ((next.inside.map (·.base)).getD g.act) =
    g.point.callAct?.getD ((g.point.inside.map (·.base)).getD g.act)
  unfold SourcePt.callAct? SourcePt.inside
  rw [same]

/-- Delivery already leaves the activation ready. For a continuation of
that activation the last-row condition therefore identifies the delivered
machine with the arrival itself. -/
theorem host_arrived {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits dest writes next))
    (same : next.caller = g.point.caller) :
    f = { g with point := next } ∧ R.Moment src m prior s f m.view [] ∧
    Resumed m s strand g f ∧
    ∃ atEnd, HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next
      (env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls)
      (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls) atEnd ∧
      ∃ before after,
        SameOn (Readable id s strand.holding) store before ∧
        Puts before ((writes.map strand.reached).zip
          (env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls)) atEnd.store ∧
        SameOn (Readable id s strand.holding) atEnd.store after ∧
        (∀ c, dest.root ≠ .constant c) ∧
        (∀ v, env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls = .owned v →
          Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace (strand.reached dest)) ∧
        after.put (strand.reached dest) (some (env.inputs.hostOutcome g.origin
          (made.counts g.origin).hostCalls)) = some m.store := by
  obtain ⟨atEnd, wrote, before, after, delivered, rest, first, puts, second, sub, later, ⟨runs, resumed⟩, paused, fixed, history, put⟩ :=
    host_delivered h free ex ready arrives row
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have source := (h.runsAt free reach).source
  have straight := ((reached_strands source.1 source.2.2.1).2.2 strand
    (List.mem_of_find?_eq_some row.running)).redirect
  rw [Strand.reached_nil straight dest] at fixed
  have own : ({ g with point := next } : Frame SourcePt).readAct = f.readAct :=
    (readAct_after g same).trans row.own
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · injection eq with here tail
    subst delivered
    subst rest
    obtain ⟨_, _, found, _, _, mode, _, frames⟩ := ready
    obtain ⟨_, _, found', _, _, _, _, frames'⟩ := runs
    obtain rfl := Option.some.inj (found.symm.trans found')
    have moment : R.Moment src m prior s f m.view [] :=
      .inr ⟨made, earlier, g, strand, store, events, .host fn args waits dest writes next, row,
        rfl, m, prior, List.suffix_refl _, later, ⟨_, _, _, found, mode, frames, rfl⟩, paused, rfl⟩
    have frame := (List.cons.inj (frames.symm.trans frames')).1
    exact ⟨frame, moment, by rw [frame]; exact resumed, atEnd, wrote, before, after,
      first, puts, second, fixed, history, put⟩
  · exact absurd runs (row.last delivered rest shorter later _ own)

/-- Induction over the writes actually performed. The target list is
the declaration's, before redirection. The host can stop before the
last target, including before the first element of a range. -/
theorem typed_puts {σ : StateSetting} (reach : Place → Place)
    (P : Store → Prop) (targets : List (Place × σ.Ty))
    (step : ∀ p ty, (p, ty) ∈ targets → ∀ w, typedHeld σ (.owned w) ty = true →
      ∀ a b : Store, P a → a.placeExists (reach p) = true → a.put (reach p) (some (.owned w)) = some b → P b)
    (values : List Held) {a b : Store} (fit : hostWritesFit σ targets values = true)
    (puts : Puts a (((targets.map (·.1)).map reach).zip values) b) (initial : P a) : P b := by
  induction targets generalizing a values with
  | nil =>
    obtain rfl := puts
    exact initial
  | cons target targets ih =>
    cases values with
    | nil =>
      obtain rfl := puts
      exact initial
    | cons v vs =>
      obtain ⟨p, ty⟩ := target
      obtain ⟨u, exists_, put, rest⟩ := puts
      simp only [hostWritesFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at fit
      obtain ⟨first, later⟩ := fit
      have next : P u := by
        cases v with
        | owned w => exact step p ty List.mem_cons_self w first a u initial exists_ put
        | _ => cases first
      exact ih (fun q t mem => step q t (List.mem_cons_of_mem _ mem)) vs later rest next

/-- The ownership check for the executed host event separates the
destinations before any host value is produced. -/
theorem writes_apart {C P Ty : Type} [Code C P] [DecidableEq Ty]
    {ρ : SeqRun C P Ty} {m : Machine P} (real : ρ.Reached m) {s : StrandId}
    {strand : Strand P} {g : Frame P} {store : Store} {events : List RowEvent} {fn : HostFn}
    {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place} {next : P}
    (run : ρ.Running m s strand g)
    (row : execRow strand.reach (Code.rowAt ρ.code g.point g.act) m.store [] =
      .ok store events (.host fn args waits dest writes next)) :
    writes.Pairwise (fun p q => p.overlaps q = false) := by
  obtain ⟨_, _, _, checked⟩ := realizes_at real.1 run
  rw [row] at checked
  obtain ⟨_, _, _, _, acts, leaves⟩ := stepRealizes_ok checked
  unfold stepActs at acts
  simp only [Bool.and_eq_true] at acts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, passed⟩ :=
    Kernel.HostCalls.host_passes acts.2 (stepLeaves_parts leaves).callArgsMatch
  exact passed.apart

/-- The trusted answer and the machine's writes belong to the same
invocation. This also identifies the store just before result delivery. -/
theorem host_ended {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env (m :: prior))
    {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {fn : HostFn} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : SourcePt}
    (row : CallRow R src prior s f.readAct made earlier g strand store events
      (.host fn args waits dest writes next))
    (same : next.caller = g.point.caller)
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {params : List (RootEntry (R.setting src).toRelSetting)} {targets : List (Place × (R.setting src).Ty)}
    (declared : R.declaration src fn = some (sig, ty, written))
    (passed : HostPassed (R.setting src) sig args writes params targets) :
    let value := env.inputs.hostOutcome g.origin (made.counts g.origin).hostCalls
    let values := env.inputs.hostWrites g.origin (made.counts g.origin).hostCalls
    f = { g with point := next } ∧ R.Moment src m prior s f m.view [] ∧
    hostWritesFit (R.setting src) targets values = true ∧
    ResultMeets (R.setting src) sig ty params (.binding g.act sig.contract.result) store
      (hostWritten store ((writes.map strand.reached).zip values)) (R.history src made.trace) value ∧
    (∀ c, dest.root ≠ .constant c) ∧
    ∃ atEnd before after,
      HostWrote (m :: prior) s made earlier g strand store events fn args waits dest writes next value values atEnd ∧
      CallEnds R src (m :: prior) s made earlier g store events params atEnd (.host fn args waits dest writes next) ∧
      SameOn (Readable id s strand.holding) store before ∧
      Puts before (writes.zip values) atEnd.store ∧
      (∀ pair ∈ writes.zip values, atEnd.store.get? pair.1 = some pair.2) ∧
      (∀ q ∈ writes.drop values.length, atEnd.store.get? q = before.get? q) ∧
      SameOn (Readable id s strand.holding) atEnd.store after ∧
      Arrivals.JoinWrite (Readable id s strand.holding) atEnd.trace m.trace dest ∧
      after.put dest (some value) = some m.store := by
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  have running : RunningFrom (R.code src) env (R.startOf src start) made s strand g := by
    obtain ⟨live, _, found, _, idle, mode, frames⟩ := row.ready
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    exact ⟨reaches_started.mp reach, live, row.running, idle, mode, frames⟩
  have real := (h.runsAt free reach).source
  have run : RunningFrame (R.started src start received) env made s strand g := ⟨reach, running.2⟩
  have apart := writes_apart real (Realized.run_running.mpr run) row.row
  have straight := ((reached_strands real.1 real.2.2.1).2.2 strand (List.mem_of_find?_eq_some row.running)).redirect
  have direct : strand.reached = id := funext (Strand.reached_nil straight)
  have gives := hostGives_of_base h.base h.hostArguments running row.row declared passed
  obtain ⟨frame, moment, _, atEnd, wrote, before, after, first, puts, second, fixed, history, put⟩ :=
    host_arrived h free ex ready arrives row same
  have ended : CallEnds R src (m :: prior) s made earlier g store events params atEnd
      (.host fn args waits dest writes next) := .host _ _ _ _ _ _ _ _ _ row.running gives wrote
  obtain ⟨_, _, _, _, dec, actual, fit, meets⟩ := gives
  cases declared.symm.trans dec
  cases passed.2.2.2.1.symm.trans actual.2.2.2.1
  rw [direct, List.map_id] at puts
  rw [Strand.reached_nil straight] at put history
  obtain ⟨v, owned⟩ := meets.1
  obtain ⟨written, untouched⟩ := puts_readback _ _ puts apart
  exact ⟨frame, moment, fit, meets, fixed, atEnd, before, after, wrote, ended, first, puts,
    written, untouched, second, history v owned, put⟩

end Kernel.DescribeProof.HostCalls
