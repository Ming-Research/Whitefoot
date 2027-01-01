module

public import Whitefoot.DescribeProof.Expressions.WaitingLookup
public import Whitefoot.DescribeProof.Forms.Began
public import Whitefoot.DescribeProof.Forms.Waiting
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.OwnProofs.WaitingAbove

/-!
# Repeating the source handle lookup at a live wait (#2225)

The entry phase is a property of the source point. No valuation of
symbolic acts or availability of the guarded object is used here. The
waiting machine has only landed (`LandsAt`): its own row, its answers and
its guard are not read. The machine whose row began the statement ran it.
-/

@[expose] public section


namespace Kernel.DescribeProof

open ReadyArrivalsProof Others StrandLocal

private theorem begin_source {c : SiteCode} {pt : SourcePt} {act : ActId}
    {r : StrandReach} {s t : Store} {events : List RowEvent} {o : ObjId}
    {hd : Atomic} {next : SourcePt} (caller : pt.caller = none) (phase : pt.phase = 0)
    (ran : execRow r (c.rowAt pt act) s [] = .ok t events (.atomicBegin o hd next)) :
    c.rowAt pt act = sourceRowOf c.base.params c.base.source posInfo pt act := by
  cases site : c.siteAt pt with
  | some z =>
    simp only [SiteCode.rowAt, site] at ran
    rcases own_execRow_finishes r (RowReasons.siteRow_controls site act) ran with
      ⟨_, _, _, bad⟩ | ⟨_, bad, _⟩ <;> cases bad
  | none =>
    simp only [SiteCode.rowAt, site, caller, SiteCode.plainRow]
    split <;> simp [phase, runLeavePhase, loopLaunchPhase]

/-- The lookup in a store `t` whose values at the places the walk reads are
the waiting machine's. -/
theorem waiting_lookup_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {strand : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt}
    (h : LandsAt w permits src env start received m) (tries : AttemptsMatch w src env start received)
    (rows : ∀ n ∈ prior, RowsStayLocalIn (R.started src start received) env n)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    (look : m.strand? s = some strand) (pending : strand.pending = [])
    (mode : strand.mode = .atomic o hd seen next) (frames : strand.frames = f :: callers)
    (phase : f.point.phase = 0) {fn : SourceFn} {tree : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (kind : tree.stmt.prod = "atomic_stmt") {x : String} {p : Tree} (target : (x, p) ∈ atomicTargets tree.stmt)
    {t : Store} (cut : ∀ q : Place, Readable id f.readAct.1 [] q.root →
      (∀ z ∈ atomicTargets tree.stmt, q.root ≠ .binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) → q.Open →
      ∀ v, t.get? q = some v → m.store.get? q = some v) :
    HandleReads m f.readAct t
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (tree.stmt.tokens.length * 4 + 8) p fun _ => .outside "end of handle resolution") := by
  letI := R.bodyTypes src
  obtain ⟨made, earlier, st, g, rest, store, evs, before, ready, running, ran, eq, ⟨after, sub, step⟩, idle⟩ :=
    FormsProof.waited prior m ex strand seen look mode
  rw [frames] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  have there := h.earlier ex before
  have caller := ready_plain there ready
  have own : f.readAct = f.act := (SourcePt.reading_plain caller).1 f.act
  have row : execRow st.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  have code : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act :=
    begin_source (c := R.code src) caller phase row
  obtain ⟨owned, run⟩ := row_runs there ready running
  have plain : st.reach.redirect = [] := by
    have clear := ((reached_strands owned.1 owned.2.2.1).2.2 st (List.mem_of_find?_eq_some running)).redirect
    unfold Strand.reach
    split <;> exact clear
  rw [code] at row
  obtain ⟨_, ⟨_, _, _, _, _, bound⟩, writes, _⟩ :=
    Began.binds_ran plain (Began.atomicRow_binds found caller stands kind phase) row
  obtain ⟨made_, walks⟩ := found_target plain caller found stands phase kind row
  obtain ⟨k, v, lead, u, es, place, path, passes, inside⟩ := walks (x, p) target
  rw [← code] at path
  have result : (w.realized src env start received).run.result made st f =
      .ok store evs (.atomicBegin o hd next) := ran.row
  obtain ⟨idx, j, b, node, a, _, at_⟩ := SharesKept.at_of_outside owned run result
  let d := SharesKept.contextOf owned there.owned.2 run ran.frames result at_
  obtain ⟨_, _, _, last⟩ : ∃ name handle guard, node.evs.getLast? = some (.atomicBegin name handle guard) := by
    have control := at_.control
    unfold controlMatches at control
    generalize nodeReleases (ctxAt d.R.tc (d.R.pr idx) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have control := (Bool.and_eq_true_iff.mp control).2
    split at control
    · exact ⟨_, _, _, by assumption⟩
    · cases control
  have only := StepShares.single_of at_.formed last rfl
  have empty : st.reach.holding = [] := by
    have within := ((reached_strands owned.1 owned.2.2.1).2.2 st (List.mem_of_find?_eq_some running)).within
    have unheld := beginsUnheld_of_waits h.ownership.waits owned s st f run store evs o hd next result
    simp [Strand.reach, unheld, within]
  obtain ⟨stored, waiting, _, present, going, pend, waitingMode, stack⟩ :=
    Began.begins_after ready running ran.row step
  have kept := (Began.begin_since (R := w.realized src env start received)
    present going pend waitingMode stack prior m ex h.landed sub live
    (fun n later suffix size g _ => idle n later (suffix.trans (List.suffix_cons _ _)) size g)).2
  rw [stored] at kept
  have own_ : f.act.1 = s :=
    (ExitHistory.frame_ids owned ready.1 (List.mem_of_find?_eq_some running) f
      (by rw [ran.frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id running)
  have since : SameOn (Readable id f.act.1 []) store m.store := by
    rw [own_]
    refine ⟨fun root near => kept.root root ?_, fun act y near => kept.act act y near⟩
    cases root <;> first | exact near | cases near
  conv => arg 4; rw [own]
  rw [own] at cut
  have within : ReadsOpen (withPlace (R.params src) (R.source src) f.act (scopeAt fn f.point.pos)
      (tree.stmt.tokens.length * 4 + 8) p fun _ => (.outside "end of handle resolution" : Row SourcePt)) :=
    SourceCopies.closed_withPlace readsOpen_closed
      (SourceNames.scopeAt (h.contexts.names.source fn (List.mem_of_find?_eq_some found)) f.point.pos)
      fun _ _ => readsOpen_closed.outside _
  refine resolution_done d tries.attempts tries.headers h.ownership.named
    h.ownership.states only h.landed.arrived h.landed.run live look pending mode frames
    own plain empty
    ((h.frozenUnread made there.reaches).2 s st f store evs _ (Realized.run_running.mp run) ran.row).2 path passes inside
    (binders := (atomicTargets tree.stmt).map fun z => binderName z.1 (f.point.pos ++ [0])) ?_ ?_ since
    within (FormsProof.machine_plain h.static (fun _ _ _ _ => rows made (before.subset List.mem_cons_self))
      there.reaches).store fun q near apart => cut q near fun z hz =>
      apart _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  · intro a mem write
    rcases writes a mem write with old | ⟨v, mem⟩
    · cases old
    · obtain ⟨z, hz, eq⟩ := (bound _ mem).1
      exact ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, eq⟩
  · intro b hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
    exact made_ z hz

/-- The lookup at the waiting machine's own reading. It takes no valuation,
no test of the guard and no exclusion of another holder. -/
theorem waiting_lookup {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {strand : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt}
    (h : LandsAt w permits src env start received m) (tries : AttemptsMatch w src env start received)
    (rows : ∀ n ∈ prior, RowsStayLocalIn (R.started src start received) env n)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    (look : m.strand? s = some strand) (pending : strand.pending = [])
    (mode : strand.mode = .atomic o hd seen next) (frames : strand.frames = f :: callers)
    (phase : f.point.phase = 0) {fn : SourceFn} {tree : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (kind : tree.stmt.prod = "atomic_stmt") {x : String} {p : Tree} (target : (x, p) ∈ atomicTargets tree.stmt) :
    HandleReads m f.readAct (R.reading src m prior s f).store
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (tree.stmt.tokens.length * 4 + 8) p fun _ => .outside "end of handle resolution") :=
  waiting_lookup_at h tries rows ex live look pending mode frames phase found stands kind target
    fun _ _ _ _ _ got => got

end Kernel.DescribeProof
