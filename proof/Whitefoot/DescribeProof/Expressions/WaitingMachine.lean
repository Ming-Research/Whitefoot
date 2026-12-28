import Whitefoot.DescribeProof.Expressions.WaitingLookup
import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Forms.Waiting
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.WaitingAbove

/-!
# Repeating the source handle lookup at a live wait (#2225)

The entry phase is a property of the source point. No valuation of
symbolic acts or availability of the guarded object is used here.
-/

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
    split <;> simp [phase, runLeavePhase]

/-- The lookup in a store `t` whose values at the places the walk reads are
the waiting machine's. -/
theorem waiting_lookup_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {strand : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    (look : m.strand? s = some strand) (pending : strand.pending = [])
    (mode : strand.mode = .atomic o hd seen next) (frames : strand.frames = f :: callers)
    (phase : f.point.phase = 0) {fn : SourceFn} {tree : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (kind : tree.stmt.prod = "atomic_stmt") {x : String} {p : Tree} (target : (x, p) ∈ atomicTargets tree.stmt)
    {t : Store} (cut : atomicTargets tree.stmt = [(x, p)] → ∀ q : Place, Readable f.readAct.1 [] q.root →
      q.root ≠ .binding f.readAct (binderName x (f.point.pos ++ [0])) → q.Open →
      ∀ v, t.get? q = some v → m.store.get? q = some v) :
    HandleReads m f.readAct t
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (tree.stmt.tokens.length * 4 + 8) p fun _ => .outside "end of handle resolution") := by
  letI := R.bodyTypes src
  obtain ⟨made, earlier, st, g, rest, store, evs, _, ready, running, ran, eq, ⟨after, sub, step⟩, idle⟩ :=
    FormsProof.waited prior m ex strand seen look mode
  rw [frames] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  have past := execution_suffix (m :: prior) after (made :: earlier) ex sub
  have reach := newest_reached (execution_tail past).2
  have caller := ready_plain h free reach ready
  have own : f.readAct = f.act := (SourcePt.reading_plain caller).1 f.act
  have row : execRow st.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  have code : Code.rowAt (R.code src) f.point f.act =
      sourceRowOf (R.params src) (R.source src) posInfo f.point f.act :=
    begin_source (c := R.code src) caller phase row
  obtain ⟨owned, run⟩ := row_runs h free reach ready running
  have plain : st.reach.redirect = [] := by
    have clear := ((reached_strands owned.1 owned.2.2.1).2.2 st (List.mem_of_find?_eq_some running)).redirect
    unfold Strand.reach
    split <;> exact clear
  have alone := Began.ran_alone (R := w.realized src env start received) ready running row step
    (owned_reached h free (newest_reached past)).1
  rw [code] at row
  obtain ⟨_, _, ⟨z, q, targets, _⟩, _⟩ :=
    Began.binds_ran plain (Began.atomicRow_binds found caller stands kind phase) row alone
  rw [targets] at target
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp target)
  obtain ⟨⟨k, startRow⟩, _, _, _, u, es, place, passes, _, _, _, log⟩ :=
    found_target plain caller found stands phase kind targets row
  have result : (w.realized src env start received).result made st f =
      .ok store evs (.atomicBegin o hd next) := ran.row
  obtain ⟨idx, j, b, node, a, _, at_⟩ := SharesKept.at_of owned run result
  let d := SharesKept.contextOf owned (owned_reached h free reach).2 run ran.frames result at_
  obtain ⟨name, path, guard, last⟩ : ∃ name path guard, node.evs.getLast? = some (.atomicBegin name path guard) := by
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
    (fun _ r => owned_reached h free r) present going pend waitingMode stack prior m ex sub live
    (fun n later suffix size g _ => idle n later (suffix.trans (List.suffix_cons _ _)) size g)).2
  rw [stored] at kept
  have id := ExitHistory.frame_ids owned ready.1 (List.mem_of_find?_eq_some running) f
    (by rw [ran.frames]; exact List.mem_cons_self)
  rw [ExitOthers.strand_id running] at id
  have since : SameOn (Readable f.act.1 []) store m.store := by
    rw [id]
    refine ⟨fun root near => kept.root root ?_, fun act y near => kept.act act y near⟩
    cases root <;> first | exact near | cases near
  conv => arg 4; rw [own]
  rw [own] at cut
  have within : ReadsOpen (withPlace (R.params src) (R.source src) f.act (scopeAt fn f.point.pos)
      (tree.stmt.tokens.length * 4 + 8) p fun _ => (.outside "end of handle resolution" : Row SourcePt)) :=
    SourceCopies.closed_withPlace readsOpen_closed
      (SourceNames.scopeAt (h.contexts.names.source fn (List.mem_of_find?_eq_some found)) f.point.pos)
      fun _ _ => readsOpen_closed.outside _
  refine resolution_done d (h.ownership.attempts free) (h.ownership.headers free) h.ownership.named
    h.ownership.states only (owned_reached h free (newest_reached ex)).1 live look pending mode frames
    own plain empty (code.trans startRow) passes (fetch := {kind := .read, place := place.place})
    (bind := {kind := .write, place := Place.binding f.act (binderName x (f.point.pos ++ [0]))}) ?_ rfl since
    within (FormsProof.machine_plain h free reach).store (cut targets)
  change RowEvent.accesses evs = _
  rw [log, RowEvent.accesses_append, RowEvent.accesses_append, List.append_assoc]
  rfl

/-- The lookup at the waiting machine's own reading. It takes no valuation,
no test of the guard and no exclusion of another holder. -/
theorem waiting_lookup {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {strand : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic}
    {seen : List (Held × Nat)} {next : SourcePt}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    (look : m.strand? s = some strand) (pending : strand.pending = [])
    (mode : strand.mode = .atomic o hd seen next) (frames : strand.frames = f :: callers)
    (phase : f.point.phase = 0) {fn : SourceFn} {tree : Tree}
    (found : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (kind : tree.stmt.prod = "atomic_stmt") {x : String} {p : Tree} (target : (x, p) ∈ atomicTargets tree.stmt) :
    HandleReads m f.readAct (R.reading src m prior s f).store
      (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
        (tree.stmt.tokens.length * 4 + 8) p fun _ => .outside "end of handle resolution") :=
  waiting_lookup_at h free ex live look pending mode frames phase found stands kind target
    fun _ _ _ _ _ _ got => got

end Kernel.DescribeProof
