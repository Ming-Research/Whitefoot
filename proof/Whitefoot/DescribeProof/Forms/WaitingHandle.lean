module

public import Whitefoot.DescribeProof.Forms.Began
public import Whitefoot.DescribeProof.Forms.BeginReplay
public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.DescribeProof.Forms.Waiting
public import Whitefoot.DescribeProof.Others.Begun

/-!
# The targets and bindings at the machine that tests a guard (part L8, #2123)

The waiting strand has taken no row since the begin. Other steps
preserve both the local inputs of each handle and the new references.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof StrandLocal ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {made m : Machine SourcePt} {earlier prior : List (Machine SourcePt)}

theorem waiting_handle (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) (live : m.ended = none)
    {st x : Strand SourcePt} (look : m.strand? s = some st)
    {fn : SourceFn} {tree : Tree} {state : State (R.setting src)} {inputs : SValuation → Prop}
    (H : Here R src made earlier s f x fn tree state inputs)
    (kind : tree.stmt.prod = "atomic_stmt") (first : f.point.phase = 0)
    {callers : List (Frame SourcePt)} {store : Store} {evs : List RowEvent}
    {o : ObjId} {hd : Atomic} {next : SourcePt}
    (ran : StepUses.Ran (R.started src start received) made x f callers store evs (.atomicBegin o hd next))
    {after : Machine SourcePt} (sub : (after :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some after)
    (idle : ∀ n later, (n :: later) <:+ prior → earlier.length < later.length → ∀ g, ¬ Ready n s g) :
    (∃ entry : Arrival, enterWith fn.body f.point.pos 0 = some entry ∧
      next = {fn := f.point.fn, pos := entry.1.1, phase := entry.1.2}) ∧
    ∀ z ∈ atomicTargets tree.stmt,
      (∃ i ∈ hd.held o, m.store.get? (Place.binding f.readAct (binderName z.1 (f.point.pos ++ [0]))) =
        some (.ref ⟨.state i, []⟩)) ∧
      ∃ i events place, (∀ e ∈ events, e.IsRead) ∧ Walks (Q := SourcePt) st.reach m.store
        (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
          (tree.stmt.tokens.length * 4 + 8) z.2) (.gives m.store events place) ∧
        st.reach.redirect = [] ∧
        ({kind := .read, place := place.place} : Access).defined m.store st.reach.holding = true ∧ m.store.get? place.place = some (.owned (.handle i)) := by
  have past := execution_suffix (m :: prior) after (made :: earlier) ex sub
  have from_ := step_from h free (newest_reached (execution_tail past).2) H.at_ step
  obtain ⟨stored, waiting, rest, found, going, pend, mode, frames⟩ :=
    Began.begins_after H.ready H.at_ ran.row step
  have kept := (Began.begin_since (R := w.realized src env start received)
    found going pend mode frames prior m ex
    (h.runsAt free (newest_reached ex)).toLandsAt.landed sub live
    (fun n later suffix size g _ => idle n later suffix size g)).2
  rw [stored] at kept
  have local_ : SameOn (Readable ActOrder.machine.home s []) store m.store := by
    refine ⟨fun root near => kept.root root ?_, fun act y near => kept.act act y near⟩
    cases root <;> first | exact near | cases near
  have row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  rcases H.row row (fun _ eq => by cases eq) with code | ⟨_, _, bad⟩
  · rw [code] at row
    obtain ⟨ws, ⟨_, _, _, same, writes, targets⟩, _, values⟩ :=
      Began.binds_ran H.reach_plain (Began.atomicRow_binds H.fn_ H.caller H.stands kind first) row
    obtain ⟨rfl, rfl, _⟩ := Control.atomicBegin.inj same
    obtain ⟨entry, _, walks⟩ := found_handles H.reach_plain H.caller H.fn_ H.stands first kind
      (AtomicWaits.begin_writes from_ ran.owes ran.mode ran.frames ran.row) row
    rw [H.own]
    refine ⟨entry, fun z hz => ⟨?_, ?_⟩⟩
    · have own := ExitHistory.frame_ids from_.1 H.ready.1 (List.mem_of_find?_eq_some H.at_) f
        (by rw [ran.frames]; exact List.mem_cons_self)
      rw [ExitOthers.strand_id H.at_] at own
      obtain ⟨v, mem⟩ := writes z hz
      obtain ⟨u, hu, before⟩ := values _ mem
      obtain ⟨i, held, eq⟩ := (targets _ hu).2
      change u = _ at eq
      subst u
      exact ⟨i, held, (local_.get? [] (r := .binding f.act (binderName z.1 (f.point.pos ++ [0]))) own).trans before⟩
    · have plain := ((reached_strands (h.runsAt free (newest_reached ex)).source.1 (h.runsAt free (newest_reached ex)).source.2.2.1).2.2 st
        (List.mem_of_find?_eq_some look)).redirect
      obtain ⟨i, events, place, passes, defined, got, inside⟩ := walks z hz
      have straight : st.reach.redirect = [] := by unfold Strand.reach; split <;> exact plain
      obtain ⟨quiet, walk, yes, read⟩ := begin_replay (r := st.reach) from_ h.ownership.named (beginsUnheld_of_waits h.ownership.waits from_.1)
        ran.owes ran.mode ran.frames ran.row
        ((h.frozenUnread free made (newest_reached (execution_tail past).2)).2 s x f store evs _
          (Realized.run_running.mp (row_runs (h.runsAt free (newest_reached (execution_tail past).2)) H.ready H.at_).2)
          ran.row).2
        passes defined got inside local_
        (by rw [H.reach_plain]; exact straight)
      exact ⟨i, events, place, quiet, walk, straight, yes, read⟩
  · cases bad

end Kernel.FormsProof
