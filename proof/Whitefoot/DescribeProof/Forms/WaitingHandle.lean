import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Forms.BeginReplay
import Whitefoot.DescribeProof.Forms.ObjectEnd
import Whitefoot.DescribeProof.Forms.Waiting

/-!
# The target and binding at the machine that tests a guard (part L8, #2123)

The waiting strand has taken no row since the begin. Other steps
preserve both its local handle inputs and the new reference. The
realized strand at the first wait supplies the single-target fact.
-/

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
    ∃ name p entry, atomicTargets tree.stmt = [(name, p)] ∧ enterWith fn.body f.point.pos 0 = some entry ∧
      next = {fn := f.point.fn, pos := entry.1.1, phase := entry.1.2} ∧
      m.store.get? (Place.binding f.readAct (binderName name (f.point.pos ++ [0]))) =
        some (.ref ⟨.state o, []⟩) ∧
      ∃ events place, (∀ e ∈ events, e.IsRead) ∧ Walks (Q := SourcePt) st.reach m.store
        (withPlace (R.params src) (R.source src) f.readAct (scopeAt fn f.point.pos)
          (tree.stmt.tokens.length * 4 + 8) p) (.gives m.store events place) ∧
        m.store.placeExists place.place = true ∧ m.store.get? place.place = some (.owned (.handle o)) := by
  have past := execution_suffix (m :: prior) after (made :: earlier) ex sub
  have from_ := step_from h free (newest_reached (execution_tail past).2) H.at_ step
  obtain ⟨stored, waiting, rest, found, going, pend, mode, frames⟩ :=
    Began.begins_after H.ready H.at_ ran.row step
  have kept := (Began.begin_since (R := w.realized src env start received)
    (fun _ reach => Others.owned_reached h free reach) found going pend mode frames prior m ex sub live
    (fun n later suffix size g _ => idle n later suffix size g)).2
  rw [stored] at kept
  have local_ : SameOn (Readable s []) store m.store := by
    refine ⟨fun root near => kept.root root ?_, fun act y near => kept.act act y near⟩
    cases root <;> first | exact near | cases near
  have alone := ((reached_strands (codeRealizes h.accepts h.ownership free) (newest_reached past)).2.2
    waiting (List.mem_of_find?_eq_some found)).alone _ _ _ _ mode
  have row : execRow x.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  rcases H.row row (fun _ eq => by cases eq) with code | ⟨_, _, bad⟩
  · rw [code] at row
    obtain ⟨_, _, ⟨name, p, targets, _⟩, _⟩ :=
      Began.binds_ran H.reach_plain (Began.atomicRow_binds H.fn_ H.caller H.stands kind first) row
        (by intro _ _ _ eq; cases eq; exact alone)
    obtain ⟨entry, entered, dst, u, events, place, passes, defined, got, put, log⟩ :=
      found_handle H.reach_plain H.caller H.fn_ H.stands first kind targets row
    rw [H.own]
    refine ⟨name, p, entry, targets, entered, dst, ?_, events, place, ?_⟩
    · have own := ExitHistory.frame_ids from_.1 H.ready.1 (List.mem_of_find?_eq_some H.at_) f
        (by rw [ran.frames]; exact List.mem_cons_self)
      rw [ExitOthers.strand_id H.at_] at own
      exact (local_.get? [] (r := .binding f.act (binderName name (f.point.pos ++ [0]))) own).trans
        (StateProof.get?_put_self put)
    · have plain := ((reached_strands (codeRealizes h.accepts h.ownership free) (newest_reached ex)).2.2 st
        (List.mem_of_find?_eq_some look)).redirect
      exact begin_replay from_ h.ownership.named (beginsUnheld_of_waits h.ownership.waits from_.1)
        ran.owes ran.mode ran.frames ran.row passes defined got log local_
        (by rw [H.reach_plain]; unfold Strand.reach; split <;> exact plain)
  · cases bad

end Kernel.FormsProof
