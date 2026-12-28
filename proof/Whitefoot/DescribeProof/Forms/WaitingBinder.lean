import Whitefoot.DescribeProof.Forms.WaitingOrigin
import Whitefoot.DescribeProof.Others.Begun
import Whitefoot.DescribeProof.Others.Places
import Whitefoot.OwnProofs.WaitingValid

/-!
# The binding of a waiting statement (part L8, #2123)

The row that begins an atomic statement writes the statement's binding, and
the edge into the block declares it after the wait. So the write is in the
trace of the machine that tests the guard. A reference valid there was bound
before the row, as neither the row nor the wait puts one into another binding
of the activation, and the write did not end it (`waiting_binder`). What the
activation was given to refer to holds no reference still, so a root of the
state placed where the store holds one is at the binding of its own name
(`waiting_named`).
-/

namespace Kernel.FormsProof

open DescribeProof OtherSteps StrandLocal ReadyArrivalsProof
open DescribeProof.Parameters (Pointed pointed_owned)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {st : Strand SourcePt}
  {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic} {next : SourcePt}

theorem waiting_binder (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) {seen : List (Held × Nat)} (look : m.strand? s = some st)
    (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    {fn : SourceFn} {tree p : Tree} {name : String} (fn_ : (R.source src).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body f.point.pos = some tree) (single : atomicTargets tree.stmt = [(name, p)]) :
    refValid m.trace (.binding f.act (binderName name (f.point.pos ++ [0]))) = true ∧
      (∀ y held, y ≠ binderName name (f.point.pos ++ [0]) → m.store.root? (.binding f.act y) = some held →
        held.targets.isNone = false → refValid m.trace (.binding f.act y) = true →
          held.endedBy (.write (Place.binding f.act (binderName name (f.point.pos ++ [0])))) = false) ∧
      ∀ q, Pointed (w.realized src env start received) [] f.act callers q → ∀ v, m.store.get? q = some v →
        v.targets = none := by
  obtain ⟨made, earlier, x, store, evs, _, sub, ready, found, ran, ⟨after, tail, step⟩, idle, _⟩ :=
    waiting_run h free so others look owes mode frames
  have before := soFar_before so sub
  have reach := newest_reached before.execution
  obtain ⟨strand, fn', tree', state, original, H⟩ := here_of h covered free before (so.before _ sub) ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain h free reach ready) ran.row)
  obtain rfl := Option.some.inj (H.at_.symm.trans found)
  obtain rfl := Option.some.inj (H.fn_.symm.trans fn_)
  obtain rfl := Option.some.inj (H.stands.symm.trans stands)
  obtain ⟨kind, first⟩ := waiting_origin h covered free before H ran
  have from_ := step_from h free reach H.at_ step
  have wrote : RowEvent.access { kind := .write, place := Place.binding f.act (binderName name (f.point.pos ++ [0])) }
      none ∈ evs := by
    have row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
        .ok store evs (.atomicBegin o hd next) := ran.row
    have code := (H.row row (fun _ eq => by cases eq)).resolve_right (by rintro ⟨_, _, eq⟩; cases eq)
    rw [code] at row
    obtain ⟨_, _, _, _, _, _, _, _, _, _, log⟩ :=
      found_handle H.reach_plain H.caller H.fn_ H.stands first kind single row
    rw [log]
    refine List.mem_append_right _ ?_
    unfold RowEvent.ofWrite
    split <;> simp
  have written := (List.mem_filterMap.2 ⟨_, wrote, rfl⟩ : (⟨.write,
    Place.binding f.act (binderName name (f.point.pos ++ [0])), false, false⟩ : Access) ∈ RowEvent.accesses evs)
  obtain ⟨z, begins, only⟩ := AtomicWaits.begin_writes from_ ran.owes ran.mode ran.frames ran.row
  obtain rfl : binderName name (f.point.pos ++ [0]) = z :=
    (Root.binding.inj (congrArg Place.root (only _ written fun no => by cases no))).2
  obtain ⟨kept, binds⟩ := AtomicWaits.begin_keeps from_ ran.owes ran.mode ran.frames ran.row
    ⟨_, written, (fun no => by cases no), rfl⟩
  obtain ⟨_, ⟨st1, found1, holds1⟩, new, trace, refs, logs⟩ :=
    AtomicWaits.begins_added (ExitHistory.recording from_.1) H.ready H.at_ ran.row step
  obtain ⟨stored, st1', _, found1', going1, pend1, mode1, frames1⟩ :=
    Began.begins_after H.ready H.at_ ran.row step
  obtain rfl := Option.some.inj (found1.symm.trans found1')
  obtain ⟨_, since, more, trace', quiet⟩ := AtomicWaits.waiting_since (R := w.realized src env start received)
    (fun _ reach => Others.owned_reached h free reach) found1 going1 pend1 mode1 frames1 prior m so.execution tail
    (fun n rest suffix longer => idle n rest suffix (by simp only [List.length_cons] at longer; omega))
  have own : f.act.1 = s := by
    have own := ExitHistory.frame_ids from_.1 H.ready.1 (List.mem_of_find?_eq_some H.at_) f
      (by rw [ran.frames]; exact List.mem_cons_self)
    rwa [ExitOthers.strand_id H.at_] at own
  rw [holds1] at since
  obtain ⟨reached, run⟩ := Others.owned_reached h free (newest_reached so.execution)
  refine ⟨atomicBindingValid reached run (List.mem_of_find?_eq_some look) mode frames begins,
    fun y held ne there refers valid => ?_, fun q pointed v get => ?_⟩
  rotate_left
  · have near : Readable s [] q.root := by
      refine readable_of_accessible own q.root pointed.reaches ?_
      cases root : q.root with
      | state o => exact (pointed.states o root).1
      | _ => exact True.intro
    have got : made.store.get? q = some v := by
      rw [← kept.get? q.path (pointed.away _), ← stored, ← since.get? q.path near]
      exact get
    exact pointed_owned from_.1 (ready_running reach H.ready H.at_).1 ran.frames pointed got
  have whole : m.trace = made.trace ++ (new ++ more).toArray := by
    rw [trace', trace, Array.append_assoc]
    simp
  rw [whole] at valid
  obtain ⟨_, spares⟩ := DescribeProof.valid_since (new ++ more) made.trace (fun e mem q ts b kind => by
    rcases List.mem_append.1 mem with mem | mem
    · rw [binds q ts b (refs e mem q ts b kind)]
      exact fun same => ne (Root.binding.inj same).2.symm
    · exact quiet e mem f.act own q ts b kind y) valid
  have old : made.store.root? (.binding f.act y) = some held := by
    rw [← kept.root (.binding f.act y) (fun same => ne (Root.binding.inj same).2), ← stored,
      ← since.root (.binding f.act y) own]
    exact there
  cases targets : held.targets with
  | none => rw [targets] at refers; cases refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt from_.1 _ held ts old targets
    obtain ⟨e, mem, kind⟩ := logs _ wrote
    obtain ⟨ends, supports, _⟩ := (spares i ts held.support last e (List.mem_append_left _ mem)
      (fun q us b bind => by rw [kind] at bind; cases bind)).1
      (.write (Place.binding f.act (binderName name (f.point.pos ++ [0])))) (by unfold invEvOf; rw [kind]; rfl)
    unfold Held.endedBy
    rw [targets, Option.getD_some, ends, supports]
    rfl

/-- A root of the state where a strand waits is at the binding of its own name, or
outside the activation where the store holds no reference. -/
theorem waiting_named (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) (live : m.ended = none) {seen : List (Held × Nat)}
    (look : m.strand? s = some st) (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers) {fn : SourceFn} {tree p : Tree} {name : String}
    (fn_ : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (single : atomicTargets tree.stmt = [(name, p)]) {state : State (R.setting src)}
    (state_ : R.stateAt src (SPt.of f.point) = some state) :
    ∀ r ∈ state.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → q = Place.binding f.readAct r.1 ∨
      (∀ y, q.root ≠ .binding f.readAct y) ∧ ∀ v, m.store.get? q = some v → v.targets = none := by
  obtain ⟨_, at_⟩ := RootPlaces.placed_at h covered free so look frames
  have empty : st.holding = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, empty, _⟩ := GuardReads.waiting_frame
      (Others.owned_reached h free (newest_reached so.execution)).1 live look owes mode frames
    exact empty
  intro r mem q place
  rcases at_.roots state state_ r mem q place with own | ⟨_, holds, _⟩ | ⟨z, points⟩
  · exact .inl own
  · rw [empty] at holds
    cases holds
  · have pointed := (at_.given z q points).1
    refine .inr ⟨pointed.away, ?_⟩
    rw [empty, at_.own] at pointed
    exact (waiting_binder h covered free so others look owes mode frames fn_ stands single).2.2 q pointed

end Kernel.FormsProof
