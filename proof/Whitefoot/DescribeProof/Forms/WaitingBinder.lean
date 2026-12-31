module

public import Whitefoot.DescribeProof.Forms.WaitingOrigin
public import Whitefoot.DescribeProof.Others.Begun
public import Whitefoot.DescribeProof.Others.Places
public import Whitefoot.OwnProofs.WaitingValid

/-!
# The bindings of a waiting statement (part L8, #2123)

The row that begins an atomic statement writes the statement's bindings, and
the edge into the block declares them after the wait. So the writes are in the
trace of the machine that tests the guard. A reference valid there is one of
them, to the whole state of an object, or was bound before the row, as neither
the row nor the wait puts one into another binding of the activation, and the
writes did not end it (`waiting_binder`). What the
activation was given to refer to holds no reference still, so a root of the
state placed where the store holds one is at the binding of its own name
(`waiting_named`).
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof OtherSteps StrandLocal ReadyArrivalsProof
open DescribeProof.Parameters (Pointed pointed_owned)

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {s : StrandId} {f : Frame SourcePt}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {st : Strand SourcePt}
  {callers : List (Frame SourcePt)} {o : ObjId} {hd : Atomic} {next : SourcePt}

/-- A write of a binding of the activation ends no reference to a whole state. -/
private theorem state_spared (r : Root) (i : ObjId) :
    (Held.ref ⟨.state i, []⟩).endedBy (.write ⟨r, []⟩) = false := by
  simp [Held.endedBy, Held.targets, Held.support, Held.base, Held.selectors, RefSupport.endedBy, RefSupport.places, invalidates,
    machineRel]

theorem waiting_binder (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (others : OthersKeep R src env m prior) {seen : List (Held × Nat)} (look : m.strand? s = some st)
    (owes : st.pending = []) (mode : st.mode = .atomic o hd seen next) (frames : st.frames = f :: callers)
    {fn : SourceFn} {tree : Tree} (fn_ : (R.source src).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body f.point.pos = some tree)
    (bound : ∀ z ∈ atomicTargets tree.stmt, ∃ i : ObjId,
      m.store.get? (Place.binding f.act (binderName z.1 (f.point.pos ++ [0]))) = some (.ref ⟨.state i, []⟩)) :
    (∀ z ∈ atomicTargets tree.stmt,
      refValid m.trace (.binding f.act (binderName z.1 (f.point.pos ++ [0]))) = true ∧
      ∀ y held, y ≠ binderName z.1 (f.point.pos ++ [0]) → m.store.root? (.binding f.act y) = some held →
        held.targets.isNone = false → refValid m.trace (.binding f.act y) = true →
          held.endedBy (.write (Place.binding f.act (binderName z.1 (f.point.pos ++ [0])))) = false) ∧
      ∀ q, Pointed (w.realized src env start received) [] f.act callers q → ∀ v, m.store.get? q = some v →
        v.targets = none := by
  obtain ⟨made, earlier, x, store, evs, _, sub, ready, found, ran, ⟨after, tail, step⟩, idle, _⟩ :=
    waiting_run (h.runsAt free (newest_reached so.execution)).toLandsAt so others look owes mode frames
  have before := soFar_before so sub
  have reach := newest_reached before.execution
  obtain ⟨strand, fn', tree', state, original, H⟩ := here_of (h.runsAt free reach) covered (so.before _ sub) ready
    (SiteCode.has_of_ran h.contexts.sites (Others.ready_plain (h.runsAt free reach) ready) ran.row)
  obtain rfl := Option.some.inj (H.at_.symm.trans found)
  have sameFn : fn' = fn := Option.some.inj (H.fn_.symm.trans fn_)
  subst fn'
  have sameTree : tree' = tree := Option.some.inj (H.stands.symm.trans stands)
  subst tree'
  obtain ⟨kind, first⟩ := waiting_origin h covered free before H ran
  have from_ := step_from h free reach H.at_ step
  have records := AtomicWaits.begin_records from_ ran.owes ran.mode ran.frames ran.row
  have row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) := ran.row
  have code := (H.row row (fun _ eq => by cases eq)).resolve_right (by rintro ⟨_, _, eq⟩; cases eq)
  rw [code] at row
  obtain ⟨_, wrote, _⟩ := found_handles H.reach_plain H.caller H.fn_ H.stands first kind
    (AtomicWaits.begin_writes from_ ran.owes ran.mode ran.frames ran.row) row
  have written : ∀ a ∈ RowEvent.accesses evs, a.kind = .write → AtomicWaits.BoundAt f tree a.place.root := by
    obtain ⟨_, ⟨_, _, _, _, _, named⟩, writes, _⟩ :=
      Began.binds_ran H.reach_plain (Began.atomicRow_binds H.fn_ H.caller H.stands kind first) row
    intro a mem hw
    rcases writes a mem hw with no | ⟨v, hv⟩
    · cases no
    obtain ⟨z, hz, eq⟩ := (named _ hv).1
    exact ⟨z, hz, congrArg Place.root eq⟩
  obtain ⟨kept, binds⟩ := AtomicWaits.begin_keeps from_ ran.owes ran.mode ran.frames ran.row written
  obtain ⟨_, ⟨st1, found1, holds1⟩, new, trace, refs, logs⟩ :=
    AtomicWaits.begins_added (ExitHistory.recording from_.1) H.ready H.at_ ran.row step
  obtain ⟨stored, st1', _, found1', going1, pend1, mode1, frames1⟩ :=
    Began.begins_after H.ready H.at_ ran.row step
  obtain rfl := Option.some.inj (found1.symm.trans found1')
  obtain ⟨_, since, more, trace', quiet⟩ := AtomicWaits.waiting_since (R := w.realized src env start received)
    found1 going1 pend1 mode1 frames1 prior m so.execution
    (h.runsAt free (newest_reached so.execution)).toLandsAt.landed tail
    (fun n rest suffix longer => idle n rest suffix (by simp only [List.length_cons] at longer; omega))
  have own : f.act.1 = s := by
    have own := ExitHistory.frame_ids from_.1 H.ready.1 (List.mem_of_find?_eq_some H.at_) f
      (by rw [ran.frames]; exact List.mem_cons_self)
    rwa [ExitOthers.strand_id H.at_] at own
  rw [holds1] at since
  obtain ⟨reached, run⟩ := (h.runsAt free (newest_reached so.execution)).owned
  refine ⟨fun z hz => ⟨?_, fun y held ne there refers valid => ?_⟩, fun q pointed v get => ?_⟩
  rotate_right
  · have near : Readable ActOrder.machine.home s [] q.root := by
      refine readable_of_accessible (ord := .machine) own q.root pointed.ordinary pointed.reaches ?_
      cases root : q.root with
      | state o => exact (pointed.states o root).1
      | _ => exact True.intro
    have got : made.store.get? q = some v := by
      rw [← kept.get? q.path (fun ⟨_, _, same⟩ => pointed.away _ same), ← stored, ← since.get? q.path near]
      exact get
    exact pointed_owned from_.1 (Realized.run_running.mpr (ready_running reach H.ready H.at_).1) ran.frames pointed got
  · obtain ⟨_, y, begins, at_⟩ := records _
      (List.mem_filterMap.2 ⟨_, wrote z hz, rfl⟩ : (⟨.write,
        Place.binding f.act (binderName z.1 (f.point.pos ++ [0])), false, false⟩ : Access) ∈ RowEvent.accesses evs)
      fun no => by cases no
    have same : binderName z.1 (f.point.pos ++ [0]) = y := (Root.binding.inj (congrArg Place.root at_)).2
    rw [same]
    exact atomicBindingValid reached run (List.mem_of_find?_eq_some look) mode frames begins
  by_cases other : AtomicWaits.BoundAt f tree (.binding f.act y)
  · obtain ⟨z', hz', eq⟩ := other
    obtain ⟨i, stored'⟩ := bound z' hz'
    have stored' : m.store.root? (.binding f.act (binderName z'.1 (f.point.pos ++ [0]))) =
        some (.ref ⟨.state i, []⟩) := stored'
    rw [← eq, there] at stored'
    rw [Option.some.inj stored']
    exact state_spared _ i
  have whole : m.trace = made.trace ++ (new ++ more).toArray := by
    rw [trace', trace, Array.append_assoc]
    simp
  rw [whole] at valid
  obtain ⟨_, spares⟩ := DescribeProof.valid_since (new ++ more) made.trace (fun e mem q ts b kind => by
    rcases List.mem_append.1 mem with mem | mem
    · exact fun same => other (same ▸ binds q ts b (refs e mem q ts b kind))
    · exact quiet e mem f.act own q ts b kind y) valid
  have old : made.store.root? (.binding f.act y) = some held := by
    rw [← kept.root (.binding f.act y) other, ← stored, ← since.root (.binding f.act y) own]
    exact there
  cases targets : held.targets with
  | none => rw [targets] at refers; cases refers
  | some ts =>
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt from_.1 _ held ts old targets
    obtain ⟨e, mem, kind⟩ := logs _ (wrote z hz)
    obtain ⟨ends, supports, _⟩ := (spares i ts held.support last e (List.mem_append_left _ mem)
      (fun q us b bind => by rw [kind] at bind; cases bind)).1
      (.write (Place.binding f.act (binderName z.1 (f.point.pos ++ [0])))) (by unfold invEvOf; rw [kind]; rfl)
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
    (frames : st.frames = f :: callers) {fn : SourceFn} {tree : Tree}
    (fn_ : (R.source src).fn? f.point.fn = some fn) (stands : stmtAt fn.body f.point.pos = some tree)
    (bound : ∀ z ∈ atomicTargets tree.stmt, ∃ i : ObjId,
      m.store.get? (Place.binding f.act (binderName z.1 (f.point.pos ++ [0]))) = some (.ref ⟨.state i, []⟩))
    {state : State (R.setting src)}
    (state_ : R.stateAt src (SPt.of f.point) = some state) :
    ∀ r ∈ state.roots, ∀ q, (R.reading src m prior s f).place r.1 = some q → q = Place.binding f.readAct r.1 ∨
      (∀ y, q.root ≠ .binding f.readAct y) ∧ ∀ v, m.store.get? q = some v → v.targets = none := by
  obtain ⟨_, at_⟩ := RootPlaces.placed_at (h.runsAt free (newest_reached so.execution)).toLandsAt covered so look frames
  have empty : st.holding = [] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, empty, _⟩ := GuardReads.waiting_frame
      (h.runsAt free (newest_reached so.execution)).source
      (h.runsAt free (newest_reached so.execution)).owned.2 live look owes mode frames
    exact empty
  intro r mem q place
  rcases at_.roots state state_ r mem q place with own | ⟨_, holds, _⟩ | ⟨z, points⟩
  · exact .inl own
  · rw [empty] at holds
    cases holds
  · have pointed := (at_.given z q points).1
    refine .inr ⟨pointed.away, ?_⟩
    rw [empty, at_.own] at pointed
    exact (waiting_binder h covered free so others look owes mode frames fn_ stands bound).2 q pointed

end Kernel.FormsProof
