module

public import Whitefoot.DescribeProof.ArrivalReads
public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.OwnProofs.StartStep

/-!
# The end of a row that starts a call (part L8, #2123)

After its row a start binds the arguments in the first activation of a new context
and records the start (`start_leaves`). Each argument is an owned value, so no
reference is bound, and the start ends none (`valid_started`). No root the
activation reads is a binding of the new context (`started_taken`), so the arrival
after the arguments' acts agrees with the machine after the step.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof StrandLocal

/-! ## The machine -/

section Machine

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {Q : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

/-- The context a start of the frame `f` begins. -/
abbrev childOf (m : Machine P) (f : Frame P) : StrandId := f.origin ++ [(m.counts f.origin).started]

/-- The step of a start leaves the store of its row with the arguments bound in the
new context, its trace with the start, and the strand at the point after it. -/
theorem start_leaves (hfrom : Q.run.StepFrom m s st m') (run : RunningFrame Q.code Q.env m s st f)
    (hfr : st.frames = f :: callers) {entry n : P} {args : List (String × Held)} {dest : Option Place}
    {walk : Option (Owned → List ObjId)} (hres : Q.result m st f = .ok store evs (.start entry args dest n walk))
    (owned : ∀ z ∈ args, z.2.targets = none) :
    m'.store = bindArgs store (childOf m f, 0) args ∧
      (∃ new : List Event, m'.trace = (m.afterRow s store evs).trace ++ new.toArray ∧
        ∀ x ∈ new, ∃ i, x.kind = .start i) ∧
      m'.strand? s = some { st with
        steps := st.steps + 1
        frames := { f with point := n, children := f.children ++ [childOf m f] } :: callers } := by
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom hfrom run.2.2.2.1 run.2.2.2.2.1 hfr hres
  have none_ : bindEvents (childOf m f, 0) args = [] := by
    unfold bindEvents
    refine List.filterMap_eq_nil_iff.2 fun ⟨x, w⟩ mem => ?_
    have none_ : w.targets = none := owned _ mem
    simp [none_]
  simp only [applyControl, Machine.afterRow_counts] at control
  cases control
  refine ⟨?_, ?_, ?_⟩
  · rw [eq]
    show (Machine.emit _ _ _).store = _
    rw [Machine.emit_store]
    show bindArgs (m.afterRow s store evs).store _ args = _
    rw [Machine.afterRow_store]
  · obtain ⟨new, trace, kinds⟩ := ExitSeparate.emit_new
      ((({ m.afterRow s store evs with
          store := bindArgs (m.afterRow s store evs).store (childOf m f, 0) args
          strands := (m.afterRow s store evs).strands ++ [{
            id := childOf m f
            frames := [{ point := entry, act := (childOf m f, 0), origin := childOf m f }]
            resultTo := dest
            resultRelease := walk }] } : Machine P).setCounts f.origin
          { m.counts f.origin with started := (m.counts f.origin).started + 1 })) st.id
      (.start (childOf m f) :: bindEvents (childOf m f, 0) args)
      ((Machine.afterRow_record _ _ _ _).trans hfrom.2.1.1)
    refine ⟨new, by rw [eq]; exact trace, fun x mem => ?_⟩
    have kind := kinds x mem
    rw [none_] at kind
    exact ⟨_, List.mem_singleton.1 kind⟩
  · have old : m.strands.find? (·.id == s) = some st := hfrom.2.2.1
    rw [eq, ExitOthers.commit_strand?]
    refine FrameStep.strand?_setStrand_self _ (y := st)
      (show st.id = s from ExitOthers.strand_id hfrom.2.2.1) ?_
    unfold Machine.strand?
    rw [Machine.emit_strands]
    show ((m.afterRow s store evs).strands ++ _).find? (·.id == s) = some st
    rw [Machine.afterRow_strands, List.find?_append, old]
    rfl

/-- Records of starts end no reference and bind none. -/
theorem valid_started {r : Root} : ∀ (new : List Event) (t : History), (∀ x ∈ new, ∃ i, x.kind = .start i) →
    refValid (t ++ new.toArray) r = refValid t r
  | [], t, _ => by simp
  | e :: new, t, starts => by
    obtain ⟨i, kind⟩ := starts e List.mem_cons_self
    rw [ConsumeKeeps.append_cons_toArray,
      valid_started new (t.push e) fun x mem => starts x (List.mem_cons_of_mem _ mem)]
    exact valid_after_quiet (fun _ _ _ h => by rw [kind] at h; cases h) (by simp [invEvOf, kind])
      fun _ h => by rw [kind] at h; cases h

/-- A row's store holds references of no binding of the context the frame would
start next, and none into one. -/
theorem started_unnamed (h : Q.run.Reached m) (run : RunningFrame Q.code Q.env m s st f) {ctl : Control P}
    (res : Q.result m st f = .ok store evs ctl) {r : Root} {v : Held} {ts : List Place} (look : store.root? r = some v)
    (targets : v.targets = some ts) : ExitFacts.rootsOf ts v.support (RowControl.Elsewhere .machine (childOf m f)) := by
  have mem := ov_root?_mem look
  obtain ⟨b, x, rfl, within⟩ := StackOrder.refsAfterRow h (Realized.run_running.mpr run) res mem targets
  have exec := res
  unfold Realized.result at exec
  have valid := PlaceFrame.reached (Realized.run_at.mp h.2.2.1)
  have there : b ∈ m.store.acts := by
    have exists_ := (valid.2.1.row exec) _ _ mem
    rw [← (PlaceFrame.rowFrame exec).1]
    simpa [Store.rootExists] using exists_
  have inv := FrameStep.inv_reaches (Realized.run_at.mp h.2.2.1) (FrameStep.inv_start Q.code)
  have other : b.1 ≠ childOf m f := fun same =>
    Nat.lt_irrefl _ ((inv.acts b there).2 f.origin _ (by rw [same]; exact List.prefix_refl _))
  exact ⟨fun q hq => RowControl.elsewhere_of_accessible (ord := .machine) other _ (within.1 q hq),
    fun q hq => RowControl.elsewhere_of_accessible (ord := .machine) other _ (within.2 q hq)⟩

end Machine

/-! ## The arrival -/

section Arrival

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {acts : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {n : SourcePt}

/-- The end of a start's row. -/
theorem started_taken {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (ex : Execution (R.started src entryStart received) env (m :: prior)) (ready : Ready m s f)
    (at_ : m.strand? s = some strand) (along : Along R src m prior s f st0 inputs acts a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (valid : ValidAs m s f.readAct evs (st0.applyAll acts) a) (mine : f.readAct.1 = s) {entry : SourcePt}
    {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (owned : ∀ z ∈ args, z.2.targets = none)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok a.store evs (.start entry args dest n walk))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ObjectTaken R src m prior s f st0 inputs m1 n acts a held ∧ EndsQuiet m m1 s evs := by
  have reach := newest_reached ex
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨stored, ⟨new, trace, starts⟩, found⟩ := start_leaves hfrom run frames row owned
  rw [afterRow_events] at trace
  have other : f.readAct.1 ≠ childOf m f := by
    rw [mine, ← ExitOthers.strand_id at_]
    exact OwnStep.fresh_child (FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src entryStart received)))
      f.origin strand
      (List.mem_of_find?_eq_some at_)
  refine ⟨object_taken (Z := RowControl.Elsewhere .machine (childOf m f)) (fun r mem => ?_) along places ?_ (fun _ => trivial)
    (fun r _ p there => ?_) (fun r v ts look targets => started_unnamed hfrom.1 run row look targets)
    ⟨_, callers, _, found, run.2.2.2.2.1, owes_none run.2.2.2.1, rfl⟩, new, trace, fun e mem _ _ _ kind => ?_⟩
  · rw [valid r mem, trace]
    exact (valid_started new _ starts).symm
  · rw [stored]
    exact SitePlaces.bind_same _ _ _ fun x elsewhere => elsewhere rfl
  · rw [places] at there
    exact RowControl.elsewhere_of_accessible (ord := .machine) other _
      (Arrivals.placed_within (Arrivals.stores_within (h.runsAt free reach).toLandsAt ex) s f there).1
  · obtain ⟨i, is⟩ := starts e mem
    rw [is] at kind
    cases kind

end Arrival

end FormsProof

end Kernel
