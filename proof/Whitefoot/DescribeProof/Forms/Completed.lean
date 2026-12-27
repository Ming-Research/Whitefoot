import Whitefoot.DescribeProof.Forms.Leaving
import Whitefoot.DescribeProof.Forms.ObjectEnd
import Whitefoot.OwnProofs.ExitHoldPend

/-!
# The end of a row that completes an atomic statement (part L8, #2123)

The step ends the handle the statement counted as (`complete_leaves`). It changes
no store, and its record ends the references of its own strand into the object's
state [SHARE-2]: those that the state's root leaving scope ends in the symbolic
state (`valid_completed`, `left_completed`). So the act by which that root leaves
leads to an arrival that agrees with the machine after the step
(`completed_taken`). Where the statement's handle was the last, the strand still
owes the object's end of life, which is the release of no place.
-/

namespace Kernel

namespace FormsProof

open DescribeProof OtherSteps StateProof StrandLocal

/-! ## The machine -/

section Machine

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {Q : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}

omit [Code C P] [DecidableEq Ty] in
/-- A completion records itself and the end of the handle it counted as. -/
theorem complete_trace {x mc : Machine P} {o : ObjId} {pend : List Pending} (recording : x.record = true)
    (ok : completeStatement x s [o] = .ok (mc, pend)) :
    mc.trace = Creation.appendEvents (Creation.appendEvents x.trace s (x.originOf s) [.atomicEnd o]) s (x.originOf s)
      [.handleEnd o] := by
  simp only [completeStatement] at ok
  split at ok
  · cases ok
  · rename_i ended
    cases ok
    simp only [endHandle] at ended
    repeat' split at ended
    all_goals first
      | (cases ended; done)
      | (cases ended
         simp only [Machine.emit, Machine.setObj, recording, ↓reduceIte]
         rfl)

/-- The step of a completion leaves the store of its row and its own two
records. -/
theorem complete_leaves (hfrom : Q.StepFrom m s st m') (run : RunningFrame Q.code Q.env m s st f)
    (hfr : st.frames = f :: callers) {o : ObjId} (holds : st.holding = [o]) {n : P}
    (hres : Q.result m st f = .ok store evs (.atomicEnd n)) :
    m'.store = store ∧
      m'.trace = Creation.appendEvents (Creation.appendEvents (m.afterRow s store evs).trace s
        ((m.afterRow s store evs).originOf s) [.atomicEnd o]) s ((m.afterRow s store evs).originOf s) [.handleEnd o] ∧
      ∃ st1, m'.strand? s = some st1 ∧ st1.mode = .run ∧ st1.owedPlaces = [] ∧
        st1.frames = { f with point := n } :: callers := by
  obtain rfl : st.id = s := ExitOthers.strand_id hfrom.2.2.1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom hfrom run.2.2.2.1 run.2.2.2.2.1 hfr hres
  simp only [applyControl, holds] at control
  split at control
  case h_2 => cases control
  rename_i mc pend ok
  cases control
  have found := RowControl.acting_found hfrom eq
    ((OwnStep.complete_strands [o] ok).trans (Machine.afterRow_strands m st.id store evs)) rfl
  refine ⟨?_, ?_, _, found, run.2.2.2.2.1, ?_, rfl⟩
  · rw [eq]
    exact (StackOrder.complete_store [o] ok).trans (Machine.afterRow_store m st.id store evs)
  · have traced := complete_trace ((Machine.afterRow_record _ _ _ _).trans hfrom.2.1.1) ok
    rw [eq]
    exact traced
  · show List.filterMap _ (pend ++ st.pending) = []
    rw [run.2.2.2.1, List.append_nil]
    refine List.filterMap_eq_nil_iff.2 fun it mem => ?_
    obtain ⟨_, _, rfl⟩ := Hold.completeStatement_pend _ _ _ _ ok it mem
    rfl

end Machine

/-! ## The references the completion ends -/

section History

variable {t : History} {r : Root} {s : StrandId} {o : ObjId} {held : Held}

/-- The records of a completion end the references of its strand into the object's
state, and no other. -/
theorem valid_completed (g : StrandId) (mine : r.strand? = some s)
    (last : refValid t r = true → ∃ i, lastBind t r = some (i, held.targets.getD [], held.support)) :
    refValid (Creation.appendEvents (Creation.appendEvents t s g [.atomicEnd o]) s g [.handleEnd o]) r =
      (refValid t r && !held.endedBy (.scopeEnd [.state o])) := by
  have completes : completesState r (held.targets.getD []) held.support ⟨s, .atomicEnd o, g, false⟩ =
      held.endedBy (.scopeEnd [.state o]) := by
    rw [Bool.eq_iff_iff, ended_scope]
    simp only [completesState, mine, beq_self_eq_true, Bool.true_and, List.any_eq_true, List.mem_append, beq_iff_eq,
      List.mem_singleton]
  have quiet : Unbinding (⟨s, .atomicEnd o, g, false⟩ : Event) := fun _ _ _ h => nomatch h
  have first : refValid (t.push ⟨s, .atomicEnd o, g, false⟩) r =
      (refValid t r && !held.endedBy (.scopeEnd [.state o])) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · intro valid
      have old := valid_before (last_unbinding quiet) valid
      obtain ⟨i, last⟩ := last old
      exact ⟨old, completes.symm.trans (valid_of_push last quiet valid).2.2⟩
    · rintro ⟨valid, spared⟩
      obtain ⟨i, last⟩ := last valid
      exact Creation.valid_push last valid _ (last_unbinding quiet) (fun ev h => by simp [invEvOf] at h)
        (completes.trans spared)
  have ends : refValid ((t.push ⟨s, .atomicEnd o, g, false⟩).push ⟨s, .handleEnd o, g, false⟩) r =
      refValid (t.push ⟨s, .atomicEnd o, g, false⟩) r :=
    valid_after_quiet (e := ⟨s, .handleEnd o, g, false⟩) (fun _ _ _ h => nomatch h) (by simp [invEvOf])
      fun _ h => nomatch h
  rw [Creation.append_cons, Creation.append_nil, Creation.append_cons, Creation.append_nil, ends, first]

/-- With that trace as its history an arrival is one the root of the object's
state has left. -/
theorem left_completed {σ : StateSetting} {hist : Array Event → σ.History} (reads : ReadsTrace σ hist) {st : State σ}
    {act : ActId} {a : ArrivalAt σ} (g : StrandId) (mine : act.1 = s)
    (valid : ∀ x ∈ st.roots, σ.refValid a.history (.binding act x.1) = refValid t (.binding act x.1))
    (refs : RefsLast st act t a) {root : String} (place : a.place root = some ⟨.state o, []⟩) :
    historyLeft st a { a with history := hist (Creation.appendEvents (Creation.appendEvents t s g [.atomicEnd o]) s g
      [.handleEnd o]) } root = true := by
  have leaving : a.leaving root = [.state o] := by simp [ArrivalAt.leaving, place]
  simp only [historyLeft, validAfter, leaving, List.all_eq_true, Option.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  intro x mem q at_
  refine .inr fun held there => ?_
  cases owned : held.targets.isNone with
  | true => exact .inl rfl
  | false =>
    obtain ⟨rfl, last⟩ := refs x mem q at_ held there owned
    refine .inr ?_
    show σ.refValid (hist _) (.binding act x.1) = (σ.refValid a.history (.binding act x.1) && _)
    rw [(reads _ _).1, valid x mem]
    exact valid_completed g (congrArg some mine) last

end History

/-! ## The arrival -/

section Arrival

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {evs : List RowEvent} {root : String} {n : SourcePt}

/-- The end of a row that completes the statement on the object the strand holds,
whose state the root `root` stands for. The store stays as it was. -/
theorem completed_taken {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (reads : ReadsTrace (R.setting src) (R.history src)) (ready : Ready m s f) (at_ : m.strand? s = some strand)
    (along : Along R src m prior s f st0 inputs done a held)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r)
    (valid : ValidAs m s f.readAct evs (st0.applyAll done) a)
    (refs : RefsLast (st0.applyAll done) f.readAct (m.emit s (evs.map RowEvent.toEvKind)).trace a)
    (mine : f.readAct.1 = s) {o : ObjId} (holds : strand.holding = [o]) (place : a.place root = some ⟨.state o, []⟩)
    (row : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok a.store evs (.atomicEnd n))
    (step : stepBy (R.started src entryStart received) env m s = some m1) :
    ∃ a1 out, ObjectTaken R src m prior s f st0 inputs m1 n (done ++ [.leave root]) a1 out ∧ a1.store = a.store ∧
      m1.store = a.store := by
  have hfrom := step_from h free reach at_ step
  obtain ⟨run, callers, frames⟩ := ready_running reach ready at_
  obtain ⟨store, trace, st1, found, mode, owes, going⟩ := complete_leaves hfrom run frames holds row
  rw [afterRow_events] at trace
  have left := left_completed reads ((m.afterRow s a.store evs).originOf s) mine valid refs place
  rw [← trace] at left
  have taken : ActsTaken (R.setting src) (st0.applyAll done) [.leave root] a
      { a with history := R.history src m1.trace } held
      (FromAct (st0.applyAll done) (.leave root) a { a with history := R.history src m1.trace } held) := by
    refine taken_here fun v _ _ => ⟨rfl, fun x mem gone => ?_, left⟩
    have known : (st0.applyAll done).has x.name = true :=
      has_of_mem (show x ∈ (st0.applyAll done).nodes from mem)
    rw [known] at gone
    cases gone
  exact ⟨_, _, object_taken (Z := fun _ => True) (fun _ _ => by exact (reads _ _).1) (along.step taken fun _ => rfl)
    places (by rw [store]; exact .refl _) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    ⟨st1, callers, f.children, found, mode, owes, going⟩, rfl, store⟩

end Arrival

end FormsProof

end Kernel
