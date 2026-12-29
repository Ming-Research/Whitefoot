import Whitefoot.DescribeProof.InPlaceScopes

/-!
# The store between an operation and the next arrival (#2192)

A jump, join or scope exit keeps the objects held by the strand. After
accounting for pending releases, the strand can therefore use the same
readable roots through the wait for its next row.
-/

namespace Kernel.DescribeProof.InPlaceCalls

open ReadyArrivalsProof FormsProof Arrivals StrandLocal Others

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n : Machine SourcePt} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {f g : Frame SourcePt} {strand st : Strand SourcePt} {store : Store} {events : List RowEvent}
  {ctl : Control SourcePt} {roots : List String} {dst : SourcePt}

private theorem holding_after (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    st.holding = strand.holding := by
  obtain ⟨sid, _, _, _, _, _, _, raw, rfl⟩ := row_step row.ready row.running row.row step
  rw [ExitOthers.commit_strand?] at found
  have holds : ∀ (u : Machine SourcePt) (x : Strand SourcePt), (u.setStrand x).strand? s = some st →
      u.strands = made.strands → x.id = s → x.holding = strand.holding →
      st.holding = strand.holding := by
    intro u x there same id held
    have before : u.strand? s = some strand := by
      unfold Machine.strand?
      rw [same]
      exact row.running
    obtain rfl := Option.some.inj (there.symm.trans (FrameStep.strand?_setStrand_self u id before))
    exact held
  have kept := Machine.afterRow_strands made s store events
  rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩ <;> simp only [applyControl] at raw
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · injection raw with raw _
    subst raw
    exact holds _ _ found kept sid rfl
  · split at raw
    · injection raw with raw _
      subst raw
      cases roots with
      | nil => exact holds _ _ found kept sid rfl
      | cons => exact holds _ _ found ((Machine.emit_strands _ _ _).trans kept) sid rfl
    · cases raw

theorem operation_since {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events ctl)
    (leads : Leads [] roots dst ctl)
    (sub : (n :: made :: earlier) <:+ (m :: prior))
    (step : stepBy (R.started src start received) env made s = some n) (found : n.strand? s = some st) :
    f.point = dst ∧ SameOn (Readable s strand.holding) (n.store.emptied st.owedPlaces) m.store := by
  rw [← holding_after row leads step found]
  have empty : ∀ z : Strand SourcePt, z.pending = [] → z.owedPlaces = [] := by
    intro z none_
    rw [owedPlaces_eq, none_]
    rfl
  by_cases once : GoesAtOnce ctl
  · have good : ∀ x, Reaches (R.started src start received) env (Machine.start (R.started src start received)) x →
        (w.realized src env start received).Reached x ∧ (w.realized src env start received).AgreedRun x :=
      fun _ reach => owned_reached h free reach
    obtain ⟨z, k, callers, here, mode, frames, act, plain⟩ := runs_after row.ready row.running row.row step once
    obtain rfl := Option.some.inj (found.symm.trans here)
    have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
    have own := (read_ready h free reach row.ready).symm.trans row.own
    obtain ⟨last, atLast, _, stack, _, _, same⟩ :=
      store_since (R := w.realized src env start received) good here mode frames plain prior m ex sub ready.1
        fun x rest suffix size there => row.last x rest suffix (by simp only [List.length_cons] at size; omega)
          k ((read_ready h free (newest_reached (execution_suffix _ x rest ex
            (suffix.trans (List.suffix_cons _ _)))) there).trans (act.trans own)) there
    obtain ⟨_, _, now, _, pending, _, _, top⟩ := ready
    cases atLast.symm.trans now
    rw [empty _ pending] at same
    refine ⟨?_, same⟩
    have eq := (List.cons.inj (top.symm.trans stack)).1
    rw [eq]
    rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
    · obtain ⟨_, _, atStep, _, next, _⟩ := goto_step row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
    · cases once
    · obtain ⟨_, _, atStep, _, next, _⟩ :=
        exit_step (ExitHistory.recording (good made reach).1) row.ready row.running row.row step
      cases here.symm.trans atStep
      exact congrArg Frame.point (List.cons.inj (frames.symm.trans next)).1
  · have join : ctl = .join dst := by
      rcases leads with ⟨rfl | rfl, _⟩ | ⟨rel, rfl⟩
      · exact absurd True.intro once
      · rfl
      · exact absurd True.intro once
    subst ctl
    obtain ⟨_, _, here, _, _, frame, same, _⟩ := joined_since h free ex ready arrives row sub
    obtain ⟨_, _, atStep, _, _, pending, _⟩ := join_step row.ready row.running row.row step
    cases found.symm.trans here
    cases found.symm.trans atStep
    rw [empty _ pending]
    exact ⟨congrArg Frame.point frame, same⟩

end Kernel.DescribeProof.InPlaceCalls
