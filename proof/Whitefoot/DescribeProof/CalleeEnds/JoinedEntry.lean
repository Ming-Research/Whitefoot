module

public import Whitefoot.DescribeProof.CalleeEnds.Child
public import Whitefoot.DescribeProof.CalleeEnds.LaunchLine
public import Whitefoot.DescribeProof.FrameLevels
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.CalleeEnds.JoinedArguments

/-! # The arguments of the actual start that a join observes (#2189) -/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open EntryRows

theorem joined_entry {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {m made n atEnd first launch : Machine SourcePt} {prior earlier later launchPrior : List (Machine SourcePt)}
    {s t : StrandId} {act : ActId} {under : Strand SourcePt} {g h : Frame SourcePt} {rs : List Owned}
    {passed : List (String × Held)} {acts : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (pr : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (covered : StepStaysCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (ret : FrameReturns R src prior t under n later h rs atEnd) (alone : under.frames = [h])
    (before : (made :: earlier) <:+ prior)
    (started : R.StartRow src (made :: earlier) s act launch launchPrior g passed acts info)
    (birth : (first :: launch :: launchPrior) <:+ (made :: earlier))
    (absent : launch.strand? t = none) (present : (first.strand? t).isSome = true)
    (calls : CallsTake R src env start launch launchPrior) :
    (first :: launch :: launchPrior) <:+ (n :: later) ∧
    ∃ f strand store events ctl st inputs a1 args, Ready first t f ∧ f.act = (t, 0) ∧
      ChildLine (R.started src start received) env t (first :: launch :: launchPrior) (t, 0) (n :: later) h.act ∧
      ¬ FrameStep.Allocated launch f.act ∧ EntryRows.Bound first store f.act passed ∧
      EntryRows.PassedTo R src launch launchPrior s g strand store events ctl f.point passed st acts info inputs a1 args := by
  have sub := birth_before so.execution (birth.trans before) absent ret.before ret.running
  have atFirst := soFar_before so (birth.trans before)
  obtain ⟨⟨_, step⟩, ex⟩ := execution_tail atFirst.execution
  have runs := pr.runsAt free (newest_reached ex)
  have live : first.ended = none := by
    cases WaysKept.suffix_reaches _ _ (soFar_before so ret.before).execution sub with
    | refl => exact ret.ready.1
    | step _ _ _ _ moved _ => exact StepSquare.going moved
  obtain ⟨other, suffix, changed⟩ := started.before
  have same := (List.suffix_of_suffix_length_le suffix birth (by simp)).eq_of_length (by simp)
  obtain rfl := (List.cons.inj same).1
  have own := FrameLevels.own_step runs.reaches started.ready step live changed
  obtain ⟨strand, store, events, entry, dest, next, rel, found, ran⟩ := started.row
  obtain ⟨_, y, look, _, _, _, rest, frames⟩ := started.ready
  cases Option.some.inj (found.symm.trans look)
  let ctl : Control SourcePt := .start entry passed (some dest) next rel
  have row : RanRow (R.started src start received) launch s strand g rest store events ctl :=
    ⟨started.ready, found, frames, ran⟩
  obtain ⟨line, _, f, ready, point, id, began, stored, valid⟩ := started_child_line
    (soFar_before so ret.before).execution sub ret.running alone own row live absent present
  have enters : Entering ctl entry passed := .inr (.inl ⟨_, _, _, rfl⟩)
  have inside := enters_source pr free runs.reaches row enters
  have described := atFirst.before _ (List.suffix_refl _)
  have distinct := row_distinct runs covered described row enters inside
  have fresh := began.fresh
  have bound := row_bound runs row distinct
    (fun mem => fresh ((FrameStep.inv_reaches runs.reaches (FrameStep.inv_start _)).acts _ mem)) stored valid
  obtain ⟨inputs, st, traced, state⟩ := ready_state runs.static covered described row.ready inside
  have owed : (SPt.of g.point, acts, info) ∈ (R.symbolic src).owedCalls := List.mem_append_right _ started.given
  obtain ⟨pt, control, names, given, _⟩ := owed_row pr.accepts pr.reads (Others.ready_plain runs row.ready)
    state owed ran enters.passes
  have samePoint : entry = pt := by
    rcases control with ⟨_, _, bad⟩ | ⟨_, _, _, eq⟩ | ⟨_, bad⟩
    · cases bad
    · exact (Control.start.inj eq).1
    · cases bad
  subst pt
  obtain ⟨a1, args, taken⟩ := (calls.starts described s g strand row.ready found acts info st inputs started.given state
    traced store events entry passed (some dest) next rel ran).2
  have transfer := owed_transfer pr.reads owed state
  rw [← List.append_nil acts] at transfer
  obtain ⟨well, folds, covers⟩ := transfer_covers covered R src pr.accepts pr.reads pr.laws pr.sound transfer state
    (traced_run traced) taken.1
  refine ⟨sub, f, strand, store, events, ctl, st, inputs, a1, args, ready,
    id, line, fresh, bound, ?_⟩
  rw [point]
  exact ⟨row.ready, found, ran, enters, names, state, traced, owed, given, taken, well, folds, covers⟩

end Kernel.DescribeProof.CalleeEnds
