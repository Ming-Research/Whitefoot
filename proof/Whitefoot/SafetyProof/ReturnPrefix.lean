module

public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeProof.Forms.RowEnd
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.DescribeProof.SiteRows
public import Whitefoot.SafetyProof.EdgeReleases

/-! # Which returning rows have run

The last ready occurrence is tested only inside the prior history.
If the very next step is outside that history and leaves the strand
unchanged, the returning row may still be pending. -/

@[expose] public section

namespace Kernel.DescribeProof

open ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {n u m atEnd : Machine SourcePt}
    {prior later xs : List (Machine SourcePt)} {s : StrandId} {under : Strand SourcePt}
    {k saved f : Frame SourcePt} {rest : List (Frame SourcePt)} {rs : List Owned}

private theorem return_logs (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) n)
    {source : StepSource} (step : stepAt (R.started src start received) env n source = some u)
    (changed : u.strand? s ≠ n.strand? s) : atEnd.trace.toList <+: u.trace.toList := by
  obtain ⟨_, st, found, _, due, mode, _⟩ := ret.ready
  have equal := Option.some.inj (ret.running.symm.trans found)
  subst st
  have own : source.concerns = s := by
    apply Classical.byContradiction
    intro other
    exact changed ((StrandSteps.otherKeeps reach step ret.running (Ne.symm other)).trans ret.running.symm)
  have turn : stepBy (R.started src start received) env n s = some u := by
    cases source with
    | strand t =>
      have eq : t = s := own
      subst t
      exact step
    | host t =>
      have eq : t = s := own
      subst t
      obtain ⟨_, _, _, _, _, _, _, look, _, waiting, _⟩ := Strands.stepAt_host step
      cases ret.running.symm.trans look
      rw [mode] at waiting
      cases waiting
    | terminate =>
      obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
      exact (changed (by unfold Machine.strand?; rw [same])).elim
  obtain ⟨store, events, ran, rfl⟩ := ret.row
  obtain ⟨_, _, control, rfl⟩ := ReplaySteps.rowNextOf turn ret.running due mode stack ran
  obtain ⟨y, wrote, rfl, _, _⟩ := applyControl_ret_cons control
  let a := n.afterRow under.id store events
  have record : a.record = true :=
    (Machine.afterRow_record _ _ _ _).trans (FrameReach.struct_reaches reach).inv.record
  have pre := FrameSample.emit_grows (m := a) record under.id (activationEnd a k.act)
  have kept := (Machine.emit_record a under.id (activationEnd a k.act)).trans record
  rw [← ExitOthers.strand_id ret.running]
  -- Dropping the activation changes the store. Installing the
  -- caller and committing preserve the trace after the writes.
  change a.trace.toList <+: y.trace.toList
  exact FrameRows.writes_grow (a := a)
    (m := (a.emit under.id (activationEnd a k.act)).dropActivation k.act)
    (m' := y) pre kept wrote

/-- If a different strand took the last step and the same frame
is still on top at the member return, its row has no events. -/
theorem return_prefix_or_pending
    (ex : Execution (R.started src start received) env (m :: xs))
    (path : u :: prior <:+ m :: xs)
    (ready : Ready m s f ∨ Reader.WaitsAtGuard m s f)
    (member : (f.point.callAct?.isSome && f.point.phase == memberReturnPhase) = true)
    (ret : FrameReturns R src prior s under n later k rs atEnd)
    (stack : under.frames = k :: saved :: rest) :
    atEnd.trace.toList <+: m.trace.toList ∨
      (u :: prior <:+ xs ∧ prior = n :: later ∧ u.strand? s = some under) := by
  have run := execution_suffix _ u prior ex path
  have sub := ret.before.trans (List.suffix_cons u prior)
  obtain ⟨x, next, source, step⟩ := next_machine _ n later run sub
    (Nat.lt_succ_of_le ret.before.length_le)
  have reach := newest_reached (execution_suffix _ n later run sub)
  by_cases same : x.strand? s = n.strand? s
  · have here := same.trans ret.running
    rcases List.suffix_cons_iff.mp next with eq | old
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rcases List.suffix_cons_iff.mp path with eq | earlier
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        have top : ∃ fs, under.frames = f :: fs := by
          rcases ready with ⟨_, z, look, _, _, _, fs, frames⟩ | ⟨z, fs, _, _, _, _, look, _, _, frames⟩
          all_goals
            have equal := Option.some.inj (here.symm.trans look)
            subst z
            exact ⟨fs, frames⟩
        obtain ⟨fs, frames⟩ := top
        have eq := (List.cons.inj (stack.symm.trans frames)).1
        subst k
        obtain ⟨called, phase⟩ := Bool.and_eq_true_iff.mp member
        obtain ⟨a, role⟩ := Option.isSome_iff_exists.mp called
        have returns : f.point.returnsMember = true := by
          simp only [SourcePt.returnsMember, called, phase, Bool.true_or, Bool.and_true]
        obtain ⟨t, evs, ran, rfl⟩ := ret.row
        obtain ⟨_, rfl, _⟩ := MemberStacks.return_row (c := R.code src) role returns ran
        left
        rw [FormsProof.afterRow_events, List.map_nil, Machine.emit_nil]
        exact ObjectPlaces.tracePrefix reach (ObjectsMade.reaches_between _ _ ex sub)
      · exact .inr ⟨earlier, rfl, here⟩
    have live : x.ended = none := by
      obtain ⟨_, _, _, move⟩ := next_machine _ x (n :: later) run next
        (Nat.lt_succ_of_le old.length_le)
      exact running_of_stepAt move
    have stays : (FrameSlot.mk s under.frames.tail.length k.act).Through (n :: later) (x :: n :: later) := by
      rw [stack, List.tail_cons]
      refine ⟨List.suffix_cons _ _, fun v ys left right => ?_⟩
      rcases List.suffix_cons_iff.mp right with eq | prev
      · cases eq
        exact FrameSlot.at_top here stack
      · cases prev.eq_of_length_le left.length_le
        exact FrameSlot.at_top ret.running stack
    obtain ⟨_, z, found, active⟩ := ret.ready
    exact (ret.last x _ old (Nat.lt_succ_self _) stays ⟨live, z, same.trans found, active⟩).elim
  have within := next.trans path
  exact .inl ((return_logs ret stack reach step same).trans
    (ObjectPlaces.tracePrefix (newest_reached (execution_suffix _ x _ ex within))
      (ObjectsMade.reaches_between _ _ ex within)))

#print axioms return_prefix_or_pending

end Kernel.DescribeProof
