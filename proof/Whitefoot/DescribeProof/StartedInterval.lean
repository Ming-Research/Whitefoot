module

public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.CallProof.Progress
public import Whitefoot.DescribeProof.CalleeEnds.LaunchLine
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.Returns.Started
public import Whitefoot.DescribeProof.Returns.TransferInterval
public import Whitefoot.DescribeProof.SuppliedInterval

/-!
# The activation of a started library function at its return

A new child starts at activation zero, alone in its strand. Only a source body
transfers, so the activation of a library function is still the one that returns,
even if it made other calls.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open ReadyArrivalsProof FrameLevels

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- An activation with a supplied entry cannot run a source body.
Nor does it stand where a member ends: that function has a body
(`CallProof.At`), and an activation runs one function. -/
theorem supplied_outside {next n : Machine SourcePt} {before later : List (Machine SourcePt)}
    {t : StrandId} {y under : Strand SourcePt} {f k : Frame SourcePt} {name : String}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (next :: before) <:+ (n :: later))
    (born : next.strand? t = some y)
    (top : f ∈ y.frames) (mark : (R.layout src).supplied f.point = some name)
    (found : n.strand? t = some under) (mem : k ∈ under.frames) (same : k.act = f.act) :
    ¬ R.InSource src k.point := by
  letI := R.bodyTypes src
  have laid := points_laid h free
  obtain ⟨ms, turns, at_⟩ := turns_of ex
  have here := (at_ n later (List.suffix_refl _)).2
  obtain ⟨le, first⟩ := at_ next before sub
  obtain ⟨i, hi, fn, fd, began, lookup, body⟩ := CallProof.supplied_of turns laid h.paths
    (act := k.act) ⟨_, le, y, by rw [first]; exact List.mem_of_find?_eq_some born, f, top, same.symm, name, mark⟩
  obtain ⟨fn', point, last⟩ := (laid.frames_known h.paths.selfTail turns _ (Nat.le_refl _) under
    (by rw [here]; exact List.mem_of_find?_eq_some found)).1 k mem
  have eq : fn = fn' := by
    rcases began.how with initial | ⟨_, _, _, _, _, _, _, _, _, begins, _, _, _, lt, _⟩ |
        ⟨_, _, _, _, _, _, _, begins, _, _, _, lt⟩
    · obtain ⟨_, _, at₀⟩ := began.entry turns initial hi
      obtain rfl := Option.some.inj (lookup.symm.trans at₀.fn)
      exact (Option.some_ne_none _ (at₀.body.symm.trans body)).elim
    · exact CallProof.Began.same turns begins (Nat.lt_of_lt_of_le lt hi) began hi last (Nat.le_refl _)
    · exact CallProof.Began.same turns begins (Nat.lt_of_lt_of_le lt hi) began hi last (Nat.le_refl _)
  subst fn'
  cases point with
  | node hf hb _ _ =>
    obtain rfl := Option.some.inj (lookup.symm.trans hf)
    rw [body] at hb
    cases hb
  | ended _ written =>
    obtain ⟨_, _, hf, hb⟩ := written
    obtain rfl := Option.some.inj (lookup.symm.trans hf)
    rw [body] at hb
    cases hb
  | supplied _ _ _ marked =>
    have marked : (R.layout src).supplied k.point = some fn := marked
    exact h.placed.supplied _ (by rw [marked]; rfl)

/-- A library function is never replaced by a transfer, which a source body
makes. Its activation, alone in its strand, is the one that returns. -/
theorem supplied_activation (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {made next n : Machine SourcePt} {earlier later : List (Machine SourcePt)} {s t : StrandId}
    {g f k : Frame SourcePt} {st y x : Strand SourcePt} {callers : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {resume : SourcePt} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)} {name : String}
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (next :: made :: earlier) <:+ (n :: later))
    (row : RanRow (R.started src start received) made s st g callers store events
      (.start f.point args dest resume walk))
    (ready : Ready next t f) (born : next.strand? t = some y) (single : y.frames = [f]) (act : f.act = (t, 0))
    (fresh : ¬ FrameStep.Allocated made f.act) (bound : Bound next store f.act args)
    (mark : (R.layout src).supplied f.point = some name)
    (found : n.strand? t = some x) (alone : x.frames = [k]) : k.act = f.act := by
  obtain ⟨_, _, _, _, serves⟩ :=
    Returns.started_serving h free (execution_suffix _ next _ ex sub) row ready born single act fresh bound
  have source := (h.runsAt free (newest_reached ex)).source
  rcases (CalleeEnds.child_interval ex sub found alone).first_transfer ex source serves.ready.under with
    last | ⟨u, l, v, z, j, _, pre, _, _, transfer, _, post⟩
  · exact (Returns.only_top last found alone).1.trans act.symm
  obtain ⟨_, _, old, values, evs, entry, passed, rel, stack, same, run, ran⟩ := id transfer
  have within : (u :: l) <:+ (n :: later) := (List.suffix_cons _ _).trans post.starts
  have there := execution_suffix _ u l ex within
  have running := Realized.run_running.mp run
  have top : old ∈ z.frames := by rw [stack]; exact List.mem_cons_self
  have inside : R.InSource src old.point :=
    row_source h free (newest_reached there) ⟨ClauseReads.ready_of_running running, running.2.2.1, stack, ran⟩ id
      (by intro _ eq; cases eq)
  exact absurd inside (supplied_outside h free there pre.starts born (by rw [single]; exact List.mem_cons_self) mark
    running.2.2.1 top (same.trans act.symm))

/-- The start that added the child bound the arguments of its first
activation, which is the one that returns where the entry is a library
function's. The ordering and the two lookups refer to the same transition. -/
theorem started_entry {m made next n atEnd : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s t : StrandId}
    {g k : Frame SourcePt} {st y under : Strand SourcePt} {callers : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {args : List (String × Held)}
    {dest : Place} {walk : Option (Owned → List ObjId)} {rs : List Owned}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : RanRow (R.started src start received) made s st g callers store events
      (.start entry args (some dest) resume walk))
    (sub : (next :: made :: earlier) <:+ (n :: later))
    (changed : next.strand? s ≠ made.strand? s)
    (absent : made.strand? t = none) (born : next.strand? t = some y)
    (ret : FrameReturns R src prior t under n later k rs atEnd) (alone : under.frames = [k]) :
    ∃ f, Ready next t f ∧ f.point = entry ∧ ¬ FrameStep.Allocated made f.act ∧ Bound next store f.act args ∧
      ∀ name, (R.layout src).supplied entry = some name → k.act = f.act := by
  have here := soFar_before so ret.before
  have first := execution_suffix _ next _ here.execution sub
  obtain ⟨⟨_, step⟩, older⟩ := execution_tail first
  have live : next.ended = none := by
    cases ObjectsMade.reaches_between later n here.execution sub with
    | refl => exact ret.ready.1
    | step _ _ _ _ step _ => exact running_of_stepAt step
  have reach := newest_reached older
  have own := FrameLevels.own_step reach row.ready step live changed
  obtain ⟨f, ready, point, act, began, stored, valid, child, found, single⟩ :=
    CalleeEnds.started_child own row live absent (by rw [born]; rfl)
  obtain rfl := Option.some.inj (born.symm.trans found)
  have fresh := began.fresh
  have runs := h.runsAt free reach
  have enters : Entering (.start entry args (some dest) resume walk) entry args := .inr (.inl ⟨_, _, _, rfl⟩)
  have before := (List.suffix_cons next (made :: earlier)).trans (sub.trans ret.before)
  have names := row_distinct runs covered (so.before _ before) row enters
    (enters_source h free reach row enters)
  have new : f.act ∉ made.store.acts := fun a =>
    fresh ((FrameStep.inv_reaches reach (FrameStep.inv_start _)).acts _ a)
  have bound := row_bound runs row names new stored valid
  subst entry
  exact ⟨f, ready, rfl, fresh, bound, fun _ mark =>
    supplied_activation h free here.execution sub row ready born single act fresh bound mark ret.running alone⟩

end Kernel.DescribeProof.EntryRows
