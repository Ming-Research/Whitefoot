module

public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.CallProof.Progress
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.SuppliedInterval

/-!
# The activation of a started call at its return

A new child starts at activation zero. While a frame lives its stack
level is fixed. A call in that strand therefore cannot supply the frame
returning at level zero, even if the child made other calls.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open ReadyArrivalsProof FrameLevels

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- A child returning with no caller underneath is still in its
initial activation. The executing strand cannot be the root. -/
theorem child_activation (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    {n : Machine SourcePt} {later : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received n later)
    {t : StrandId} {x : Strand SourcePt} {k : Frame SourcePt}
    (child : t ≠ []) (ready : Ready n t k) (found : n.strand? t = some x) (alone : x.frames = [k]) :
    k.act = (t, 0) := by
  have mem := List.mem_of_find?_eq_some found
  have top : k ∈ x.frames := by rw [alone]; exact List.mem_cons_self
  obtain ⟨owned, _⟩ := (h.runsAt free (newest_reached so.execution)).owned
  have own : k.act.1 = t := (ExitHistory.frame_ids owned ready.1 mem k top).trans (ExitOthers.strand_id found)
  rcases frames_began (fun u path => never_overlaps (h.runsAt free path)) later n
      (fun u l sub => by
        intro _ _ _ _ _ _ _ _ _ r
        have there := newest_reached (execution_suffix _ u l so.execution (sub.trans (List.suffix_cons _ _)))
        exact source_never_tails (h.runsAt free there) covered (so.before _ sub) r
          (row_source h free there r id (by intro _ eq; cases eq)))
      so.execution ready.1 x mem k top with first | ⟨next, made, earlier, s, f, sub, first, began, eq, stays⟩
  · rw [first] at own
    exact (child own.symm).elim
  have ex := execution_suffix _ next _ so.execution sub
  obtain ⟨owned₀, _⟩ := (h.runsAt free (newest_reached ex)).owned
  obtain ⟨y, rest, lookup, stack, level⟩ := at_ready first
  have origin := (ExitHistory.frame_ids owned₀ first.1 (List.mem_of_find?_eq_some lookup) f
    (by rw [stack]; exact List.mem_cons_self)).trans (ExitOthers.strand_id lookup)
  have identical : s = t := origin.symm.trans ((congrArg Prod.fst eq).trans own)
  cases identical
  cases began with
  | start =>
    rw [← eq]
  | @call s st g callers store events entry resume args dests row stored valid =>
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have reach := newest_reached older
    have ownStep := FrameLevels.own_step reach row.ready step first.1 (by
      intro same
      rw [same] at lookup
      refine BegunFrames.call_unnumbered g.origin ((FrameReach.struct_reaches reach).allocated
        (List.mem_of_find?_eq_some lookup) (List.mem_append_left _ ?_))
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, by rw [stack]; exact List.mem_cons_self, rfl⟩, rfl⟩)
    obtain ⟨z, hz, frames⟩ := call_stack ownStep row
    have same := Option.some.inj (hz.symm.trans lookup)
    subst z
    have size := congrArg List.length (stack.symm.trans frames)
    obtain ⟨_, y', here, _, pending, _⟩ := ready
    have same := Option.some.inj (here.symm.trans found)
    subst y'
    have bottom : FrameReach.At n _ 0 k.act :=
      at_frames found (above := []) (callers := []) alone (fun _ => by rw [pending]; rfl)
    rw [← eq] at bottom stays
    have kept := (level_kept level later n so.execution sub stays).1
    have zero := level_unique (FrameReach.struct_reaches (newest_reached so.execution)) kept bottom
    simp only [List.length_cons] at size
    omega

/-- Invert the step from the machine where the caller evaluated the
arguments to the machine containing a new strand. -/
theorem start_successor {C P : Type} [Code C P] {c : C}
    {made next : Machine P} {s t : StrandId} {st y : Strand P} {g : Frame P} {callers : List (Frame P)}
    {store : Store} {events : List RowEvent} {entry resume : P} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)}
    (reach : Reaches c env (Machine.start c) made)
    (step : stepBy c env made s = some next)
    (row : RanRow c made s st g callers store events (.start entry args dest resume walk))
    (absent : made.strand? t = none) (born : next.strand? t = some y) (live : next.ended = none) :
    t ≠ [] ∧ y.resultTo = dest ∧ ∃ f, Ready next t f ∧ f.point = entry ∧ f.act = (t, 0) ∧ ¬ FrameStep.Allocated made f.act ∧
      next.store = bindArgs store f.act args ∧
      (made.record = true → ∀ x v ts, (x, v) ∈ args → v.targets = some ts →
        refValid next.trace (.binding f.act x) = true) := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  rw [ReplaySteps.commitOf step raw] at born live ⊢
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  obtain ⟨_, _, found, _, owes, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  rw [stepStrand_row hend look active room owes mode] at raw
  unfold rowStep at raw
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [same] at raw
  simp only [row.frames, row.ran] at raw
  obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env (made.afterRow st.id store events) { st with steps := st.steps + 1, frames := g :: callers }
        g callers (.start entry args dest resume walk) accs eff = .next m₂ e := ⟨_, _, raw⟩
  obtain ⟨stored, hs⟩ := start_grown raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at hs
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  have idY := ExitOthers.strand_id born
  rw [ExitOthers.commit_strand?] at born
  have mem := List.mem_of_find?_eq_some born
  rw [hs] at mem
  have old : ∀ z ∈ made.strands, z.id ≠ t := by
    intro z hz eq
    have exists_ := strand?_of_nodup (strandIds_nodup reach) hz
    rw [eq, absent] at exists_
    cases exists_
  rcases HostCalls.mem_setL mem with rfl | ⟨part, _⟩
  · exact (old st (List.mem_of_find?_eq_some look) idY).elim
  rcases List.mem_append.1 part with prev | new
  · exact (old y prev idY).elim
  obtain rfl := List.mem_singleton.1 new
  change g.origin ++ [(made.counts g.origin).started] = t at idY
  subst t
  refine ⟨by simp, rfl, ?_⟩
  refine ⟨{ point := entry, act := (g.origin ++ [(made.counts g.origin).started], 0),
            origin := g.origin ++ [(made.counts g.origin).started] },
    ⟨live, _, born, rfl, rfl, rfl, [], rfl⟩, rfl, rfl, BegunFrames.start_unnumbered _, stored, ?_⟩
  · intro record x v ts mem refers
    have now := start_valid raw (afterRow_record record _ _ _) mem refers
    rw [Machine.afterRow_counts] at now
    exact now

/-- The start that added the child bound the arguments of its returning
activation. The ordering and the two lookups refer to the same transition. -/
theorem started_entry {m made next n atEnd : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s t : StrandId}
    {g k : Frame SourcePt} {st y under : Strand SourcePt} {callers : List (Frame SourcePt)}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)} {rs : List Owned}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : RanRow (R.started src start received) made s st g callers store events
      (.start entry args dest resume walk))
    (sub : (next :: made :: earlier) <:+ (n :: later))
    (changed : next.strand? s ≠ made.strand? s)
    (absent : made.strand? t = none) (born : next.strand? t = some y)
    (ret : FrameReturns R src prior t under n later k rs atEnd) (alone : under.frames = [k]) :
    y.resultTo = dest ∧ ∃ f, Ready next t f ∧ f.point = entry ∧ k.act = f.act ∧ ¬ FrameStep.Allocated made f.act ∧
      Bound next store f.act args := by
  have here := soFar_before so ret.before
  have first := execution_suffix _ next _ here.execution sub
  obtain ⟨⟨_, step⟩, older⟩ := execution_tail first
  have live : next.ended = none := by
    cases ObjectsMade.reaches_between later n here.execution sub with
    | refl => exact ret.ready.1
    | step _ _ _ _ step _ => exact running_of_stepAt step
  have reach := newest_reached older
  have own := FrameLevels.own_step reach row.ready step live changed
  obtain ⟨child, target, f, ready, point, act, fresh, stored, valid⟩ := start_successor reach own row absent born live
  have same := child_activation h free covered here child ret.ready ret.running alone
  have runs := h.runsAt free reach
  have enters : Entering (.start entry args dest resume walk) entry args := .inr ⟨_, _, _, rfl⟩
  have before := (List.suffix_cons next (made :: earlier)).trans (sub.trans ret.before)
  have names := row_distinct runs covered (so.before _ before) row enters
    (enters_source h free reach row enters)
  have new : f.act ∉ made.store.acts := fun a =>
    fresh ((FrameStep.inv_reaches reach (FrameStep.inv_start _)).acts _ a)
  exact ⟨target, f, ready, point, same.trans act.symm, fresh, row_bound runs row names new stored valid⟩

/-- An activation with a supplied entry cannot run a source body.
The point classification also admits a member endpoint, whose row
immediately returns without touching the store. -/
theorem supplied_or_endpoint {next n : Machine SourcePt} {before later : List (Machine SourcePt)}
    {t : StrandId} {y under : Strand SourcePt} {f k : Frame SourcePt} {name : String}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (next :: before) <:+ (n :: later))
    (born : next.strand? t = some y)
    (top : f ∈ y.frames) (mark : (R.layout src).supplied f.point = some name)
    (found : n.strand? t = some under) (mem : k ∈ under.frames) (same : k.act = f.act) :
    (¬ R.InSource src k.point) ∨ ∃ fn, w.memberEnd k.point = some fn := by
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
    · obtain ⟨_, _, _, at₀⟩ := began.entry turns initial hi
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
  | ended last => exact .inr ⟨_, last⟩
  | supplied _ _ _ marked =>
    have marked : (R.layout src).supplied k.point = some fn := marked
    exact .inl (h.placed.supplied _ (by rw [marked]; rfl))

/-- A bound start has a destination, so its single returning frame
cannot be a member endpoint. Its earlier library mark also excludes a
source body for this activation. -/
theorem started_outside {next n : Machine SourcePt} {before later : List (Machine SourcePt)}
    {t : StrandId} {y under : Strand SourcePt} {f k : Frame SourcePt} {dest : Place} {name : String}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    (sub : (next :: before) <:+ (n :: later))
    (born : next.strand? t = some y) (target : y.resultTo = some dest)
    (top : f ∈ y.frames) (mark : (R.layout src).supplied f.point = some name)
    (found : n.strand? t = some under) (alone : under.frames = [k]) (same : k.act = f.act) :
    ¬ R.InSource src k.point := by
  letI := R.bodyTypes src
  have laid := points_laid h free
  have reached := newest_reached (execution_suffix _ next _ ex sub)
  obtain ⟨z, there, kept⟩ := Owing.strand_along reached (ObjectsMade.reaches_between later n ex sub) born
  have destEq : under.resultTo = some dest := by
    rw [Option.some.inj (found.symm.trans there), kept, target]
  have paid := laid.paid laid.starts_paid (newest_reached ex) under (List.mem_of_find?_eq_some found)
  rw [alone, destEq] at paid
  have noEnd := (paid.2.1 (by simp [CallProof.dueOf])).2.1
  rcases supplied_or_endpoint h free ex sub born top mark found
      (k := k) (by rw [alone]; exact List.mem_cons_self) same with outside | ⟨_, last⟩
  · exact outside
  · exact (Option.some_ne_none _ (last.symm.trans noEnd)).elim

end Kernel.DescribeProof.EntryRows
