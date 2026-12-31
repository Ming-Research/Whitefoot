module

public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.WaysKept.Callers
public import Whitefoot.OwnProofs.StepSharesBinds
public import Whitefoot.ConcurrencyProof.StepSquare

/-!
# The entry and return of a started strand (#2189)

A strand record persists, so its birth precedes the observed return.
The sole returning frame belongs to activation zero of the child.
A nested call cannot supply this frame because its caller remains below it.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open FrameLevels ReadyArrivalsProof

section Steps

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n first launch : Machine P}
  {prior later earlier : List (Machine P)} {s t : StrandId} {under : Strand P}

private theorem persists (reach : Reaches c env (Machine.start c) n) (path : Reaches c env n launch)
    (present : (n.strand? t).isSome = true) : (launch.strand? t).isSome = true := by
  induction path with
  | refl => exact present
  | step x y z src step _ ih =>
    apply ih (reach.tail step)
    obtain ⟨u, found⟩ := Option.isSome_iff_exists.1 present
    rcases FrameReach.record reach step found with same | ⟨_, _, _, _, same, _⟩ <;> rw [same] <;> rfl

theorem birth_before (ex : Execution c env (m :: prior))
    (born : (first :: launch :: earlier) <:+ prior) (absent : launch.strand? t = none)
    (before : (n :: later) <:+ prior) (running : n.strand? t = some under) :
    (first :: launch :: earlier) <:+ (n :: later) := by
  by_cases le : (n :: later).length ≤ (launch :: earlier).length
  · have prev := (List.suffix_cons _ _).trans born
    have sub := List.suffix_of_suffix_length_le before prev le
    have atLaunch := execution_suffix _ launch earlier ex (prev.trans (List.suffix_cons _ _))
    have atEnd := execution_suffix _ n later ex (before.trans (List.suffix_cons _ _))
    have present := persists (t := t) (newest_reached atEnd) (WaysKept.suffix_reaches _ _ atLaunch sub)
      (by rw [running]; rfl)
    rw [absent] at present
    cases present
  exact List.suffix_of_suffix_length_le born before (by simp only [List.length_cons] at le ⊢; omega)

theorem started_child {st : Strand P} {g : Frame P} {rest : List (Frame P)} {store : Store}
    {events : List RowEvent} {entry next : P} {passed : List (String × Held)} {dest : Place}
    {rel : Option (Owned → List ObjId)}
    (step : stepBy c env launch s = some first)
    (row : RanRow c launch s st g rest store events (.start entry passed (some dest) next rel))
    (live : first.ended = none) (absent : launch.strand? t = none) (present : (first.strand? t).isSome = true) :
    t ≠ [] ∧ ∃ f, Ready first t f ∧ f.point = entry ∧ f.act = (t, 0) ∧ Began c launch first t f ∧
      first.store = bindArgs store f.act passed ∧
      (launch.record = true → ∀ x v ts, (x, v) ∈ passed → v.targets = some ts →
        refValid first.trace (.binding f.act x) = true) := by
  obtain ⟨m₂, e, raw⟩ := stepBy_next step
  have eq := ReplaySteps.commitOf step raw
  subst first
  obtain ⟨hend, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (row.found.symm.trans look)
  obtain ⟨_, y, found, _, owes, mode, _⟩ := row.ready
  obtain rfl := Option.some.inj (row.found.symm.trans found)
  rw [stepStrand_row hend look active room owes mode] at raw
  unfold rowStep at raw
  have same : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
  rw [same] at raw
  simp only [row.frames, row.ran] at raw
  obtain ⟨accs, eff, raw⟩ : ∃ (accs : List Access) (eff : List Effect),
      applyControl env (launch.afterRow st.id store events) { st with steps := st.steps + 1, frames := g :: rest } g rest
        (.start entry passed (some dest) next rel) accs eff = .next m₂ e := ⟨_, _, raw⟩
  obtain ⟨stored, strands⟩ := start_grown raw
  rw [Machine.afterRow_strands, Machine.afterRow_counts] at strands
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  obtain ⟨child, held⟩ := Option.isSome_iff_exists.1 present
  rw [ExitOthers.commit_strand?] at held
  have parent := ExitOthers.strand_id look
  rcases StepShares.started_after (m := launch) (m' := m₂) strands (s := s) parent held with
    ⟨rfl, _⟩ | ⟨_, old⟩ | ⟨rfl, rfl⟩
  · rw [absent] at look
    cases look
  · rw [absent] at old
    cases old
  have valid : launch.record = true → ∀ x v ts, (x, v) ∈ passed → v.targets = some ts →
      refValid m₂.trace (.binding (g.origin ++ [(launch.counts g.origin).started], 0) x) = true := by
    intro record x v ts mem targets
    have now := start_valid raw (afterRow_record record _ _ _) mem targets
    rwa [Machine.afterRow_counts] at now
  let id := g.origin ++ [(launch.counts g.origin).started]
  let f : Frame P := { point := entry, act := (id, 0), origin := id }
  refine ⟨?_, f, ?_, rfl, rfl, .start row stored valid, stored, valid⟩
  · change g.origin ++ [_] ≠ []
    simp
  · exact ⟨live, _, held, rfl, rfl, rfl, [], rfl⟩

end Steps

theorem child_activation {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed}
    {m n atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)}
    {t : StrandId} {under : Strand SourcePt} {h : Frame SourcePt} {rs : List Owned}
    (pr : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (covered : StepStaysCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (ret : FrameReturns R src prior t under n later h rs atEnd)
    (alone : under.frames = [h]) (child : t ≠ []) : h.act = (t, 0) := by
  have last := soFar_before so ret.before
  have mem := List.mem_of_find?_eq_some ret.running
  have top : h ∈ under.frames := by rw [alone]; exact List.mem_cons_self
  have reach := newest_reached last.execution
  have own : h.act.1 = t := (ExitHistory.frame_ids (pr.runsAt free reach).owned.1 ret.ready.1 mem h top).trans
    (ExitOthers.strand_id ret.running)
  rcases frames_began (fun u path => never_overlaps (pr.runsAt free path)) later n
      (fun u l sub => by
        intro _ _ _ _ _ _ _ _ _ r
        have there := newest_reached (execution_suffix _ u l last.execution (sub.trans (List.suffix_cons _ _)))
        exact EntryRows.source_never_tails (pr.runsAt free there) covered (last.before _ sub) r
          (row_source pr free there r id (by intro _ eq; cases eq)))
      last.execution ret.ready.1 under mem h top with first | ⟨u, made, earlier, s, f, sub, ready, began, eq, stays⟩
  · rw [first] at own
    exact absurd own.symm child
  have ex := execution_suffix _ u _ last.execution sub
  have owned := (pr.runsAt free (newest_reached ex)).owned.1
  obtain ⟨y, rest, found, stack, level⟩ := at_ready ready
  have same := (ExitHistory.frame_ids owned ready.1 (List.mem_of_find?_eq_some found) f
    (by rw [stack]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  obtain rfl : s = t := same.symm.trans ((congrArg Prod.fst eq).trans own)
  have bottom : FrameReach.At n s 0 h.act := by
    refine at_frames ret.running (above := []) (callers := []) alone fun _ => ?_
    obtain ⟨_, x, look, _, pending, _⟩ := ret.ready
    cases ret.running.symm.trans look
    rw [pending]
    rfl
  rw [eq] at level
  have len := level_unique (FrameReach.struct_reaches reach) (level_kept level later n last.execution sub stays).1 bottom
  have empty := List.eq_nil_of_length_eq_zero len
  subst rest
  cases began with
  | start =>
    exact eq.symm
  | @call sid st g callers store events entry resume args dests row stored valid =>
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have reached := newest_reached older
    have ownStep := FrameLevels.own_step reached row.ready step ready.1 (by
      intro unchanged
      rw [unchanged] at found
      refine BegunFrames.call_unnumbered g.origin ((FrameReach.struct_reaches reached).allocated
        (List.mem_of_find?_eq_some found) (List.mem_append_left _ ?_))
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, by rw [stack]; exact List.mem_cons_self, rfl⟩, rfl⟩)
    obtain ⟨x, lookup, frames⟩ := call_stack ownStep row
    cases Option.some.inj (lookup.symm.trans found)
    rw [stack] at frames
    cases frames

end Kernel.DescribeProof.CalleeEnds
