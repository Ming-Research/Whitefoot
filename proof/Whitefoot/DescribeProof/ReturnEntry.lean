import Whitefoot.DescribeProof.FrameLevels
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.ExitFrames

/-!
# The entry of a frame that returned

A frame above the waiting caller cannot be the initial activation. Its
beginning therefore identifies the machine where the caller's own row
bound the arguments, even when the same function was called repeatedly.
-/

namespace Kernel.DescribeProof.EntryRows

theorem returned_entry {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made n : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k below : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {rs : List Owned} {atEnd : Machine SourcePt} {callers : List (Frame SourcePt)}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (covered : StepStaysCovered) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (returns : FrameReturns R src prior s under n later k rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = k :: below :: callers) (waits : below.act = g.act) :
    ∃ next f, (next :: made :: earlier) <:+ (n :: later) ∧ Ready next s f ∧ f.point = entry ∧
      f.act = k.act ∧ ¬ FrameStep.Allocated made f.act ∧ Bound next store f.act passed ∧
      ∀ u l, (next :: made :: earlier) <:+ (u :: l) → (u :: l) <:+ (n :: later) →
        ∃ y ∈ u.strands, ∃ j ∈ y.frames, j.act = f.act := by
  have here := soFar_before so returns.before
  have mem := List.mem_of_find?_eq_some returns.running
  have top : k ∈ under.frames := by rw [frames]; exact List.mem_cons_self
  obtain ⟨owned, _⟩ := (h.runsAt free (newest_reached here.execution)).owned
  have own : k.act.1 = s := (ExitHistory.frame_ids owned returns.ready.1 mem k top).trans
    (ExitOthers.strand_id returns.running)
  rcases frames_began (fun u path => never_overlaps (h.runsAt free path)) later n
      here.execution returns.ready.1 under mem k top with first | replacement |
        ⟨next, made₀, earlier₀, t, f, sub, ready, began, eq, stays⟩
  · have order := StackOrder.activationOrder owned mem
    rw [frames] at order
    obtain ⟨base, lt⟩ := (List.pairwise_cons.mp order).1 below List.mem_cons_self
    rw [first] at base lt
    have le := StackOrder.entryFirst owned mem below (by rw [frames]; simp) (base.trans rfl)
    exact (Nat.not_lt_of_ge le lt).elim
  · obtain ⟨next, u, l, y, j, sub, _, _, _, installed⟩ := replacement
    obtain ⟨_, _, _, _, _, _, _, _, r⟩ := installed.ran
    have sub' : (u :: l) <:+ later := by
      have len := sub.length_le
      simp only [List.length_cons] at len
      exact List.suffix_of_suffix_length_le ((List.suffix_cons next _).trans sub)
        (List.suffix_cons n later) (by simp only [List.length_cons]; omega)
    have there := newest_reached (execution_suffix _ u l here.execution (sub'.trans (List.suffix_cons _ _)))
    exact (source_never_tails (h.runsAt free there) covered (here.before _ sub') r
      (row_source h free there r id (by intro _ e; cases e))).elim
  have ex := execution_suffix _ next _ here.execution sub
  obtain ⟨owned₀, _⟩ := (h.runsAt free (newest_reached ex)).owned
  obtain ⟨_, y, found, _, _, _, rest, stack⟩ := id ready
  have id₀ := (ExitHistory.frame_ids owned₀ ready.1 (List.mem_of_find?_eq_some found) f
    (by rw [stack]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  obtain rfl : t = s := id₀.symm.trans ((congrArg Prod.fst eq).trans own)
  have before : (made :: earlier) <:+ later :=
    List.suffix_of_suffix_length_le row.before ((List.suffix_cons _ _).trans returns.before) after
  have runs := h.runsAt free (newest_reached (soFar_before so row.before).execution)
  obtain ⟨madeEq, earlierEq, st, tail, store', evs, args, ds, pt, ran, stored, valid⟩ :=
    FrameLevels.entered_by here.execution sub ready began
      (by rw [eq]; exact stays) returns.ready returns.running frames eq.symm before row.ready waits (by
        intro u l earlier lt j same now
        refine row.last u l (earlier.trans ((List.suffix_cons _ _).trans returns.before)) lt j ?_ now
        rw [Others.read_ready (h.lands free (soFar_before so (earlier.trans
          ((List.suffix_cons _ _).trans returns.before))).execution) now, same, ← Others.read_ready runs.toLandsAt row.ready]
        exact row.own)
  subst made₀ earlier₀
  have stEq := Option.some.inj (ran.found.symm.trans row.running)
  subst st
  have same := ran.ran.symm.trans row.row
  injection same with storeEq eventsEq ctlEq
  injection ctlEq with point argsEq dsEq resumeEq
  subst store' evs args ds pt entry
  have enters : Entering (.call f.point passed dests resume) f.point passed := .inl ⟨_, _, rfl⟩
  have names := row_distinct runs covered (so.before _ row.before) ran enters
    (enters_source h free runs.reaches ran enters)
  have fresh := began.fresh
  have absent : f.act ∉ made.store.acts := fun a =>
    fresh ((FrameStep.inv_reaches runs.reaches (FrameStep.inv_start _)).acts _ a)
  exact ⟨next, f, sub, ready, rfl, eq, fresh, row_bound runs ran names absent stored valid, by rw [eq]; exact stays⟩

end Kernel.DescribeProof.EntryRows
