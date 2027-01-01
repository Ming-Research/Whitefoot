module

public import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
public import Whitefoot.DescribeProof.Returns.CallerRoots
public import Whitefoot.DescribeProof.SuppliedEntry

/-!
# The entry of a supplied frame that returned

The function of the first activation has no source body. A transfer of
that activation would require a node of that body. Track it across the
execution above the caller, allowing transfers elsewhere.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

open ReadyArrivalsProof

/-- An activation outside the source is never replaced: a transfer runs a row of
a body, which a supplied definition has none of. -/
theorem library_stays {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {next made n : Machine SourcePt}
    {earlier later : List (Machine SourcePt)} {y : Strand SourcePt} {f : Frame SourcePt}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (n :: later))
    {W : CallWrites.Ongoing (w.realized src env start received).run}
    (segment : AboveIn W.call.strand W.call.depth next made earlier (n :: later)) (first : W.At next)
    (lastOwned : (w.realized src env start received).run.Reached n)
    (firstRun : RunningFrame (R.started src start received) env next W.call.strand y f) (act : f.act = W.call.act)
    (outside : ¬ R.InSource src f.point) : W.At n := by
  letI := R.bodyTypes src
  obtain ⟨ms, turns, at_⟩ := turns_of ex
  obtain ⟨le, eq⟩ := at_ next _ segment.starts
  have laid := points_laid h free
  obtain ⟨my, mf⟩ := CallProof.running_mem firstRun
  obtain ⟨fn, startPoint, kept⟩ := laid.one_function h.paths turns le (by rw [eq]; exact my) mf
  have noBody : ∃ fd, (R.functions src).fn? fn = some fd ∧ fd.body = none := by
    cases startPoint with
    | node _ _ site _ =>
      have site : (R.layout src).site f.point = some (fn, _) := site
      exact (outside (h.placed.source f.point (.inl (by rw [site]; rfl)))).elim
    | ended last =>
      have last : w.memberEnd f.point = some fn := last
      exact (outside (h.placed.source f.point (.inr (by rw [last]; rfl)))).elim
    | supplied hf hb => exact ⟨_, hf, hb⟩
  obtain ⟨_, through⟩ := kept noBody
  exact segment.fixed ex lastOwned first (by
    intro u l sub t st count transfer
    obtain ⟨_, _, fr, out, evs, pt, args, rel, _, actEq, runs, ran⟩ := transfer
    obtain ⟨upto, turn⟩ := at_ u l sub
    obtain ⟨hs, hf⟩ := CallProof.running_mem (Realized.run_running.mp runs)
    have placed := through _ upto st (by rw [turn]; exact hs) fr hf (actEq.trans act.symm)
    obtain ⟨_, _, _, _, node, _⟩ := laid.transfers h.paths.selfTail placed
      (e := pt) (args := args) (rel := rel) ⟨st.reach, u.store, out, evs, ran⟩
    obtain ⟨_, decl, none_⟩ := noBody
    obtain rfl := Option.some.inj (decl.symm.trans node.fn)
    cases none_.symm.trans node.body)

theorem returned_entry {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made n : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k below : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {rs : List Owned} {atEnd : Machine SourcePt} {callers : List (Frame SourcePt)}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (outside : ¬ R.InSource src entry) (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (returns : FrameReturns R src prior s under n later k rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = k :: below :: callers) (waits : below.act = g.act) :
    ∃ next f, (next :: made :: earlier) <:+ (n :: later) ∧ Ready next s f ∧ f.point = entry ∧
      f.act = k.act ∧ f.act = (g.origin, (made.counts g.origin).acts) ∧
      ¬ FrameStep.Allocated made f.act ∧ Bound next store f.act passed ∧
      ∀ u l, (next :: made :: earlier) <:+ (u :: l) → (u :: l) <:+ (n :: later) →
        ∃ y ∈ u.strands, ∃ j ∈ y.frames, j.act = f.act := by
  letI := R.bodyTypes src
  have here := soFar_before so returns.before
  have reach := newest_reached (soFar_before so row.before).execution
  have same : ∀ y l, (y :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready y s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro y l there g' now eq
    rw [Others.read_ready (h.lands free (soFar_before so there).execution) now,
      Others.read_ready (h.runsAt free reach).toLandsAt row.ready, eq]
  obtain ⟨next, step, _, segment⟩ := callee_segment so.execution row returns after frames waits same
  have ex := (soFar_before so (segment.starts.trans returns.before)).execution
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env
      made s strand g := ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, point, body, atNode, last, called, _, calleeBody, _⟩ :=
    ClauseReads.call_sides h.static owned run running stack row.row
  have nextOwned := (h.runsAt free (newest_reached ex)).source
  have lastOwned := (h.runsAt free (newest_reached here.execution)).source
  have from_ : (w.realized src env start received).run.StepFrom made s strand next :=
    ⟨owned, run.agree, row.running, step, run.share, run, nextOwned.edge owned.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨_, begun, _⟩ := CallWrites.call_checked_with_destinations from_ nextOwned pending mode stack
    row.row point body atNode last called calleeBody
  let f : Frame SourcePt := { point := entry, act := (g.origin, (made.counts g.origin).acts), dests, origin := g.origin }
  obtain ⟨⟨_, y, look, still, going, stack'⟩, _⟩ := from_.callControl pending mode stack row.row
  simp only [Machine.afterRow_counts] at stack'
  have firstRun : RunningFrame (R.started src start received) env next s y f :=
    ⟨newest_reached ex, from_.callEnded pending mode stack row.row, look, still, going, _, stack'⟩
  have fresh : ¬ FrameStep.Allocated made f.act := fun old => Nat.lt_irrefl _ old.1
  have absent : f.act ∉ made.store.acts := fun mem =>
    fresh ((FrameStep.inv_reaches reach (FrameStep.inv_start _)).acts _ mem)
  have bound : Bound next store f.act passed :=
    ⟨begun.stored, begun.distinct, StatementBindings.fresh_root (R := (w.realized src env start received).run)
      owned row.row absent, begun.valid⟩
  obtain ⟨alive, _, hy, _, noPending, mode', tailFrames⟩ := returns.ready
  obtain rfl := Option.some.inj (returns.running.symm.trans hy)
  have lastRun : RunningFrame (R.started src start received) env n s under k :=
    ⟨newest_reached here.execution, alive, returns.running, noPending, mode', tailFrames⟩
  obtain ⟨ms, turns, at_⟩ := turns_of here.execution
  obtain ⟨_, eq⟩ := at_ next _ segment.starts
  have fixed := library_stays h free here.execution segment begun.under lastOwned firstRun rfl outside
  obtain ⟨isLast, _⟩ := Returns.waiting_top fixed lastOwned lastRun
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits⟩
  refine ⟨next, f, segment.starts, ClauseReads.ready_of_running firstRun, rfl, isLast.symm, rfl, fresh, bound, ?_⟩
  intro u l earlierSub sub
  obtain ⟨upto, turn⟩ := at_ u l sub
  have lo : (made :: earlier).length ≤ l.length := Nat.le_of_succ_le_succ earlierSub.length_le
  have final := (at_ n later (List.suffix_refl _)).2
  rw [← turn]
  exact CallProof.frame_between turns lo upto (Nat.le_refl _)
    (by rw [eq]; exact CallProof.running_has firstRun)
    (by rw [final]; exact ⟨under, List.mem_of_find?_eq_some returns.running, k,
      by rw [frames]; exact List.mem_cons_self, isLast⟩)

end Kernel.DescribeProof.EntryRows
