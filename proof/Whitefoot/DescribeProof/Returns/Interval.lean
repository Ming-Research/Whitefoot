import Whitefoot.DescribeProof.ClauseReads.PassedAtEnd
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.DescribeProof.Returns.CallerRoots
import Whitefoot.DescribeProof.Returns.End
import Whitefoot.DescribeProof.SiteReturns

/-!
# Writes of a source call up to the row that returns

The store at the first turn includes the argument bindings. The last
store includes the effects of the return row but excludes writeback.
-/

namespace Kernel.DescribeProof.Returns

open CallProof CallWrites ReadyArrivalsProof

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

private theorem good_at (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    MemberStands.Good (R.started src start received) env m := by
  have count : ∀ u, PassesThrough (R.started src start received) env m u → HandlesCountedIn u := by
    intro u past
    obtain ⟨own, run⟩ := Others.owned_reached h free past.1
    exact (CountSteps.counted (h.ownership.handles free) (h.ownership.quiet free)
      (h.ownership.walks free) (h.ownership.starts free) own run).elim StrandCount.Count.counted fun x => x.2.1
  exact ⟨reach, count m ⟨reach, .refl _⟩, HeldLive.All.passed count ⟨reach, .refl _⟩⟩

/-- The caller only needs to account for places selected by the callee's
row at entry, including the writes of nested calls. -/
theorem source_root_edits {ms : Nat → Machine SourcePt} {p j e : Nat}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k : Frame SourcePt}
    {strand under : Strand SourcePt} {a store out : Store} {events evs : List RowEvent}
    {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place} {rs : List Owned}
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (row : CallRow R src prior s act (ms j) earlier g strand store events (.call entry given dests resume))
    (stores : ArgumentStoresAgree a store events (.call entry given dests resume))
    (premises : letI := R.bodyTypes src
      CallProof.RowPremises (R.functions src) (R.started src start received) (w.realization src) env ms p)
    (waiting : WaitsDeclared (R.bodies src) (R.functions src) w.views)
    (opens : OpensOnlyWhereWaiting (R.functions src) (w.realization src))
    (direct : ∀ i, i < p → Direct (R.started src start received) env (ms i))
    (after : j < e) (last : e < p)
    (step : stepBy (R.started src start received) env (ms j) s = some (ms (j + 1)))
    (path : DirectPath (R.started src start received) env s strand.frames.length (ms (j + 1)) (ms e))
    (deep : ∀ i, j + 1 < i → i ≤ e → FrameReach.Deep (ms i) s strand.frames.length)
    (endFrame : RunningFrame (R.started src start received) env (ms e) s under k)
    (frames : ∃ below rest, under.frames = k :: below :: rest ∧ below.act = g.act)
    (finish : stepBy (R.started src start received) env (ms e) s = some (ms (e + 1)))
    (ran : execRow under.reach (Code.rowAt (R.code src) k.point k.act) (ms e).store [] = .ok out evs (.ret rs))
    (source : ∃ fn i, (w.realization src).site k.point = some (fn, i)) :
    letI := R.bodyTypes src
    KeptOutside (KeptRoot s under.holding k.act)
      (fun d => (RowCovers (R.started src start received) env (R.functions src) (w.realization src) ms e
        k.act (ms (j + 1)).store true d ∧ ParentsThere (ms (j + 1)).store d) ∧
        KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
      (a.emptied ((Control.call entry given dests resume).vacated store)) out := by
  letI := R.bodyTypes src
  have reaches : ∀ t, t ≤ p →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) (ms t) := by
    intro t le
    have walk := premises.run.reaches (Nat.zero_le t) le
    rw [premises.run.1] at walk
    exact walk
  have reach := reaches j (Nat.le_of_lt (Nat.lt_trans after last))
  obtain ⟨owned, run⟩ := Others.owned_reached h free reach
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (R.started src start received) env (ms j) s strand g :=
    ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, here, body, atNode, final, called, _, calleeBody, _⟩ :=
    ClauseReads.call_sides h owned run running stack row.row
  have next := reaches (j + 1) (Nat.le_trans after (Nat.le_of_lt last))
  have nextOwned := (Others.owned_reached h free next).1
  have from_ : (w.realized src env start received).StepFrom (ms j) s strand (ms (j + 1)) :=
    ⟨owned, run.agree, row.running, step, run.share, run, nextOwned.2.2.2.2⟩
  obtain ⟨_, _, stackEnd, waits⟩ := frames
  have same := callee_act from_ pending mode stack row.row here body atNode final called path
    (Others.owned_reached h free endFrame.1).1 endFrame.2.2.1 stackEnd waits
  obtain ⟨_, begun, _⟩ :=
    call_checked_with_destinations from_ pending mode stack row.row here body atNode final called calleeBody
  obtain ⟨fn, i, site⟩ := source
  obtain ⟨_, at_, _⟩ := chained_all
    (premises.laid.chained endFrame.1 under (List.mem_of_find?_eq_some endFrame.2.2.1)) k
    (by rw [stackEnd]; exact List.mem_cons_self)
  obtain ⟨_, f, b, hf, hb, _⟩ := premises.laid.at_site at_ site
  have node : AtNode (R.functions src) (w.realization src) k.point fn i f b := ⟨site, hf, hb⟩
  have F := CallTurns.of_begun (R := w.realized src env start received) premises
    (Others.owned_reached h free (reaches p (Nat.le_refl _))).1
    (SiteSteps.rows_local h.contexts.places free _) (fun t le => good_at h free (reaches t le))
    running step begun direct (FormsProof.machine_plain h free next).store after last deep h.runs
    waiting opens endFrame same node
  obtain ⟨inside, mutableRoot, edits⟩ := caller_roots (h.ownership.handles free) (h.ownership.quiet free)
    (h.ownership.walks free) (h.ownership.starts free) F begun path endFrame same finish ran stores
  rw [same]
  exact edits.widen fun d hd _ => ⟨d, ⟨hd.1, inside d hd, mutableRoot d hd⟩, ov_covers_refl d⟩

/-- Recover the last row and its edits from the caller's arrival. Keep the
site test separate so the supplied case can use its own execution evidence. -/
theorem returned_edits {m made : Machine SourcePt} {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {f g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {st : State (R.setting src)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (waiting : WaitsDeclared (R.bodies src) (R.functions src) w.views)
    (opens : OpensOnlyWhereWaiting (R.functions src) (w.realization src))
    (facts : letI := R.bodyTypes src
      RunTo (R.started src start received) env (turn m prior) prior.length →
      CallProof.RowPremises (R.functions src) (R.started src start received) (w.realization src) env
        (turn m prior) prior.length) :
    letI := R.bodyTypes src
    let ms := turn m prior
    ∃ n later under k rs atEnd, prior = n :: later ∧
      CalleeEnds R src prior s g.act earlier k rs atEnd ∧ atEnd.strand? s = some under ∧
      ((∃ fn i, (w.realization src).site k.point = some (fn, i)) →
        KeptOutside (KeptRoot s under.holding k.act)
          (fun d => (RowCovers (R.started src start received) env (R.functions src) (w.realization src)
            ms later.length k.act (ms (earlier.length + 1)).store true d ∧
            ParentsThere (ms (earlier.length + 1)).store d) ∧
            KeptRoot s under.holding k.act d.root ∧ ∀ x, d.root ≠ .constant x)
          (a1.store.emptied ((Control.call entry passed dests resume).vacated store)) atEnd.store) := by
  letI := R.bodyTypes src
  obtain ⟨n, later, under, k, out, evs, rs, past, ends, found, run, direct, first, last, _, after, bound,
    step, path, deep, endFrame, frames, finish, ran⟩ := returning_turns h covered free so ready arrives row
  refine ⟨n, later, under, k, rs, n.afterRow s out evs, past, ends, found, ?_⟩
  intro site
  rw [Machine.afterRow_store]
  rw [← first] at row step
  rw [← last] at path endFrame finish ran
  exact source_root_edits h free row given.2.2.2.2.1 (facts run) waiting opens direct after bound
    step path deep endFrame frames finish ran site

end Kernel.DescribeProof.Returns
