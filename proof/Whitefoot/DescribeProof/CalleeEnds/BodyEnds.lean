module

public import Whitefoot.DescribeProof.CalleeEnds.LogicalChain
public import Whitefoot.DescribeProof.CalleeEnds.BodyEntry
public import Whitefoot.DescribeProof.Returns.End

/-!
# The end an ordinary call has in the symbolic code (part L8) [CALL-6]

The first machine after a calling row runs the callee's first activation with
the row's arguments (`called_serving`). The return that ends the call is at that
activation's depth, and it is of that activation or of the last of the chain of
transfers it began. `logical_chain` gives the first activation its end either
way (`body_ends`).
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open EntryRows ClauseReads StateProof ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n first atEnd : Machine SourcePt} {prior earlier later : List (Machine SourcePt)}
  {s : StrandId} {act : ActId} {g h below : Frame SourcePt} {strand under : Strand SourcePt}
  {callers : List (Frame SourcePt)} {store : Store} {events : List RowEvent} {entry resume : SourcePt}
  {passed : List (String × Held)} {dests : List Place} {rs : List Owned}

/-- The activation an ordinary call begins serves it, and the return that ends
the call is at its depth. -/
theorem called_serving (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (ret : FrameReturns R src prior s under n later h rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = h :: below :: callers) (waits : below.act = g.act) :
    ∃ W : CallWrites.Ongoing (w.realized src env start received).run, W.call.strand = s ∧
      W.call.act = (g.origin, (made.counts g.origin).acts) ∧
      ∃ first y f rt, f.point = entry ∧ AboveIn W.call.strand W.call.depth first made earlier (n :: later) ∧
        Returns.Serving w src env start received W first (made :: earlier) y f store passed rt ∧
        under.frames = h :: W.below ∧ EntryRows.Bound first store (g.origin, (made.counts g.origin).acts) passed := by
  letI := R.bodyTypes src
  have reach := newest_reached (soFar_before so row.before).execution
  have same : ∀ y l, (y :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready y s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro y l there g' now eq
    rw [Others.read_ready (pr.lands free (soFar_before so there).execution) now,
      Others.read_ready (pr.runsAt free reach).toLandsAt row.ready, eq]
  obtain ⟨next, step, path, segment⟩ := callee_segment so.execution row ret after frames waits same
  have ex := (soFar_before so (segment.starts.trans ret.before)).execution
  obtain ⟨owned, run⟩ := (pr.runsAt free reach).owned
  obtain ⟨live, _, found, _, pending, mode, rest, stack⟩ := row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have running : RunningFrame (w.realized src env start received).code (w.realized src env start received).env
      made s strand g := ⟨reach, live, row.running, pending, mode, rest, stack⟩
  obtain ⟨_, _, _, _, _, fa, ws, cb, boundary, here, body, atNode, last, called, enter, calleeBody, _, ofName, params,
    compared⟩ := ClauseReads.call_sides pr.static owned run running stack row.row
  have nextOwned := (pr.runsAt free (newest_reached ex)).source
  have from_ : (w.realized src env start received).run.StepFrom made s strand next :=
    ⟨owned, run.agree, row.running, step, run.share, run, nextOwned.edge owned.2.2.1 (src := .strand s) step, step⟩
  obtain ⟨pos, begun, checked, _, clear⟩ :=
    CallWrites.call_checked_with_destinations from_ nextOwned pending mode stack row.row here body atNode last called
      calleeBody
  let f : Frame SourcePt := { point := entry, act := (g.origin, (made.counts g.origin).acts), dests, origin := g.origin }
  obtain ⟨⟨_, y, look, still, going, stack'⟩, _⟩ := from_.callControl pending mode stack row.row
  simp only [Machine.afterRow_counts] at stack'
  have firstRun : RunningFrame (R.started src start received) env next s y f :=
    ⟨newest_reached ex, from_.callEnded pending mode stack row.row, look, still, going, _, stack'⟩
  have fresh : ¬ FrameStep.Allocated made f.act := fun old => Nat.lt_irrefl _ old.1
  have absent : f.act ∉ made.store.acts := fun mem =>
    fresh ((FrameStep.inv_reaches reach (FrameStep.inv_start _)).acts _ mem)
  have bound : EntryRows.Bound next store f.act passed :=
    ⟨begun.stored, begun.distinct, StatementBindings.fresh_root (R := (w.realized src env start received).run)
      owned row.row absent, begun.valid⟩
  have lastOwned := (pr.runsAt free (newest_reached (soFar_before so ret.before).execution)).source
  have lastRun : RunningFrame (R.started src start received) env n s under h := by
    obtain ⟨alive, _, hy, _, noPending, mode', tailFrames⟩ := ret.ready
    obtain rfl := Option.some.inj (ret.running.symm.trans hy)
    exact ⟨newest_reached (soFar_before so ret.before).execution, alive, ret.running, noPending, mode', tailFrames⟩
  obtain ⟨_, _, current⟩ := begun.under.along nextOwned.2.2.1
    ((Realized.run_passesAbove (R := w.realized src env start received)).mpr path) lastOwned
  obtain ⟨_, level, _⟩ := Returns.waiting_top current lastOwned lastRun
    ⟨below, callers, frames, { g with point := resume }, List.mem_cons_self, waits⟩
  refine ⟨CallWrites.calling (w.realized src env start received).run made s strand g rest store resume passed ws fa cb pos,
    rfl, rfl, next, y, f, _, rfl, segment, ⟨begun.ready, checked, ?_, firstRun, rfl, enter, ?_⟩, level, bound⟩
  · intro boundary' ofName' i p hi mode' rd hrd eq physical u ts given targets
    obtain rfl := Option.some.inj (ofName.symm.trans ofName')
    obtain ⟨i', position, read⟩ := compared i p hi mode' rd hrd eq physical
    subst position
    refine (clear (x := p.name) (t := p.type) ?_ given targets read).2
    rw [params]
    unfold Boundary.bodyParams
    rw [List.getElem?_map, hi]
    simp [mode']
  · exact first_of_fresh (soFar_before so row.before).execution (.inr fresh)

/-- **An ordinary call's first activation has an end in the symbolic code.** The
values are those the return gave, the store is that of its row, and the history
is the one the caller's clauses read (`bodyHistory`). -/
theorem body_ends (pr : DescribePremises w permits src env start received)
    (rowsPass : RowsPassArguments) (covered : StepStaysCovered) (codeFormed : AcceptedCodeFormed)
    (rootsTyped : SourceRootsTyped) (others : OthersAndAtomic) (rowsTake : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (framesAgree : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (argsApart : EntryArgumentsApart)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (writes : CallWritesApart) (resolve : Returns.WrittenPartsResolve) (lengths : Returns.LengthsFollowed)
    (apartAfter : Returns.TransferWritesApartAfter)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (inPlace : ∀ n later, (n :: later) <:+ prior → InPlaceCallDescribed R src env start n later)
    {f : Frame SourcePt} (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (ends : CalleeEnds R src prior s g.act earlier h rs atEnd)
    {fn : SourceFn} (mem : fn ∈ (R.source src).fns) (point : entry = entryOf fn) :
    ∃ first n later k, (first :: made :: earlier) <:+ prior ∧
      EntryRows.Bound first store (g.origin, (made.counts g.origin).acts) passed ∧
      k.readAct = (g.origin, (made.counts g.origin).acts) ∧ (R.reading src n later s k).entry = first.store ∧
      LogicalEnd R src (g.origin, (made.counts g.origin).acts) fn.name (R.reading src n later s k) rs atEnd.store
        (bodyHistory R src (m :: prior) made earlier g h atEnd) := by
  obtain ⟨under, n, later, below, callers, ret, after, frames, waits⟩ := ends.returns
  obtain ⟨within, step⟩ := Returns.returned_step pr free so.execution ready arrives row ret after frames waits
  obtain ⟨W, rfl, act, first, _, _, _, at_, segment, serves, level, bound⟩ :=
    called_serving pr free so row ret after frames waits
  obtain ⟨n', later', k, _, inside, own, initial, end_⟩ := logical_chain pr rowsPass covered codeFormed rootsTyped
    others rowsTake ways references framesAgree reach led argsApart entered writes resolve lengths apartAfter free so
    within (inPlace n later ret.before) mem ret step level segment serves (at_.trans point)
  have sub := segment.starts.trans ret.before
  rw [act] at own end_
  refine ⟨first, n', later', k, sub, bound, own, initial, ?_⟩
  rw [body_history sub]
  exact end_

end Kernel.DescribeProof.CalleeEnds
