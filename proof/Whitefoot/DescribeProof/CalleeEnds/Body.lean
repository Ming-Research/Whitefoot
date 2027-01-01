module

public import Whitefoot.DescribeProof.CalleeEnds.BodyEnds
public import Whitefoot.DescribeProof.CalleeEnds.Library
public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.PassedRows

/-!
# Ordinary calls with a returning frame (#2189)

The machine after the call is the entry machine. For a library
definition, the layout identifies the same definition on its final
row. The trusted guarantee applies to precisely that interval.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open EntryRows ClauseReads

variable {R : Reader} {src : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m made n first atEnd launch : Machine SourcePt} {prior earlier later : List (Machine SourcePt)}
  {s : StrandId} {h f : Frame SourcePt} {under top : Strand SourcePt} {rs : List Owned}

theorem library_end (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (covered : StepStaysCovered)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ret : FrameReturns R src prior s under n later h rs atEnd)
    (sub : (first :: launch :: earlier) <:+ (n :: later)) (ready : Ready first s f)
    (same : f.act = h.act) (fresh : ¬ FrameStep.Allocated launch f.act) (outside : ¬ R.InSource src f.point)
    {fn : String} {sig : EntrySig (R.setting src)} {ty written}
    (began : SuppliedRuns (R := R) src env start first s top f first s top f fn sig ty written) :
    SuppliedRuns (R := R) src env start first s top f n s under h fn sig ty written := by
  have last := soFar_before so ret.before
  have name := EndedStates.one_function covered later.length later n (Nat.le_refl _)
    (pr.runsAt free (newest_reached last.execution)) last s h ret.ready first _ f sub ready same
  have away : ¬ R.InSource src h.point := by
    unfold Reader.InSource Source.has
    rw [← name]
    exact outside
  have run : RunningFrom (R.code src) env (R.startOf src start) n s under h := by
    refine ⟨reaches_started.1 (newest_reached last.execution), ret.ready.1, ret.running, ?_⟩
    obtain ⟨_, _, found, _, pending, mode, stack⟩ := ret.ready
    cases found.symm.trans ret.running
    exact ⟨pending, mode, stack⟩
  obtain ⟨_, _, _, _, _, rest, frames⟩ := id run
  obtain ⟨lib, marked, _, kept⟩ := library_frame pr free last.execution (List.mem_of_find?_eq_some ret.running)
    (f := h) (by rw [frames]; exact List.mem_cons_self) away
  obtain ⟨_, points⟩ := kept first (launch :: earlier) sub
  obtain ⟨_, _, found, _, _, _, stack⟩ := began.began
  have point := (points top (List.mem_of_find?_eq_some found) f (by rw [stack]; exact List.mem_cons_self)
    same).2 ⟨fn, began.entry⟩
  cases Option.some.inj (point.symm.trans began.first)
  have installation := FrameSlot.ordinary_installation last.execution sub found began.began.2.2.2.1
    began.began.2.2.2.2.2 ret.running run.2.2.2.1 run.2.2.2.2.2 same.symm fresh
  exact began.later last.execution installation.installed.stays.ordered run installation.same marked

theorem body_gives (supplied : SuppliedReturnsReadThere)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (closed : OfEntries ClosedStateHolds) (inPlace : OfCalls BodilessCallDescribed)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : CallPlacesLed)
    (resolve : Returns.WrittenPartsResolve) (lengths : Returns.LengthsFollowed)
    (apartAfter : Returns.TransferWritesApartAfter) :
    OfCalls fun R src _ _ m prior => BodyGives R src m prior := by
  intro writes covered formed typed others rows ways references reads R w permits src env start received pr free m prior so
    s caller readyCaller arrives made earlier g strand store events entry passed dests resume row
    q before info after st inputs a1 args at_ given a2 params result atEnd h rs kept
  have atMade := soFar_before so row.before
  obtain ⟨handed, gives⟩ := body_passed pr free covered so
    (rowsPassArguments covered formed typed others rows R w permits src env start received pr free made earlier atMade)
    row at_ given
  by_cases inside : R.InSource src entry
  · obtain ⟨fn, point, source⟩ := handed.source pr.declarations inside
    obtain ⟨first, n, later, k, sub, bound, own, initial, end_⟩ := body_ends pr rowsPassArguments covered formed typed
      others rows ways references frames reach led entryArgumentsApart entered writes resolve lengths apartAfter free so
      (fun n later sub => (inPlace writes covered formed typed others rows ways references reads R w permits src
        env start received pr free n later (soFar_before so sub)).1)
      readyCaller arrives row kept.ends source.mem point
    exact body_source pr free covered so row at_ handed gives kept sub bound source.mem point source.callee own initial
      end_
  obtain ⟨under, n, later, below, callers, ret, lt, stacked, waits⟩ := kept.ends.returns
  obtain ⟨first, f, sub, ready, point, same, born, fresh, bound, _⟩ :=
    returned_entry pr free inside so row ret lt stacked waits
  have atFirst := soFar_before so (sub.trans ret.before)
  have atLast := soFar_before so ret.before
  subst entry
  obtain ⟨offset, t, top, sig, ty, written, target, _, name, signed, _, began⟩ :=
    supplied_entry pr free atFirst.execution
      (references covered formed ways R w permits src env start received pr free made earlier atMade)
      (entryArgumentsApart rowsPassArguments covered formed typed others rows ways references R w permits src env start
        received pr free first (made :: earlier) atFirst) bound handed gives ready fresh inside
  have run := library_end pr free covered so ret sub ready same fresh inside began
  obtain ⟨sig', ty', written', d, decl, found, agrees⟩ := pr.declarations _ _ _ target
  rw [name] at decl found
  cases decl.symm.trans run.declared
  obtain ⟨d', actual, contract, ctx, resultTy⟩ := continuation_declared pr.reads at_.into
  cases Option.some.inj (actual.symm.trans found)
  have valid := (supplied rowsPassArguments entryArgumentsApart (fun _ _ => entered) covered formed typed others rows
    ways references R w permits src env start received pr free m prior so).2
  have formedCall := continuation_formed (formed R src pr.accepts pr.reads) at_.into at_.state
  have argForm := owed_formed pr.accepts handed.owed at_.state
  obtain ⟨v, hv, cover⟩ := handed.covers
  have argsAt := kept.given v hv cover
  obtain ⟨actualParams, other, listed⟩ := handed.arguments hv cover
  have mem := arguments_mem argForm argsAt other listed
  obtain ⟨arrives, firstRow⟩ := fresh_arrival pr free atFirst.execution ready fresh
  have lands := pr.lands free atFirst.execution
  have arrived := (passed_arrived lands atFirst.execution bound.received handed gives ready arrives firstRow signed hv cover
    argsAt mem).1
  rw [entry_reading atFirst.execution arrives firstRow] at arrived
  have atEntry := body_parameters kept.ended born
  rw [same] at atEntry
  have initial := argument_constants pr.reads (newest_reached atFirst.execution) (newest_reached atMade.execution)
    at_.taken hv
  have ending := argument_constants pr.reads (newest_reached atLast.execution) (newest_reached atMade.execution)
    at_.taken hv
  -- A library function's body runs no transfer, so its contract is read at its end.
  have viewed : bodyHistory R src (m :: prior) made earlier g h atEnd = R.history src atEnd.trace := by
    show R.history src (contractHistory _ h.act _ atEnd.trace) = _
    rw [contractHistory, ite_eq_left (same.symm.trans born)]
  exact library_result pr.base pr.laws pr.reads valid
    (closed covered formed typed others rows ways references reads R w permits src env start received pr free m prior so)
    ret agrees contract ctx resultTy (fun closing => ⟨_, _, _, target, name, closing⟩) run at_.into signed.entered
    formedCall argsAt kept.named kept.returned arrived (Others.read_ready lands ready)
    (fun p hp => (signed.plain p hp).1) atEntry (ReturnCounts.viewed kept.counts) initial (final_constants ret ending kept.same) ending
    (entry_agrees gives hv cover argForm argsAt signed.signature bound) (fun _ _ _ => viewed) kept.reads

end Kernel.DescribeProof.CalleeEnds
