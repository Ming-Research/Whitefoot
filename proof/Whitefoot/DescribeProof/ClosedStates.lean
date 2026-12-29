import Whitefoot.DescribeProof.GuardedStates
import Whitefoot.DescribeProof.SuppliedEntry
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.StateProof.ValueFrames

/-!
# The state handed back by a close (part L8, #2176)

Both a direct call and a started call return from a frame. Locate that
frame's entry on the execution, then use the prefix ending at the handback
to read the invariant of the unheld object [STATE-2].
-/

namespace Kernel.DescribeProof.ClosedStates

/-- At the return the payload still satisfies the invariants of its type.
The state need no longer be in the store. Only the constants are read there. -/
theorem handback (passes : RowsPassArguments) (apart : EntryArgumentsApart) (objects : ObjectStatesKept)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs) (ways : EveryDescribed KeepsWays)
    (references : ReferencesSelect) {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    {m n atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId} {under : Strand SourcePt}
    {k : Frame SourcePt} {rs : List Owned} (returns : FrameReturns R src prior s under n later k rs atEnd)
    {fn : String} {sig : EntrySig (R.setting src)} {ty state : (R.setting src).Ty}
    {written : List (R.setting src).Ty} (marked : (R.layout src).supplied k.point = some fn)
    (close : R.Closes src fn) (decl : R.declaration src fn = some (sig, ty, written))
    {vs : List String} {tag i : Nat} (variants : (R.setting src).variants ty = some vs)
    (tagged : (packResults rs).tag? = some tag) (index : indexIn "Some" vs = some tag)
    (field : (R.setting src).payloadField ty "Some" "value" = some (i, state)) :
    ∃ o v, (packResults rs).at? [i] = some v ∧
      InvariantsMet (R.setting src) (R.history src atEnd.trace) n.store (.state o) v state ∧
      ConstantsKept (R.setting src).toRelSetting n.store atEnd.store := by
  have so' := soFar_before so returns.before
  obtain ⟨live, st, found, _, owes, mode, rest, frames⟩ := returns.ready
  obtain rfl := Option.some.inj (found.symm.trans returns.running)
  have run : RunningFrom (R.code src) env (R.startOf src start) n s st k :=
    ⟨reaches_started.1 (newest_reached so'.execution), live, found, owes, mode, rest, frames⟩
  obtain ⟨m₀, before, s₀, st₀, f₀, fn', sig', ty', written', store₀, args, entered⟩ :=
    libraryEntered passes apart covered formed typed others rows ways references R w permits src env start received
      h free n later so' s st k run (h.placed.supplied _ (by rw [marked]; rfl))
  obtain rfl := Option.some.inj (marked.symm.trans entered.run.point)
  cases decl.symm.trans entered.run.declared
  obtain ⟨_, made, earlier, rfl, began⟩ := entered.began
  obtain ⟨store, events, row, endEq⟩ := returns.row
  obtain ⟨o, atClose, past, back⟩ := h.closes _ _ _ _ _ _ _ _ _ _ _ _ close entered.run
    made earlier later began so'.execution entered.within store events rs row vs tag i state variants tagged index field
  obtain ⟨own, one, type⟩ := h.closeTypes _ _ _ _ _ _ _ _ _ _ _ _ close entered.run
    made earlier later began so'.execution entered.within store events rs row vs tag i state variants tagged index field
    o atClose past back
  have here := soFar_before so (back.untilReturn.trans returns.before)
  have reach := newest_reached here.execution
  have all := objects covered formed typed others rows R w permits src env start received h free atClose past here
  have meets := GuardedStates.recorded_meets (h.runsAt free reach).toLandsAt covered here all
    (List.suffix_refl _) one type
  obtain ⟨v, payload, held⟩ := back.value
  have met := ((meets back.free).2 v held).2
  refine ⟨o, v, ?_, StateProof.invariantsMet_store ?_ met, ?_⟩
  · simpa [closedState?, variants, tagged, index, field] using payload
  · intro x _ _ _
    exact ((ConstantsKept.reaches_keeps_constants reach).1 x).trans
      ((ConstantsKept.reaches_keeps_constants (newest_reached so'.execution)).1 x).symm
  · rw [endEq, Machine.afterRow_store]
    exact fun x _ _ _ => (ConstantsKept.execRow_consts _ _ row x).symm

end Kernel.DescribeProof.ClosedStates
