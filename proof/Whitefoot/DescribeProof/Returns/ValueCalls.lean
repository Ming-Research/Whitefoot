import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.ClauseReads.Return
import Whitefoot.DescribeProof.InPlaceReturns
import Whitefoot.DescribeProof.Returns.AfterReads

/-!
# The comparison for joins and operations evaluated in the caller
-/

namespace Kernel.DescribeProof.Returns

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
  {params : List (RootEntry (R.setting src).toRelSetting)} {atEnd : Machine SourcePt} {v : SValuation}

/-- The choice of the return store, including its history, is arbitrary
subject to the original return test. -/
theorem value_call_reads (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (others : OthersAndAtomic) (rows : RowTakesActs)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrival : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (noCall : ∀ entry passed dests resume, c ≠ .call entry passed dests resume)
    (noHost : ∀ fn actual waits dest writes next, c ≠ .host fn actual waits dest writes next)
    (noEnd : ∀ fn actual status dest, c ≠ .endExecution fn actual status dest)
    (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (taken : TakenAfter R src (m :: prior) s made earlier g store events c
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 params atEnd) :
    (∀ z ∈ callPlaces (R.setting src) (st.applyAll before) info v a1.store,
      PlaceApart (st.applyAll before) a2 z.1 z.2 (atCall := true)) ∧
    lookupsKept (st.applyAll before) a1 a2
      (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true := by
  have refs := value_call_refs h free covered formed typed others rows so ready arrival row at_ noCall noHost noEnd
  have rooted := CallWriteApart.formed_roots (CallWriteApart.call_formed h.accepts h.reads at_.into at_.state).1
  rw [InPlaceCalls.places_none refs] at taken ⊢
  exact ⟨by simp, empty_lookups h.laws cov rooted taken.same (fun p => taken.outside p (by simp))⟩

end Kernel.DescribeProof.Returns
