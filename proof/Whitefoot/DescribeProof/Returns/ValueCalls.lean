module

public import Whitefoot.DescribeProof.CallWriteApart
public import Whitefoot.DescribeProof.ClauseReads.Return
public import Whitefoot.DescribeProof.InPlaceReturns
public import Whitefoot.DescribeProof.Returns.AfterReads

/-!
# The comparison for joins and operations evaluated in the caller
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
  {params : List (RootEntry (R.setting src).toRelSetting)} {atEnd : Machine SourcePt} {v : SValuation}

/-- The absence of reference arguments is a property of the same
call information at every argument arrival. It suffices to exhibit one
covered valuation of the argument evaluation supplied by the row. -/
theorem value_call_refs (h : DescribePremises w permits src env start received)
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
    : info.refs = [] := by
  have past := soFar_before so row.before
  by_cases join : ∃ dest next, c = .joinOne dest next
  · obtain ⟨dest, next, rfl⟩ := join
    have phase := ClauseReads.ready_sourcePhase (past.calls made List.mem_cons_self) row.ready
    exact ClauseReads.joined_passes_none h.reads phase at_.into row.row
  have noJoin : ∀ dest next, c ≠ .joinOne dest next := fun dest next eq => join ⟨dest, next, eq⟩
  obtain ⟨_, evaluates, noStart⟩ := InPlaceCalls.row_in_place (h.lands free so.execution)
    covered so ready arrival row noJoin ⟨q, before, info, after, at_.into⟩
  have atRow := rows covered formed typed others R w permits src env start received h free made earlier past
  obtain ⟨_, _, _, given⟩ := atRow.calls.calls (so.before _ row.before) s g strand row.ready
    row.running q before info after st inputs at_.into at_.state at_.walked store events c row.row evaluates
  have noTail := InPlaceCalls.resumed_no_tail (h.lands free so.execution) so.execution ready arrival row
  obtain ⟨_, _, _, _, _, _, _, each⟩ :=
    InPlaceCalls.given_in_place noCall noStart noTail noHost noEnd given
  obtain ⟨formedIn, transfer⟩ := CallWriteApart.call_formed h.accepts h.reads at_.into at_.state
  obtain ⟨_, _, value, hv, covers⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) at_.state (traced_run at_.traced) given.1
  obtain ⟨_, passed, owned⟩ := each value hv covers
  unfold CallInfo.formedIn at formedIn
  exact InPlaceCalls.refs_none (Bool.and_eq_true_iff.mp formedIn).1 passed (InPlaceCalls.values_owned owned)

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
