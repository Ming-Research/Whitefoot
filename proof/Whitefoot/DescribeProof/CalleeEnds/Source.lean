module

public import Whitefoot.DescribeProof.CalleeEnds.FinalStep
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.CalleeEnds.LogicalEnd
public import Whitefoot.DescribeProof.CalleeEnds.Checked
public import Whitefoot.DescribeProof.ClauseReads.Return

/-!
# A source function's guarantees at its caller (part L8, #2189)

The return row is earlier than the caller's arrival. Use the covered
valuation at the exit and the obligations checked there. The comparison
of histories needed for a reference read comes from that row's EndReads.
For invariants, the continuation identifies the exact declaration whose
clauses are owed. The end may be one the activation reached through a self
transfer (`LogicalEnd`).
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof FormsProof ClauseReads FramesAlike

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m n first atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)} {s : StrandId}
  {under : Strand SourcePt} {h : Frame SourcePt} {rs : List Owned}

/-- Only the already executed row of the returning frame is used.
A call made on that very row is covered by the in-place premise. -/
theorem source_end {w : Witness R} {permits : HostPermits}
    (pr : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ret : FrameReturns R src prior s under n later h rs atEnd)
    (inside : R.InSource src h.point)
    (forms : FormsTake R src env start n later)
    (inPlace : InPlaceCallDescribed R src env start n later) :
    h.point.returnsMember = false ∧ h.readAct = h.act ∧ R.EndsAt src n later s h rs atEnd := by
  have earlier := soFar_before so ret.before
  have plain := Others.ready_plain (pr.runsAt free (newest_reached earlier.execution)) ret.ready
  have own := Others.read_ready (pr.lands free earlier.execution) ret.ready
  have ordinary : h.point.returnsMember = false := by simp [SourcePt.returnsMember, SourcePt.callAct?, plain]
  refine ⟨ordinary, own, ?_⟩
  obtain ⟨store, events, row, eq⟩ := ret.row
  rw [eq]
  by_cases call : PassesCall (R.symbolic src) (SPt.of h.point)
  · exact inPlace.ends (so.before _ ret.before) s h under ret.ready ret.running call store events rs row
  · exact forms.ends (so.before _ ret.before) s h under ret.ready inside ret.running ordinary call store events rs row

/-- The function's own return row is the logical end of the activation that ran
it: its clauses are read in the machine after the row. -/
theorem logical_last (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src))
    (returned : ReturnedReferenceValid R src env start m prior)
    (ret : FrameReturns R src prior s under n later h rs atEnd) (plain : h.point.returnsMember = false)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (fn : f.name = h.point.fn)
    (ends : R.EndsAt src n later s h rs atEnd) :
    LogicalEnd R src h.act f.name (R.reading src n later s h) rs atEnd.store (R.history src atEnd.trace) := by
  obtain ⟨x, hx, pointEq, a, path, trace, endReads, evaluate⟩ := ends
  have here : x.point.fn = f.name := (congrArg SPt.fn pointEq).trans fn.symm
  refine ⟨⟨x, hx, here, a, path, exit_run trace, ?_, ?_, evaluate⟩, ?_⟩
  · rw [fn]
    exact endReads
  · intro T state ty declared
    exact traced_exit_value covered accepts reads laws sound hf declared hx here trace state
  · intro start sig into same o owed t ht y early through param fresh need
    exact returned s under n later h rs atEnd ret plain start sig into (same.trans fn) o owed t ht y early through
      param fresh need

/-- What a source function guarantees its caller at the end of the activation the
caller began. The clauses are read in `view`, whether that activation returned
itself or transferred. -/
theorem source_result (covered : StepStaysCovered) (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesCountedSound (R.setting src) (R.derives src))
    {f : SourceFn} (hf : f ∈ (R.source src).fns) {act : ActId} {finish : Store} {view : (R.setting src).History}
    (end_ : LogicalEnd R src act f.name (R.reading src n later s h) rs finish view)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry f = some sig)
    {q p : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (callee : info.callee = f.name)
    {caller : State (R.setting src)} (formed : info.formedIn caller = true)
    {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting} {v : SValuation}
    (args : ReturnArgs (R.setting src) caller info v params)
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    (value : result.held = .owned (packResults rs)) (atEntry : ParametersAtEntry act params)
    {passed : List (String × Held)} {store : Store}
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ passed) (bound : EntryRows.Received first store act passed)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) first)
    (initialStore : (R.reading src n later s h).entry = first.store) (own : h.readAct = act)
    (there : ∀ e ∈ params, info.readsThrough e.name → ((R.setting src).referent e.ty).isSome = true →
      ∀ (initial final : Store) (hist : (R.setting src).History),
        (R.setting src).refValid hist e.root =
          (R.setting src).refValid view (.binding act (entryName e.name)) →
        HeldAgree initial a1.store e.held → HeldAgree final finish e.held →
        ∀ early, PassedThere (R.setting src) initial final hist early e)
    (counts : ReturnCounts (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (firstSame : ConstantsKept (R.setting src).toRelSetting first.store a1.store)
    (kept : ConstantsKept (R.setting src).toRelSetting a1.store a2.store)
    (old : ∀ e ∈ params, HeldAgree first.store a1.store e.held)
    (history : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true →
      a2.history = view)
    (now : ∀ e ∈ params, info.readsThrough e.name → HeldAgree a2.store finish e.held) :
    ResultGiven R src info a1 a2 params result := by
  have declared := continuation_declared reads into
  obtain ⟨name, entered, contract, apart⟩ := checked_signature accepts reads hf entry declared callee
  obtain ⟨⟨x, hx, here, a, path, run, endReads, produced, evaluate⟩, valid⟩ := end_
  have initial := endReads.1.trans initialStore
  rw [← initial] at firstSame old
  have code := acceptedCodeFormed R src accepts reads
  obtain ⟨st, w, hs, along, cover, _⟩ := covered _ _ _ _ _ _ laws sound.sound accepts.headers code run
  have content := evaluate st hs w along cover
  have fold : StoresFold a := by
    refine storesFold_of_run (c := R.symbolic src) (derives := R.derives src) ?_ run ⟨w, along⟩
    intro p b inputs reached _ _
    obtain ⟨u, v, state, held, cov, _⟩ := covered _ _ _ _ _ _ laws sound.sound accepts.headers code reached
    exact ⟨u, v, state, held, cov⟩
  have resultTy : ((R.stateParams src).declared f.name).map (·.resultTy) = some info.resultTy := by
    obtain ⟨d, decl, _, _, ty⟩ := declared
    rw [← callee, decl, ty]
    rfl
  have produced := produced st hs _ resultTy
  have record := exit_record accepts reads laws hf entry entered.formed hs here
  have saved := KnownReferents.entry_kept accepts reads laws hf entry entered.formed hs here cover
  obtain ⟨read, proved⟩ := checked_exit accepts reads hf entry declared callee contract hx here hs record.wf
  have startAt := entry_into reads hf entry
  have shape := returnShape_of formed
  have ty : st.tyOf (st.canon x.value) = some info.resultTy := produced.made.node
  have canonical := Growing.canon_of_has record.wf (has_of_tyOf ty)
  have readable : st.readsVal x.value = true := by
    unfold State.readsVal at read ⊢
    rw [canonical] at read
    exact read
  have typed := produced.made.typed readable w along _ _ content ty
  have hasType : typedHeld (R.setting src) result.held result.ty = true := by rw [value, named.2]; exact typed
  have frame := exit_frame reads hf entry entered contract args mem bound own endReads initial startAt rfl
    (st := st) (v := w) (r := x.value) (result := result) named.1
    (content.trans (congrArg some value.symm)) (ty.trans (congrArg some named.2.symm)) hasType
  have frame' : ExitReturnFrame (R.setting src) sig st (st.canon x.value) a w params result := by
    unfold ExitReturnFrame
    rw [canonical]
    exact frame
  have same : ConstantsKept (R.setting src).toRelSetting a.store a2.store := by
    intro y t k hk
    exact (fold y t k hk).1.symm.trans ((firstSame y t k hk).trans (kept y t k hk))
  have agree := body_agrees formed entered args endReads startAt rfl frame atEntry old history now
  have available : ∀ e ∈ params, info.readsThrough e.name → ((R.setting src).referent e.ty).isSome = true →
      ∀ early, PassedThere (R.setting src) a.entry a.store a.history early e := by
    intro e he through ref
    obtain ⟨valid, earlier, later⟩ := agree e he ref through
    refine there e he through ref a.entry a.store a.history ?_ earlier
      (fun y hy => (later y hy).trans (now e he through y hy))
    rw [valid, history e he ref, atEntry e he ((parameter_held formed args he).2 ref)]
  refine result_of_exit (a := a) laws reads shape args named ⟨_, value⟩ hasType firstSame same agree counts ?_
  refine derived laws sound entered.formed shape contract entered.params.symm apart
    (fun y t k hk => (reads.constants y t k hk).1) record read cover saved fold ?_ frame' atEntry named.2
    ⟨_, value⟩ (fun _ he => (parameter_held formed args he).1) available counts
    (ex := x.info) (number := fun rt => ((R.setting src).variants info.resultTy).bind (indexIn rt.variant))
    (fun _ => rfl) ?_ proved ?_
  · intro y hy
    obtain ⟨⟨t, k⟩, hk⟩ := Option.isSome_iff_exists.1 hy
    obtain ⟨_, present, -⟩ := EntryRows.constant_there (env := env) (received := received) reads hk
    have eq : a.entry.get? ⟨.constant y, []⟩ = a.store.get? ⟨.constant y, []⟩ := (fold y t k hk).1
    rw [← eq, initial, present first reach]
    exact ⟨rfl, rfl⟩
  · intro ns selected
    obtain ⟨k, listed, node⟩ := produced.variants ns selected
    exact ⟨_, k, value, node.content record.wf content, listed⟩
  · intro o ho t ht y early through param fresh physical
    have owed : R.OwedAtEnd src sig o := by
      rcases List.mem_append.1 ho with post | inv
      · exact .inl ⟨x.info, fun rt => ((R.setting src).variants info.resultTy).bind (indexIn rt.variant), post⟩
      · exact .inr ⟨q, p, before, info, after, into, name, contract, inv⟩
    exact EndReadsIn.valid endReads startAt rfl param (atEntry := early)
      (valid _ sig startAt rfl o owed t ht y early through param fresh
        ⟨q, p, before, info, after, into, name, contract, physical⟩)

end Kernel.DescribeProof.CalleeEnds
