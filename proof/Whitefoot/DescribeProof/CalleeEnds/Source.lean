import Whitefoot.DescribeProof.CalleeEnds.Produced
import Whitefoot.DescribeProof.CalleeEnds.Arguments
import Whitefoot.DescribeProof.CalleeEnds.Checked
import Whitefoot.DescribeProof.ClauseReads.Return

/-!
# A source function's guarantees at its caller (part L8, #2189)

The return row is earlier than the caller's arrival. Use the covered
valuation at the exit and the obligations checked there. The comparison
of histories needed for a reference read comes from that row's EndReads.
For invariants, the continuation identifies the exact declaration whose
clauses are owed.
-/

namespace Kernel.DescribeProof.CalleeEnds

open StateProof FormsProof ClauseReads FramesAlike

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m n first atEnd : Machine SourcePt} {prior later : List (Machine SourcePt)} {s : StrandId}
  {under : Strand SourcePt} {h : Frame SourcePt} {rs : List Owned}

theorem source_result (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src))
    (returned : ReturnedReferenceValid R src env start m prior)
    (ret : FrameReturns R src prior s under n later h rs atEnd) (plain : h.point.returnsMember = false)
    {f : SourceFn} (hf : f ∈ (R.source src).fns) (fn : f.name = h.point.fn)
    {sig : EntrySig (R.setting src)} (entry : (R.stateParams src).entry f = some sig)
    {q p : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (callee : info.callee = f.name)
    {caller : State (R.setting src)} (formed : info.formedIn caller = true)
    {a a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting} {v : SValuation}
    (args : ReturnArgs (R.setting src) caller info v params)
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    (value : result.held = .owned (packResults rs)) (atEntry : ParametersAtEntry h.act params)
    {passed : List (String × Held)} {store : Store}
    (mem : ∀ e ∈ params, (e.name, e.held) ∈ passed) (bound : EntryRows.Bound first store h.act passed)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) first)
    (initial : a.entry = first.store) (own : h.readAct = h.act)
    (endReads : R.EndReads src h.act h.point.fn a (R.reading src n later s h) atEnd)
    {x : ExitPoint (R.setting src)} (hx : x ∈ (R.symbolic src).exits) (point : x.point.fn = h.point.fn)
    {st : State (R.setting src)} (hs : R.stateAt src x.point = some st) {w : SValuation}
    (cover : CoversUnder (R.setting src) st a w) (fold : StoresFold a)
    (content : contentIn (evalAll (R.setting src) w st) (st.canon x.value) = some (.owned (packResults rs)))
    {path : SValuation → Prop} (along : path w)
    (produced : ExitValue st path ⟨x.value, x.info⟩ info.resultTy)
    (there : ∀ e ∈ params, info.readsThrough e.name → ((R.setting src).referent e.ty).isSome = true →
      ∀ (initial final : Store) (hist : (R.setting src).History),
        (R.setting src).refValid hist e.root =
          (R.setting src).refValid (R.history src atEnd.trace) (.binding h.act (entryName e.name)) →
        HeldAgree initial a1.store e.held → HeldAgree final atEnd.store e.held →
        ∀ early, PassedThere (R.setting src) initial final hist early e)
    (firstSame : ConstantsKept (R.setting src).toRelSetting a.entry a1.store)
    (kept : ConstantsKept (R.setting src).toRelSetting a1.store a2.store)
    (old : ∀ e ∈ params, HeldAgree a.entry a1.store e.held)
    (history : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true →
      a2.history = R.history src atEnd.trace)
    (now : ∀ e ∈ params, info.readsThrough e.name → HeldAgree a2.store atEnd.store e.held) :
    ResultGiven R src info a1 a2 params result := by
  have declared := continuation_declared reads into
  obtain ⟨name, entered, apart⟩ := checked_signature accepts reads hf entry declared callee
  have here := point.trans fn.symm
  have record := exit_record accepts reads laws hf entry entered.formed hs here
  have saved := KnownReferents.entry_kept accepts reads laws hf entry entered.formed hs here cover
  obtain ⟨read, proved⟩ := checked_exit accepts reads hf entry declared callee entered.contract hx here hs record.wf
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
  have frame := exit_frame reads hf entry entered args mem bound own endReads initial startAt fn
    (st := st) (v := w) (r := x.value) (result := result) named.1
    (content.trans (congrArg some value.symm)) (ty.trans (congrArg some named.2.symm)) hasType
  have frame' : ExitReturnFrame (R.setting src) sig st (st.canon x.value) a w params result := by
    unfold ExitReturnFrame
    rw [canonical]
    exact frame
  have same : ConstantsKept (R.setting src).toRelSetting a.store a2.store := by
    intro y t k hk
    exact (fold y t k hk).1.symm.trans ((firstSame y t k hk).trans (kept y t k hk))
  have agree := body_agrees formed entered args endReads startAt fn frame atEntry old history now
  have available : ∀ e ∈ params, info.readsThrough e.name → ((R.setting src).referent e.ty).isSome = true →
      ∀ early, PassedThere (R.setting src) a.entry a.store a.history early e := by
    intro e he through ref
    obtain ⟨valid, earlier, later⟩ := agree e he ref through
    refine there e he through ref a.entry a.store a.history ?_ earlier
      (fun y hy => (later y hy).trans (now e he through y hy))
    rw [valid, history e he ref, atEntry e he ((parameter_held formed args he).2 ref)]
  refine result_of_exit (a := a) laws reads shape args named ⟨_, value⟩ hasType firstSame same agree ?_
  refine derived laws sound entered.formed shape entered.contract entered.params.symm apart
    (fun y t k hk => (reads.constants y t k hk).1) record read cover saved fold ?_ frame' atEntry named.2
    ⟨_, value⟩ (fun _ he => (parameter_held formed args he).1) available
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
  · intro o ho t ht y early through param fresh
    have owed : R.OwedAtEnd src sig o := by
      rcases List.mem_append.1 ho with post | inv
      · exact .inl ⟨x.info, fun rt => ((R.setting src).variants info.resultTy).bind (indexIn rt.variant), post⟩
      · exact .inr ⟨q, p, before, info, after, into, name, entered.contract, inv⟩
    exact EndReads.valid endReads startAt fn param (atEntry := early)
      (returned s under n later h rs atEnd ret plain _ sig startAt fn o owed t ht y early through param fresh)

end Kernel.DescribeProof.CalleeEnds
