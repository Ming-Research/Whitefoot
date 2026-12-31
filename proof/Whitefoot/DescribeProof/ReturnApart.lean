module

public import Whitefoot.DescribeProof.Entries
public import Whitefoot.StateProof.CallWrites

/-!
# Separation for the result write (part L8, #2187)

The comparison at the end of a call gives the premises for checking
its destination. The valuation witnessing the caller's arguments is
the one from which the continuation takes its inputs.
-/

@[expose] public section


namespace Kernel.DescribeProof

open StateProof.CallWrites

variable {R : Reader} {src : SourceProgram} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
  {result : RootEntry (R.setting src).toRelSetting}

/-- The written places have two descriptions. The row gives one list
per selected target, and the comparison uses their union. -/
theorem taken_after {view : (R.setting src).History} (kept : StoreKept R src prior s made earlier g store events c st info a1 args a2 params
    result atEnd view) {v : SValuation} (hv : args v) (cover : CoversUnder (R.setting src) st a1 v)
    (returned : CallReturned (R.setting src) st info v a1 { a2 with history := view } params result) :
    TakenAfter R src prior s made earlier g store events c (callPlaces (R.setting src) st info v a1.store)
      a1 a2 params atEnd := by
  obtain ⟨_, _, outside, writes, _⟩ := returned
  refine ⟨⟨kept.same, ?_, ?_, kept.written v hv cover⟩, kept.ended⟩
  · intro p off
    apply outside
    intro e he t ht selected qs found q hq
    exact off (t.root, q) (mem_callPlaces.mpr
      ⟨e, he, t, List.mem_filter.mpr ⟨ht, selected⟩, rfl, by rw [found]; exact hq⟩)
  · rintro ⟨r, q⟩ mem
    obtain ⟨e, he, t, ht, rfl, hq⟩ := mem_callPlaces.mp mem
    obtain ⟨target, qs, only, found, each⟩ := writes e he
    unfold chosenTargets at ht
    rw [only] at ht
    obtain rfl := List.mem_singleton.mp ht
    rw [found] at hq
    exact (each q hq).2.2.2

/-- An update writes the result as the first act after the call. Neither
selection of the target nor separation of the write requires taking it. -/
theorem write_back_apart {env : Env} {entry : EntryStart}
    (apart : CallWriteApart R src env entry m prior) (reads : ReadsThere R src m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (argued : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    {view : (R.setting src).History}
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd view)
    (contract : ClauseReads.ContractAt R src (m :: prior) s made earlier g atEnd c view)
    (given : ResultGiven R src info a1 { a2 with history := view } params result)
    {act : Act (R.setting src)} {rest : List (Act (R.setting src))} (first : after = act :: rest)
    {u : SValuation} (from_ : FromCall (st.applyAll before) info a1 a2 result.held args u)
    (cover : CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 u) :
    WriteBackApart (callContinuation (R.setting src) (st.applyAll before) info) u a2 act := by
  obtain ⟨v, hv, cov, _⟩ := from_.1
  have returned := (return_arguments reads row at_ (fun _ => argued) kept contract given).2.2 v hv cov
  have taken := taken_after kept hv cov returned.1
  have checks := (apart s f ready arrives made earlier g strand store events c row start before info after st
    inputs a1 args at_ v hv cov).2 a2 params atEnd taken
  exact checks.2.2 result.held [] act rest first a2 _ (.nil _ _ _) u from_ cover

end Kernel.DescribeProof
