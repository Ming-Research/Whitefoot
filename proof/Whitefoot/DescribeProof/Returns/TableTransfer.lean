module

public import Whitefoot.DescribeProof.Returns.PartialAgreement
public import Whitefoot.DescribeProof.Returns.Statements

/-!
# The table row of a returned library call at the caller

The operation is the one the actual entry ran. A row of the window table
takes its evaluation from that execution, so a row that gives nothing at the
store is not accepted. A construction names no window, and leaves only that
each range its caller selects lies where the caller's version has it.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open WindowRecords

/-- The two kinds of operation, compared at the caller's version and store. -/
theorem operation_agreement {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation}
    {a a' entry : ArrivalAt σ} {params : List (RootEntry σ.toRelSetting)} {op : String} {sig : EntrySig σ}
    (reading : SuppliedOperation σ info.callee op sig) (selected : σ.rowOp info.callee = some op)
    (records : RecordRows σ) (shaped : WindowResultsShaped σ)
    (met : EntryMeets σ sig entry) (entered : info.sig.params = sig.params)
    (stores : TableStores σ a.store entry.entry params (entryFrame σ sig entry).roots)
    (complete : ∀ row, windowRows.find? (·.op.spelling == op) = some row → σ.rowRefs info.callee ≠ [] →
      completeWindows σ op entry.entry (entryFrame σ sig entry).roots = true)
    (values : WindowValues st info op v a.store) (call : TableInputs σ st info v a.store params)
    (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (bounds : windowRows.find? (·.op.spelling == op) = none →
      ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll σ v st) = true →
      t.src.within σ (v.place t.src.root)
        (t.src.projection.bind (contentIn (evalAll σ v st)))
        (contentIn (evalAll σ v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll σ v st) t.before) = true) :
    rowAgrees σ st info v a a' params = true := by
  rcases reading.form with ⟨⟨row, found⟩, refs⟩ | ⟨outside, ranges⟩
  · exact retained_agreement shaped selected found values stores (complete row found refs) laws cover
      records refs ((context_positions entered).trans reading.positions) call
  · exact construction_agreement selected outside met ranges stores call (bounds outside)

/-- The operation, its evaluation and its results come from the one execution
between the call and its return. -/
theorem supplied_table_agrees {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    {prior later : List (Machine SourcePt)} {s : StrandId} {next n atEnd : Machine SourcePt}
    {y under : Strand SourcePt} {f k : Frame SourcePt} {rs : List Owned}
    {info : CallInfo (R.setting src)} {st : State (R.setting src)} {op : String}
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {params : List (RootEntry (R.setting src).toRelSetting)} {a a' : ArrivalAt (R.setting src)} {v : SValuation}
    (selected : (R.setting src).rowOp info.callee = some op)
    (actual : SuppliedRuns (R := R) src env start next s y f n s under k info.callee sig ty written)
    (returns : FrameReturns R src prior s under n later k rs atEnd)
    (entered : info.sig.params = sig.params)
    (stores : TableStores (R.setting src) a.store next.store params (R.enteredWith src sig next s f))
    (cover : CoversUnder (R.setting src) st a v)
    (call : TableInputs (R.setting src) st info v a.store params)
    (values : WindowValues st info op v a.store)
    (bounds : windowRows.find? (·.op.spelling == op) = none →
      ∀ k t, (k, t) ∈ (tableCall st info op).windows →
      t.target.selected v (evalAll (R.setting src) v st) = true →
      t.src.within (R.setting src) (v.place t.src.root)
        (t.src.projection.bind (contentIn (evalAll (R.setting src) v st)))
        (contentIn (evalAll (R.setting src) v st) t.src.ref) (st.tyOf t.src.ref) (st.tyOf t.before)
        (contentValue (evalAll (R.setting src) v st) t.before) = true) :
    rowAgrees (R.setting src) st info v a a' params = true := by
  have tables := h.suppliedTables
  obtain ⟨store, events, row, _⟩ := returns.row
  exact operation_agreement
    (tables.operations _ _ op sig ty written actual.first selected actual.declared) selected
    tables.records tables.shapes actual.meets entered stores
    (fun r found refs => tables.evaluated next s y f n s under k info.callee sig ty written actual
      store events rs row op r selected found refs)
    values call h.laws cover bounds

end Kernel.DescribeProof.Returns
