module

public import Whitefoot.DescribeProof.CalleeEnds.Close
public import Whitefoot.OwnProofs.RowNext

/-!
# The return of a library definition (#2189)

Apply the trusted declaration to the run beginning at this call's entry.
The final row gives one value. Its declaration supplies the written
postconditions, and the invariant of a closed state comes separately
from the state handed back by that row.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open StateProof FramesAlike ClauseReads

theorem library_result {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {permits : HostPermits} (base : R.TrustedBase permits src env start)
    (laws : StateLaws (R.setting src)) (reads : R.Reads src)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (valid : SuppliedReferencesValid R src prior) (closed : ClosedStateHolds R src env start m prior)
    {s : StrandId} {under : Strand SourcePt} {n atEnd : Machine SourcePt} {later : List (Machine SourcePt)}
    {h : Frame SourcePt} {rs : List Owned} (ret : FrameReturns R src prior s under n later h rs atEnd)
    {t : CallTarget} {sig : EntrySig (R.setting src)} {ty written d}
    (decl : DeclarationAgrees R src t sig ty written d) {info : CallInfo (R.setting src)}
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (closes : t.closes = true → R.Closes src info.callee)
    {first : Machine SourcePt} {child : StrandId} {top : Strand SourcePt} {f : Frame SourcePt}
    (run : SuppliedRuns (R := R) src env start first child top f n s under h info.callee sig ty written)
    {q p : SPt} {before after : List (Act (R.setting src))}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (entered : EntryFrame.Entered sig info)
    {st : State (R.setting src)} (formed : info.formedIn st = true)
    {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    (args : ReturnArgs (R.setting src) st info v params)
    {result : RootEntry (R.setting src).toRelSetting}
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    (value : result.held = .owned (packResults rs))
    (arrived : EntryFrame.Arrived params sig
      (arrivalRead (R.setting src) (R.history src) referentBinding none child f first))
    (own : f.readAct = f.act) (plain : ∀ p ∈ sig.params, referentBinding p.1 = none)
    (atEntry : ParametersAtEntry h.act params)
    {a1 a2 : ArrivalAt (R.setting src)}
    (counts : ReturnCounts (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (initial : ConstantsKept (R.setting src).toRelSetting first.store a1.store)
    (final : ConstantsKept (R.setting src).toRelSetting atEnd.store a2.store)
    (ending : ConstantsKept (R.setting src).toRelSetting n.store a1.store)
    (old : ∀ e ∈ params, HeldAgree first.store a1.store e.held)
    (history : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true →
      a2.history = R.history src atEnd.trace)
    (now : ∀ e ∈ params, info.readsThrough e.name → HeldAgree a2.store atEnd.store e.held) :
    ResultGiven R src info a1 a2 params result := by
  obtain ⟨store, events, row, eq⟩ := ret.row
  have meets := base.definitions first n child s top under f h info.callee sig ty written
    run.began run.entry run.first run.since run.runs run.invocation run.point run.declared run.meets
  obtain ⟨w, single, promised⟩ := (meets.2 store events _ row).2 rs rfl
  have stored : atEnd.store = store := by rw [eq, Machine.afterRow_store]
  have held : result.held = .owned w := by rw [value, single]; rfl
  rw [← stored, ← held] at promised
  have shape := returnShape_of formed
  refine supplied_result laws reads decl contract ctx resultTy shape named promised args counts ?_ initial final ?_
  · refine supplied_arguments valid ret into run.point run.declared entered formed args arrived ?_
      atEntry old history now
    intro e he
    obtain ⟨_, listed⟩ := entered.listed args he
    have free : referentBinding e.name = none := plain _ listed
    rw [run.act, ← own]
    exact EntryRows.parameter_place (entry := first.store) (opened := []) (act := f.readAct) free
  · intro closing
    exact close_transfer laws reads decl contract ctx resultTy shape entered.formed named args ending final value
      (closed s under n later h rs atEnd ret info.callee sig ty written run.point (closes closing) run.declared) closing

end Kernel.DescribeProof.CalleeEnds
