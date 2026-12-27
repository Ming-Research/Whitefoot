import Whitefoot.DescribeProof.Returns.Reads
import Whitefoot.DescribeProof.Returns.Selection
import Whitefoot.DescribeProof.Returns.Taken

/-!
# Combining the store and the argument facts of a body return

The arrival and its parameters are common to all valuations. The table
equations are needed only for a callee with an operation row. The source
of a clause read uses the entry copy, never the parameter's final value.
-/

namespace Kernel.DescribeProof.Returns

open StateProof.CallWrites (chosenTargets)

theorem body_kept {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
    {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g k : Frame SourcePt}
    {strand under : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {rs : List Owned} {atEnd : Machine SourcePt}
    {inputs args : SValuation → Prop} {a1 a2 : ArrivalAt (R.setting src)}
    {result : RootEntry (R.setting src).toRelSetting}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (passes : RowPassesArguments R src env start made earlier)
    (selects : SelectsReferences R src env start made earlier)
    (apart : CallWriteApart R src env start m prior)
    (ready : Ready m s f) (arrived : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    (running : atEnd.strand? s = some under)
    (distinct : (passed.map Prod.fst).Nodup)
    (owned : result.held = .owned (packResults rs))
    (history : a2.history = R.history src atEnd.trace)
    (kept : ∀ y, atEnd.strand? s = some y → StrandLocal.SameOn (KeptRoot s y.holding k.act) atEnd.store
      (a2.store.emptied ((Control.call entry passed dests resume).vacated store)))
    (taken : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      TakenAfter R src prior s made earlier g store events (.call entry passed dests resume)
        (callPlaces (R.setting src) (st.applyAll before) info v a1.store) a1 a2 (parameters k.act info passed) atEnd)
    (typed : StoreTyped (R.setting src) (st.applyAll before) a2)
    (compared : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      callCompared (R.setting src) (st.applyAll before) info v a1.store (parameters k.act info passed) = true)
    (one : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ x ∈ callWrites (R.setting src) info (st.applyAll before).canon,
        ∃ t qs, chosenTargets (st.applyAll before) v x = [t] ∧
          rowPlaces (R.setting src) (st.applyAll before) v a1.store x.1 t x.2 = some qs)
    (shown : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      shownAlike (R.setting src) (st.applyAll before) v a1 a2
        (callPlaces (R.setting src) (st.applyAll before) info v a1.store) = true)
    (paths : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ e ∈ parameters k.act info passed, info.readsThrough e.name → (R.setting src).refValid a2.history e.root = true →
        ∀ ty, (R.setting src).referent e.ty = some ty → (∀ p ∈ heldPlaces e.held, (ownedAt a2.store p).isSome = true) →
        ∀ r, info.refs.lookup e.name = some r → (st.applyAll before).readsTarget r = true →
        ∀ t, ((st.applyAll before).targetsOf (st.applyAll before).nodes.length r).filter
          (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))) = [t] →
          targetAt (R.setting src) (st.applyAll before) v a1.store t e.held ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t e.held ty = true)
    (table : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ∀ op, (R.setting src).rowOp info.callee = some op →
        rowExecuted (R.setting src) info.callee (parameters k.act info passed) result a1.store a2.store = true ∧
        rowAgrees (R.setting src) (st.applyAll before) info v a1 a2 (parameters k.act info passed) = true) :
    BodyKept R src prior s made earlier g store events (.call entry passed dests resume) (st.applyAll before)
      info a1 args a2 (parameters k.act info passed) result atEnd k rs := by
  have values : ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      ReturnArgs (R.setting src) (st.applyAll before) info v (parameters k.act info passed) :=
    fun v hv cov => return_args k.act distinct (given.2.2.2.2.2 v hv cov)
  obtain ⟨folds, ⟨u, hu, cu⟩, initial⟩ := selected_at_call h covered free so passes selects row at_ given values
  refine { same := (taken u hu cu).same
           given := values
           call := ?_
           ended := (taken u hu cu).ended
           history := history
           reads := reads h (acceptedCodeFormed R src h.accepts h.reads) free so.execution row at_.into
             at_.state ends running (kept under running)
           written := fun v hv cov => (taken v hv cov).taken
           ends := ends
           returned := owned
           kept := kept }
  intro v hv cov available
  refine returned apart ready arrived row at_ hv cov (table v hv cov) (taken v hv cov)
    (compared v hv cov) (one v hv cov) (shown v hv cov) typed (fun x ty z hz => (folds x ty z hz).1) ?_ available
  intro cl tag hc use mem
  exact selection (a := a1) (b := a2) owned (initial v hv cov) (paths v hv cov) hc mem (available cl tag hc use mem)

end Kernel.DescribeProof.Returns
