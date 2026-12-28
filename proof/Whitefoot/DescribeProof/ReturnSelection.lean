import Whitefoot.DescribeProof.CallWriteApart
import Whitefoot.DescribeProof.ClauseReads.Selected
import Whitefoot.DescribeProof.RootTypes.Kept

/-!
# A reference used to write a result back (part L8, #2187)

The run stands at the call. Its transfer up to the call gives the
selection at the arguments, and the ways kept through the callee give
the same target in the returned store. The continuation adds nodes and
can change versions, but keeps the types used to interpret that target.
-/

namespace Kernel.DescribeProof

open StateProof StateProof.Extend

variable {R : Reader} {src : SourceProgram} {m made atEnd : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
  {start : SPt} {before after : List (Act (R.setting src))}
  {info : CallInfo (R.setting src)} {st : State (R.setting src)} {inputs args : SValuation → Prop}
  {a1 a2 : ArrivalAt (R.setting src)} {params : List (RootEntry (R.setting src).toRelSetting)}
  {result : RootEntry (R.setting src).toRelSetting}

/-- The return clause of `KeepsWays` up to the returned store (#2136).
It does not require the write through the reference to have taken place. -/
def WaysAtReturn (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s act p q (a a1 a2 : ArrivalAt (R.setting src)) inputs args,
    R.Traced src s act (m :: prior) p a inputs →
    R.CallEnded src s act (m :: prior) p q a a1 args a2 →
    ∀ before info after st, SymCode.into (R.symbolic src) q = .continuation p before info after →
      R.stateAt src p = some st → ActsTaken (R.setting src) st before a a1 inputs args →
    ∀ params result, (∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
      CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result ∧
        ReturnArgs (R.setting src) (st.applyAll before) info v params) →
    ∀ v, args v → CoversUnder (R.setting src) (st.applyAll before) a1 v →
    ∀ root ver h, (root, ver) ∈ (st.applyAll before).roots → a1.place root = some (.binding act root) →
      a1.store.get? (.binding act root) = some h → (R.setting src).refValid a1.history (.binding act root) = true →
      (R.setting src).refValid a2.history (.binding act root) = true →
      contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h →
      (∀ t ∈ (st.applyAll before).targetsOf (st.applyAll before).nodes.length ver,
        t.selected v (evalAll (R.setting src) v (st.applyAll before)) = true →
        ∀ ty, targetAt (R.setting src) (st.applyAll before) v a1.store t h ty = true →
          targetAt (R.setting src) (st.applyAll before) v a2.store t h ty = true) ∧
      (∀ t ty, (st.applyAll before).tyOf ver = some t → (R.setting src).referent t = some ty →
        ReferentThere (R.setting src) a1.store ty h → ReferentThere (R.setting src) a2.store ty h) ∧
      ∀ p ∈ heldPlaces h, ∀ d : Place, d.covers p = true → d ≠ p → tagAt a2.store d = tagAt a1.store d

theorem return_selection {env : Env} {entry : EntryStart} {act : ActId}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (selects : SelectsReferences R src env entry m prior) (ways : WaysAtReturn R src m prior)
    (available : ReadsThere R src m prior)
    (row : CallRow R src prior s act made earlier g strand store events c)
    (at_ : ArgumentsAt R src made earlier s g start before info after st inputs a1 args)
    (argued : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events c a1 args)
    (kept : StoreKept R src (m :: prior) s made earlier g store events c (st.applyAll before) info a1 args a2 params
      result atEnd)
    (given : ResultGiven R src info a1 a2 params result)
    (wf : (st.applyAll before).WellFormed = true)
    {u : SValuation} (from_ : FromCall (st.applyAll before) info a1 a2 result.held args u)
    (cover : CoversUnder (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) a2 u)
    {root ver : String} {h : Held} {t ty : (R.setting src).Ty}
    (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (held : a1.store.get? (.binding act root) = some h)
    (valid : (R.setting src).refValid a1.history (.binding act root) = true)
    (still : (R.setting src).refValid a2.history (.binding act root) = true)
    (content : contentIn (evalAll (R.setting src) u (st.applyAll before)) ver = some h)
    (typed : (st.applyAll before).tyOf ver = some t) (ref : (R.setting src).referent t = some ty)
    (known : (st.applyAll before).placesKnown ver = true) (target : (st.applyAll before).readsTarget ver = true) :
    SelectedSource (R.setting src) (callContinuation (R.setting src) (st.applyAll before) info) u a2.store ver h ty := by
  obtain ⟨traced, _, ended, returned⟩ := return_arguments available row at_ (fun _ => argued) kept given
  obtain ⟨formed, transfer⟩ := CallWriteApart.call_formed accepts reads at_.into at_.state
  obtain ⟨v, hv, cov, same⟩ := from_.1
  have has := has_of_tyOf typed
  have old : contentIn (evalAll (R.setting src) v (st.applyAll before)) ver = some h := by
    obtain ⟨n, hn, eq⟩ := has_iff.mp has
    rw [← eq, same n hn, eq]
    exact content
  have here := selects s act _ _ _ ⟨_, traced, .inl rfl⟩ st before before [] transfer at_.state
    (List.append_nil _).symm a1 args at_.taken v hv cov
  obtain ⟨⟨z, one, atTarget⟩, _⟩ := here.2.1 root ver _ h t ty mem place valid old typed ref known target
  have on := (ways s act _ _ _ _ _ _ _ traced ended before info after st at_.into at_.state at_.taken
    params result returned v hv cov root ver h mem place held valid still old).1
  have picked := List.mem_filter.mp (one.symm ▸ List.mem_singleton_self z :
    z ∈ ((st.applyAll before).targetsOf (st.applyAll before).nodes.length ver).filter
      (RefTarget.selected v (evalAll (R.setting src) v (st.applyAll before))))
  have now : SelectedSource (R.setting src) (st.applyAll before) v a2.store ver h ty :=
    ⟨z, one, on z picked.1 picked.2 ty atTarget⟩
  have w := wellFormed_iff.mp wf
  have more := callContinuation_wf laws w formed
  have names := (callContinuation_quiet laws w formed).1.known.trans
    (callValued_inv laws w (callFormed_of formed)).rooted.known
  refine ClauseReads.selected_move wf wf more.2.wellFormed (fun _ hn => hn) more.1.nodes rfl names same
    (cover.1.trans (kept.same.2.2.1.trans cov.1.symm)) (cover.2.1.trans (kept.same.2.1.trans cov.2.1.symm))
    has ?_ now
  intro q _ k b hk hb
  have eq := RootTypes.rootTyOf_call laws w formed q.root
  unfold State.rootTyOf at eq
  rw [hk, Option.bind_some, hb] at eq
  exact Option.bind_eq_some_iff.mp eq

end Kernel.DescribeProof
