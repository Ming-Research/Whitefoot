import Whitefoot.DescribeProof.MeasureCuts
import Whitefoot.DescribeProof.MeasureHeaders
import Whitefoot.DescribeProof.MeasureReturns
import Whitefoot.DescribeProof.MeasureActs
import Whitefoot.DescribeProof.MeasureCallInputs
import Whitefoot.DescribeProof.MeasureSources
import Whitefoot.DescribeProof.MeasurePrefixes

/-! # Using the completed versions at a measure read -/

#print axioms Kernel.DescribeProof.traced_entry_inputs
#print axioms Kernel.StateProof.acts_version_inputs
#print axioms Kernel.StateProof.raw_measure_read

#print axioms Kernel.StateProof.returned_cut_at

#print axioms Kernel.StateProof.header_bases_at
#print axioms Kernel.StateProof.header_selection_at
#print axioms Kernel.StateProof.projected_cut_at

#print axioms Kernel.StateProof.call_written_bases
#print axioms Kernel.StateProof.call_valued_bases
#print axioms Kernel.StateProof.call_selection_at

#print axioms Kernel.StateProof.acts_plain_read
#print axioms Kernel.StateProof.call_from_inputs

namespace MeasureCuts

open Kernel Kernel.StateProof Kernel.ReferentVersions

-- Read a current name after the actual continuation acts. Only
-- the argument witness is supplied by the caller of this example.
example {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b c : ArrivalAt σ}
    {args out : SValuation → Prop} {v : SValuation} {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {post : List (Act σ)}
    (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (input : args v) (cover : CoversUnder σ st a v) (before : ValuesUnder row alive st a args)
    (actual : ∀ u, args u → CoversUnder σ st a u →
      CallReturned σ st info u a b params result ∧ ReturnArgs σ st info u params ∧ ReturnCuts row alive st info u a b)
    (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (taken : ActsTaken σ (callContinuation σ st info) post b c (FromCall st info a b result.held args) out)
    (ok : (callContinuation σ st info).actsFormed post = true)
    (support : ActsSupport row id (callContinuation σ st info) post b (FromCall st info a b result.held args)) :
    let raw := (callContinuation σ st info).applyAll post
    ∃ w, out w ∧ CoversUnder σ raw c w ∧
      ∀ p, Extend.PlainlyRead raw p → ∀ n ∈ raw.nodes, n.name = p.1 →
      ∀ r ver ty path, (∀ d, raw.formal? r = some d → Tracked row alive r d) →
      raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path p.1 → ∀ x, contentIn (evalAll σ w raw) n.name = some (.owned x) →
        σ.typed x n.ty = true := by
  obtain ⟨returned, arguments, cuts⟩ := actual v input cover
  obtain ⟨u, from_, raw, _⟩ :=
    call_selection_at laws wf formed input cover returned arguments res posts invs (before v input cover) cuts
  have start := call_from_inputs laws wf formed before actual
  have well := (Extend.callContinuation_quiet laws (Extend.wellFormed_iff.mp wf) formed).2.wellFormed
  obtain ⟨w, done, _, _, after, read⟩ := acts_plain_read laws taken well ok from_ raw start support
  exact ⟨w, done, after, read⟩

end MeasureCuts

#print axioms Kernel.DescribeProof.traced_return_inputs
#print axioms Kernel.StateProof.frame_write_at
#print axioms Kernel.DescribeProof.origin_measure_inputs
#print axioms Kernel.StateProof.untouched_bases
#print axioms Kernel.StateProof.projected_slot_typed

namespace MeasureCuts

open Kernel Kernel.StateProof Kernel.ReferentVersions

-- The state a point's facts are measured in is the raw state after all the
-- acts of the edge. Its own measure closure is not needed to read it.
theorem raw_read_typed {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {id : ActId} {row : List RowEntry} {known : List (String × FormalReads)} {p : SPt} {st : State (R.setting src)}
    {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop} {acts : List (Act (R.setting src))}
    {v : SValuation} (know : DescribeProof.FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (cases_ : OriginCases R src m prior s id p.fn row known (UsedIn R src p.fn)) (origin : Origin R src m prior s id p st a inputs)
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st acts a b inputs out)
    (chosen : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll acts) b v) {x : String × String}
    (plain : Extend.PlainlyRead (st.applyAll acts) x) {r ver : String} {ty target : (R.setting src).Ty}
    {path : SPath} (root : (st.applyAll acts).rootVer r = some ver) (type : (st.applyAll acts).tyOf ver = some ty)
    (tracked : ∀ d, (st.applyAll acts).formal? r = some d →
      Tracked row (fun x => UsedIn R src p.fn x ∧ formalValid (st.applyAll acts) b x = true) r d)
    (single : (st.applyAll acts).projectionOf r = none)
    (node : (⟨x.1, .val (.read ver path), target⟩ : SNode (R.setting src)) ∈ (st.applyAll acts).nodes)
    {w : Owned} (content : contentIn (evalAll (R.setting src) v (st.applyAll acts)) x.1 = some (.owned w)) :
    (R.setting src).typed w target = true :=
  (DescribeProof.origin_measure_inputs (post := []) know accepts cases_ origin
    (by rw [List.append_nil]; exact listed) taken chosen cover).2 x plain _ node rfl r ver ty path tracked root type single
    (.inr ⟨target, node⟩) w content

end MeasureCuts

#print axioms MeasureCuts.raw_read_typed
