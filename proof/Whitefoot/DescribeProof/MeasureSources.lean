module

public import Whitefoot.DescribeProof.MeasureActs
public import Whitefoot.DescribeProof.MeasureCallInputs
public import Whitefoot.DescribeProof.ReferentVersions.ActivationRows

/-! # Source evidence for the versions used by a measure -/

@[expose] public section


namespace Kernel

open ReferentVersions

namespace StateProof

open Growing Extend _root_.Kernel.StateProof.CallWrites

variable {σ : StateSetting} {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
  {row : List RowEntry} {alive : String → Prop} {info : CallInfo σ}
  {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- The raw continuation, its roots and its selected clause inputs
all use the witness of the very same return. -/
theorem call_selection_at {prior : SValuation → Prop} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (input : prior v) (covered : CoversUnder σ st a v)
    (returned : CallReturned σ st info v a b params result)
    (args : ReturnArgs σ st info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (before : AtFormals st v (ValueAt σ row alive a.store)) (cuts : ReturnCuts row alive st info v a b) :
    let raw := callContinuation σ st info
    ∃ w, FromCall st info a b result.held prior w ∧ CoversUnder σ raw b w ∧
      AtFormals raw w (ValueAt σ row alive b.store) ∧ MeasureBases row alive raw w ∧
      ∀ c ∈ info.returnClauses, ∀ x ∈ c.1.readUses, ∀ tag y, x.selection = some tag →
        x.mapped (callReadMap σ st info).2 = some y → (callReadMap σ st info).2.length x.root = none →
        ∃ z ty, Holds1 raw w y z ty ∧ typedHeld σ (.owned z) ty = true := by
  obtain ⟨w, from_, raw, ⟨_, _, _, _, keeps, _, supply, folded, _⟩, selected⟩ :=
    call_inputs laws wf formed input covered returned args res posts invs
  have valued := call_valued_bases laws wf formed covered args returned before cuts supply folded
  have inv := callValued_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  obtain ⟨quiet, final⟩ := callContinuation_quiet laws (wellFormed_iff.mp wf) formed
  have values := valued.kept inv.wf.wellFormed final.wellFormed quiet.adds.nodes quiet.roots quiet.known keeps
  exact ⟨w, from_, raw, values, raw_bases laws raw values, selected⟩

/-- A direct or indirect write on the running row. The selected row
and its entry bindings provide the cuts. Only the preceding state
needs coverage, since the act itself supplies its raw successor. -/
theorem frame_write_at {α : Type} {body : Body α} {id : ActId}
    {known : List (String × FormalReads)} {act : Act σ}
    (laws : StateLaws σ) (start : RowStart known body id st a)
    (selected : RowsSelected σ st body.row) (formed : act.formedIn st = true)
    (writes : act.writes = true) (filled : WritesFilled st v a act)
    (cover : CoversUnder σ st a v) (before : AtFormals st v (ValueAt σ body.row alive a.store))
    (taken : ActTaken σ st v a b act) :
    ∃ u, ActOutput st act v u ∧ CoversUnder σ (st.perform act) b u ∧
      AtFormals (st.perform act) u (ValueAt σ body.row alive b.store) ∧
      MeasureBases body.row alive (st.perform act) u := by
  have rooted : st.formalsRooted = true := by
    cases act with
    | write => simp only [Act.formedIn, Bool.and_eq_true] at formed; exact formed.2
    | through => simp only [Act.formedIn, Bool.and_eq_true] at formed; exact formed.1.2
    | _ => cases writes
  have change : act.quiet = false := by cases act <;> first | rfl | cases writes
  obtain ⟨u, raw, output⟩ := FormsProof.act_covered laws start.wf.wellFormed formed cover taken
  have values := values_change laws start.wf.wellFormed start.separate start.apart formed change
    cover before taken output raw (fun _ => ⟨(start.rows laws selected cover rooted).1, filled⟩)
  exact ⟨u, output, raw, values, raw_bases laws raw values⟩

end StateProof

namespace DescribeProof

open StateProof

/-- Read the state before measure closure at any prefix of a transfer.
The two origins are the activation's own point and a call within its row.
The valuation is any one the prefix admits and that covers this state. -/
theorem origin_measure_inputs {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {id : ActId} {row : List RowEntry} {known : List (String × FormalReads)} {p : SPt}
    {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {v : SValuation}
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src) (cases_ : OriginCases R src m prior s id p.fn row known (UsedIn R src p.fn))
    (origin : Origin R src m prior s id p st a inputs)
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src))
    (taken : ActsTaken (R.setting src) st pre a b inputs out) (given : out v)
    (cover : CoversUnder (R.setting src) (st.applyAll pre) b v) :
    let σ := R.setting src
    let raw := st.applyAll pre
    let alive := fun r => UsedIn R src p.fn r ∧ formalValid raw b r = true
    MeasureBases row alive raw v ∧
      ∀ name, Extend.PlainlyRead raw name → ∀ node ∈ raw.nodes, node.name = name.1 →
      ∀ r ver ty path, (∀ d, raw.formal? r = some d → Tracked row alive r d) →
      raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path name.1 → ∀ x, contentIn (evalAll σ v raw) node.name = some (.owned x) →
        σ.typed x node.ty = true := by
  obtain ⟨⟨u, first, _⟩, _⟩ := FormsProof.acts_back taken ⟨v, given, cover⟩
  have lasts := cases_.lasts listed b
  obtain ⟨well, _⟩ := cases_.start know accepts origin ⟨u, first⟩
    (lasts.back (cases_.backs _ _ _ _ origin rfl pre post listed b out taken ⟨v, given⟩))
  have formed := transfers_formed R src accepts know.reads _ _ _ listed
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have wf := FormsProof.acts_wellFormed know.laws well formed.1
  have values := cases_.values know accepts origin listed taken lasts v given cover
  have bases := raw_bases know.laws cover values
  refine ⟨bases, ?_⟩
  intro name _ node member eq r ver ty path tracked root type plain read x content
  rw [← eq] at read
  exact raw_measure_read know.laws wf (bases r tracked) root type plain member read content

/-- Follow the argument and continuation acts of this return. The entry
and the return belong to the same activation in the given prefix. The
only supplied coverage is at the point before the argument acts. -/
theorem traced_return_inputs {R : Reader} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {id : ActId} {p q : SPt} {st : State (R.setting src)}
    {a a1 a2 b : ArrivalAt (R.setting src)} {inputs args out : SValuation → Prop}
    {pre post : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    {v : SValuation} {row : List RowEntry} {alive : String → Prop}
    (laws : StateLaws (R.setting src)) (ex : Execution (R.started src start received) env (m :: prior))
    (none_ : NoneTaken m) (trace : R.Traced src s id (m :: prior) p a inputs)
    (ended : R.CallEnded src s id (m :: prior) p q a a1 args a2)
    (into : SymCode.into (R.symbolic src) q = .continuation p pre info post)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st pre a a1 inputs args)
    (actual : ∀ u, args u → CoversUnder (R.setting src) (st.applyAll pre) a1 u →
      CallReturned (R.setting src) (st.applyAll pre) info u a1 a2 params result ∧
      ReturnArgs (R.setting src) (st.applyAll pre) info u params ∧ ReturnCuts row alive (st.applyAll pre) info u a1 a2)
    (res : ResultEntry (R.setting src) info result)
    (posts : PostconditionsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (invs : InvariantsAtReturn (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (rest : ActsTaken (R.setting src) (callContinuation (R.setting src) (st.applyAll pre) info) post a2 b
      (FromCall (st.applyAll pre) info a1 a2 result.held args) out)
    (wf : st.WellFormed = true) (preOk : st.actsFormed pre = true)
    (formed : info.formedIn (st.applyAll pre) = true)
    (postOk : (callContinuation (R.setting src) (st.applyAll pre) info).actsFormed post = true)
    (input : inputs v) (cover : CoversUnder (R.setting src) st a v)
    (before : ValuesUnder row alive st a inputs) (preSupport : ActsSupport row id st pre a inputs)
    (postSupport : ActsSupport row id (callContinuation (R.setting src) (st.applyAll pre) info) post a2
      (FromCall (st.applyAll pre) info a1 a2 result.held args)) :
    let σ := R.setting src
    let raw := (callContinuation σ (st.applyAll pre) info).applyAll post
    R.Traced src s id (m :: prior) q b out ∧
    (∃ n earlier f, (n :: earlier) <:+ (m :: prior) ∧
      Execution (R.started src start received) env (n :: earlier) ∧ NoneTaken n ∧
      Ready n s f ∧ f.readAct = id ∧ R.lastPoint src earlier s f = none) ∧
    ∃ w, out w ∧ CoversUnder σ raw b w ∧
      ∀ name, Extend.PlainlyRead raw name → ∀ node ∈ raw.nodes, node.name = name.1 →
      ∀ r ver ty path, (∀ d, raw.formal? r = some d → Tracked row alive r d) →
      raw.rootVer r = some ver → raw.tyOf ver = some ty → raw.projectionOf r = none →
      Bounds.ReadsAt raw ver path name.1 → ∀ x, contentIn (evalAll σ w raw) node.name = some (.owned x) →
        σ.typed x node.ty = true := by
  obtain ⟨n, earlier, f, _, _, sub, ran, clean, ready, _, last, act, _⟩ := traced_entry_inputs laws ex none_ trace
  refine ⟨.returned _ _ _ _ _ _ _ _ _ _ trace
    (.mk q p pre post info st a a1 a2 b inputs args out params result a2.history into state taken
      (fun u hu hc => ⟨(actual u hu hc).1, (actual u hu hc).2.1⟩) res posts invs rest (fun _ _ => rfl)) ended,
    ⟨n, earlier, f, sub, ran, clean, ready, act, last⟩, ?_⟩
  obtain ⟨arg, given, _, ⟨well, argCover⟩, _⟩ := acts_inputs laws taken wf preOk input cover
  have initial := preSupport.apply laws wf preOk taken before
  obtain ⟨returned, arguments, cuts⟩ := actual arg given argCover
  obtain ⟨u, from_, raw, _⟩ := call_selection_at laws well formed given argCover returned arguments
    res posts invs (initial arg given argCover) cuts
  have mid := call_from_inputs laws well formed initial actual
  have valid := (Extend.callContinuation_quiet laws (Extend.wellFormed_iff.mp well) formed).2.wellFormed
  obtain ⟨w, done, _, _, after, read⟩ := acts_plain_read laws rest valid postOk from_ raw mid postSupport
  exact ⟨w, done, after, read⟩

end DescribeProof
end Kernel
