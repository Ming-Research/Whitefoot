import Whitefoot.DescribeProof.VersionsKept
import Whitefoot.StateProof.CarriedMeasures

/-! # Coverage and measure typing with the same input witness

The raw state remains available at a header. Closing the state never
changes the witness used for the next transfer. -/

namespace Kernel.StateProof
open Extend

variable {σ : StateSetting} {s t : State σ} {a b : ArrivalAt σ} {v w : SValuation}
  {prior out : SValuation → Prop} {acts : List (Act σ)}

structure Measured (s : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (v : SValuation) : Prop where
  wf : WF s
  input : prior v
  stores : StoresFold a
  covered : CoversUnder σ s a v
  typed : MeasuresTyped σ s v
  holds : CarriedHold σ s v a.entry a.store a.history
  carried : CarriedTyped s v

namespace Measured

theorem entry (laws : StateLaws σ) {sig : EntrySig σ} (arr : EntryArrival σ sig a) :
    let st := entryRoots σ sig
    let pair := st.valuesFor (entryNames σ sig) st.rootVer (some (entryUses σ sig))
    let initial := entryValuation σ sig a
    let u := initial.supply (pair.2.batch σ (pointFrame σ st initial a))
    Measured (stateAtEntry σ sig) a (fun _ => True) u := by
  obtain ⟨cov,typed⟩ := entry_measures laws arr
  refine ⟨wellFormed_iff.mp (entryWellFormed σ laws sig arr.1), trivial,
    constantsInStore_stores arr.2.2.2.2.1 rfl rfl, cov, typed,
    ?_, ?_⟩
  all_goals
    intro c hc
    rw [entry_carried laws arr.1] at hc
    cases hc

theorem advance (h : Measured s a prior v) (wf : WF t) (sub : ∀ n ∈ s.nodes, n ∈ t.nodes)
    (same : t.carried = s.carried) (keep : KeepsInputs s v w) (start : b.entry = a.entry)
    (consts : ConstantsKept σ.toRelSetting a.store b.store) (done : out w)
    (cov : CoversUnder σ t b w) (typed : MeasuresTyped σ t w) : Measured t b out w :=
  ⟨wf, done, storesFold_kept h.stores start consts, cov, typed,
    carriedHold_of_agreement h.wf.wellFormed wf.wellFormed sub (by rw [same]; exact fun _ m => m)
      keep (by rw [start]; exact fun _ _ _ _ => rfl) consts h.holds,
    h.carried.inherited h.wf wf sub keep same⟩

theorem close (h : Measured s a prior v) (laws : StateLaws σ) (sources : MeasureSources σ) :
    Measured s.readMeasures a prior v := by
  have more := readMeasures_more laws h.wf
  exact h.advance more.wf more.quiet.adds.nodes more.quiet.carried (fun _ _ => rfl) rfl
    (fun _ _ _ _ => rfl) h.input (measuresCoverOfRaw laws sources h.wf.wellFormed h.covered h.typed)
    (measuresTypedForward laws sources h.wf.wellFormed h.typed)

theorem afterActs (h : Measured s a prior v) (laws : StateLaws σ) (cells : SourceCells σ)
    (taken : ActsTaken σ s acts a b prior out) (ok : s.actsFormed acts = true)
    (shape : ∀ act ∈ acts, EdgeShape act) :
    ∃ w, Measured (s.applyAll acts) b out w ∧ KeepsInputs s v w ∧ ActInputs σ s acts a b v w := by
  obtain ⟨u,done,keep,⟨wf,cov⟩,typed,trace⟩ := acts_measures laws taken h.wf.wellFormed ok h.input
    h.covered h.typed (fun act mem => edge_demands laws cells (shape act mem))
  obtain ⟨_,start,consts⟩ := acts_keepConstants taken done
  exact ⟨u,h.advance (wellFormed_iff.mp wf) (Identities.acts_ok laws acts s h.wf.wellFormed ok).1
    (acts_carried laws h.wf ok) keep start consts done cov typed,keep,trace⟩

theorem joined (h : Measured s a prior v) (laws : StateLaws σ) (cells : SourceCells σ)
    (theory : σ.theorySup = ObligationProblem.sup σ.toRelSetting)
    {j : String} {i : Nat} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wfs : ∀ st ∈ inputs, st.WellFormed = true)
    (input : inputs[i]? = some s) (fresh : s.namesJoin j = false)
    (facts : fork.facts ⊆ s.facts) (forms : fork.carried ⊆ s.carried)
    (rooted : ∀ t ∈ inputs, t.knownRooted = true) :
    let u := v.atJoin s a j i
    Measured (join σ j fork inputs) (joinArrival a j i)
      (fun z => ∃ y, prior y ∧ CoversUnder σ s a y ∧ z = y.atJoin s a j i) u ∧
      KeepsInputs s v u ∧ (VersionsTyped s v → VersionsTyped (join σ j fork inputs) u) ∧
      FormsProof.JoinedContents s (join σ j fork inputs).readMeasures v u := by
  obtain ⟨keep,cov,holds,versions,typed,ct,_,_,take⟩ := join_input laws formed wfs input fresh facts forms
    h.covered h.holds (constantsInStore_stores h.stores rfl rfl) cells theory h.typed h.carried
  exact ⟨⟨wellFormed_iff.mp (joinExtends σ laws j fork inputs formed wfs).1,
    ⟨v,h.input,h.covered,rfl⟩,h.stores,cov,typed,holds,ct⟩,keep,versions,
    FormsProof.contents_of_take take rooted keep⟩

theorem invariant (h : Measured s a prior v) (laws : StateLaws σ)
    {derive : State σ → Obligation → Bool} {inv : LocalInvariant} (site : String)
    (sound : DerivesSound σ derive) (apart : s.bindingsApart (Stated.rel inv.rel).names = true)
    (available : ReadsAvailable σ s a [.rel inv.rel] prior)
    (held : ReadsHeld σ s a (s.readsFor [.rel inv.rel])) (bases : PointValues.SingleBases s v) :
    ∃ w, Measured (s.localInvariant derive inv site) a (FromInput s a prior) w ∧ KeepsInputs s v w := by
  obtain ⟨u,done,keep,cov,typed⟩ := invariant_measures (site := site) laws sound h.wf.wellFormed
    apart available held h.stores h.input h.covered h.typed bases
  obtain ⟨ext,wf⟩ := localInvariantExtends σ derive laws s inv site h.wf.wellFormed
  exact ⟨u,h.advance (wellFormed_iff.mp wf) ext.1.1 (invariant_carried laws h.wf derive inv site)
    keep rfl (fun _ _ _ _ => rfl) done cov typed,keep⟩

def ReturnSupply (s : State σ) (info : CallInfo σ) (a b : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting) (v w : SValuation) : Prop :=
  ∃ before, KeepsInputs s v before ∧ CallInputs s info b before ∧
        CoversUnder σ (callValued σ s info) b before ∧ KeepsInputs (callValued σ s info) before w ∧
        w = before.supply ((info.result, some result.held) :: (callReadMap σ s info).2.batch σ
          (returnFrame σ params result a.store b.store b.history)) ∧
        before = v.supply (CallWrites.newInputs s (callWritten σ s info) (rootContent s b)) ∧
        CallWrites.Reached s before (rootContent s b) (CallWrites.PathAt s info before a.store)
          (CallWrites.PathAt s info before a.store) (callWritten σ s info) ∧
        CallWrites.Storing s (callWritten σ s info) info a b before (callValued σ s info)

/-- The valuation before result placement still identifies the region
writes and the stored table windows of this return. -/
theorem returned (h : Measured s a prior v) (laws : StateLaws σ) {info : CallInfo σ}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (formed : info.formedIn s = true) (done : CallReturned σ s info v a b params result)
    (args : ReturnArgs σ s info v params) (res : ResultEntry σ info result)
    (posts : PostconditionsAtReturn σ info (returnFrame σ params result a.store b.store b.history))
    (invs : InvariantsAtReturn σ info (returnFrame σ params result a.store b.store b.history)) :
    ∃ w,
      ReturnSupply s info a b params result v w ∧
      Measured (callContinuation σ s info) b (FromCall s info a b result.held prior) w ∧ KeepsInputs s v w := by
  obtain ⟨u,writes,origin,keep,cov,typed⟩ := call_measure_inputs laws h.wf.wellFormed formed h.input
    h.covered done args res posts invs h.typed
  obtain ⟨adds,wf⟩ := callContinuation_wf laws h.wf formed
  exact ⟨u,writes,h.advance wf adds.nodes (call_carried laws h.wf formed) keep done.1.1
    done.1.2.2.2 origin cov typed,keep⟩

theorem others (h : Measured s a prior v) (laws : StateLaws σ)
    (start : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ s v a b) : Measured s b prior v := by
  obtain ⟨done,cov,typed,holds⟩ := untouched_measures laws h.wf.wellFormed h.input h.covered h.typed
    h.holds start place took away
  exact ⟨h.wf,done,storesFold_kept h.stores start away.2,cov,typed,holds,h.carried⟩

end Measured
end Kernel.StateProof
