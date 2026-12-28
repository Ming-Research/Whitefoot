import Whitefoot.DescribeProof.MeasureReturns
import Whitefoot.DescribeProof.VersionsKept
import Whitefoot.StateProof.CarriedMeasures

/-! # Coverage and measure typing with the same input witness

The raw state remains available at a header. Closing the state never
changes the witness used for the next transfer. -/

namespace Kernel.StateProof
open Extend ReferentVersions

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

/-- An edge to `t` keeps every node of `s` and the value it has. -/
structure EdgeKeeps (s t : State σ) (v w : SValuation) : Prop where
  nodes : ∀ n ∈ s.nodes, n ∈ t.nodes
  keeps : KeepsInputs s v w

namespace EdgeKeeps

theorem trans {m : State σ} {u : SValuation} (one : EdgeKeeps s m v u) (two : EdgeKeeps m t u w) (wf : WF s)
    (mid : WF m) : EdgeKeeps s t v w :=
  ⟨fun n hn => two.nodes n (one.nodes n hn),
    Identities.keeps_trans one.keeps (Identities.keeps_down wf.wellFormed mid.wellFormed one.nodes two.keeps)⟩

theorem close (edge : EdgeKeeps s t v w) (laws : StateLaws σ) (wf : WF t) : EdgeKeeps s t.readMeasures v w :=
  ⟨fun n hn => (readMeasures_more laws wf).quiet.adds.nodes n (edge.nodes n hn), edge.keeps⟩

theorem ofActs (laws : StateLaws σ) (trace : ActInputs σ s acts a b v w) :
    WF s → s.actsFormed acts = true → EdgeKeeps s (s.applyAll acts) v w := by
  induction trace with
  | nil => exact fun _ _ => ⟨fun _ h => h, fun _ _ => rfl⟩
  | @cons s act acts a b c v u w batch fresh one output raw rest ih =>
    intro wf ok
    simp only [State.actsFormed, Bool.and_eq_true] at ok
    obtain ⟨sub, next⟩ := Identities.perform_ok laws wf.wellFormed ok.1
    have first : EdgeKeeps s (s.perform act) v u := by
      refine ⟨sub, fun n hn => ?_⟩
      have eq := output.1 n hn
      rw [evalAll_supply v s batch fresh] at eq
      exact eq
    exact first.trans (ih (wellFormed_iff.mp next) ok.2) wf (wellFormed_iff.mp next)

end EdgeKeeps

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

/-- A conditional transport at the actual two witnesses. No other input
valuation, even one satisfying the same predicate, is used. -/
def ActValues (s : State σ) (acts : List (Act σ)) (a b : ArrivalAt σ)
    (prior : SValuation → Prop) (v w : SValuation) : Prop :=
  ∀ {row id}, AtFormals s v (ValueAt σ row a.store) → ActsSupport row id s acts a prior →
    AtFormals (s.applyAll acts) w (ValueAt σ row b.store)

theorem afterActs (h : Measured s a prior v) (laws : StateLaws σ) (cells : SourceCells σ)
    (taken : ActsTaken σ s acts a b prior out) (ok : s.actsFormed acts = true)
    (shape : ∀ act ∈ acts, EdgeShape act) :
    ∃ w, Measured (s.applyAll acts) b out w ∧ ActInputs σ s acts a b v w ∧
      ActValues s acts a b prior v w := by
  induction taken generalizing v with
  | nil => exact ⟨v,h,.nil _ _ _,fun start _ => start⟩
  | cons t act rest a b c prior out here tail ih =>
    simp only [State.actsFormed,Bool.and_eq_true] at ok
    obtain ⟨batch,fresh,one⟩ := here v h.input h.covered
    have cov := coversUnder_supply batch fresh h.covered
    obtain ⟨u,raw,output⟩ := FormsProof.act_covered laws h.wf.wellFormed ok.1 cov one
    obtain ⟨sub,wf⟩ := Identities.perform_ok laws h.wf.wellFormed ok.1
    have first : ActInputs σ t [act] a b v u := .cons fresh one output raw (.nil _ _ _)
    have formed : t.actsFormed [act] = true := by simp [State.actsFormed,ok.1]
    have typed := first.measures laws h.wf.wellFormed formed h.covered h.typed
      (fun x mem => edge_demands laws cells (shape x (List.mem_cons.mpr (.inl (List.mem_singleton.mp mem)))))
    have keeps : KeepsInputs t v u := by
      intro n hn
      have eq := output.1 n hn
      rw [evalAll_supply v t batch fresh] at eq
      exact eq
    have origin : FromAct t act a b prior u := ⟨v,batch,h.input,h.covered,fresh,one,output⟩
    have constants := act_keepsConstants one
    have mid := h.advance (wellFormed_iff.mp wf) sub (acts_carried laws h.wf formed) keeps
      constants.1 constants.2 origin raw typed
    obtain ⟨w,result,trace,values⟩ := ih mid ok.2 (fun x mem => shape x (List.mem_cons_of_mem _ mem))
    refine ⟨w,result,.cons fresh one output raw trace,?_⟩
    rintro row id start ⟨sep,α,body,saved,rfl,apart,edits⟩
    have supplied : AtFormals t (v.supply batch) (ValueAt σ body.row a.store) := by
      unfold AtFormals
      rw [evalAll_supply v t batch fresh]
      exact start
    refine values (id := id) ?_ ⟨DescribeProof.FormalsApart.act_apart laws h.wf.wellFormed ok.1 one sep,
      α,body,saved,rfl,apart,?_⟩
    · cases quiet : act.quiet with
      | true =>
        have eq := quiet_arrival quiet one
        have q := (perform_quiet laws h.wf act ok.1 quiet).1
        rw [eq]
        exact supplied.kept h.wf.wellFormed wf q.adds.nodes q.roots q.known output.1
      | false =>
        exact values_change laws h.wf.wellFormed sep apart ok.1 quiet cov supplied one output raw fun edit =>
          edits [] act rest rfl edit a b prior (.nil t a prior) v batch h.input fresh cov supplied u one output raw
    · intro pre next post eq edit d e inputs earlier
      exact edits (act :: pre) next post (congrArg (List.cons act) eq) edit d e inputs
        (.cons t act pre a b d prior inputs here earlier)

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
      FormsProof.JoinedContents s (join σ j fork inputs).readMeasures v u ∧
      EdgeKeeps s (join σ j fork inputs) v u := by
  obtain ⟨keep,cov,holds,versions,typed,ct,_,_,take⟩ := join_input laws formed wfs input fresh facts forms
    h.covered h.holds (constantsInStore_stores h.stores rfl rfl) cells theory h.typed h.carried
  exact ⟨⟨wellFormed_iff.mp (joinExtends σ laws j fork inputs formed wfs).1,
    ⟨v,h.input,h.covered,rfl⟩,h.stores,cov,typed,holds,ct⟩,keep,versions,
    FormsProof.contents_of_take take rooted keep,
    fun n hn => (join_parts_wf laws (wellFormed_iff.mp take.jwf)).1.adds.nodes n (take.sub n hn), keep⟩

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

theorem ReturnSupply.values {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {row : List RowEntry}
    (supply : ReturnSupply s info a b params result v w)
    (h : Measured s a prior v) (laws : StateLaws σ) (formed : info.formedIn s = true)
    (done : CallReturned σ s info v a b params result) (args : ReturnArgs σ s info v params)
    (start : AtFormals s v (ValueAt σ row a.store)) (cuts : ReturnCuts row s info v a b) :
    AtFormals (callContinuation σ s info) w (ValueAt σ row b.store) := by
  obtain ⟨u,_,_,_,keep,_,eq,folded,_⟩ := supply
  have values := call_valued_bases laws h.wf.wellFormed formed h.covered args done start cuts eq folded
  have inv := callValued_inv laws h.wf (callFormed_of formed)
  obtain ⟨q,wf⟩ := callContinuation_quiet laws h.wf formed
  exact values.kept inv.wf.wellFormed wf.wellFormed q.adds.nodes q.roots q.known keep

theorem others (h : Measured s a prior v) (laws : StateLaws σ)
    (start : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ s v a b) : Measured s b prior v := by
  obtain ⟨done,cov,typed,holds⟩ := untouched_measures laws h.wf.wellFormed h.input h.covered h.typed
    h.holds start place took away
  exact ⟨h.wf,done,storesFold_kept h.stores start away.2,cov,typed,holds,h.carried⟩

end Measured
end Kernel.StateProof
