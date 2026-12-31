module

public import Whitefoot.DescribeProof.MeasureReturns
public import Whitefoot.DescribeProof.ReferentVersions.Steps

/-! # The valuation chosen by the continuation

A continuation can choose inputs other than the batch constructed by
the coverage proof. The call reads only older nodes, the recorded
choices and places, and the returned root for each fresh region.
-/

@[expose] public section


namespace Kernel.StateProof

open ReferentVersions Extend Growing Kernel.StateProof.CallWrites

variable {σ : StateSetting} {st S : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
  {v w : SValuation} {row : List RowEntry} {alive : String → Prop}

def NewKinds (st S : State σ) (P : NodeKind → Prop) : Prop :=
  ∀ n ∈ S.nodes, st.has n.name = false → P n.kind

private theorem add_kind {P : NodeKind → Prop} {name : String} {k : NodeKind} {ty : σ.Ty}
    (prev : NewKinds st S P) (kind : P k) : NewKinds st (S.addNode name k ty) P := by
  cases has : S.has name with
  | true => rw [addNode_of_has _ _ _ _ has]; exact prev
  | false =>
    intro n mem fresh
    rw [addNode_nodes _ _ _ _ has] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact kind
    exact prev n old fresh

def RegionKind (k : NodeKind) : Prop :=
  (∃ old before src reg, k = .ver (.region old before src reg)) ∨
    ∃ c choice yes no, k = .ver (.cond c choice yes no)

private theorem written_kinds (st : State σ) (info : CallInfo σ) :
    NewKinds st (callWritten σ st info) RegionKind := by
  rw [callWritten_eq]
  apply foldl_inv (fun S => NewKinds st S RegionKind)
  · intro S x _ prev
    unfold writeStep State.writeThrough
    refine foldl_inv (fun T => NewKinds st T RegionKind) _ ?_ _ prev
    intro T y _ earlier
    obtain ⟨t, i⟩ := y
    dsimp only
    split
    · split
      · exact add_kind (add_kind earlier (.inl ⟨_, _, _, _, rfl⟩)) (.inr ⟨_, _, _, _, rfl⟩)
      · exact earlier
    · exact earlier
  · intro n mem fresh
    cases (has_of_mem mem).symm.trans fresh

private theorem valued_kinds (st : State σ) (info : CallInfo σ) :
    NewKinds (callWritten σ st info) (callValued σ st info)
      (fun k => ∃ old c i t, k = .ver (.stored old c i t)) := by
  let P := fun k : NodeKind => ∃ old c i t, k = .ver (.stored old c i t)
  have start : NewKinds (callWritten σ st info) (callWritten σ st info) P := by
    intro n mem fresh
    cases (has_of_mem mem).symm.trans fresh
  unfold callValued
  split
  · dsimp only
    refine foldl_inv (fun T => NewKinds (callWritten σ st info) T P) _ ?_ _ start
    intro T x _ prev
    unfold storedStep
    split
    · split
      · exact add_kind prev ⟨_, _, _, _, rfl⟩
      · exact prev
    · exact prev
  · exact start

private theorem old_memo (wf : WF st) (v : SValuation)
    (same : ∀ x, st.has x = true → S.tyOf x = st.tyOf x) :
    foldMemo σ v S.tyOf st.nodes = evalAll σ v st := by
  suffices ∀ ns : List (SNode σ), (∀ n ∈ ns, n ∈ st.nodes) →
      foldMemo σ v S.tyOf ns = foldMemo σ v st.tyOf ns from this _ (fun _ h => h)
  intro ns
  induction ns with
  | nil => exact fun _ => rfl
  | cons n ns ih =>
    intro sub
    rw [foldMemo_cons, foldMemo_cons, ih (fun m hm => sub m (List.mem_cons_of_mem _ hm))]
    rw [evalNode_congr (tyOf' := st.tyOf) (memo' := foldMemo σ v st.tyOf ns) v n
      (fun _ _ => rfl) (fun y hy => same y (wf.reads (sub n List.mem_cons_self) y hy))]

theorem call_keeps (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (place : w.place = v.place) (took : w.took = v.took)
    (keeps : KeepsInputs st v w) (inputs : CallInputs st info b w) :
    KeepsInputs (callValued σ st info)
      (v.supply (newInputs st (callWritten σ st info) (rootContent st b))) w := by
  let u := v.supply (newInputs st (callWritten σ st info) (rootContent st b))
  let T := callValued σ st info
  have well := wellFormed_iff.mp wf
  have cf := callFormed_of formed
  have inv := callValued_inv laws well cf
  have mid := callWritten_inv laws well cf
  have holds : w.holds = u.holds := by unfold SValuation.holds; rw [took]; rfl
  have loc : w.place = u.place := place
  have step : ∀ n ∈ T.nodes, st.has n.name = false → ∀ memo,
      evalNode σ w memo T.tyOf n = evalNode σ u memo T.tyOf n := by
    intro n mem fresh memo
    cases has : (callWritten σ st info).has n.name with
    | true =>
      obtain ⟨m, hm, name⟩ := has_iff.mp has
      have found := node?_of_mem inv.wf.nodup (callValued_nodes st info m hm)
      rw [name, node?_of_mem inv.wf.nodup mem] at found
      have eq := Option.some.inj found
      subst m
      rcases written_kinds st info n hm fresh with ⟨old, before, src, reg, kind⟩ | ⟨c, choice, yes, no, kind⟩
      · have own : w.own n.name = u.own n.name :=
          (inputs n hm fresh old before src reg kind).trans (newInputs_own mid.wf v hm fresh kind).symm
        simp only [evalNode, nodeContent, kind, loc, own]
      · simp only [evalNode, nodeContent, kind, holds]
    | false =>
      obtain ⟨old, c, i, t, kind⟩ := valued_kinds st info n mem has
      have puts : c.puts σ w memo T.tyOf i t = c.puts σ u memo T.tyOf i t :=
        tablePuts_congr c i t (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by rw [holds])
          (fun _ _ => by rw [loc]) (fun _ _ => rfl) (by rw [holds]) (by rw [loc])
      have lacks : c.lacks σ w memo T.tyOf i t = c.lacks σ u memo T.tyOf i t :=
        tableLacks_congr c i t (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by rw [holds])
          (fun _ _ => by rw [loc]) (fun _ _ => rfl) (fun _ _ => rfl) (by rw [holds]) (by rw [loc])
      simp only [evalNode, nodeContent, kind, puts, lacks]
  have same : ∀ x, st.has x = true → T.tyOf x = st.tyOf x :=
    fun _ h => tyOf_cases wf inv.wf.wellFormed inv.rooted.adds.nodes (.inl h)
  obtain ⟨new, eq, names⟩ := (CallReads.callValued_versions wf info cf.formed.nodes).nodes
  have fold : ∀ ns : List (SNode σ), (∀ n ∈ ns, n ∈ new) →
      foldMemo σ w T.tyOf (ns ++ st.nodes) = foldMemo σ u T.tyOf (ns ++ st.nodes) := by
    intro ns
    induction ns with
    | nil =>
      intro _
      rw [List.nil_append, old_memo well w same, old_memo well u same, FollowsProof.evalAll_kept well keeps]
      exact (evalAll_supply v st _ newInputs_fresh).symm
    | cons n ns ih =>
      intro sub
      have hn := sub n List.mem_cons_self
      have mem : n ∈ T.nodes := by rw [show T.nodes = _ from eq]; exact List.mem_append_left _ hn
      have fresh : st.has n.name = false := by
        apply has_false_iff.mpr
        intro m hm e
        exact cf.formed.nodes m hm (e.symm ▸ names n hn)
      rw [List.cons_append, foldMemo_cons, foldMemo_cons,
        ih (fun m hm => sub m (List.mem_cons_of_mem _ hm)), step n mem fresh]
  have memo : evalAll σ w T = evalAll σ u T := by
    rw [evalAll_eq, evalAll_eq, show T.nodes = _ from eq]
    exact fold new (fun _ h => h)
  intro n _
  exact congrArg (fun l => contentIn l n.name) memo.symm

/-- The caller may use any witness of FromCall at the raw continuation.
Only the argument state and this unextended state need coverage. -/
theorem call_from_inputs {prior : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (before : ValuesUnder row alive st a prior)
    (actual : ∀ v, prior v → CoversUnder σ st a v →
      CallReturned σ st info v a b params result ∧ ReturnArgs σ st info v params ∧ ReturnCuts row alive st info v a b) :
    ValuesUnder row alive (callContinuation σ st info) b (FromCall st info a b result.held prior) := by
  rintro w ⟨⟨v, input, cover, keeps⟩, _, inputs⟩ raw
  obtain ⟨returned, args, cuts⟩ := actual v input cover
  obtain ⟨u, _, _, _, supply, folded, _⟩ :=
    callWritesReached σ st info a b v params result laws wf formed cover returned
  have values := call_valued_bases laws wf formed cover args returned (before v input cover) cuts supply folded
  have keep := call_keeps laws wf formed (raw.2.1.trans (returned.1.2.1.trans cover.2.1.symm))
    (raw.1.trans (returned.1.2.2.1.trans cover.1.symm)) keeps inputs
  rw [supply] at values
  have inv := callValued_inv laws (wellFormed_iff.mp wf) (callFormed_of formed)
  obtain ⟨quiet, final⟩ := callContinuation_quiet laws (wellFormed_iff.mp wf) formed
  exact values.kept inv.wf.wellFormed final.wellFormed quiet.adds.nodes quiet.roots quiet.known keep

end Kernel.StateProof
