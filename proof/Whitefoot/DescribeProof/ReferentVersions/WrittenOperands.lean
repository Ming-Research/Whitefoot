module

public import Whitefoot.DescribeProof.ReferentVersions.ReadOperands
public import Whitefoot.DescribeProof.Forms.Taken

/-! # Reference bindings after one act

The only new version with known targets is a whole copy. The edge
check gives its source among the temporaries made on this edge.
A conditional update through a reference has no known targets. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing StateProof.Writes
  DescribeProof.HeldReferences

variable {σ : StateSetting} {S T : State σ} {u w : SValuation} {a b : ArrivalAt σ}
  {act : Act σ} {made : List String}

/-- Classify the version, without assuming that its content is present. -/
def BindingChange (S T : State σ) (act : Act σ) (r x : String) : Prop :=
  (r, x) ∈ S.roots ∨
  (∃ n, T.node? x = some n ∧ SaysNothing n.kind) ∨
  ∃ y ty, act.binds? = some y ∧ S.tyOf (S.canon y) = some ty ∧
    T.node? x = some ⟨x, .ver (.value (S.canon y)), ty⟩

theorem binding_change (laws : StateLaws σ) (wf : WF S)
    (formed : act.formedIn S = true) (edge : S.edgeAct act = true)
    {r x : String} (mem : (r, x) ∈ (S.perform act).roots) :
    BindingChange S (S.perform act) act r x := by
  have wt := (perform_addsWF laws wf act formed).2
  by_cases quiet : act.quiet = true
  · rw [(perform_quiet laws wf act formed quiet).1.roots] at mem
    exact .inl mem
  cases act with
  | constant name k =>
    have formed' : (S.fresh name && S.constantFormed k) = true := formed
    obtain ⟨_, _, found, _, _, root, node⟩ := ValueActs.constantFormed_spec (Bool.and_eq_true_iff.1 formed').2
    have made := ValueActs.constRoot_spec laws wf.wellFormed found root node
    have grown : JoinStages.Grows (S.constRoot k) (S.perform (.constant name k)) :=
      DescribeProof.RootTypes.constant_grows S name k
    rw [grown.roots] at mem
    rcases made.roots _ mem with old | new
    · exact .inl old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj new
      exact .inr (.inl ⟨_, node?_of_mem wt.nodup (grown.nodes.subset made.node), trivial⟩)
  | leave => exact .inl (List.mem_filter.mp mem).1
  | through ref place wk ver =>
    obtain ⟨_, _, past⟩ := past_through (place := place) (wk := wk) wf (through_formed wf formed)
    rcases past.mem (r, x) mem with old | ⟨_, _, _, _, _, _, _, node, _⟩
    · exact .inl old.1
    exact .inr (.inl ⟨_, node, trivial⟩)
  | write root place wk ver =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨fresh, capture⟩, _⟩, types⟩, _⟩, _⟩ := formed
    obtain ⟨old, hr⟩ : ∃ old, S.rootVer root = some old := by
      cases hr : S.rootVer root with
      | some old => exact ⟨old, rfl⟩
      | none => simp [State.capturePath, State.versionType, hr] at capture
    obtain ⟨ty, ht⟩ := version_typed wf hr
    obtain ⟨k, shape, kind⟩ := write_kind (ver := ver) hr ht (place.canonical S.canon) (S.canonWrite wk)
    have shape : S.perform (.write root place wk ver) = (S.addNode ver (.ver k) ty).setRoot root ver := shape
    rw [shape] at mem ⊢
    have cases_ := Iterations.setRoot_mem mem
    rw [addNode_roots] at cases_
    rcases cases_ with eq | other
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have node := addNode_node?_self S _ (.ver k) ty (fresh_name fresh).new
      rcases kind with ⟨empty, y, value, rfl⟩ | nothing
      · obtain rfl := StateProof.canonical_nil empty
        cases wk with
        | value z =>
          obtain rfl : S.canon z = y := WriteKind.value.inj value
          exact .inr (.inr ⟨z, ty, rfl, write_value_type laws wf.wellFormed (x := z) hr ht types, node⟩)
        | _ => cases value
      · exact .inr (.inl ⟨_, node, nothing⟩)
    · exact .inl other.1
  | declare id root y ver =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨fresh, _⟩, reads⟩ := formed
    have val : S.isVal (S.canon y) = true := reads
    obtain ⟨ty, ht⟩ := tyOf_of_has (has_of_isVal val)
    have shape : S.perform (.declare id root y ver) =
        { (S.addNode ver (.ver (.value (S.canon y))) ty).setRoot root ver with names := (id, root) :: S.names } := by
      show S.declare id root y ver = _
      simp only [State.declare, ht]
    rw [shape] at mem ⊢
    change (r, x) ∈ ((S.addNode ver (.ver (.value (S.canon y))) ty).setRoot root ver).roots at mem
    have cases_ := Iterations.setRoot_mem mem
    rw [addNode_roots] at cases_
    rcases cases_ with eq | other
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact .inr (.inr ⟨y, ty, rfl, ht, addNode_node?_self S _ _ ty (fresh_name fresh).new⟩)
    · exact .inl other.1
  | atomic root ver ty site =>
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have fresh := fresh_name formed.1.1.1.1
    have grown : JoinStages.Grows
        { (S.addNode ver (.ver .base) ty).setRoot root ver with
          known := ((S.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
        (S.perform (.atomic root ver ty site)) := by
      show JoinStages.Grows _ (S.atomicEntry root ver ty site)
      unfold State.atomicEntry
      dsimp only
      refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
      obtain ⟨c, i⟩ := a
      dsimp only
      split
      · exact JoinStages.addRead_grows _ _ _ _ _ _
      · exact JoinStages.Grows.refl _
    rw [grown.roots] at mem
    change (r, x) ∈ ((S.addNode ver (.ver .base) ty).setRoot root ver).roots at mem
    have cases_ := Iterations.setRoot_mem mem
    rw [addNode_roots] at cases_
    rcases cases_ with eq | other
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      have node := grown.nodes.subset (List.mem_of_find?_eq_some
        (addNode_node?_self S _ (.ver .base) ty fresh.new))
      exact .inr (.inl ⟨_, node?_of_mem wt.nodup node, trivial⟩)
    · exact .inl other.1
  | _ => exact absurd rfl quiet

theorem PlainBindings.after (plain : PlainBindings S) (wf : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes)
    (change : ∀ r x, (r, x) ∈ T.roots → BindingChange S T act r x) :
    PlainBindings T := by
  intro r x n old y mem node kind
  rcases change r x mem with before | ⟨m, found, nothing⟩ | ⟨_, _, _, _, found⟩
  · rw [← JoinCovered.within_node? wt.wellFormed sub
      (has_of_isVer (wf_rootVer wf.wellFormed _ before))] at node
    exact plain r x n old y before node kind
  · obtain rfl := Option.some.inj (found.symm.trans node)
    rw [kind] at nothing
    exact nothing ⟨rfl, y, rfl⟩
  · obtain rfl := Option.some.inj (node.symm.trans found)
    cases kind

theorem BindingOperands.after (was : BindingOperands S u) (wf : WF S) (wt : WF T)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (known : T.known = S.known)
    (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : ∀ r d, S.formal? r = some d → w.place r = u.place r)
    (temps : ∀ x ∈ made, OperandName S u x) (kept : ActKept S made act)
    (change : ∀ r x, (r, x) ∈ T.roots → BindingChange S T act r x) :
    BindingOperands T w := by
  intro r x t ty mem typed refers places
  rcases change r x mem with before | ⟨n, node, nothing⟩ | ⟨y, tp, binds, ht, node⟩
  · have old : OperandName S u x :=
      ⟨has_of_isVer (wf_rootVer wf.wellFormed _ before), fun t ty => was r x t ty before⟩
    exact (old.move wf wt sub known keeps took place).2 t ty typed refers places
  · obtain ⟨among, named⟩ := node?_mem node
    exact absurd places (by rw [← named, unknown_of_kind wt.wellFormed among nothing]; decide)
  · have eq : tp = t := Option.some.inj ((Extend.tyOf_of_node? node).symm.trans typed)
    subst t
    have temp := temps _ (kept.binds y binds (by rw [ht, Option.bind_some, refers]; rfl))
    have among := (node?_mem node).1
    rw [(passes_on wt.wellFormed among (.inr (.inl rfl))).2] at places
    have type : T.tyOf (S.canon y) = some tp := by
      rw [tyOf_cases wf.wellFormed wt.wellFormed sub (.inl temp.1), ht]
    have old := (temp.move wf wt sub known keeps took place).2 tp ty type refers places
    exact old.copy wt among (.inr (.inl rfl)) (node_content wt.wellFormed w among)

end Kernel.ReferentVersions
