module

public import Whitefoot.ContractMeasures
public import Whitefoot.StateProof.Selections

/-!
# State changes during preparation of contract measures

The structural argument is independent of execution and the call proofs.
-/

@[expose] public section


namespace Kernel.StateProof

open Growing

variable {σ : StateSetting}

theorem privateNode_spec (laws : StateLaws σ) (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty)
    (fresh : NameFree st (st.unused hint)) :
    let (s, y) := st.privateNode hint kind ty
    Grow st s ∧ s.facts = st.facts ∧ (⟨y, kind, ty⟩ : SNode σ) ∈ s.nodes := by
  change Grow st (st.privateNode hint kind ty).1 ∧ (st.privateNode hint kind ty).1.facts = st.facts ∧
    (⟨(st.privateNode hint kind ty).2, kind, ty⟩ : SNode σ) ∈ (st.privateNode hint kind ty).1.nodes
  unfold State.privateNode
  split
  · next n h =>
    have mem := List.mem_of_find?_eq_some h
    have same := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    refine ⟨Grow.refl st, rfl, ?_⟩
    rw [laws.same_ty _ _ same.2, ← same.1]
    exact mem
  · exact ⟨grow_addNode fresh _ _, addNode_facts _ _ _ _,
      addNode_mem (unused_apart st hint []).2.1 (Grow.refl _)⟩

/-- The operand is either the original observation or a read of a value
version of it. Reusing a node and allocating it give the same evidence. -/
def ActualPart (s : State σ) (actual x : String) (base ty : σ.Ty) (path : SPath) : Prop :=
  (path = [] ∧ x = actual) ∨ ∃ ver,
    (⟨ver, .ver (.value actual), base⟩ : SNode σ) ∈ s.nodes ∧
    (⟨x, .val (.read ver path), ty⟩ : SNode σ) ∈ s.nodes

theorem ActualPart.grow {s t : State σ} {actual x : String} {base ty : σ.Ty} {path : SPath}
    (part : ActualPart s actual x base ty path) (g : Grow s t) : ActualPart t actual x base ty path := by
  rcases part with p | ⟨ver, hv, hx⟩
  · exact .inl p
  · exact .inr ⟨ver, g.mem _ hv, g.mem _ hx⟩

theorem checkedBase_spec (laws : StateLaws σ) {st s : State σ} {versions : String → Option String}
    {ref actual m k : String} {suffix : SPath}
    (made : st.checkedBase versions ref actual suffix m = some (s, k)) :
    Grow st s ∧ s.facts = st.facts ∧ ∃ base ty sv x y,
      st.measureSource versions ref suffix m = some (ty, sv) ∧ st.tyOf actual = some base ∧
      pathTy σ base (suffix.canonical st.canon) = some ty ∧
      ActualPart s actual x base ty (suffix.canonical st.canon) ∧
      Grow (st.privateOperand ("selected for " ++ actual) sv ty).1 s ∧
      (⟨y, .val sv, ty⟩ : SNode σ) ∈ s.nodes ∧
      (⟨k, .val (.checkedMeasure x y m), ty⟩ : SNode σ) ∈ s.nodes := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, source, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, actualTy, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨part, pathTy', made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, same, result⟩ := Option.bind_eq_some_iff.1 made
  have eq := laws.same_ty _ _ (of_guard_some same)
  subst part
  let path := suffix.canonical st.canon
  let sel := st.privateOperand ("selected for " ++ actual) sv ty
  obtain ⟨g, facts, hy⟩ := privateNode_spec laws st _ (.val sv) ty
    (nameFree_prefix st "selected for " actual (by decide))
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have observed : Grow sel.1 obs.1 ∧ obs.1.facts = sel.1.facts ∧ ActualPart obs.1 actual obs.2 base ty path := by
    unfold obs
    split
    · next empty => exact ⟨Grow.refl _, rfl, .inl ⟨List.isEmpty_iff.1 empty, rfl⟩⟩
    · let snap := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      obtain ⟨g, facts, hv⟩ := privateNode_spec laws sel.1 _ (.ver (.value actual)) base
        (nameFree_prefix sel.1 "snapshot of " actual (by decide))
      obtain ⟨h, more, hx⟩ := privateNode_spec laws snap.1 _ (.val (.read snap.2 path)) ty
        (nameFree_prefix snap.1 "part of " actual (by decide))
      exact ⟨g.trans h, more.trans facts, .inr ⟨snap.2, h.mem _ hv, hx⟩⟩
  let out := obs.1.privateOperand ("checked " ++ m ++ " of " ++ actual) (.checkedMeasure obs.2 sel.2 m) ty
  have fresh : NameFree obs.1 (obs.1.unused ("checked " ++ m ++ " of " ++ actual)) := by
    rw [String.append_assoc, String.append_assoc]
    exact nameFree_prefix _ "checked " _ (by decide)
  obtain ⟨h, more, hk⟩ := privateNode_spec laws obs.1 _ (.val (.checkedMeasure obs.2 sel.2 m)) ty fresh
  have output : out = (s, k) := Option.some.inj result
  rw [← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).1,
    ← (Prod.mk.inj (show (out.1, out.2) = (s, k) from output)).2]
  exact ⟨g.trans (observed.1.trans h), more.trans (observed.2.1.trans facts),
    base, ty, sv, obs.2, sel.2, source, actualTy, pathTy', observed.2.2.grow h,
    observed.1.trans h, (observed.1.trans h).mem _ hy, hk⟩

end Kernel.StateProof

namespace Kernel.ContractMeasures

open StateProof StateProof.Growing

variable {σ : StateSetting} {m : ReadMap} {entry : String → Option String}

/-- Recover the precise input, time and normalized path of a successful
occurrence. In particular, the version map belongs to this step, even if
later occurrences extend the state again. -/
theorem prepareOne_spec {st s : State σ} {u : ReadUse} {b : Binding}
    (made : prepareOne st m entry u = some (s, b)) :
    ∃ moment ref actual path ty,
      u.selection = some moment ∧ m.length u.root = none ∧
      (∃ input, inputKey st actual = some input ∧
        (⟨input, u.root, moment⟩ : ReadInput) ∈ m.inputs) ∧
      m.name u.root = some ref ∧ u.mapped m = some actual ∧
      Term.toValues m [] u.term = .measure b.base b.label ∧
      (u.scope.any fun d => u.term.names.contains d.var) = false ∧
      pathFrom actual b.base = some path ∧ path.subscripts.all st.isVal = true ∧
      mappedIndices m path = true ∧
      ((st.tyOf actual).bind fun base => pathTy σ base (path.canonical st.canon)) = some ty ∧
      defaultHeld σ ty = none ∧
      st.checkedBase (if moment then entry else st.rootVer) ref actual path b.label =
        some (s, b.checked) := by
  unfold prepareOne at made
  obtain ⟨moment, time, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, len, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨ref, name, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨actual, mapped, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨input, key, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, valid, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨⟨n, x, a⟩, mem, same⟩ := List.any_eq_true.1 (of_guard_some valid)
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨⟨hx, ha⟩, hn⟩ := same
  subst x
  subst a
  subst n
  split at made
  · next base label term =>
    obtain ⟨_, free, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨path, found, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, indices, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, positions, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨ty, typed, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, absent, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨⟨t, k⟩, checked, made⟩ := Option.bind_eq_some_iff.1 made
    cases Option.some.inj made
    exact ⟨moment, ref, actual, path, ty, time, Option.isNone_iff_eq_none.1 (of_guard_some len),
      ⟨input, key, mem⟩, name, mapped, term, (Bool.not_eq_true' _).mp (of_guard_some free),
      found, of_guard_some indices, of_guard_some positions, typed, Option.isNone_iff_eq_none.1 (of_guard_some absent), checked⟩
  · contradiction

/-- Preparation can allocate nodes, including a private version for a
projected observation. All state tables outside the node list stay fixed. -/
def withoutNodes (s : State σ) : State σ := { s with nodes := [] }

private theorem private_tables (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty) :
    withoutNodes (st.privateNode hint kind ty).1 = withoutNodes st := by
  unfold State.privateNode
  split
  · rfl
  · change withoutNodes (st.addNode (st.unused hint) kind ty) = withoutNodes st
    unfold State.addNode
    split <;> rfl

private theorem checked_tables {st s : State σ} {ref actual label k : String} {suffix : SPath}
    (made : st.checkedBase entry ref actual suffix label = some (s, k)) :
    withoutNodes s = withoutNodes st := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.1 made
  let path := suffix.canonical st.canon
  let sel := st.privateOperand ("selected for " ++ actual) sv ty
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have eq : obs.1.privateOperand ("checked " ++ label ++ " of " ++ actual)
      (.checkedMeasure obs.2 sel.2 label) ty = (s, k) := Option.some.inj result
  have middle : withoutNodes obs.1 = withoutNodes sel.1 := by
    unfold obs
    split
    · rfl
    · simp only [State.privateOperand, private_tables]
  have output := congrArg (fun pair : State σ × String => withoutNodes pair.1) eq
  exact output.symm.trans ((private_tables obs.1 ("checked " ++ label ++ " of " ++ actual)
    (.val (.checkedMeasure obs.2 sel.2 label)) ty).trans
    (middle.trans (private_tables st ("selected for " ++ actual) (.val sv) ty)))

/-- Every binding in the output comes from one particular use and has
both its input and output state embedded in the final state. -/
def Prepared (st : State σ) (m : ReadMap) (entry : String → Option String)
    (uses : List ReadUse) (out : State σ × List Binding) : Prop :=
  Grow st out.1 ∧ out.1.facts = st.facts ∧
    ∀ b ∈ out.2, ∃ u ∈ uses, ∃ before after : State σ,
      Grow st before ∧ prepareOne before m entry u = some (after, b) ∧ Grow after out.1 ∧
      before.carried = st.carried

theorem prepare_result (laws : StateLaws σ) (st : State σ) (m : ReadMap)
    (entry : String → Option String) (uses : List ReadUse) :
    withoutNodes (prepare st m entry uses).1 = withoutNodes st ∧
      Prepared st m entry uses (prepare st m entry uses) := by
  suffices go : ∀ todo : List ReadUse, (∀ u ∈ todo, u ∈ uses) →
      ∀ acc : State σ × List Binding, withoutNodes acc.1 = withoutNodes st → Prepared st m entry uses acc →
        withoutNodes (todo.foldl (step m entry) acc).1 = withoutNodes st ∧
          Prepared st m entry uses (todo.foldl (step m entry) acc) from
    go uses (fun _ h => h) (st, []) rfl ⟨Grow.refl _, rfl, fun _ h => nomatch h⟩
  intro todo
  induction todo with
  | nil => exact fun _ _ tables h => ⟨tables, h⟩
  | cons u us ih =>
    intro subset acc tables prior
    rw [List.foldl_cons]
    unfold step
    cases made : prepareOne acc.1 m entry u with
    | none => exact ih (fun x hx => subset x (List.mem_cons_of_mem _ hx)) acc tables prior
    | some pair =>
      obtain ⟨s, b⟩ := pair
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
      obtain ⟨grow, facts, _⟩ := checkedBase_spec laws checked
      apply ih (fun x hx => subset x (List.mem_cons_of_mem _ hx)) (s, b :: acc.2)
        ((checked_tables checked).trans tables)
      refine ⟨prior.1.trans grow, facts.trans prior.2.1, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | old
      · exact ⟨u, subset _ (List.mem_cons_self ..), acc.1, s, prior.1, made, Grow.refl _,
          by
            have kept := congrArg State.carried tables
            exact kept⟩
      · obtain ⟨v, hv, a, t, ha, source, ht, kept⟩ := prior.2.2 x old
        exact ⟨v, hv, a, t, ha, source, ht.trans grow, kept⟩

theorem prepare_spec (laws : StateLaws σ) (st : State σ) (m : ReadMap)
    (entry : String → Option String) (uses : List ReadUse) :
    Prepared st m entry uses (prepare st m entry uses) :=
  (prepare_result laws st m entry uses).2

/-- In particular a private snapshot cannot replace the version named
by a root. This only requires well-formedness at the two endpoints. -/
theorem Prepared.root_node {st t : State σ} {us : List ReadUse} {bs : List Binding}
    (prepared : Prepared st m entry us (t, bs))
    (before : st.WellFormed = true) (after : t.WellFormed = true)
    {r x : String} (root : (r, x) ∈ t.roots) : t.node? x = st.node? x := by
  have grow := prepared.1
  have roots : t.roots = st.roots := grow.kept.roots
  rw [roots] at root
  exact node?_cases before after grow.mem (.inl (has_of_isVer (wf_rootVer before (r, x) root)))

end Kernel.ContractMeasures
