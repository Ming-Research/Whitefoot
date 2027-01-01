module

public import Whitefoot.StateProof.CheckedPreparation
public import Whitefoot.StateProof.Extend.Acts

/-!
# Formation of the private operands of a returned measure

Each selected read uses its own version. A nonempty projection needs a
private value version of the actual observation. This version is never
installed as a root.
-/

@[expose] public section


namespace Kernel.StateProof.Extend

open Growing ValueActs ContractMeasures

variable {σ : StateSetting}

private theorem selected_node (laws : StateLaws σ) {st : State σ} (wf : WF st)
    {versions : String → Option String} {ref label name : String} {suffix : SPath}
    {ty : σ.Ty} {sv : SVal} (fresh : VersionName st name)
    (source : st.measureSource versions ref suffix label = some (ty, sv)) :
    NodeOk st ⟨name, .val sv, ty⟩ := by
  unfold State.measureSource at source
  obtain ⟨_, typed, rest⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, root, _⟩ := Option.bind_eq_some_iff.1 typed
  obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.1 root
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨⟨sel, targets⟩, chosen, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨reads, mapped, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.1 rest
  cases Option.some.inj result
  apply refReadValue_node laws fresh
  intro r hr
  obtain ⟨⟨origin, target⟩, member, made⟩ := mapM_mem targets mapped r hr
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 made
  exact refReadVersion_ok laws wf (readTargets_ok wf chosen _ member) (has_of_tyOf found) read

private theorem private_node (laws : StateLaws σ) {st : State σ} (wf : WF st)
    (hint : String) (kind : NodeKind) (ty : σ.Ty) (plain : Plain hint.toList)
    (ok : VersionName st (st.unused hint) → NodeOk st ⟨st.unused hint, kind, ty⟩) :
    AddsWF st (st.privateNode hint kind ty).1 ∧
      (⟨(st.privateNode hint kind ty).2, kind, ty⟩ : SNode σ) ∈ (st.privateNode hint kind ty).1.nodes := by
  unfold State.privateNode
  split
  · next n found =>
    have same := List.find?_some found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at same
    refine ⟨⟨Adds.refl _, wf⟩, ?_⟩
    rw [laws.same_ty _ _ same.2, ← same.1]
    exact List.mem_of_find?_eq_some found
  · have fresh := versionName_unused laws st [] plain
    exact ⟨addNode_wf wf (fun _ => ok fresh), addNode_mem fresh.new (Grow.refl _)⟩

private theorem observed_part (laws : StateLaws σ) {st : State σ} (wf : WF st)
    {actual : String} {base ty : σ.Ty} {path : SPath}
    (value : st.isVal actual = true) (typed : st.tyOf actual = some base)
    (part : pathTy σ base path = some ty) (indices : ∀ i ∈ path.subscripts, st.has i = true) :
    let snap := st.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    let out := snap.1.privateOperand ("part of " ++ actual) (.read snap.2 path) ty
    AddsWF st out.1 ∧ out.1.has out.2 = true := by
  let snap := st.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
  obtain ⟨more, node⟩ := private_node laws wf ("snapshot of " ++ actual) (.ver (.value actual)) base
    (plain_pre (pre := "snapshot of ") ⟨by decide, by decide⟩ actual) (by
      intro fresh
      refine fresh.node ?_ ?_
      · intro y hy
        have eq : y = actual := List.mem_singleton.1 hy
        exact eq.symm ▸ has_of_isVal value
      · change (st.isVal actual && (st.tyOf actual).any (σ.sameTy base)) = true
        rw [value, typed, Bool.true_and]
        exact laws.same_ty_refl base)
  have ver : snap.1.isVer snap.2 = true :=
    isVer_iff.2 ⟨_, _, node?_of_mem more.2.nodup node, rfl⟩
  have kind : snap.1.tyOf snap.2 = some base := tyOf_of_mem more.2.nodup node
  obtain ⟨last, read⟩ := private_node laws more.2 ("part of " ++ actual) (.val (.read snap.2 path)) ty
    (plain_pre (pre := "part of ") ⟨by decide, by decide⟩ actual) (by
      intro fresh
      refine fresh.node ?_ ?_
      · intro y hy
        change y ∈ snap.2 :: path.subscripts at hy
        rcases List.mem_cons.1 hy with rfl | sub
        · exact has_of_isVer ver
        · exact more.1.kept.has (indices _ sub)
      · change (snap.1.isVer snap.2 && ((snap.1.tyOf snap.2).bind fun t => pathTy σ t path).any
          fun t => σ.sameTy t ty) = true
        rw [ver, kind, Option.bind_some, part, Bool.true_and]
        exact laws.same_ty_refl ty)
  exact ⟨more.trans last, has_of_mem read⟩

theorem checkedBase_wf (laws : StateLaws σ) {st t : State σ} (wf : WF st)
    {versions : String → Option String} {ref actual label k : String} {suffix : SPath}
    (value : st.isVal actual = true) (indices : suffix.subscripts.all st.isVal = true)
    (made : st.checkedBase versions ref actual suffix label = some (t, k)) : AddsWF st t := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, source, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, typed, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨part, pathType, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, same, result⟩ := Option.bind_eq_some_iff.1 made
  have eq := laws.same_ty _ _ (of_guard_some same)
  subst part
  let path := suffix.canonical st.canon
  let sel := st.privateOperand ("selected for " ++ actual) sv ty
  obtain ⟨more, node⟩ := private_node laws wf ("selected for " ++ actual) (.val sv) ty
    (plain_pre (pre := "selected for ") ⟨by decide, by decide⟩ actual)
    (fun fresh => selected_node laws wf fresh source)
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have observed : AddsWF sel.1 obs.1 ∧ obs.1.has obs.2 = true := by
    unfold obs
    split
    · exact ⟨⟨Adds.refl _, more.2⟩, more.1.kept.has (has_of_isVal value)⟩
    · exact observed_part laws more.2 (more.1.kept.isVal value) (more.1.kept.tyOf _ typed) pathType
        (fun i hi => more.1.kept.has (canonical_has_of_has wf (path := suffix)
          (fun j hj => has_of_isVal (List.all_eq_true.1 indices j hj)) i hi))
  let hint := "checked " ++ label ++ " of " ++ actual
  have plain : Plain hint.toList := by
    unfold hint
    rw [String.append_assoc, String.append_assoc]
    exact plain_pre (pre := "checked ") ⟨by decide, by decide⟩ _
  let kind := NodeKind.val (.checkedMeasure obs.2 sel.2 label)
  have out : obs.1.privateNode hint kind ty = (t, k) := Option.some.inj result
  have last := private_node laws observed.1.2 hint kind ty plain (by
    intro fresh
    refine fresh.node ?_ rfl
    intro y hy
    change y ∈ [obs.2, sel.2] at hy
    rcases List.mem_cons.1 hy with h | h
    · rw [h]; exact observed.2
    · rw [List.mem_singleton.1 h]
      exact observed.1.1.kept.has (has_of_mem node))
  rw [out] at last
  exact more.trans (observed.1.trans last.1)

/-- No layout or selection premise is required for formation. The tests
inside preparation already check the path and every version operand. -/
theorem prepare_wf (laws : StateLaws σ) {st : State σ} (wf : WF st)
    (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    AddsWF st (prepare st m versions uses).1 := by
  unfold prepare
  refine foldl_inv (fun acc : State σ × List Binding => AddsWF st acc.1)
    (g := step m versions) uses ?_ (st, []) ⟨Adds.refl _, wf⟩
  intro acc u _ prior
  unfold step
  cases made : prepareOne acc.1 m versions u with
  | none => exact prior
  | some pair =>
    obtain ⟨s, b⟩ := pair
    obtain ⟨_, _, actual, _, _, _, _, ⟨_, key, _⟩, _, _, _, _, _, indices, _, _, _, checked⟩ :=
      prepareOne_spec made
    have value : acc.1.isVal actual = true := by
      unfold inputKey at key
      split at key
      · next _ _ found => exact isVal_iff.2 ⟨_, _, found, rfl⟩
      · next _ _ _ found => exact isVal_iff.2 ⟨_, _, found, rfl⟩
      · next _ _ _ _ found => exact isVal_iff.2 ⟨_, _, found, rfl⟩
      · contradiction
    exact prior.trans (checkedBase_wf laws prior.2 value indices checked)

/-! ## The nodes preparation adds -/

/-- What a private node of a returned measure is: the selected value, a
snapshot of the observation, a part of that snapshot or the checked measure. -/
inductive PrivateKind (st : State σ) : NodeKind → Prop where
  | selected (selection : RefSelection) (reads : List RefRead) :
    PrivateKind st (.val (State.refReadValue selection reads))
  | snapshot (y : String) (seen : ObservedValue st y) : PrivateKind st (.ver (.value y))
  | part (ver : String) (path : SPath) : PrivateKind st (.val (.read ver path))
  | checked (x y m : String) : PrivateKind st (.val (.checkedMeasure x y m))

private theorem measureSource_value {st : State σ} {versions : String → Option String} {ref label : String}
    {suffix : SPath} {ty : σ.Ty} {sv : SVal} (source : st.measureSource versions ref suffix label = some (ty, sv)) :
    ∃ selection reads, sv = State.refReadValue selection reads := by
  unfold State.measureSource at source
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨⟨sel, targets⟩, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨reads, _, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.1 rest
  cases Option.some.inj result
  exact ⟨sel, reads, rfl⟩

private theorem inputKey_observed {st : State σ} {actual input : String}
    (key : inputKey st actual = some input) : ObservedValue st actual := by
  unfold inputKey at key
  split at key
  · next found =>
    obtain ⟨mem, named⟩ := node?_mem found
    exact ⟨_, mem, named, fun _ h => by cases h⟩
  · next found =>
    obtain ⟨mem, named⟩ := node?_mem found
    exact ⟨_, mem, named, fun _ h => by cases h⟩
  · next found =>
    obtain ⟨mem, named⟩ := node?_mem found
    exact ⟨_, mem, named, fun _ h => by cases h⟩
  · contradiction

theorem privateNode_keeps (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty) :
    ∀ n ∈ st.nodes, n ∈ (st.privateNode hint kind ty).1.nodes := by
  unfold State.privateNode
  split
  · exact fun _ h => h
  · exact addNode_keeps _ _ _ _

section Relation

variable {R : State σ → State σ → Prop} (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
  (node : ∀ (s : State σ) hint kind ty, PrivateKind s kind → R s (s.privateNode hint kind ty).1)

include refl trans node

private theorem checkedBase_rel {st t : State σ} {versions : String → Option String}
    {ref actual label k : String} {suffix : SPath} (seen : ObservedValue st actual)
    (made : st.checkedBase versions ref actual suffix label = some (t, k)) : R st t := by
  unfold State.checkedBase at made
  obtain ⟨⟨ty, sv⟩, source, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨base, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨selection, reads, eq⟩ := measureSource_value source
  let path := suffix.canonical st.canon
  let sel := st.privateNode ("selected for " ++ actual) (.val sv) ty
  have first : R st sel.1 := node st _ (.val sv) ty (by rw [eq]; exact .selected selection reads)
  have still : ObservedValue sel.1 actual := seen.mono (privateNode_keeps st _ _ _)
  let obs := if path.isEmpty then (sel.1, actual) else
    let (u, ver) := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
    u.privateOperand ("part of " ++ actual) (.read ver path) ty
  have middle : R sel.1 obs.1 := by
    unfold obs
    split
    · exact refl _
    · let snap := sel.1.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      exact trans (node sel.1 ("snapshot of " ++ actual) (.ver (.value actual)) base (.snapshot actual still))
        (node snap.1 ("part of " ++ actual) (.val (.read snap.2 path)) ty (.part snap.2 path))
  have out : obs.1.privateNode ("checked " ++ label ++ " of " ++ actual)
      (.val (.checkedMeasure obs.2 sel.2 label)) ty = (t, k) := Option.some.inj result
  have last := node obs.1 ("checked " ++ label ++ " of " ++ actual)
    (.val (.checkedMeasure obs.2 sel.2 label)) ty (.checked obs.2 sel.2 label)
  rw [out] at last
  exact trans first (trans middle last)

/-- Preparation is a sequence of additions of private nodes, so it has every
reflexive and transitive relation that each such addition has. -/
theorem prepare_rel (st : State σ) (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    R st (prepare st m versions uses).1 := by
  unfold prepare
  refine foldl_inv (fun acc : State σ × List Binding => R st acc.1) (g := step m versions) uses ?_ (st, []) (refl st)
  intro acc u _ prior
  unfold step
  cases made : prepareOne acc.1 m versions u with
  | none => exact prior
  | some pair =>
    obtain ⟨s, b⟩ := pair
    obtain ⟨_, _, actual, _, _, _, _, ⟨_, key, _⟩, _, _, _, _, _, _, _, _, _, checked⟩ := prepareOne_spec made
    exact trans prior (checkedBase_rel refl trans node (inputKey_observed key) checked)

end Relation

private theorem privateNode_quiet (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty)
    (own : PrivateKind st kind) : Quiet st (st.privateNode hint kind ty).1 := by
  unfold State.privateNode
  split
  · exact Quiet.refl st
  · cases own with
    | selected => exact addNode_quiet st _ _ ty
    | snapshot _ seen => exact addSnapshot_quiet st _ ty seen
    | part => exact addNode_quiet st _ _ ty
    | checked => exact addNode_quiet st _ _ ty

theorem prepare_quiet (laws : StateLaws σ) {st : State σ} (wf : WF st)
    (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    QuietWF st (prepare st m versions uses).1 :=
  ⟨prepare_rel (R := Quiet) Quiet.refl Quiet.trans privateNode_quiet st m versions uses, (prepare_wf laws wf m versions uses).2⟩

end Kernel.StateProof.Extend
