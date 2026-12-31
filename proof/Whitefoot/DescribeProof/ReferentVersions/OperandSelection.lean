module

public import Whitefoot.DescribeProof.ReferentVersions.ProjectedFields
public import Whitefoot.DescribeProof.HeldReferences.Known

/-! # The alternative selected by an evaluated argument (#2263)

A cleared summary need not select an alternative. When one is selected,
keep the captured offsets relative to the entry type. That type belongs
to a node shared by all iterations, even after a write of the root. -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.Extend StateProof.Growing ClauseReads DescribeProof.HeldReferences

variable {σ : StateSetting} {S A B : State σ} {u v : SValuation} {x y : String}
  {t : RefTarget} {h : Held}

structure OperandTarget (st : State σ) (v : SValuation) (t : RefTarget) (h : Held) : Prop where
  ordinary : ∀ p ks, h = .ref p ks → t.capture.isRun ≠ true
  fields : ∀ d, st.formal? t.root = some d → d.mode = none →
    t.projection = none ∧ ∀ base ty, v.place t.root = some base →
      st.tyOf (entryVerName t.root) = some ty →
      CaptureFields σ ty t.path base (some h) ∧
      (t.capture.isRun = false → ParentFields σ ty t base (evalAll σ v st))

def OperandAt (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ h, contentIn (evalAll σ v st) x = some h →
    let selected := (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st))
    selected = [] ∨ ∃ t, selected = [t] ∧ OperandTarget st v t h

theorem OperandAt.selected (at_ : OperandAt S u x)
    (content : contentIn (evalAll σ u S) x = some h) (mem : t ∈ S.targetsOf S.nodes.length x)
    (chosen : t.selected u (evalAll σ u S) = true) : OperandTarget S u t h := by
  have member := List.mem_filter.mpr ⟨mem, chosen⟩
  rcases at_ h content with none_ | ⟨other, one, target⟩
  · rw [none_] at member
    cases member
  · rw [one] at member
    cases List.mem_singleton.mp member
    exact target

theorem OperandTarget.move (target : OperandTarget A u t h)
    (wf : WF S) (wa : WF A) (wb : WF B)
    (sa : ∀ n ∈ S.nodes, n ∈ A.nodes) (sb : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (ka : A.known = S.known) (kb : B.known = S.known)
    (keeps : KeepsInputs S u v) (ok : TargetOk S t)
    (place : ∀ d, S.formal? t.root = some d → v.place t.root = u.place t.root) :
    OperandTarget B v t h := by
  refine ⟨target.ordinary, ?_⟩
  intro d formal mode
  rw [Iterations.formal?_known wb.wellFormed, kb] at formal
  have before : A.formal? t.root = some d := by
    rw [Iterations.formal?_known wa.wellFormed, ka, formal]
  have here : S.formal? t.root = some d := by
    rw [Iterations.formal?_known wf.wellFormed, formal]
  obtain ⟨plain, fields⟩ := target.fields d before mode
  refine ⟨plain, ?_⟩
  intro base ty atBase type
  have has := has_of_isVer (wf.known _ (mem_of_lookup _ formal)).entry
  rw [tyOf_cases wf.wellFormed wb.wellFormed sb (.inl has)] at type
  have old : A.tyOf (entryVerName t.root) = some ty := by
    rw [tyOf_cases wf.wellFormed wa.wellFormed sa (.inl has)]
    exact type
  obtain ⟨capture, parents⟩ := fields base ty ((place d here).symm.trans atBase) old
  refine ⟨capture, ?_⟩
  intro single ref parent
  have present := ok.operands ref (by
    unfold RefTarget.operands Capture.operands
    rw [parent]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  rw [content_shared wf.wellFormed wa.wellFormed wb.wellFormed sa sb keeps present]
  exact parents single ref parent

theorem OperandAt.move (at_ : OperandAt A u x)
    (wf : WF S) (wa : WF A) (wb : WF B)
    (sa : ∀ n ∈ S.nodes, n ∈ A.nodes) (sb : ∀ n ∈ S.nodes, n ∈ B.nodes)
    (ka : A.known = S.known) (kb : B.known = S.known)
    (keeps : KeepsInputs S u v) (took : v.took = u.took)
    (place : ∀ r d, S.formal? r = some d → v.place r = u.place r)
    (has : S.has x = true) : OperandAt B v x := by
  intro h content
  rw [content_shared wf.wellFormed wa.wellFormed wb.wellFormed sa sb keeps has] at content
  have old := at_ h content
  dsimp only at old ⊢
  rw [targets_in wf.wellFormed wa.wellFormed sa has] at old
  have ok := targetsOf_ok wf S.nodes.length x
  rw [targets_in wf.wellFormed wb.wellFormed sb has, List.filter_congr fun t mem =>
    selected_alike wf.wellFormed wa.wellFormed wb.wellFormed sa sb keeps took (ok t mem)]
  rcases old with none_ | ⟨t, one, target⟩
  · exact .inl none_
  · have mem : t ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected u (evalAll σ u A)) := by
      rw [one]
      exact List.mem_cons_self
    exact .inr ⟨t, one, target.move wf wa wb sa sb ka kb keeps (ok t (List.mem_filter.mp mem).1) (place _)⟩

theorem OperandAt.copy (at_ : OperandAt S u y) (wf : WF S)
    {kind : NodeKind} {ty : σ.Ty} (node : (⟨x, kind, ty⟩ : SNode σ) ∈ S.nodes)
    (is : kind = .val (.read y []) ∨ kind = .ver (.value y) ∨ ∃ old, kind = .ver (.write old [] (.value y)))
    (same : contentIn (evalAll σ u S) x = contentIn (evalAll σ u S) y) : OperandAt S u x := by
  unfold OperandAt
  rw [same, (passes_on wf.wellFormed node is).1]
  exact at_

theorem OperandAt.join (at_ : OperandAt S u y) (wf : WF S) {j : String} {ins : List String}
    {i : Nat} {ty : σ.Ty} (node : (⟨x, .ver (.joined j ins), ty⟩ : SNode σ) ∈ S.nodes)
    (input : ins[i]? = some y) (took : u.took j = some i) (known : S.placesKnown x = true)
    (same : contentIn (evalAll σ u S) x = contentIn (evalAll σ u S) y) : OperandAt S u x := by
  intro h content
  dsimp only
  rw [(joined_selected wf.wellFormed node input took _ known).2]
  rcases at_ h (same.symm.trans content) with none_ | ⟨t, one, target⟩
  · rw [none_]
    exact .inl rfl
  · rw [one]
    exact .inr ⟨{ t with cond := ⟨j, i⟩ :: t.cond }, rfl, target.ordinary, target.fields⟩

open StateProof.CallWrites

theorem OperandTarget.offsets {a : ArrivalAt σ} {d : FormalReads} {base p : Place}
    {ks keys : List Place} {ver : String} {q : Path} {ty : σ.Ty}
    (target : OperandTarget S u t (.ref p keys)) (laws : StateLaws σ)
    (cover : CoversUnder σ S a u) (rooted : S.formalsRooted = true)
    (formal : S.formal? t.root = some d) (held : a.capture d = some (.ref base ks))
    (root : S.rootVer t.root = some ver) (type : S.tyOf ver = some ty)
    (path : placeOf (.ref base ks) q = some p) : ArgumentFields σ ty t.path q := by
  have member := mem_of_lookup _ root
  obtain ⟨b, atBase, agree⟩ := cover.2.2.2.1 _ member
  dsimp only at agree atBase
  unfold RootAgreement at agree
  rw [formal] at agree
  obtain ⟨c, el, parts⟩ := Iterations.formalParts_of laws agree
  have eq := Option.some.inj ((formal_frame cover rooted member formal parts).1.symm.trans held)
  subst c
  cases Option.some.inj (parts.verTy.symm.trans type)
  have typed := parts.held
  simp only [captureTyped, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at typed
  obtain ⟨⟨mode, rfl⟩, _⟩ := typed
  have fields := ((target.fields d formal mode).2 _ _ ((congrFun cover.2.1 _).trans atBase) parts.entryTy).1
  have offsets := (fields _ rfl p List.mem_cons_self).2
  cases Option.some.inj path
  simpa only [List.drop_left] using offsets

/-- Specialize the evaluated references to each table lookup at this
valuation. There is no need for coverage or a result after the call. -/
theorem FnRow.cuts_of_operands {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {g : SourceFn} {body : Body R.BodyTy} {pt next : SPt} {before after : List (Act (R.setting src))}
    {st : State (R.setting src)} {info : CallInfo (R.setting src)} {a : ArrivalAt (R.setting src)}
    {v : SValuation}
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : pt.fn = g.name)
    (into : SymCode.into (R.symbolic src) next = .continuation pt before info after)
    (state : R.stateAt src pt = some st)
    (cover : CoversUnder (R.setting src) (st.applyAll before) a v)
    (operands : ∀ x ref, (x, ref) ∈ info.refs →
      (st.applyAll before).has ((st.applyAll before).canon ref) = true ∧
      OperandAt (st.applyAll before) v ((st.applyAll before).canon ref)) :
    WindowCuts body.row (st.applyAll before) info v a := by
  obtain ⟨formed, transfer⟩ := DescribeProof.CallWriteApart.call_formed H.accepts H.reads into state
  obtain ⟨wf, _⟩ := known_along_static H hg (pre := before) (post := []) (by simpa using transfer) name
  intro op table t mem d h formal held p q hit
  obtain ⟨_, x, ref, operand, root, srcEq⟩ := table_operand mem
  obtain ⟨chosen, ⟨keys, content⟩, _⟩ := table_hit srcEq hit
  obtain ⟨has, at_⟩ := operands x ref (mem_of_lookup _ operand.2.1)
  rw [canon_of_has wf.wellFormed has] at content
  have target := at_.selected content operand.2.2 chosen
  refine row.argument_cut H hg name into state cover table mem formal held hit (target.ordinary _ _ rfl) ?_
  intro base ks eq ty type
  subst h
  have path := (table_capture H.laws (call_rooted formed) cover mem formal held hit).2
  rw [srcEq] at formal
  exact target.offsets H.laws cover (call_rooted formed) formal held root type path

end Kernel.ReferentVersions
