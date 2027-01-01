module

public import Whitefoot.StateAnswers
public import Whitefoot.StateProof.CallReads
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Measures
public import Whitefoot.StateProof.Writes

/-!
# What a transfer does to the types of a state's roots (#2031)

`st.rootTyOf r` is the type of the version the root `r` has in `st`. A write
gives a root a version of its old one's type, so of the acts only a binding's
coming to exist, an atomic statement's entry and a constant's read give a root
a type it did not have (`rootTyOf_perform`). A call's continuation gives none
(`rootTyOf_call`), a join only one an input has (`rootTyOf_join`), and a
function's entry those of its parameters and of their referents
(`rootTyOf_entry`). `Headers.lean` says what a loop's header gives.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open StateProof StateProof.Extend StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

theorem rootTyOf_some {st : State σ} {r ver : String} {ty : σ.Ty} (hv : st.rootVer r = some ver)
    (ht : st.tyOf ver = some ty) : st.rootTyOf r = some ty := by
  unfold State.rootTyOf
  rw [hv]
  exact ht

theorem rootTyOf_ver {st : State σ} {r : String} {ty : σ.Ty} (h : st.rootTyOf r = some ty) :
    ∃ ver, st.rootVer r = some ver ∧ st.tyOf ver = some ty :=
  Option.bind_eq_some_iff.1 h

/-- A root at the same version has the same type once nodes are added. -/
theorem rootTyOf_same {st T : State σ} (w : WF st) (k : NodesKept st T) {r : String} (h : T.rootVer r = st.rootVer r) :
    T.rootTyOf r = st.rootTyOf r := by
  unfold State.rootTyOf
  rw [h]
  cases hv : st.rootVer r with
  | none => rfl
  | some ver =>
    obtain ⟨ty, ht⟩ := Writes.version_typed w hv
    show T.tyOf ver = st.tyOf ver
    rw [ht, k.tyOf ty ht]

theorem rootTyOf_quiet {st T : State σ} (w : WF st) (q : Quiet st T) (r : String) : T.rootTyOf r = st.rootTyOf r :=
  rootTyOf_same w q.adds.kept (q.rootVer r)

/-- A root given a new version has the new version's type, and every other
root keeps its own. -/
theorem rootTyOf_placed {st : State σ} (w : WF st) {root ver : String} {k : NodeKind} {ty : σ.Ty}
    (hn : st.has ver = false) (r : String) :
    ((st.addNode ver k ty).setRoot root ver).rootTyOf r = if r = root then some ty else st.rootTyOf r := by
  by_cases h : r = root
  · rw [ite_eq_left h, h]
    refine rootTyOf_some (setRoot_rootVer_self _ _ _) ?_
    rw [setRoot_tyOf]
    exact Extend.tyOf_of_node? (addNode_node?_self st ver k ty hn)
  · rw [ite_eq_right h]
    refine rootTyOf_same w (T := (st.addNode ver k ty).setRoot root ver) (addNode_kept st ver k ty) ?_
    rw [setRoot_rootVer_ne _ _ h, addNode_rootVer]

/-! ## The acts -/

theorem rootTyOf_declare {st : State σ} (w : WF st) {x root v ver : String} (hn : st.has ver = false)
    (hv : st.isVal (st.canon v) = true) (r : String) :
    (st.declare x root v ver).rootTyOf r = if r = root then st.tyOf (st.canon v) else st.rootTyOf r := by
  obtain ⟨ty, ht⟩ := tyOf_of_has (has_of_isVal hv)
  have he : st.declare x root v ver =
      { (st.addNode ver (.ver (.value (st.canon v))) ty).setRoot root ver with names := (x, root) :: st.names } := by
    simp only [State.declare, ht]
  rw [he, ht]
  exact rootTyOf_placed w hn r

theorem atomic_grows (st : State σ) (root ver : String) (ty : σ.Ty) (site : String) :
    JoinStages.Grows
      { (st.addNode ver (.ver .base) ty).setRoot root ver with
        known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) }
      (st.atomicEntry root ver ty site) := by
    unfold State.atomicEntry
    dsimp only
    refine (JoinStages.readInto_grows _ _ _ _).trans (JoinStages.foldl_grows (fun s a => ?_) _ _)
    obtain ⟨c, i⟩ := a
    dsimp only
    split
    · exact JoinStages.addRead_grows _ _ _ _ _ _
    · exact JoinStages.Grows.refl _

theorem rootTyOf_atomic (hl : StateLaws σ) {st : State σ} (w : WF st) {root ver : String} {ty : σ.Ty} {site : String}
    (hn : VersionName st ver) (hf : st.aliases.lookup (versionReadName ver []) = none) (r : String) :
    (st.atomicEntry root ver ty site).rootTyOf r = if r = root then some ty else st.rootTyOf r := by
  have hT := atomicEntry_wf hl w (root := root) ty site hn hf
  have hnode := addNode_node?_self st ver (.ver .base) ty hn.new
  have grown := atomic_grows st root ver ty site
  have hver : ∀ r, (st.atomicEntry root ver ty site).rootVer r =
      ((st.addNode ver (.ver .base) ty).setRoot root ver).rootVer r := HeaderSummary.rootVer_of_roots grown.roots
  by_cases h : r = root
  · rw [ite_eq_left h, h]
    refine rootTyOf_some ((hver root).trans (setRoot_rootVer_self _ _ _)) ?_
    have hm : (⟨ver, .ver .base, ty⟩ : SNode σ) ∈ (st.atomicEntry root ver ty site).nodes :=
      grown.nodes.subset (List.mem_of_find?_eq_some hnode)
    exact tyOf_of_mem hT.2.nodup hm
  · rw [ite_eq_right h]
    refine rootTyOf_same w hT.1.kept ?_
    rw [hver, setRoot_rootVer_ne _ _ h, addNode_rootVer]

theorem constant_grows (st : State σ) (name k : String) :
    JoinStages.Grows (st.constRoot k) (st.constRead name k) := by
    unfold State.constRead
    dsimp only
    have h0 := JoinStages.readInto_grows (st.constRoot k) name (State.constRootName k) []
    split
    · exact h0.trans ((JoinStages.addFact_grows _ _ _ _ _ _).trans (JoinStages.addFact_grows _ _ _ _ _ _))
    · exact h0

theorem constant_other (st : State σ) (name k : String) {r : String} (h : r ≠ State.constRootName k) :
    (st.constRead name k).rootVer r = st.rootVer r := by
  rw [HeaderSummary.rootVer_of_roots (constant_grows st name k).roots]
  unfold State.constRoot
  dsimp only
  split
  · rw [setRoot_rootVer_ne _ _ h, addNode_rootVer]
  · rfl

/-- The read of a constant keeps each root there is. -/
theorem constant_present (st : State σ) (name k : String) {r : String} (h : (st.rootVer r).isSome = true) :
    ((st.constRead name k).rootVer r).isSome = true := by
  rw [HeaderSummary.rootVer_of_roots (constant_grows st name k).roots]
  unfold State.constRoot
  dsimp only
  split
  · by_cases eq : r = State.constRootName k
    · rw [eq, setRoot_rootVer_self]
      rfl
    · rw [setRoot_rootVer_ne _ _ eq, addNode_rootVer]
      exact h
  · exact h

/-- The read of a constant gives a version to the constant's root alone. -/
theorem rootTyOf_constant (hl : StateLaws σ) {st : State σ} (w : WF st) {name k : String} (hfr : st.fresh name = true)
    (hf : st.constantFormed k = true) {r : String} (h : r ≠ State.constRootName k) :
    (st.constRead name k).rootTyOf r = st.rootTyOf r := by
  refine rootTyOf_same w (constRead_wf hl w hfr hf).1.kept ?_
  have grown := constant_grows st name k
  rw [HeaderSummary.rootVer_of_roots grown.roots]
  unfold State.constRoot
  dsimp only
  split
  · rw [setRoot_rootVer_ne _ _ h, addNode_rootVer]
  · rfl

/-- The root of a constant has its declaration's type once the constant is read. -/
theorem rootTyOf_constant_self (hl : StateLaws σ) {st : State σ} (w : WF st) {name k : String}
    (hfr : st.fresh name = true) (hf : st.constantFormed k = true) {ty : σ.Ty}
    (h : (st.constRead name k).rootTyOf (State.constRootName k) = some ty) : (σ.constant k).map (·.1) = some ty := by
  obtain ⟨t, folded, hk, _, _, hroot, hnode⟩ := constantFormed_spec hf
  have spec := constRoot_spec hl w.wellFormed hk hroot hnode
  have grown := constant_grows st name k
  have has : (st.constRead name k).rootTyOf (State.constRootName k) = some t :=
    rootTyOf_some ((HeaderSummary.rootVer_of_roots grown.roots _).trans spec.root)
      (tyOf_of_mem (constRead_wf hl w hfr hf).2.nodup (grown.nodes.subset spec.node))
  have own : (σ.constant k).map (·.1) = some t := by
    rw [hk]
    rfl
  exact own.trans (has.symm.trans h)

/-- A write of a place gives its root a version of its old one's type. -/
theorem rootTyOf_write {st : State σ} (w : WF st) {root ver : String} {place : SPath} {wk : WriteKind}
    (hn : st.has ver = false) (r : String) : (st.write root place wk ver).rootTyOf r = st.rootTyOf r := by
  unfold State.write
  cases hr : st.rootVer root with
  | none => rfl
  | some old =>
    dsimp only
    cases ht : st.tyOf old with
    | none => rfl
    | some ty =>
      dsimp only
      rw [rootTyOf_placed w hn]
      by_cases h : r = root
      · rw [ite_eq_left h, h, rootTyOf_some hr ht]
      · rw [ite_eq_right h]

/-- A write through a reference gives each root it reaches a version of its
old one's type. -/
theorem rootTyOf_through {st : State σ} (w : WF st) {ref : String} {targets : List RefTarget} {place : SPath}
    {wk : WriteKind} {ver : String} {region : State.ThroughSource}
    (F : Writes.ThroughFormed st ref targets place wk ver region) (r : String) :
    (st.writeThrough ref targets place wk ver region).rootTyOf r = st.rootTyOf r := by
  have fold : ∀ (l : List RefTarget) (k : Nat) (s : State σ), (∀ t ∈ l, t ∈ targets) →
      k + l.length ≤ targets.length → Writes.Stage st s ver k →
        ((l.zipIdx k).foldl (throughStep ref place wk ver region) s).rootTyOf r = s.rootTyOf r := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ _ => rfl
    | cons t l ih =>
      intro k s hm hk I
      rw [List.length_cons] at hk
      rw [List.zipIdx_cons, List.foldl_cons]
      obtain ⟨h1, h3⟩ := Writes.step_spec F (by omega) (hm t List.mem_cons_self) I
      rw [ih (k + 1) _ (fun x hx => hm x (List.mem_cons_of_mem _ hx)) (by omega) h1]
      rcases h3 with ⟨h3, _⟩ | ⟨old, ty, P⟩
      · rw [h3]
      · by_cases h : r = t.root
        · rw [h, rootTyOf_some P.self (Extend.tyOf_of_node? P.chosen), rootTyOf_some P.rootVer P.oldTy]
        · exact rootTyOf_same I.inv.wf (throughStep_kept ref place wk ver region s (t, k)) (P.other r h)
  rw [writeThrough_eq]
  exact fold targets 0 st (fun _ h => h) (by omega) (Writes.Stage.start w ver)

/-- A root that leaves scope takes its type with it, and the others keep
theirs. -/
theorem rootTyOf_leave (st : State σ) (root r : String) :
    (st.leave root).rootTyOf r = if r = root then none else st.rootTyOf r := by
  have ht : (st.leave root).tyOf = st.tyOf := rfl
  unfold State.rootTyOf
  rw [ht]
  by_cases h : r = root
  · rw [ite_eq_left h, h]
    cases hv : (st.leave root).rootVer root with
    | none => rfl
    | some ver =>
      have hm : (root, ver) ∈ st.roots.filter (·.1 != root) := mem_of_lookup _ hv
      have hc := (List.mem_filter.1 hm).2
      simp at hc
  · rw [ite_eq_right h]
    have hv : (st.leave root).rootVer r = st.rootVer r := lookup_filter_ne root r h st.roots
    rw [hv]

/-- The type an act gives a root it may not have had: a binding's coming to
exist its value's, and an atomic statement's entry the one it states. A
constant's read gives the constant's root, which no binding has, its
declaration's. -/
def Gives (st : State σ) : Act σ → String → σ.Ty → Prop
  | .declare _ root v _, r, ty => r = root ∧ st.tyOf (st.canon v) = some ty
  | .atomic root _ t _, r, ty => r = root ∧ ty = t
  | .constant _ k, r, ty => r = State.constRootName k ∧ (σ.constant k).map (·.1) = some ty
  | _, _, _ => False

/-- A type a root has after an act is one it had, or one the act gives. -/
theorem rootTyOf_perform (hl : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (hf : act.formedIn st = true)
    {r : String} {ty : σ.Ty} (h : (st.perform act).rootTyOf r = some ty) : st.rootTyOf r = some ty ∨ Gives st act r ty := by
  cases hq : act.quiet with
  | true => exact Or.inl ((rootTyOf_quiet w (perform_quiet hl w act hf hq).1 r).symm.trans h)
  | false =>
    cases act with
    | constant name k =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      by_cases he : r = State.constRootName k
      · subst he
        exact Or.inr ⟨rfl, rootTyOf_constant_self hl w hf.1 hf.2 h⟩
      · exact Or.inl ((rootTyOf_constant hl w hf.1 hf.2 he).symm.trans h)
    | declare x root v ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      have h1 := (rootTyOf_declare w (fresh_name hf.1.1).new hf.2 r).symm.trans h
      by_cases he : r = root
      · rw [ite_eq_left he] at h1
        exact Or.inr ⟨he, h1⟩
      · rw [ite_eq_right he] at h1
        exact Or.inl h1
    | write root place wk ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      exact Or.inl ((rootTyOf_write w (fresh_name hf.1.1.1.1.1).new r).symm.trans h)
    | through ref place wk ver => exact Or.inl ((rootTyOf_through w (Writes.through_formed w hf) r).symm.trans h)
    | atomic root ver t site =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      have h1 := (rootTyOf_atomic hl w (site := site) (root := root) (ty := t) (fresh_name hf.1.1.1.1)
        (Option.isNone_iff_eq_none.1 hf.1.2) r).symm.trans h
      by_cases he : r = root
      · rw [ite_eq_left he] at h1
        exact Or.inr ⟨he, (Option.some.inj h1).symm⟩
      · rw [ite_eq_right he] at h1
        exact Or.inl h1
    | leave root =>
      have h1 := (rootTyOf_leave st root r).symm.trans h
      by_cases he : r = root
      · rw [ite_eq_left he] at h1
        cases h1
      · rw [ite_eq_right he] at h1
        exact Or.inl h1
    | _ => simp [Act.quiet] at hq

theorem perform_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (hf : act.formedIn st = true) :
    WF (st.perform act) := (perform_addsWF hl w act hf).2

theorem applyAll_wf (hl : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st → st.actsFormed acts = true →
    WF (st.applyAll acts)
  | [], _, w, _ => w
  | act :: acts, st, w, hf => by
    have hf' : (act.formedIn st && (st.perform act).actsFormed acts) = true := hf
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf'
    exact applyAll_wf hl (acts := acts) (perform_wf hl w h1) h2

/-- The types a list of acts gives, each in the state the acts before it
leave, are ones `want` has. -/
def AllWanted (want : String → σ.Ty → Prop) : State σ → List (Act σ) → Prop
  | _, [] => True
  | st, a :: as => (∀ r ty, Gives st a r ty → want r ty) ∧ AllWanted want (st.perform a) as

theorem AllWanted.append {want : String → σ.Ty → Prop} : ∀ {xs ys : List (Act σ)} {st : State σ},
    AllWanted want st (xs ++ ys) ↔ AllWanted want st xs ∧ AllWanted want (st.applyAll xs) ys
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | x :: xs, ys, st => by
    have ih := AllWanted.append (want := want) (xs := xs) (ys := ys) (st := st.perform x)
    constructor
    · exact fun h => ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩
    · exact fun h => ⟨h.1.1, ih.2 ⟨h.1.2, h.2⟩⟩

/-- Each root of a state has a type `want` has. -/
def Typed (want : String → σ.Ty → Prop) (st : State σ) : Prop := ∀ r ty, st.rootTyOf r = some ty → want r ty

theorem Typed.applyAll (hl : StateLaws σ) {want : String → σ.Ty → Prop} : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → AllWanted want st acts → Typed want st → Typed want (st.applyAll acts)
  | [], _, _, _, _, h => h
  | act :: acts, st, w, hf, g, h => by
    have hf' : (act.formedIn st && (st.perform act).actsFormed acts) = true := hf
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf'
    refine Typed.applyAll hl (acts := acts) (perform_wf hl w h1) h2 g.2 fun r ty hr => ?_
    rcases rootTyOf_perform hl w h1 hr with hr | hr
    · exact h r ty hr
    · exact g.1 r ty hr

theorem rootTyOf_measures (hl : StateLaws σ) {st : State σ} (w : WF st) (r : String) :
    st.readMeasures.rootTyOf r = st.rootTyOf r :=
  rootTyOf_quiet w (readMeasures_more hl w).quiet r

/-! ## A call's continuation, a local invariant and a function's entry -/

/-- A call's continuation gives each root a version of its old one's type. -/
theorem rootTyOf_call (hl : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (hf : info.formedIn st = true)
    (r : String) : (callContinuation σ st info).rootTyOf r = st.rootTyOf r := by
  have F := callFormed_of hf
  have V := CallReads.callValued_versions w.wellFormed info F.formed.nodes
  exact (rootTyOf_quiet (callValued_inv hl w F).wf (callContinuation_quiet hl w hf).1 r).trans (V.types r)

/-- A local invariant adds values and facts alone. -/
theorem rootTyOf_invariant (hl : StateLaws σ) (derives : State σ → Obligation → Bool) {st : State σ} (w : WF st)
    (inv : LocalInvariant) (site : String) (r : String) :
    (st.localInvariant derives inv site).rootTyOf r = st.rootTyOf r := by
  unfold State.localInvariant
  split
  · dsimp only
    have h := valuesFor_inv hl w (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses) = p at h ⊢
    obtain ⟨t, m⟩ := p
    exact rootTyOf_quiet w (h.quiet.trans (addMapped_wf h.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)).1.quiet) r
  · rfl

/-- A list of relations added through one map adds facts alone. -/
theorem addMapped_fold {st : State σ} (w : WF st) (m : ReadMap) (src : FactSource) (id : Nat → String) (l : List Stated) :
    QuietWF st (l.zipIdx.foldl (fun st (s, i) => st.addMapped (id i) s m src) st) :=
  (factsWF_foldl w _ fun _ _ ws _ _ => addMapped_wf ws _ _ _ _ none (Or.inl rfl)).quiet

/-- A function's entry state is its roots with values and facts added. -/
theorem entry_quiet (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) :
    Quiet (entryRoots σ sig) (stateAtEntry σ sig) := by
  have w := wellFormed_iff.1 (entryRoots_wellFormed hl hf)
  unfold stateAtEntry
  dsimp only
  have h0 := valuesFor_inv hl w ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
    (entryRoots σ sig).rootVer (some (entryUses σ sig))
  generalize (entryRoots σ sig).valuesFor
    ((entryClauses σ sig).flatMap Stated.names ++ (entryUses σ sig).map (·.root)).eraseDups
    (entryRoots σ sig).rootVer (some (entryUses σ sig)) = p at h0 ⊢
  obtain ⟨t, m⟩ := p
  have h1 := addMapped_fold h0.wf m .entry (fun i => s!"entry requirement {i}") sig.contract.requires
  have h2 := addMapped_fold h1.2 m .entry (fun i => s!"entry invariant {i}") (entryInvariants σ sig)
  exact (h0.quiet.trans h1.1).trans h2.1

/-- A root of a function's entry state is a parameter, of its type, or a
reference parameter's referent, of the type it refers to. -/
theorem rootTyOf_entry (hl : StateLaws σ) {sig : EntrySig σ} (hf : sig.formed = true) {r : String} {ty : σ.Ty}
    (h : (stateAtEntry σ sig).rootTyOf r = some ty) : ∃ p ∈ sig.params,
      r = p.1 ∧ ty = p.2.1 ∨ p.2.2 = true ∧ r = referentName p.1 ∧ σ.referent p.2.1 = some ty := by
  have w := wellFormed_iff.1 (entryRoots_wellFormed hl hf)
  rw [rootTyOf_quiet w (entry_quiet hl hf)] at h
  obtain ⟨ver, hv, ht⟩ := rootTyOf_ver h
  have hm := mem_of_lookup _ hv
  rw [(entryRoots_shape hf).roots] at hm
  obtain ⟨⟨x, t, isRef⟩, hp, hm⟩ := List.mem_flatMap.1 hm
  have hp := List.mem_reverse.1 hp
  have typed : ∀ {n : SNode σ}, n ∈ paramNodes σ sig (x, t, isRef) → n.name = ver → n.ty = ty := by
    intro n hn he
    have h1 := entry_tyOf hl hf (entryRoots_node_of hf hp hn)
    rw [he, ht] at h1
    exact (Option.some.inj h1).symm
  refine ⟨(x, t, isRef), hp, ?_⟩
  cases isRef with
  | false =>
    simp only [paramRoots, List.mem_singleton, Prod.mk.injEq] at hm
    exact Or.inl ⟨hm.1, (typed (n := ⟨entryVerName x, .ver .base, t⟩) (by simp [paramNodes]) hm.2.symm).symm⟩
  | true =>
    have href : (σ.referent t).isSome = true := ((params_apart hf).2.2 _ hp).2
    obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.1 href
    simp only [paramRoots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · exact Or.inl ⟨hm.1, (typed (n := ⟨entryVerName x, .ver (.value ("&" ++ x)), t⟩)
        (by simp [paramNodes, hrt]) hm.2.symm).symm⟩
    · exact Or.inr ⟨rfl, hm.1, hrt.trans (congrArg some (typed
        (n := ⟨entryVerName (referentName x), .ver .base, rt⟩) (by simp [paramNodes, hrt]) hm.2.symm))⟩

/-! ## A join -/

/-- A type a root has after a join is the one it has in some input. -/
theorem rootTyOf_join (hl : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (hf : joinFormed j fork inputs = true) (hw : ∀ s ∈ inputs, WF s) {r : String} {ty : σ.Ty}
    (h : (join σ j fork inputs).rootTyOf r = some ty) : ∃ s ∈ inputs, s.rootTyOf r = some ty := by
  have F := Bounds.formed_of hl hf
  have I := inputs_of hl hf hw
  have wJ := wellFormed_iff.1 (joinExtends σ hl j fork inputs hf fun s hs => (hw s hs).wellFormed).1
  obtain ⟨k, first, hfl, _, G, _, _⟩ := JoinStages.join_grows (j := j) (fork := fork) F.nonempty
  have hfi : first ∈ inputs := List.mem_of_getElem? (JoinStages.mem_liveInputs hfl)
  have hB := (base_kept F I hw (first := first) (liveInputs σ inputs)).2.2.2.2 first hfi
  have G := G.trans (JoinStages.join_whole_grows j fork inputs)
  obtain ⟨ver, hv, ht⟩ := rootTyOf_ver h
  refine ⟨first, hfi, ?_⟩
  have hm := mem_of_lookup _ hv
  rw [G.roots] at hm
  -- A root of the first input has there the type its version has in the base.
  have base : ∀ p ∈ first.roots, ∃ t, first.rootTyOf p.1 = some t ∧
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).tyOf p.2 = some t := by
    intro p hp
    have hl1 := Bounds.lookup_mem_nodup first.roots (F.roots first hfi) (r := p.1) (ver := p.2) hp
    obtain ⟨t, ht⟩ := Writes.version_typed (hw first hfi) hl1
    exact ⟨t, rootTyOf_some hl1 ht, hB.tyOf t ht⟩
  have joined : ∀ q ∈ joinedRoots (liveInputs σ inputs) first, q ∈ first.roots := fun q hq =>
    (List.mem_filter.1 (List.mem_filter.1 hq).1).1
  have hhas : ∀ q ∈ joinedRoots (liveInputs σ inputs) first,
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).has q.2 = true := by
    intro q hq
    obtain ⟨t, _, h1⟩ := base q (joined q hq)
    exact has_of_tyOf h1
  have nodesB : ∀ n ∈ (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).nodes,
      n ∈ (join σ j fork inputs).nodes := fun n hn =>
    G.nodes.subset ((JoinStages.joinVersions_made j inputs _ _).nodes.subset hn)
  have hnew : ∀ q ∈ joinedRoots (liveInputs σ inputs) first,
      (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).has (joinedVer j q.1) = false := by
    intro q _
    rw [has_false_iff]
    intro n hn he
    have h4 : n.name.startsWith (j ++ " ") = false := by
      rcases JoinStages.mem_unionNodes hn with h3 | ⟨s, hs, h3⟩
      · refine F.fresh first hfi n ?_
        rw [F.forkNodes first hfi] at h3
        exact List.mem_of_mem_drop h3
      · exact F.fresh s hs n h3
    rw [he, JoinStages.prefixed_iff.1 (JoinStages.joinedVer_prefixed j q.1)] at h4
    cases h4
  have hnd : ((joinedRoots (liveInputs σ inputs) first).map (·.1)).Nodup :=
    List.Pairwise.sublist (List.Sublist.map _ (List.filter_sublist.trans List.filter_sublist)) (F.roots first hfi)
  rcases JoinStages.joinVersions_roots j inputs _ _ hhas (r, ver) hm with ⟨q, hq, he⟩ | ⟨hm, _⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨t, h1, h2⟩ := base q (joined q hq)
    have hn := JoinStages.joinVersions_nodes j inputs _ _ hhas hnew hnd q hq t h2
    have h3 : (join σ j fork inputs).tyOf (joinedVer j q.1) = some t := tyOf_of_mem wJ.nodup (G.nodes.subset hn)
    rw [e2, h3] at ht
    rw [e1, h1, ht]
  · obtain ⟨t, h1, h2⟩ := base (r, ver) (List.mem_filter.1 hm).1
    obtain ⟨n, hn, hnt⟩ := node?_of_tyOf h2
    obtain ⟨hn1, hn2⟩ := node?_mem hn
    have h3 := tyOf_of_mem wJ.nodup (nodesB n hn1)
    rw [hn2, ht, hnt] at h3
    rw [h1, h3]

end Kernel.DescribeProof.RootTypes
