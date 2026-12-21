import Whitefoot.ConcurrencyLemmas
import Whitefoot.OwnProofs.Overlap

/-! # The ordinary inputs of a later child (#1161)

`memberJoinInputs_of` gives the shared statement `MemberJoinInputs` of
`ConcurrencyLemmas.lean` from four statements there: where a child's
accesses lie over its isolated run (`MemberChildSources`, #1595), the
locality of the references that run holds (`MemberChildLocal`, #1596),
agreement at the launch (`MemberJoinLaunchInputs`, #1597) and the siblings'
footprints apart from the child's inputs (`MemberJoinSiblingsApart`, #1598).

The induction runs over the cuts of `JoinPrefix`. At the launch, the child's
activation and arguments are `JoinLaunch`'s, and the launch statement gives
its other accesses. Across an earlier sibling, `JoinReplayed.other` keeps
each argument binding and each access place: the place is member storage of
the starter by the holding `MemberChildSources` gives, it is not rooted at the
sibling's activation, it is clear of the targets, and it is outside the
footprint of the sibling's varied return, which has the trace and activations
of the sibling's return from the actual launch (`JoinContribution`).
-/

namespace Kernel

namespace JoinInputs

variable {P : Type}

/-- A run's footprint depends only on its trace and its activations. -/
theorem footprint_move {m u v : Machine P} {p : Place} (trace : v.trace = u.trace)
    (acts : v.store.acts = u.store.acts) (h : InFootprint m v p) : InFootprint m u p := by
  unfold InFootprint stepEvents at h ⊢
  rw [trace, acts] at h
  exact h

/-- At an ordinary root, member storage needs only that the strand reaches
the state it names. -/
theorem storage_of {n : Machine P} {t : Strand P} {p : Place} (ord : OrdinaryRoot p.root)
    (held : ∀ o, p.root = .state o → o ∈ t.reach.holding) : MemberStorage n t p := by
  unfold MemberStorage
  cases root : p.root with
  | state o => exact held o root
  | frozen o => rw [root] at ord; exact False.elim ord
  | word o => rw [root] at ord; exact False.elim ord
  | binding _ _ => trivial
  | constant _ => trivial

/-- A step of the isolated run keeps whatever `inside` a larger test admits. -/
theorem mono {C : Type} [Code C P] {c : C} {env : Env} {s : StrandId}
    {inside inside' : Machine P → Prop}
    {a b : Machine P} (h : ∀ x, inside x → inside' x) (path : StepsAlone c env s inside a b) :
    StepsAlone c env s inside' a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ here move _ ih => exact .step _ _ _ (h _ here) move ih

/-- A root that no store entry holds agrees at every place under it, for a
shared object's state, whose root exists in every store. -/
theorem agreesState {p : Place} {a b : Store} {o : ObjId} (target : p.root = .state o)
    (eq : a.root? p.root = b.root? p.root) : PlaceAgrees a b p := by
  have get : ∀ path, a.get? ⟨p.root, path⟩ = b.get? ⟨p.root, path⟩ := by
    intro path
    simp only [Store.get?, eq]
  constructor
  · have existsEq : a.rootExists p.root = b.rootExists p.root := by
      simp [target, Store.rootExists]
    simp only [Store.placeExists, Store.holds, existsEq, get]
  · rintro ⟨root, path⟩ cover
    have he : root = p.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp cover).1
    subst root
    exact get path

/-- Reaching is transitive. -/
theorem reachesAppend {C : Type} [Code C P] {c : C} {env : Env} {m n u : Machine P}
    (h : Reaches c env m n) (j : Reaches c env n u) : Reaches c env m u := by
  induction h with
  | refl => exact j
  | step _ _ _ _ first _ ih => exact .step _ _ _ _ first (ih j)

/-- A strand owns the bindings of its own activations. -/
theorem ownBinding (x : StrandId) (j : Nat) (name : String) :
    OwnRoot x (.binding (x, j) name) := by
  show x.isPrefixOf x = true
  exact List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil x⟩

section
variable {C Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop} {m n start after next : Machine P}
  {y : StrandId} {k : MemberKey} {st t : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- Every cut of the replay is reached from the isolated launch by steps of
the starter alone. -/
theorem alone (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    StepsAlone c env.solo y (fun _ => True) after q := by
  have hid : b.starter.id = y := ctx.paused.id
  induction pre with
  | launch => exact .refl _
  | extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ replayed _ ih =>
    have path := replayed.path
    rw [hid] at path
    exact ih.trans (mono (fun _ _ => trivial) path)

/-- A child created the state of an object `o` that neither the actual launch
nor the cut `q` before its turn has: no store holds a root for it, so they
agree at every place under it. -/
theorem createdAgrees (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (absentRoots : AbsentStateRootsEmpty) (childFresh : JoinChildrenFresh)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) {z : StrandId} (hz : z ∈ rest)
    (hzIds : z ∈ ids) {o : ObjId} (mine : z <+: o.1) {p : Place} (root : p.root = .state o) :
    PlaceAgrees q.store b.start.store p := by
  obtain ⟨startNone, cutNone⟩ :=
    childFresh C P Q c env J V den T m y k st b ids n start after next t ctx z hzIds o mine
  have qNone := cutNone _ _ _ pre hz
  obtain ⟨reach0, _, _, _, _, _, _, stepL, restL⟩ := ctx.ready.wait.launch
  have launchReach : Reaches c env (Machine.start c) b.start :=
    reachesAppend reach0 (.step _ _ _ (.strand b.starter.id) stepL (.refl _))
  have birth : MemberStart c env m y k start := by
    obtain ⟨b0, s0, h1, h2, h3, h4, h5, h6⟩ := ctx.paused.birth
    exact ⟨b0, s0, h1, h2, reachesAppend h3 (.step _ _ _ (.strand b.starter.id) stepL restL),
      h4, h5, h6⟩
  have toAfter : StepsAlone c env.solo y (fun _ => True) start after :=
    ctx.paused.alone.trans (.step n after after trivial ctx.launch (.refl _))
  have absent := absentRoots C P Q c env J V den T m ctx.facts o
  have atStart := absent.1 b.start ⟨launchReach, restL⟩ startNone
  have atCut := absent.2 y k start birth q (toAfter.trans (alone ctx pre)) qNone
  exact agreesState root (by rw [root]; exact atCut.trans atStart.symm)

/-- At every cut, the ordinary inputs of each child still to be replayed,
whose entries are distinct and listed by the launch. -/
theorem cuts (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (sources : MemberChildSources) (locality : MemberChildLocal)
    (launch : MemberJoinLaunchInputs) (apart : MemberJoinSiblingsApart)
    (absentRoots : AbsentStateRootsEmpty) (childFresh : JoinChildrenFresh)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    rest.Nodup ∧ (∀ x ∈ rest, x ∈ ids) ∧
      ∀ z ∈ rest, ∀ child key u, MemberPosition c env m z key child b.start u →
        JoinOrdinaryInput b q z u := by
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx
  have atLaunch :=
    launch sources locality absentRoots childFresh C P Q c env J V den T m y k st b ids n start after next t ctx
  have away := apart sources C P Q c env J V den T m y k st b ids n start after next t ctx
  have targetRoot : ∀ cl ∈ b.cells, ∀ x ∈ ids, ∀ name : String,
      (b.starter.reached cl.cell).root ≠ .binding (x, 0) name := by
    intro cl mem x hx name
    obtain ⟨_, _, _, apartRoot, _⟩ := ctx.available.targets cl mem
    have same : st.reached cl.cell = b.starter.reached cl.cell := by
      unfold Strand.reached
      rw [ctx.available.reach]
    rw [← same]
    exact apartRoot x hx name
  induction pre with
  | launch =>
    refine ⟨ctx.launched.distinct, fun _ h => h, ?_⟩
    intro z hz child key u position
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hz
    have hlt : j < b.entries.length := by
      rw [← ctx.launched.size]
      exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, each⟩ := ctx.launched.stack
    obtain ⟨_, _, _, _, _, _, _, acts, _, bindings⟩ :=
      each j z b.entries[j].1 b.entries[j].2 hj (List.getElem?_eq_getElem hlt)
    refine ⟨acts, fun name fresh => ?_, fun i e a hi he ha hr ord nc =>
      atLaunch z hz child key u position a ⟨⟨i, e, hi, he, ha, hr⟩, ord, nc⟩⟩
    obtain ⟨same, _⟩ := bindings name fresh
    exact same.symm
  | extend done₀ rest z' q child' key' u' varied v current frames out prior position input
      contribution replayed leaves ih =>
    obtain ⟨nodup, listed, inputs⟩ := ih
    obtain ⟨notIn, nodupRest⟩ := List.nodup_cons.mp nodup
    refine ⟨nodupRest, fun x hx => listed x (List.mem_cons_of_mem _ hx), ?_⟩
    intro z hz child key u position'
    have ne : z ≠ z' := fun e => notIn (e ▸ hz)
    have hzIds := listed z (List.mem_cons_of_mem _ hz)
    obtain ⟨activation, bindings, accesses⟩ :=
      inputs z (List.mem_cons_of_mem _ hz) child key u position'
    obtain ⟨namesApart, accessesApart⟩ :=
      away z hzIds z' input.child ne child key u child' key' u' position' position
    obtain ⟨steps, stack⟩ := replayed.stack
    have reach : ({ current with frames := frames, steps := steps } : Strand P).reach =
        b.starter.reach := input.running.2.2.2.2
    have keep : ∀ p, MemberStorage out { current with frames := frames, steps := steps } p →
        (∀ name, p.root ≠ .binding (z', 0) name) →
        (∀ cl ∈ b.cells, p.overlaps (b.starter.reached cl.cell) = false) →
        ¬ InFootprint b.start u' p → PlaceAgrees q.store out.store p :=
      fun p storage other clear outside =>
        (replayed.other _ stack p storage other clear).1 fun h =>
          outside (footprint_move contribution.2.1 contribution.2.2.2.2.1 h)
    refine ⟨(replayed.acts (z, 0)).mpr ⟨activation, fun e => ne (congrArg Prod.fst e)⟩, ?_, ?_⟩
    · intro name nameFresh
      have agree := keep (Place.binding (z, 0) name) True.intro
        (fun name' e => ne (congrArg Prod.fst (Root.binding.inj e).1))
        (fun cl mem => ov_overlaps_of_root fun e => targetRoot cl mem z hzIds name e.symm)
        (namesApart name nameFresh)
      exact (agree.2 _ (ov_covers_refl _)).symm.trans (bindings name nameFresh)
    · intro i e a hi he ha hr ord nc
      have access : ChildAccess b u a := ⟨i, e, hi, he, ha, hr⟩
      have sourced := src z hzIds child key u position'
      have before := accesses i e a hi he ha hr ord nc
      by_cases born : ∃ o, a.place.root = .state o ∧ o ∉ b.starter.reach.holding
      · obtain ⟨o, root, nothing⟩ := born
        have mine : z <+: o.1 := ((sourced.held a access o root).resolve_left nothing).1
        have newCut := JoinPrefix.extend done₀ rest z' q child' key' u' varied v current frames out
          prior position input contribution replayed leaves
        exact createdAgrees ctx absentRoots childFresh newCut hz hzIds mine root
      · have held : ∀ o, a.place.root = .state o → o ∈ b.starter.reach.holding :=
          fun o root => Classical.byContradiction fun nothing => born ⟨o, root, nothing⟩
        have agree := keep a.place
          (storage_of ord fun o root => by rw [reach]; exact held o root)
          (fun name' root => sourced.siblings a access ord z' input.child (Ne.symm ne)
            (by rw [root]; exact ownBinding z' 0 name'))
          (sourced.targets a access)
          (accessesApart a ⟨access, ord, nc⟩)
        exact ⟨agree.1.symm.trans before.1, fun r hr => (agree.2 r hr).symm.trans (before.2 r hr)⟩

end

end JoinInputs

/-- #1161. The four parts give the ordinary inputs at every cut. -/
theorem memberJoinInputs_of (sources : MemberChildSources) (locality : MemberChildLocal)
    (launch : MemberJoinLaunchInputs) (apart : MemberJoinSiblingsApart)
    (absent : AbsentStateRootsEmpty) (fresh : JoinChildrenFresh) : MemberJoinInputs := by
  intro _ _ C P Q _ c env J V den T m y k st b ids n start after next t ctx _ z rest q pre
    child key u position
  exact (JoinInputs.cuts ctx sources locality launch apart absent fresh pre).2.2 z
    List.mem_cons_self child key u position

end Kernel
