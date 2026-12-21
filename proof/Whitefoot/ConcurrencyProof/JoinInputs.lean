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

/-- A strand owns the bindings of its own activations. -/
theorem ownBinding (x : StrandId) (j : Nat) (name : String) :
    OwnRoot x (.binding (x, j) name) := by
  show x.isPrefixOf x = true
  exact List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil x⟩

section
variable {C Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : Place → Owned → Prop} {m n start after next : Machine P}
  {y : StrandId} {k : MemberKey} {st t : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- At every cut, the ordinary inputs of each child still to be replayed,
whose entries are distinct and listed by the launch. -/
theorem cuts (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (sources : MemberChildSources) (locality : MemberChildLocal)
    (launch : MemberJoinLaunchInputs) (apart : MemberJoinSiblingsApart)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    rest.Nodup ∧ (∀ x ∈ rest, x ∈ ids) ∧
      ∀ z ∈ rest, ∀ child key u, MemberPosition c env m z key child b.start u →
        JoinOrdinaryInput b q z u := by
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx
  have atLaunch :=
    launch sources locality C P Q c env J V den T m y k st b ids n start after next t ctx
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
  | extend _ rest z' q child' key' u' _ _ current frames out _ position input
      contribution replayed _ ih =>
    obtain ⟨nodup, listed, inputs⟩ := ih
    obtain ⟨fresh, nodupRest⟩ := List.nodup_cons.mp nodup
    refine ⟨nodupRest, fun x hx => listed x (List.mem_cons_of_mem _ hx), ?_⟩
    intro z hz child key u position'
    have ne : z ≠ z' := fun e => fresh (e ▸ hz)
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
      have agree := keep a.place
        (storage_of ord fun o root => by rw [reach]; exact sourced.held a access o root)
        (fun name' root => sourced.siblings a access ord z' input.child (Ne.symm ne)
          (by rw [root]; exact ownBinding z' 0 name'))
        (sourced.targets a access)
        (accessesApart a ⟨access, ord, nc⟩)
      have before := accesses i e a hi he ha hr ord nc
      exact ⟨agree.1.symm.trans before.1, fun r hr => (agree.2 r hr).symm.trans (before.2 r hr)⟩

end

end JoinInputs

/-- #1161. The four parts give the ordinary inputs at every cut. -/
theorem memberJoinInputs_of (sources : MemberChildSources) (locality : MemberChildLocal)
    (launch : MemberJoinLaunchInputs) (apart : MemberJoinSiblingsApart) : MemberJoinInputs := by
  intro _ _ C P Q _ c env J V den T m y k st b ids n start after next t ctx _ z rest q pre
    child key u position
  exact (JoinInputs.cuts ctx sources locality launch apart pre).2.2 z List.mem_cons_self
    child key u position

end Kernel
