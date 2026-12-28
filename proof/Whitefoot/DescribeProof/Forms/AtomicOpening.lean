import Whitefoot.DescribeProof.Expressions.Borrows
import Whitefoot.DescribeProof.Forms.AtomicTaken
import Whitefoot.DescribeProof.Forms.Stores
import Whitefoot.DescribeProof.Forms.WaitingEdge
import Whitefoot.DescribeProof.OwnWriteHistory

/-!
# The three acts that open an atomic block (part L8, #2123)

The strand's row wrote the statement's binding before the wait, so the
arrival's store has the reference there already. The entry, the reference and
the binding are taken one after another from it, and lead to an arrival whose
store holds the same (`Alike`), whose roots are where they were but for the
object's state, and which counts references as valid as the trace does
(`opening_taken`). That the write of the binding ends no reference valid in the
trace is a hypothesis, which `waiting_binder` gives.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.OwnWriteHistory StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {root ver site : String} {ty : σ.Ty}

/-- The parameters of the referents are still roots after an object's state is one. -/
theorem atomic_rooted (well : st.WellFormed = true) (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true)
    (rooted : st.formalsRooted = true) : (st.perform (.atomic root ver ty site)).formalsRooted = true := by
  have shape := atomic_shape well formed
  have checks : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := formed
  simp only [Bool.and_eq_true] at checks
  have new := (placementFresh_parts checks.1.1.1.2).1
  have formals : ∀ x, x ≠ root → (st.perform (.atomic root ver ty site)).formal? x = st.formal? x := by
    intro x ne
    rw [formal?_eq, formal?_eq, shape.known, shape.names, lookup_filter_ne root x ne]
  unfold State.formalsRooted at rooted ⊢
  refine List.all_eq_true.2 fun ⟨r, u⟩ mem => ?_
  rw [shape.roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · cases eq
    dsimp only
    rw [shape.own]
    rfl
  · obtain ⟨mem, off⟩ := List.mem_filter.1 old
    have prev := List.all_eq_true.1 rooted (r, u) mem
    dsimp only at prev ⊢
    rw [formals r (by simpa using off)]
    cases hd : st.formal? r with
    | none => rfl
    | some d =>
      rw [hd] at prev
      rw [Option.all_some] at prev ⊢
      refine List.all_eq_true.2 fun x hx => ?_
      have facts := List.all_eq_true.1 prev x hx
      simp only [Bool.and_eq_true] at facts ⊢
      have ne : x ≠ root := by
        rintro rfl
        rw [new] at facts
        cases facts.1.1
      have version : (st.perform (.atomic root ver ty site)).rootVer x = st.rootVer x := by
        show (st.perform (.atomic root ver ty site)).roots.lookup x = st.roots.lookup x
        have apart : (x == root) = false := by simpa using ne
        rw [shape.roots, List.lookup_cons, apart]
        exact lookup_filter_ne root x ne _
      rw [formals x ne, version]
      refine ⟨facts.1, ?_⟩
      obtain ⟨n, inside, eq⟩ := node_of_has facts.2
      rw [← eq]
      refine has_of_mem ?_
      rw [shape.nodes]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)

/-- The reference formed of a whole root has the type the act gives it, which is one
of references. The act leaves the roots. -/
theorem opened_typed (laws : StateLaws σ) {name : String} {rty : σ.Ty} (version : st.rootVer root = some ver)
    (formed : (Act.form name root [] rty none : Act σ).formedIn st = true) (p : Place) :
    (∀ t, (st.perform (.form name root [] rty none)).tyOf ((st.perform (.form name root [] rty none)).canon name) =
      some t → typedHeld σ (.ref p []) t = true) ∧
      (st.perform (.form name root [] rty none)).roots = st.roots := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, leads⟩, _⟩ := formed
  unfold State.referencePath at leads
  rw [Bool.and_eq_true, Option.any_eq_true] at leads
  obtain ⟨_, _, _, same⟩ := leads
  obtain ⟨_, refers, _⟩ := (Option.any_eq_true _ _).1 same
  let target : RefTarget :=
    { cond := [], root, ver, path := SPath.canonical [] st.canon, projection := st.projectionOf root }
  have performs : st.perform (.form name root [] rty none) = st.addValue name (.ref [target]) rty := by
    show st.formRef name root [] rty none = _
    unfold State.formRef
    rw [version] <;> rfl
  rw [performs]
  refine ⟨fun t type => ?_, addValue_roots _ _ _ _⟩
  rw [addValue_canon_self (ValueActs.fresh_alias fresh), addValue_tyOf (fresh_parts fresh).1] at type
  cases type
  exact Forming.reference_typed laws refers p []

/-- From an arrival with the store of the machine that tests the guard, the acts
that open the block are taken. -/
theorem opening_taken (laws : StateLaws σ) {hist : Array Event → σ.History} (reads : ReadsTrace σ hist)
    {S : State σ} (well : WF S) {tag : String → String} {x binder : String} {sty rty : σ.Ty}
    (formed : S.actsFormed (openingActs tag x binder sty rty) = true) (rooted : S.formalsRooted = true)
    {a : ArrivalAt σ} {act : ActId} {t : Array Event} {o : ObjId} {w : Owned}
    (apart : StoreRootApart S a (.state o)) (read : a.store.get? ⟨.state o, []⟩ = some (.owned w))
    (typed : typedHeld σ (.owned w) sty = true) (constants : ConstantsKept σ.toRelSetting a.entry a.store)
    {old : σ.History} (meets : ∀ k ∈ σ.carries sty, Holds σ.toRelSetting
      (binderFrame σ a.store old (σ.carriedClause k).1 (.state o) w sty) (σ.carriedClause k).2)
    (own : referentBinding binder = none) (at_binder : a.place binder = some (Place.binding act binder))
    (stored : a.store.root? (.binding act binder) = some (.ref ⟨.state o, []⟩))
    (valid : ∀ r ∈ S.roots, σ.refValid a.history (.binding act r.1) = Kernel.refValid t (.binding act r.1))
    (named : ∀ r ∈ S.roots, ∀ q, a.place r.1 = some q → q = Place.binding act r.1 ∨
      (∀ y, q.root ≠ .binding act y) ∧ ∀ v, a.store.get? q = some v → v.targets = none)
    (bound : Kernel.refValid t (.binding act binder) = true)
    (spared : ∀ y held, y ≠ binder → a.store.root? (.binding act y) = some held → held.targets.isNone = false →
      Kernel.refValid t (.binding act y) = true → held.endedBy (.write (Place.binding act binder)) = false)
    (prior : SValuation → Prop) :
    ∃ b out, ActsTaken σ S (openingActs tag x binder sty rty) a b prior out ∧ Alike a.store b.store ∧
      b.entry = a.entry ∧ b.took = a.took ∧
      (∀ r, b.place r = if r = referentName binder then some ⟨.state o, []⟩ else a.place r) ∧
      ∀ r ∈ (S.applyAll (openingActs tag x binder sty rty)).roots,
        σ.refValid b.history (.binding act r.1) = Kernel.refValid t (.binding act r.1) := by
  let p : Place := ⟨.state o, []⟩
  have ne : binder ≠ referentName binder := by
    intro same
    have back := referentBinding_referentName binder
    rw [← same, own] at back
    cases back
  simp only [openingActs, State.actsFormed, Bool.and_true, Bool.and_eq_true] at formed
  obtain ⟨entry, form, bind⟩ := formed
  have shape := atomic_shape well.wellFormed entry
  have well1 := RootTypes.perform_wf laws well entry
  have rooted1 := atomic_rooted well.wellFormed entry rooted
  have well2 := RootTypes.perform_wf laws well1 form
  have rooted2 := operands_rooted laws (acts := [.form (tag "reference") (referentName binder) [] rty none]) well1
    (by simp only [State.actsFormed, Bool.and_true]; exact form) (Formed.eating_one rfl) rooted1
  have rooted2 : ((S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).perform
      (.form (tag "reference") (referentName binder) [] rty none)).formalsRooted = true := rooted2
  have version : (S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).rootVer
      (referentName binder) = some (tag "state") := by
    show (S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).roots.lookup
      (referentName binder) = some (tag "state")
    rw [shape.roots]
    simp [List.lookup]
  obtain ⟨refType, sameRoots⟩ := opened_typed laws version form p
  -- the entry of the block
  let a1 : ArrivalAt σ := { placeState a (referentName binder) p with history := hist t }
  have kept : historyKept S a a1 = true := by
    refine List.all_eq_true.2 fun ⟨r, u⟩ mem => (Option.all_eq_true _ _).2 fun q at_ =>
      (Option.all_eq_true _ _).2 fun held there => ?_
    show (held.targets.isNone || σ.refValid (hist t) q.root == σ.refValid a.history q.root) = true
    cases refers : held.targets.isNone with
    | true => rfl
    | false =>
      rcases named (r, u) mem q at_ with rfl | ⟨_, none_⟩
      · have same : σ.refValid (hist t) (Place.binding act r).root = σ.refValid a.history (Place.binding act r).root :=
          ((reads t _).1).trans (valid (r, u) mem).symm
        show (false || σ.refValid (hist t) (Place.binding act r).root ==
          σ.refValid a.history (Place.binding act r).root) = true
        rw [same, beq_self_eq_true, Bool.or_true]
      · rw [none_ held there] at refers
        cases refers
  have entered : ActsTaken σ S [.atomic (referentName binder) (tag "state") sty (tag "atomic")] a a1 prior _ :=
    taken_one fun v _ covers => ⟨[(tag "state", some (.owned w))], (atomic_nodes well.wellFormed entry v typed).1,
      atomic_taken laws well entry covers rooted (p := p) rfl apart read typed constants kept meets⟩
  -- the reference to the whole state
  obtain ⟨last, opened, content⟩ := opened_formed laws well1.wellFormed shape (a := a1) (p := p)
    (show (if referentName binder = referentName binder then some p else a.place _) = some p from ite_eq_left rfl)
    read form (FromAct S (.atomic (referentName binder) (tag "state") sty (tag "atomic")) a a1 prior)
  -- its binding
  let s2 := a.store.setRoot (.binding act binder) (some (.ref p []))
  have put : a1.store.put (Place.binding act binder) (some (.ref p [])) = some s2 := Store.put_root _ _ _
  obtain ⟨H, after, chosen⟩ := history_chosen reads ((S.perform (.atomic (referentName binder) (tag "state") sty
    (tag "atomic"))).perform (.form (tag "reference") (referentName binder) [] rty none)) a1 (Place.binding act binder)
    (some (.ref p [])) (Kernel.refValid t)
    ((S.applyAll (openingActs tag x binder sty rty)).roots.map fun r => .binding act r.1)
  let b : ArrivalAt σ := { a1 with store := s2, history := H }
  have placement : ((_ && State.placementFresh _ binder) && _) = true := bind
  simp only [Bool.and_eq_true] at placement
  have fresh : ∀ r ∈ ((S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).perform
      (.form (tag "reference") (referentName binder) [] rty none)).roots, r.1 ≠ binder := by
    have gone := (placementFresh_parts placement.1.2).1
    intro r mem same
    have off := List.lookup_eq_none_iff.mp gone r mem
    simp [same] at off
  have free : FreshPlacement ((S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).perform
      (.form (tag "reference") (referentName binder) [] rty none)) a1 (Place.binding act binder) := by
    intro r mem q at_
    refine FormalsApart.apart_of_root ?_
    have off := fresh r mem
    rw [sameRoots, shape.roots] at mem
    rcases List.mem_cons.1 mem with rfl | older
    · have at_ : (if referentName binder = referentName binder then some p else a.place _) = some q := at_
      rw [ite_eq_left rfl] at at_
      cases at_
      exact fun same => nomatch same
    · obtain ⟨older, apart'⟩ := List.mem_filter.1 older
      have at_ : (if r.1 = referentName binder then some p else a.place r.1) = some q := at_
      have other : r.1 ≠ referentName binder := by simpa using apart'
      rw [ite_eq_right other] at at_
      rcases named r older q at_ with rfl | ⟨away, _⟩
      · exact fun same => off (Root.binding.inj same).2
      · exact away binder
  have bound_ : ActsTaken σ ((S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).perform
      (.form (tag "reference") (referentName binder) [] rty none))
      [.declare x binder (tag "reference") (tag "binding")] a1 b last _ :=
    taken_one fun v holds covers => ⟨[], fun _ _ => rfl, by
      rw [supply_nil]
      exact binding_taken laws well2 bind covers rooted2 (p := Place.binding act binder) (h := .ref p [])
        (show (if binder = referentName binder then some p else a.place binder) = _ from (ite_eq_right ne).trans at_binder)
        (content v holds) refType rfl rfl free put rfl rfl rfl (after b rfl)⟩
  refine ⟨b, _, entered.append (opened.append bound_), ?_, rfl, rfl, fun _ => rfl,
    fun r mem => ?_⟩
  · refine ⟨fun r _ => ?_, fun _ _ _ => Iff.rfl⟩
    by_cases same : r = .binding act binder
    · rw [same, stored]
      exact Store.root?_setRoot_self _ _ _
    · exact Store.root?_setRoot_other _ _ same
  · refine (chosen _ (List.mem_map_of_mem mem)).trans ?_
    unfold validThere
    by_cases same : r.1 = binder
    · rw [same, ite_eq_left (show Place.binding act binder = ⟨.binding act binder, []⟩ from rfl), bound,
        Bool.or_true]
    · rw [ite_eq_right (show ¬ Place.binding act binder = ⟨.binding act r.1, []⟩ from
        fun eq => same (Root.binding.inj (congrArg Place.root eq)).2.symm)]
      cases there : a1.store.root? (.binding act r.1) with
      | none => rfl
      | some held =>
        dsimp only
        cases refers : held.targets.isNone with
        | true => rfl
        | false =>
          have first : σ.refValid a1.history (.binding act r.1) = Kernel.refValid t (.binding act r.1) := (reads t _).1
          rw [first]
          cases was : Kernel.refValid t (.binding act r.1) with
          | false => rfl
          | true =>
            have spare : held.endedBy (changeEvent (Place.binding act binder) (some (.ref p []))) = false :=
              spared r.1 held same there refers was
            rw [spare]
            rfl

end Kernel.FormsProof
