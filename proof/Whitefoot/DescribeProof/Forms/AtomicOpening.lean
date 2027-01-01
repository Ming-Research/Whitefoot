module

public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescribeProof.Forms.AtomicTaken
public import Whitefoot.DescribeProof.Forms.Stores
public import Whitefoot.DescribeProof.Forms.WaitingEdge
public import Whitefoot.DescribeProof.OwnWriteHistory

/-!
# The acts that open an atomic block (part L8, #2123)

The strand's row wrote the statement's bindings before the wait, so the
arrival's store has the references there already. For each name the entry, the
reference and the binding are taken one after another from it, and lead to an
arrival whose store holds the same (`Alike`), whose roots are where they were but
for the object's state, and which counts references as valid as the trace does
(`opening_taken`). So the acts for the next name start as these did
(`openings_taken`). That the write of a binding ends no reference valid in the
trace is a hypothesis (`Opens`), which `waiting_binder` gives.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.OwnWriteHistory StateProof StateProof.Growing StateProof.Extend

variable {σ : StateSetting} {st : State σ} {root ver site : String} {ty : σ.Ty}

/-- A state that gains one root that is no reference parameter keeps the
parameters of the referents as roots. -/
private theorem newest_rooted {S T : State σ} (roots : T.roots = (root, ver) :: S.roots.filter (·.1 != root))
    (new : S.rootVer root = none) (own : T.formal? root = none) (formals : ∀ x, x ≠ root → T.formal? x = S.formal? x)
    (nodes : ∀ n ∈ S.nodes, n ∈ T.nodes) (rooted : S.formalsRooted = true) : T.formalsRooted = true := by
  unfold State.formalsRooted at rooted ⊢
  refine List.all_eq_true.2 fun ⟨r, u⟩ mem => ?_
  rw [roots] at mem
  rcases List.mem_cons.1 mem with eq | old
  · cases eq
    dsimp only
    rw [own]
    rfl
  · obtain ⟨mem, off⟩ := List.mem_filter.1 old
    have prev := List.all_eq_true.1 rooted (r, u) mem
    dsimp only at prev ⊢
    rw [formals r (by simpa using off)]
    cases hd : S.formal? r with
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
      have version : T.rootVer x = S.rootVer x := by
        show T.roots.lookup x = S.roots.lookup x
        have apart : (x == root) = false := by simpa using ne
        rw [roots, List.lookup_cons, apart]
        exact lookup_filter_ne root x ne _
      rw [formals x ne, version]
      refine ⟨facts.1, ?_⟩
      obtain ⟨n, inside, eq⟩ := node_of_has facts.2
      rw [← eq]
      exact has_of_mem (nodes n inside)

/-- The parameters of the referents are still roots after an object's state is one. -/
theorem atomic_rooted (well : st.WellFormed = true) (formed : (Act.atomic root ver ty site : Act σ).formedIn st = true)
    (rooted : st.formalsRooted = true) : (st.perform (.atomic root ver ty site)).formalsRooted = true := by
  have shape := atomic_shape well formed
  have checks : (st.fresh ver && st.placementFresh root && !st.has (versionReadName ver []) &&
      (st.aliases.lookup (versionReadName ver [])).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty (versionReadName ver []) c).isSome) = true := formed
  simp only [Bool.and_eq_true] at checks
  refine newest_rooted shape.roots (placementFresh_parts checks.1.1.1.2).1 shape.own (fun x ne => ?_) (fun n mem => ?_)
    rooted
  · rw [formal?_eq, formal?_eq, shape.known, shape.names, lookup_filter_ne root x ne]
  · rw [shape.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)

/-- So are they after a binding is declared. -/
private theorem declare_rooted {x y : String} (formed : (Act.declare x root y ver : Act σ).formedIn st = true)
    (rooted : st.formalsRooted = true) : (st.perform (.declare x root y ver)).formalsRooted = true := by
  obtain ⟨_, _, nodes, roots, _, _, known, names⟩ := declare_state formed
  have checks : (st.fresh ver && st.placementFresh root && st.readsVal y) = true := formed
  simp only [Bool.and_eq_true] at checks
  refine newest_rooted roots (placementFresh_parts checks.1.2).1 ?_ (fun r other => declared_formal? known names other)
    (fun n mem => ?_) rooted
  · rw [formal?_eq, names]
    simp
  · rw [nodes]
    exact List.mem_cons_of_mem _ mem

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
  exact reference_typed laws refers p []

/-- What the machine that tests the guard gives for one name of the statement: its
store `M` has at the name's binding a reference to the state of `o`, which is of the
type `sty` and meets the type's invariants, and by its trace `t` the reference is
valid. The write that made it ended no reference valid there. -/
structure Opens (σ : StateSetting) (M : Store) (old : σ.History) (t : Array Event) (act : ActId) (binder : String)
    (sty : σ.Ty) (o : ObjId) : Prop where
  state : ∃ w, M.get? ⟨.state o, []⟩ = some (.owned w) ∧ typedHeld σ (.owned w) sty = true ∧
    ∀ k ∈ σ.carries sty, Holds σ.toRelSetting (binderFrame σ M old (σ.carriedClause k).1 (.state o) w sty)
      (σ.carriedClause k).2
  own : referentBinding binder = none
  stored : M.root? (.binding act binder) = some (.ref ⟨.state o, []⟩)
  bound : Kernel.refValid t (.binding act binder) = true
  spared : ∀ y held, y ≠ binder → M.root? (.binding act y) = some held → held.targets.isNone = false →
    Kernel.refValid t (.binding act y) = true → held.endedBy (.write (Place.binding act binder)) = false

/-- Each root that is placed is at the binding of its own name, or outside the
activation where the store holds no reference. -/
abbrev RootsNamed (S : State σ) (a : ArrivalAt σ) (M : Store) (act : ActId) : Prop :=
  ∀ r ∈ S.roots, ∀ q, a.place r.1 = some q → q = Place.binding act r.1 ∨
    (∀ y, q.root ≠ .binding act y) ∧ ∀ v, M.get? q = some v → v.targets = none

/-- From an arrival with the store of the machine that tests the guard, the acts
that open one object are taken. -/
theorem opening_taken (laws : StateLaws σ) {hist : Array Event → σ.History} (reads : ReadsTrace σ hist)
    {S : State σ} (well : WF S) {tag : String → String} {x binder : String} {sty rty : σ.Ty}
    (formed : S.actsFormed (openingActs tag x binder sty rty) = true) (rooted : S.formalsRooted = true)
    {a : ArrivalAt σ} (away : ∀ i, ReferentsApart S a (.state i))
    {M : Store} (alike : Alike M a.store) (constants : ConstantsKept σ.toRelSetting a.entry M)
    {act : ActId} {t : Array Event} {o : ObjId} {old : σ.History} (opens : Opens σ M old t act binder sty o)
    (same : SameStateType S a ⟨.state o, []⟩ sty)
    (at_binder : a.place binder = some (Place.binding act binder))
    (valid : ∀ r ∈ S.roots, σ.refValid a.history (.binding act r.1) = Kernel.refValid t (.binding act r.1))
    (named : RootsNamed S a M act) (prior : SValuation → Prop) :
    ∃ b out, ActsTaken σ S (openingActs tag x binder sty rty) a b prior out ∧ Alike M b.store ∧
      b.entry = a.entry ∧ b.took = a.took ∧
      (∀ r, b.place r = if r = referentName binder then some ⟨.state o, []⟩ else a.place r) ∧
      (S.applyAll (openingActs tag x binder sty rty)).formalsRooted = true ∧
      (∀ i, ReferentsApart (S.applyAll (openingActs tag x binder sty rty)) b (.state i)) ∧
      (∀ r ∈ (S.applyAll (openingActs tag x binder sty rty)).roots,
        r.1 = binder ∨
          (r.1 = referentName binder ∧ (S.applyAll (openingActs tag x binder sty rty)).tyOf r.2 = some sty) ∨
          (r ∈ S.roots ∧ r.1 ≠ referentName binder)) ∧
      ∀ r ∈ (S.applyAll (openingActs tag x binder sty rty)).roots,
        σ.refValid b.history (.binding act r.1) = Kernel.refValid t (.binding act r.1) := by
  obtain ⟨⟨w, content, typed, meets⟩, own, stored, bound, spared⟩ := opens
  have read : a.store.get? ⟨.state o, []⟩ = some (.owned w) := (alike.get? [] trivial).trans content
  let p : Place := ⟨.state o, []⟩
  have ne : binder ≠ referentName binder := by
    intro same
    have back := referentBinding_referentName binder
    rw [← same, own] at back
    cases back
  have all := formed
  simp only [openingActs, State.actsFormed, Bool.and_true, Bool.and_eq_true] at formed
  obtain ⟨entry, form, bind⟩ := formed
  have shape := atomic_shape well.wellFormed entry
  have well1 := RootTypes.perform_wf laws well entry
  have rooted1 := atomic_rooted well.wellFormed entry rooted
  have well2 := RootTypes.perform_wf laws well1 form
  have rooted2 := operands_rooted laws (acts := [.form (tag "reference") (referentName binder) [] rty none]) well1
    (by simp only [State.actsFormed, Bool.and_true]; exact form) (Formed.operand_one rfl) rooted1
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
      · rw [none_ held ((alike.get? q.path trivial).symm.trans there)] at refers
        cases refers
  have entered : ActsTaken σ S [.atomic (referentName binder) (tag "state") sty (tag "atomic")] a a1 prior _ :=
    taken_one fun v _ covers => ⟨[(tag "state", some (.owned w))], (atomic_nodes well.wellFormed entry v typed).1,
      atomic_taken laws well entry covers rooted (p := p) rfl (away o) same read typed constants
        (fun c _ _ _ => (alike.root (.constant c) trivial).symm) kept meets⟩
  -- the reference to the whole state
  obtain ⟨last, opened, content⟩ := opened_formed laws well1.wellFormed shape (a := a1) (p := p)
    (show (if referentName binder = referentName binder then some p else a.place _) = some p from ite_eq_left rfl)
    read form (FromAct S (.atomic (referentName binder) (tag "state") sty (tag "atomic")) a a1 prior)
  -- its binding
  let s2 := a.store.setRoot (.binding act binder) (some (.ref p []))
  have put : a1.store.put (Place.binding act binder) (some (.ref p [])) = some s2 := Store.put_root _ _ _
  obtain ⟨H, after, chosen, _⟩ := history_chosen reads ((S.perform (.atomic (referentName binder) (tag "state") sty
    (tag "atomic"))).perform (.form (tag "reference") (referentName binder) [] rty none)) a1 (Place.binding act binder)
    (some (.ref p [])) (Kernel.refValid t)
    ((S.applyAll (openingActs tag x binder sty rty)).roots.map fun r => .binding act r.1) []
    (fun _ _ => List.not_mem_nil) (fun _ _ _ _ => List.not_mem_nil) (fun _ _ _ _ => bound)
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
        (content v holds) refType rfl rfl free put rfl rfl rfl rfl (after b rfl)⟩
  refine ⟨b, _, entered.append (opened.append bound_), ?_, rfl, rfl, fun _ => rfl,
    declare_rooted bind rooted2, fun i => referents_along laws well all (away i) fun r off => ?_, fun r mem => ?_, fun r mem => ?_⟩
  · refine alike.trans ⟨fun r _ => ?_, fun _ _ _ => Iff.rfl⟩
    by_cases same : r = .binding act binder
    · rw [same, alike.root _ trivial, stored]
      exact Store.root?_setRoot_self _ _ _
    · exact Store.root?_setRoot_other _ _ same
  · have first : Act.atomic (referentName binder) (tag "state") sty (tag "atomic") ∈ openingActs tag x binder sty rty :=
      List.mem_cons_self
    show (if r = referentName binder then some p else a.place r) = a.place r
    exact ite_eq_right fun e => off _ first (congrArg some e.symm)
  · obtain ⟨_, _, _, roots, _⟩ := declare_state bind
    have mem : r ∈ (((S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).perform
        (.form (tag "reference") (referentName binder) [] rty none)).perform
          (.declare x binder (tag "reference") (tag "binding"))).roots := mem
    rw [roots] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl rfl
    have mem := (List.mem_filter.1 mem).1
    rw [sameRoots, shape.roots] at mem
    rcases List.mem_cons.1 mem with rfl | mem
    · refine .inr (.inl ⟨rfl, ?_⟩)
      have node : (⟨tag "state", .ver .base, sty⟩ : SNode σ) ∈
          (S.perform (.atomic (referentName binder) (tag "state") sty (tag "atomic"))).nodes := by
        rw [shape.nodes]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact (RootTypes.keeps_act laws well2 bind).nodes.tyOf _
        ((RootTypes.keeps_act laws well1 form).nodes.tyOf _ (tyOf_of_mem well1.nodup node))
    · obtain ⟨old, off⟩ := List.mem_filter.1 mem
      exact .inr (.inr ⟨old, by simpa using off⟩)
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
              spared r.1 held same ((alike.root _ trivial).symm.trans there) refers was
            rw [spare]
            rfl

/-- The acts that open the statement's objects, one after another, are taken. Two
names can be of one object: the second finds the object's state as the first did,
as no act changes what the store holds. -/
theorem openings_taken (laws : StateLaws σ) {hist : Array Event → σ.History} (reads : ReadsTrace σ hist)
    {M : Store} {act : ActId} {t : Array Event} {old : σ.History} (ops : List (ObjectOpening σ))
    {S : State σ} (well : WF S)
    (formed : S.actsFormed (ops.flatMap ObjectOpening.acts) = true) (rooted : S.formalsRooted = true) {a : ArrivalAt σ}
    (away : ∀ i, ReferentsApart S a (.state i)) (alike : Alike M a.store) (constants : ConstantsKept σ.toRelSetting a.entry M)
    (opens : ∀ op ∈ ops, ∃ o, Opens σ M old t act op.binder op.sty o)
    (same : ∀ op ∈ ops, ∀ op' ∈ ops, ∀ i, Opens σ M old t act op.binder op.sty i →
      Opens σ M old t act op'.binder op'.sty i → op.sty = op'.sty)
    (previous : ∀ op ∈ ops, ∀ i, Opens σ M old t act op.binder op.sty i →
      ∀ rv ∈ S.roots, a.place rv.1 = some ⟨.state i, []⟩ → S.tyOf rv.2 = some op.sty)
    (at_binder : ∀ op ∈ ops, a.place op.binder = some (Place.binding act op.binder))
    (valid : ∀ r ∈ S.roots, σ.refValid a.history (.binding act r.1) = Kernel.refValid t (.binding act r.1))
    (named : RootsNamed S a M act) (prior : SValuation → Prop) :
    ∃ b out, ActsTaken σ S (ops.flatMap ObjectOpening.acts) a b prior out ∧ Alike M b.store ∧
      b.entry = a.entry ∧ b.took = a.took ∧
      (∀ r, (∃ op ∈ ops, ∃ o, Opens σ M old t act op.binder op.sty o ∧ r = referentName op.binder ∧
          b.place r = some ⟨.state o, []⟩) ∨
        (∀ op ∈ ops, r ≠ referentName op.binder) ∧ b.place r = a.place r) ∧
      ∀ r ∈ (S.applyAll (ops.flatMap ObjectOpening.acts)).roots,
        σ.refValid b.history (.binding act r.1) = Kernel.refValid t (.binding act r.1) := by
  induction ops generalizing S a prior with
  | nil =>
    exact ⟨a, prior, .nil _ _ _, alike, rfl, rfl, fun _ => .inr ⟨fun _ mem => absurd mem List.not_mem_nil, rfl⟩, valid⟩
  | cons op ops ih =>
    have formed : S.actsFormed (op.acts ++ ops.flatMap ObjectOpening.acts) = true := formed
    rw [actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨o, one⟩ := opens op List.mem_cons_self
    obtain ⟨b, mid, taken, alike1, entry1, took1, place1, rooted1, away1, roots1, valid1⟩ :=
      opening_taken laws reads well (tag := op.tag) (x := op.x) (rty := op.rty) formed.1 rooted away alike constants one
        (fun rv mem _ at_ => previous op List.mem_cons_self o one rv mem at_)
        (at_binder op List.mem_cons_self) valid named prior
    have apart : ∀ op' : ObjectOpening σ, referentBinding op'.binder = none → op'.binder ≠ referentName op.binder := by
      intro op' own same
      rw [same, referentBinding_referentName] at own
      cases own
    obtain ⟨c, out, rest, alike2, entry2, took2, place2, valid2⟩ := ih (S := S.applyAll op.acts) (a := b)
      (RootTypes.applyAll_wf laws well formed.1) formed.2 rooted1 away1 alike1 (by rw [entry1]; exact constants)
      (fun op' mem => opens op' (List.mem_cons_of_mem _ mem))
      (fun x hx y hy => same x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun op' mem i next rv here placed => by
        rw [place1] at placed
        rcases roots1 rv here with new | ⟨opened, typed⟩ | ⟨before, off⟩
        · rw [new, ite_eq_right (apart op one.own), at_binder op List.mem_cons_self] at placed
          cases placed
        · rw [ite_eq_left opened] at placed
          have eq : o = i := by simpa using placed
          subst i
          rw [← same op List.mem_cons_self op' (List.mem_cons_of_mem _ mem) o one next]
          exact typed
        · rw [ite_eq_right off] at placed
          exact (RootTypes.keeps_acts laws well formed.1).nodes.tyOf _
            (previous op' (List.mem_cons_of_mem _ mem) i next rv before placed))
      (fun op' mem => by
        obtain ⟨_, other⟩ := opens op' (List.mem_cons_of_mem _ mem)
        rw [place1, ite_eq_right (apart op' other.own)]
        exact at_binder op' (List.mem_cons_of_mem _ mem))
      valid1
      (fun r mem q at_ => by
        rw [place1] at at_
        by_cases opened : r.1 = referentName op.binder
        · rw [ite_eq_left opened] at at_
          cases at_
          obtain ⟨w, content, _⟩ := one.state
          refine .inr ⟨fun _ no => absurd no (by simp), fun v got => ?_⟩
          obtain rfl := Option.some.inj (content.symm.trans got)
          rfl
        · rw [ite_eq_right opened] at at_
          rcases roots1 r mem with new | same | old
          · rw [new, at_binder op List.mem_cons_self] at at_
            rw [new]
            exact .inl (Option.some.inj at_).symm
          · exact absurd same.1 opened
          · exact named r old.1 q at_)
      mid
    refine ⟨c, out, taken.append rest, alike2, entry2.trans entry1, took2.trans took1, fun r => ?_, fun r mem => ?_⟩
    · rcases place2 r with ⟨op', mem, o', facts⟩ | ⟨off, same⟩
      · exact .inl ⟨op', List.mem_cons_of_mem _ mem, o', facts⟩
      · rw [place1] at same
        by_cases opened : r = referentName op.binder
        · exact .inl ⟨op, List.mem_cons_self, o, one, opened, same.trans (ite_eq_left opened)⟩
        · refine .inr ⟨fun op' mem => ?_, same.trans (ite_eq_right opened)⟩
          rcases List.mem_cons.1 mem with rfl | mem
          · exact opened
          · exact off op' mem
    · have mem : r ∈ (S.applyAll (op.acts ++ ops.flatMap ObjectOpening.acts)).roots := mem
      rw [State.applyAll_append] at mem
      exact valid2 r mem

end Kernel.FormsProof
