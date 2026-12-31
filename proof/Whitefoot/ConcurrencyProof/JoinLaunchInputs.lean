module

public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.JoinInputs
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.JoinStart
public import Whitefoot.ConcurrencyProof.MemberLineage
public import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPath
public import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.OwnProofs.Overlap

/-! # A later child's ordinary inputs at the launch (#1597)

The shared statement is `MemberJoinLaunchInputs` in
`ConcurrencyLemmas.lean`, a premise of `memberJoinInputs_of` in
`JoinInputs.lean`.

The isolated launch `after` and the actual launch `b.start` both start from
the starter's isolated pause `n` and its actual position `b.before`.
`Launch.launchStart` says where they agree: at every place away from the
children's first bindings, once the pause agrees with the actual machine at
each place it covers, and at each first binding no copy of the site names. A
child's access is at such a place unless it is at one of its own first
bindings, and the pause agrees there because no step outside the starter's
subtree writes it (`Ordinary.protect`, or `Ordinary.privateBinding` for a
binding the child's own activations hold). The cover `Ordinary.protect` needs
is `ObligationsSound`'s, which holds of the events made inside the child, and
`ChildSources.origin` says all of them are (`childCovered`).

A child that creates a shared object writes its state, which the starter does
not hold (`ChildSources.held`): neither launch has the object, so no store
holds its root and they agree there (`JoinInputs.createdAgrees`, from
`joinChildrenFresh` and `absentStateRootsEmpty`, #1599 and #1643, in
`ObjectRoots.lean`).
-/

@[expose] public section


namespace Kernel

namespace JoinLaunchInputs

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m n start after : Machine P} {y : StrandId}
  {k : MemberKey} {st : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- A strand that owns storage owns it for every strand it extends. -/
theorem ownRoot_of_prefix {x z : StrandId} {r : Root} (h : OwnRoot z r) (xz : x <+: z) :
    OwnRoot x r := by
  unfold OwnRoot at h ⊢
  rcases r with ⟨⟨o, i⟩, name⟩ | name | ⟨o, i⟩ | ⟨o, i⟩ | ⟨o, i⟩ <;>
    simp only [ownRootB, List.isPrefixOf_iff_prefix] at h ⊢
  all_goals first | exact ov_prefix_trans xz h | exact absurd h (by decide)

/-- The strand that owns a binding is a prefix of its activation's origin. -/
theorem ownBinding_prefix {z : StrandId} {act : ActId} {name : String}
    (h : OwnRoot z (.binding act name)) : z <+: act.1 := by
  obtain ⟨o, i⟩ := act
  exact List.isPrefixOf_iff_prefix.mp h

/-- A cover of the child's accesses covers them for every strand it extends. -/
theorem cover_of_child {u : Machine P} {x z : StrandId} {a : Access}
    (h : EnclosingCover V den u z a) (xz : x <+: z) : EnclosingCover V den u x a :=
  fun w key mem taken pre => h w key mem taken (ov_prefix_trans pre xz)

/-- Every access of a child's isolated return after the launch is covered by
the views of the child's site and of the sites enclosing it: `ObligationsSound`
states it of each event made inside the child, and every such event is
(`ChildSources.origin`). -/
theorem childCovered {next : Machine P} {t : Strand P} {z : StrandId} {child : Strand P}
    {key : MemberKey} {u : Machine P}
    (ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (hz : z ∈ ids) (pos : MemberPosition c env m z key child b.start u)
    (sources : ChildSources b ids z u) {a : Access} (acc : ChildAccess b u a) :
    EnclosingCover V den u z a := by
  obtain ⟨i, e, hge, hi, hka, hra⟩ := acc
  obtain ⟨_, key0, _, _, _, fresh0, pos0, _⟩ := ctx.available.children z hz
  have born0 : (z, key0) ∈ b.start.members := by
    obtain ⟨_, _, _, _, _, _, born, _⟩ := pos0.birth
    exact born
  have starts0 : b.Starts z key0 := JoinProtection.startsAt ctx.ready.wait born0 fresh0
  exact JoinSiblingsApart.childCover ctx.facts ctx.ready.wait.launch starts0 pos0.birth
    pos.alone hi (sources.origin i e hge hi) hka hra

/-- What no step outside the starter's subtree writes at a place, it writes at
no place the place covers. -/
theorem outside_covered {start m : Machine P} {p q : Place}
    (h : OutsideFootprint c env start m y p) (hq : p.covers q = true) :
    OutsideFootprint c env start m y q := by
  intro u v src before step after outside foot
  apply h u v src before step after outside
  rcases foot with ⟨e, he, a, ha, wr, ov⟩ | ⟨act, name, root, changed⟩
  · refine Or.inl ⟨e, he, a, ha, wr, ?_⟩
    cases hp : a.place.overlaps p with
    | true => rfl
    | false =>
      have apart := ov_apart_of_covers hp (ov_covers_refl a.place) hq
      rw [apart] at ov
      exact absurd ov (by simp)
  · exact Or.inr ⟨act, name, ((ov_covers_iff.mp hq).1).symm.trans root, changed⟩

/-- The starter's history to the machine of the join, and the actual
executions it runs along. -/
theorem history (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n)
    (pos : MemberPosition c env b.before y k b.starter start n) :
    MemberHistory c env start m y k st ∧ Reaches c env (Machine.start c) start ∧
      Reaches c env start b.before ∧ Reaches c env start b.start ∧
      Reaches c env b.start m ∧ Reaches c env b.before m := by
  obtain ⟨bef, s, path, first, through, fresh, born, taken⟩ := pos.birth
  obtain ⟨_, _, _, _, _, _, _, step, rest⟩ := ready.wait.launch
  have tail := Reaches.step _ _ _ (.strand b.starter.id) step rest
  have hist := memberLineage C P Q c env J V den T m facts y k st start
    ready.member ready.taken ready.live ready.wait.current ready.running
    ⟨bef, s, path, first, Lineage.append through tail, fresh, born, taken⟩
  exact ⟨hist, path.tail (s := .strand s) first, through,
    Lineage.append through (Reaches.step _ _ _ (.strand b.starter.id) step (.refl _)),
    rest, tail⟩

/-- The isolated pause agrees with the actual machine before the launch at a
place no step outside the starter's subtree writes, where the starter holds
what the place needs. -/
theorem pauseAgrees (ready : JoinReady c env m y k st b ids n)
    (pos : MemberPosition c env b.before y k b.starter start n)
    {q : Place} (apart : OutsideFootprint c env start m y q) (ord : OrdinaryRoot q.root)
    (held : ∀ o, q.root = .state o → o ∈ b.starter.reach.holding) :
    PlaceAgrees b.before.store n.store q := by
  obtain ⟨bef, s, path, first, through, fresh, born, taken⟩ := pos.birth
  obtain ⟨_, _, _, _, _, _, _, step, rest⟩ := ready.wait.launch
  have tail := Reaches.step _ _ _ (.strand b.starter.id) step rest
  obtain ⟨t, _, control, agree⟩ := pos.control
  refine agree q ?_ ?_
  · unfold MemberRetained
    cases root : q.root with
    | frozen o => rw [root] at ord; exact False.elim ord
    | word o => rw [root] at ord; exact False.elim ord
    | _ => exact JoinInputs.storage_of ord (fun o h => by rw [← control.2.2.1]; exact held o h)
  · intro u v src pre move post away
    exact memberPlaceFrame C P c env u v src _
      (Lineage.append (path.tail (s := .strand s) first) pre) move
      (apart u v src pre move (Lineage.append post tail) away)

/-- No step outside the starter's subtree writes a place a child of the site
accesses, nor any place under it. -/
theorem footprint (facts : MemberFacts c env J V den T m)
    (ready : JoinReady c env m y k st b ids n)
    (pos : MemberPosition c env b.before y k b.starter start n)
    (avail : JoinAvailable c env T m y st b ids) (launched : JoinLaunch b ids n after)
    (pre : b.starter.id <+: b.frame.origin) {z : StrandId} (hz : z ∈ ids)
    {u : Machine P}
    (sources : ChildSources b ids z u)
    (locality : ∀ a, ChildOrdinaryAccess b z u a → ¬ OwnRoot z a.place.root →
      ∀ act name, a.place.root = .binding act name →
        ∀ x, IsContext m x → (x <+: b.starter.id ↔ x <+: act.1))
    {a : Access} (acc : ChildOrdinaryAccess b z u a) (covered : EnclosingCover V den u z a)
    (held : ∀ o, a.place.root = .state o → o ∈ b.starter.reach.holding) :
    OutsideFootprint c env start m y a.place := by
  obtain rfl : b.starter.id = y := pos.id
  obtain ⟨hist, reachStart, through, toStart, rest, tail⟩ := history facts ready pos
  have yz : b.starter.id <+: z := JoinStart.childPrefix launched pre hz
  by_cases own : ∃ act name, a.place.root = .binding act name ∧ OwnRoot z a.place.root
  · obtain ⟨act, name, hroot, ownz⟩ := own
    have ownY : b.starter.id <+: act.1 := by
      rw [hroot] at ownz
      exact ov_prefix_trans yz (ownBinding_prefix ownz)
    exact outside_covered (Ordinary.privateBinding hist ownY name)
      (ov_covers_iff.mpr ⟨hroot, ⟨_, rfl⟩⟩)
  · have path := Ordinary.onPath facts (Ordinary.advances facts ready.live)
    have reachEq : ∀ p, b.starter.reached p = st.reached p := by
      intro p
      unfold Strand.reached
      rw [avail.reach]
    have sel : Ordinary.Selected V den start m u b.starter.id st a :=
      ⟨fun x hx => sources.members x (path.members start b.start reachStart toStart rest x hx),
        cover_of_child covered yz,
        by
          rcases sources.own a acc.1 acc.2.1 with ownz | ⟨p, hp⟩
          · exact .inr (ownRoot_of_prefix ownz yz)
          · exact .inl ⟨p, by rw [hp.trans (reachEq p)]; exact ov_covers_refl _⟩,
        fun act name hroot => by
          by_cases ownz : OwnRoot z a.place.root
          · exact absurd ⟨act, name, hroot, ownz⟩ own
          · exact locality a acc ownz act name hroot,
        acc.2.1,
        fun o hroot => by
          rw [avail.reach]
          exact held o hroot⟩
    exact Ordinary.protect facts path hist sel

end JoinLaunchInputs

/-- #1597. Before any child is replayed, the isolated launch agrees with the
actual one at every ordinary access of a child's return outside its copies. -/
theorem memberJoinLaunchInputs : MemberJoinLaunchInputs := by
  intro sources locality C P Q _ c env J V den T m y k st b ids n start
    after next t ctx z hz child key u pos a acc
  have src := sources C P Q c env J V den T m y k st b ids n start after next t ctx z hz
    child key u pos
  have loc := locality C P Q c env J V den T m y k st b ids n start after next t ctx z hz
    child key u pos
  obtain ⟨starts, firsts, pre⟩ := Launch.launchStart memberFactsRestrict memberPlacesStable
    ctx.facts ctx.ready.wait ctx.paused ctx.launch
  by_cases first : ∃ z' ∈ ids, ∃ name, a.place.root = .binding (z', 0) name
  · obtain ⟨z', hz', name, hroot⟩ := first
    have same : z' = z := by
      by_cases eq : z' = z
      · exact eq
      · exact (src.siblings a acc.1 acc.2.1 z' hz' eq
          (by rw [hroot]; exact JoinInputs.ownBinding z' 0 name)).elim
    rw [same] at hroot
    have noCopy : ∀ i, i < b.cells.length → name ≠ copyName i := by
      intro i hi eq
      exact acc.2.2 i hi (by rw [hroot, eq]; rfl)
    obtain ⟨atRoot, inAfter, inStart⟩ := firsts z hz name noCopy
    refine PlaceFrame.by_root ?_ (by rw [hroot]; exact atRoot)
    rw [hroot]
    exact (List.contains_iff_mem.mpr inAfter).trans (List.contains_iff_mem.mpr inStart).symm
  · have away : ∀ z' ∈ ids, ∀ name, a.place.root ≠ .binding (z', 0) name :=
      fun z' hz' name h => first ⟨z', hz', name, h⟩
    by_cases born : ∃ o, a.place.root = .state o ∧ o ∉ b.starter.reach.holding
    · -- The child created this object: neither launch has its state.
      obtain ⟨o, root, nothing⟩ := born
      have mine : z <+: o.1 := ((src.held a acc.1 o root).resolve_left nothing).1
      exact JoinInputs.createdAgrees ctx JoinPrefix.launch hz hz mine root
    · have held : ∀ o, a.place.root = .state o → o ∈ b.starter.reach.holding :=
        fun o root => Classical.byContradiction fun nothing => born ⟨o, root, nothing⟩
      refine starts a.place away ?_
      have fp := JoinLaunchInputs.footprint ctx.facts ctx.ready ctx.paused ctx.available
        ctx.launched pre hz src loc acc (JoinLaunchInputs.childCovered ctx hz pos src acc.1) held
      intro q hq
      have rq : q.root = a.place.root := (ov_covers_iff.mp hq).1
      exact JoinLaunchInputs.pauseAgrees ctx.ready ctx.paused
        (JoinLaunchInputs.outside_covered fp hq) (by rw [rq]; exact acc.2.1)
        (fun o h => held o (by rw [← rq]; exact h))

end Kernel
