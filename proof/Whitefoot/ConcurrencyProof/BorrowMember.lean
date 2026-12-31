module

public import Whitefoot.ConcurrencyProof.BorrowCleanup
public import Whitefoot.ConcurrencyProof.MemberPlaces
public import Whitefoot.ConcurrencyProof.ReplayStorage

/-! # Prospective frozen paths at a member position

The first holder uses the enclosing launches. Each inside holder uses
the preceding object's lifetime. A reference inherited at birth need
not have produced an access to any of these holders.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {T : CellDomain}
  {m start n : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P}
  {bounds : MemberSite P → Frame P → List Place → Prop}
  {ls : List Link} {o : ObjId}

/-- Project only after fixing the route. The stored handle at return
is the last crossing of that very chain. -/
theorem Chain.returnStorage (chain : Chain ls o) {p : Place} {t : Strand P}
    (root : p.root = .frozen o) (links : ∀ l ∈ ls, l.atStore m.store) :
    ReplayStorageProof.ReturnStorage m t p := by
  obtain ⟨l, hl, eq⟩ := chain.last
  subst o
  simp only [ReplayStorageProof.ReturnStorage, root]
  exact ⟨l.place, .owned (.handle l.obj), links l hl, List.mem_cons_self⟩

theorem Source.returnStorage {ctx : Context P} {es store p route}
    (source : Source ctx es store p route o) :
    ReplayStorageProof.ReturnStorage ctx.machine ctx.strand p :=
  source.chain.1.returnStorage source.root fun l hl => (source.chain.2 l hl).1

theorem Protected.returnStorage {store h loan} (safe : Protected m store h loan)
    {idx : Nat} {d : Dependency} (occ : loan.others[idx]? = some d) (t : Strand P) :
    ReplayStorageProof.ReturnStorage m t d.place := by
  obtain ⟨⟨_, root, chain⟩, _, _, _, look⟩ := safe.dependencies d (List.mem_of_getElem? occ)
  exact chain.returnStorage root fun l hl => (look l hl).2.1

/-- Keep the agreed physical occurrence as well as the count. -/
def Link.agreed (l : Link) (m n : Machine P) : Prop :=
  PlaceAgrees m.store n.store l.place ∧ l.atStore m.store ∧
    ∃ ob, m.obj? l.obj = some ob ∧ ob.live = true ∧ 0 < ob.handles

private theorem transferLink (facts : MemberFacts c env J V den T m)
    (pos : MemberPosition c env m y k st start n) {l : Link}
    (get : l.atStore n.store) (same : PlaceAgrees m.store n.store l.place) :
    l.agreed m n := by
  have has : l.obj ∈ (Held.owned (.handle l.obj)).handleList := List.mem_cons_self
  exact ⟨same, (same.2 _ (ov_covers_refl _)).trans get,
    pos.handleOfAgreement facts same get has⟩

theorem Chain.agreement (chain : Chain ls o) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (links : ∀ l ∈ ls, l.atStore n.store ∧ n.liveRoot l.obj (.frozen l.obj) = true)
    (layers : ∀ l ∈ ls, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den bounds start m n y st l.place) :
    ∀ l ∈ ls, l.agreed m n := by
  induction chain with
  | first l base =>
    have ord : OrdinaryRoot l.place.root := by
      rcases base with ⟨_, _, root⟩ | ⟨_, root⟩ <;> rw [root] <;> trivial
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact transferLink facts pos (links _ List.mem_cons_self).1
      ((layers _ List.mem_cons_self ord).agrees facts hist pos)
  | @inner tail u l outer root ih =>
    have prior := ih (fun x hx => links x (List.mem_cons_of_mem _ hx))
      (fun x hx => layers x (List.mem_cons_of_mem _ hx))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · obtain ⟨container, hc, eq⟩ := outer.last
      subst u
      have live := (links container (List.mem_cons_of_mem _ hc)).2
      exact transferLink facts pos (links _ List.mem_cons_self).1
        (ObjectPlaces.frozenAgreement facts hist pos root live (prior container hc).2.2)
    · exact prior x mem

/-- Supply both the place and the lifetime used when replay pauses. -/
theorem Chain.field (chain : Chain ls o) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st) (pos : MemberPosition c env m y k st start n)
    (links : ∀ l ∈ ls, l.atStore n.store ∧ n.liveRoot l.obj (.frozen l.obj) = true)
    (layers : ∀ l ∈ ls, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den bounds start m n y st l.place)
    {p : Place} (root : p.root = .frozen o) :
    (∀ l ∈ ls, l.agreed m n) ∧ OutsidePreserves c env start m y p ∧
      ObjectRetained m n o ∧ PlaceAgrees m.store n.store p := by
  obtain ⟨x, hx, eq⟩ := chain.last
  subst o
  have same := chain.agreement facts hist pos links layers
  have actual := (same x hx).2.2
  have live := (links x hx).2
  refine ⟨same, ?_, ObjectRetained.of_handle actual live,
    ObjectPlaces.frozenAgreement facts hist pos root live actual⟩
  apply ObjectPlaces.frozenOutside (ObjectPlaces.stepLaw c) facts hist pos root live
  obtain ⟨ob, lookup, alive, _⟩ := actual
  simp [lookup, alive]

theorem Source.memberField {ctx : Context P} {es store p route}
    (source : Source ctx es store p route o) (res : Resources ctx.machine)
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start ctx.machine)
    (layers : ∀ l ∈ route.links o, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den bounds start m ctx.machine y st l.place) :
    (∀ l ∈ route.links o, l.agreed m ctx.machine) ∧ OutsidePreserves c env start m y p ∧
      ObjectRetained m ctx.machine o ∧ PlaceAgrees m.store ctx.machine.store p :=
  source.chain.1.field facts hist pos
    (fun l hl => ⟨(source.chain.2 l hl).1, source.allLive res l hl⟩) layers source.root

/-- Select by occurrence in the remaining dependencies, even if the
same place also occurs elsewhere in the list. -/
theorem Protected.memberField {store h loan} (safe : Protected n store h loan)
    (res : Resources n) {idx : Nat} {dep : Dependency} (occ : loan.others[idx]? = some dep)
    (facts : MemberFacts c env J V den T m) (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start n)
    (layers : ∀ l ∈ dep.links, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den bounds start m n y st l.place) :
    ∃ u, dep.place.root = .frozen u ∧ (∀ l ∈ dep.links, l.agreed m n) ∧
      OutsidePreserves c env start m y dep.place ∧ ObjectRetained m n u ∧
      PlaceAgrees m.store n.store dep.place := by
  have mem := List.mem_of_getElem? occ
  obtain ⟨⟨u, root, chain⟩, _, _, _, look⟩ := safe.dependencies dep mem
  exact ⟨u, root, chain.field facts hist pos
    (fun l hl => ⟨(look l hl).2.1, safe.live res mem hl⟩) layers root⟩

/-- Compare every occurrence of a borrowed operand at the final row
prefix. A nested read can use a different object from the borrowed one. -/
theorem Checked.memberLoan {ctx : Context P} {ev : Evaluation} {loan u bound}
    (checked : Checked ctx ev o) (via : ev.route.inherited o = some (loan, u, bound))
    (res : Resources ctx.machine) (facts : MemberFacts c env J V den T m)
    (hist : MemberHistory c env start m y k st)
    (pos : MemberPosition c env m y k st start ctx.machine)
    (selected : ∀ l ∈ ev.route.links o, OrdinaryRoot l.place.root →
      Ordinary.HolderLayers c env V den bounds start m ctx.machine y st l.place)
    (others : ∀ (idx : Nat) (d : Dependency), loan.others[idx]? = some d →
      ∀ l ∈ d.links, OrdinaryRoot l.place.root →
        Ordinary.HolderLayers c env V den bounds start m ctx.machine y st l.place) :
    let h := history ctx ev.use.prior
    loan.formedAt u ∧ loan.since ≤ bound ∧ Retained loan ev.use.store h ∧
      Protected ctx.machine ev.use.store h loan ∧
      (∀ l ∈ ev.route.links o, l.agreed m ctx.machine) ∧
      PlaceAgrees m.store ctx.machine.store ev.use.access.place ∧
      ObjectRetained m ctx.machine o ∧
      PlaceAgrees m.store ctx.machine.store loan.selected ∧
      ObjectRetained m ctx.machine u ∧
      ∀ (idx : Nat) (d : Dependency), loan.others[idx]? = some d →
        ∃ v, d.place.root = .frozen v ∧ (∀ l ∈ d.links, l.agreed m ctx.machine) ∧
          OutsidePreserves c env start m y d.place ∧ ObjectRetained m ctx.machine v ∧
          PlaceAgrees m.store ctx.machine.store d.place := by
  obtain ⟨formed, le, kept, safe⟩ := checked.source.inherited via
  obtain ⟨same, _, life, field⟩ := checked.source.memberField res facts hist pos selected
  have sub := Route.inherited_links via
  obtain ⟨_, _, oldLife, oldField⟩ := formed.1.field facts hist pos
    (fun l hl => ⟨(checked.source.chain.2 l (sub l hl)).1,
      checked.source.allLive res l (sub l hl)⟩)
    (fun l hl => selected l (sub l hl)) formed.2.2.2
  exact ⟨formed, le, kept, safe, same, field, life, oldField, oldLife,
    fun idx d occ => safe.memberField res occ facts hist pos (others idx d occ)⟩

end Kernel.FrozenBorrow
