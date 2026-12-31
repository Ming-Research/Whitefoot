module

public import Whitefoot.ConcurrencyProof.BorrowOrder
public import Whitefoot.ConcurrencyProof.JoinAvailable
public import Whitefoot.ConcurrencyProof.MemberWords

/-!
# A step uses no object that the step before it created (#1958)

Of two steps in turn by separated strands (`MemberStands.InTurn`), the later
uses only objects that existed before the earlier one, or that it creates
itself. An object's first handle is where the creating step wrote it or in a
binding of an activation that step began. The later step reads and writes no
such place (`InTurn.noNew`), so it selects no handle of the object
(`InTurn.selects_old`). Where it reads a frozen value by a borrow, no handle is
read. The views around the two strands then keep the first step from the place
of the route's first handle (`InTurn.routeSpared`, `InTurn.keptOld`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberCleanup MemberWords

namespace MemberFresh

variable {C P : Type} [Code C P] {c : C} {env : Env} {u m n m₁ N : Machine P}
  {src : StepSource} {s t : StrandId} {o : ObjId} {e : Event} {a : Access}

theorem stored_there (owned : StoredHandlesLive u) {p : Place} {h : Held} (get : u.store.get? p = some h)
    (has : o ∈ h.handleList) : ∃ ob, u.obj? o = some ob ∧ ob.live = true := by
  obtain ⟨w, stored, contains⟩ := Store.handleAtRoot get has
  exact owned _ stored o contains

/-- A strand accesses no binding of an activation that a step of a strand
separated from it begins. -/
theorem begunApart {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
    (facts : MemberFacts c env J V den T N) (reach : Reaches c env (Machine.start c) m)
    (first : stepAt c env m src = some m₁) (sides : Sides m src.concerns t) (keeps : Keeps m N)
    (he : e ∈ N.trace.toList) (es : e.strand = t) (under : t <+: e.origin) (kind : e.kind = .access a)
    {act : ActId} {name : String} (root : a.place.root = .binding act name) (old : act ∉ m.store.acts) :
    act ∉ m₁.store.acts := by
  intro new
  obtain ⟨x, hx⟩ := sides.left
  have owner := ownerOf reach hx
  have origin := begun_origin reach first old new
  have below : m.originOf src.concerns <+: act.1 := by
    rcases origin with eq | ⟨q, eq, _⟩
    · rw [eq]
      exact List.prefix_refl _
    · exact ⟨[q], eq.symm⟩
  rcases side facts keeps sides.apart he es under kind root with
    ⟨d, _, ⟨y, hy, _⟩, sep, iso⟩ | ⟨w, v, _, pre, _, no⟩
  · refine sep ⟨fun left => iso.mpr (Lineage.chain left (Lineage.chain owner.under below)), fun right => ?_⟩
    have inside := iso.mp right
    rcases origin with eq | ⟨q, eq, fresh⟩
    · rw [eq] at inside
      exact owner.longest d ⟨y, hy⟩ inside
    · rw [eq] at inside
      rcases lastChild inside with h | h
      · exact owner.longest d ⟨y, hy⟩ h
      · exact absurd ⟨y, by rw [eq, ← h]; exact hy⟩ fresh
  · exact no (Lineage.chain pre (Lineage.chain owner.under below))

end MemberFresh

namespace MemberStands.InTurn

open MemberFresh

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n m₁ m₂ : Machine P}
  {src src' : StepSource} {o : ObjId} {y : Strand P} {f : Frame P} {source : Place → Prop}
  {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {R : CellDomain}
  (T : InTurn c env m m₁ n m₂ src src')
include T

theorem rest : Rest m₁ n := by
  obtain ⟨y, look⟩ := T.sides.right
  obtain ⟨_, _, mv⟩ := moves T.start T.first T.live
  exact (cleanupRests T.handles T.path T.reach₁ (mv.adds.kept _ _ (Ne.symm T.ne) look)).1

theorem owned {u : Machine P} (reach : Reaches c env.unordered (Machine.start c) u) : StoredHandlesLive u :=
  (T.handles env.unordered u (.refl _) reach).owed.live

theorem keeps : Keeps m m₂ :=
  (keepsStep T.start T.first T.live).trans
    ((keepsCleanup T.path T.reach₁).trans (keepsStep T.reachN T.second T.live'))

/-- An event of the second step is one of the trace, made by its strand. -/
theorem eventAfter {e : Event} (he : e ∈ stepEvents n m₂) {a : Access} (kind : e.kind = .access a) :
    e ∈ m₂.trace.toList ∧ e.strand = src'.concerns ∧ src'.concerns <+: e.origin := by
  rcases StepEvents.source T.second he with ⟨es, eo, x, hx⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, es, by rw [eo]; exact (ownerOf T.reachN hx).under⟩
  · rw [kind] at other
    cases other

/-- What the two steps use of the statements about the execution. -/
structure Uses (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q) (R : CellDomain)
    (m m₂ : Machine P) (s t : StrandId) : Prop where
  atomic : AtomicExclusive
  moves : HandlesMove
  facts : MemberFacts c env.unordered J V den R m₂
  receives : ∀ u : Machine P, Reaches c env.unordered (Machine.start c) u → Receives u
  quiet : Quiet m s ∨ Quiet m t

variable (U : Uses c env J V den R m m₂ src.concerns src'.concerns)
include U

/-- A place that holds a handle of an object without a record before the first
step is one that step wrote at or above, or a binding of an activation it
began. -/
theorem placed (absent : m.obj? o = none) {q : Place} (held : n.heldAt o (.place q) = true) :
    (∃ d ∈ stepEvents m m₁, ∃ b, d.kind = .access b ∧ b.writes = true ∧ b.place.covers q = true) ∨
      ∃ act name, q.root = .binding act name ∧ act ∉ m.store.acts ∧ act ∈ m₁.store.acts := by
  have get : n.store.get? q = some (.owned (.handle o)) := of_decide_eq_true held
  have same : n.store.root? q.root = m₁.store.root? q.root := by
    rcases T.rest.gone q.root with same | gone
    · exact same
    · rw [FrameStep.get?_of_root?_none gone] at get
      cases get
  have get₁ : m₁.store.get? q = some (.owned (.handle o)) :=
    (FrameStep.get?_of_root (t := m₁.store) (t' := n.store) (q := q) same).symm.trans get
  have self : o ∈ Held.handleList (.owned (.handle o)) := List.mem_singleton.mpr rfl
  obtain ⟨ob, found, live⟩ := stored_there (T.owned T.reach₁) get₁ self
  rcases (U.moves C P c env.unordered m m₁ src T.start T.first (T.good m T.start).counted
    (T.good m₁ T.reach₁).counted o).1 (HandleOrder.live_of_there found live) (.place q)
    (show m₁.heldAt o (.place q) = true from decide_eq_true get₁) with old | put
  · obtain ⟨ob', found', _⟩ := stored_there (T.owned T.start)
      (show m.store.get? q = some (.owned (.handle o)) from of_decide_eq_true old) self
    rw [absent] at found'
    cases found'
  · simp only [Machine.puts, Bool.or_eq_true] at put
    rcases put with wrote | begun
    · obtain ⟨d, hd, wrote⟩ := List.any_eq_true.mp wrote
      split at wrote
      · rename_i b kb
        simp only [Bool.and_eq_true, beq_iff_eq] at wrote
        exact .inl ⟨d, hd, b, kb, by simp [Access.writes, wrote.1], wrote.2⟩
      · cases wrote
    · split at begun
      · rename_i act name r
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at begun
        exact .inr ⟨act, name, r, by simpa using begun.1, begun.2⟩
      · cases begun

/-- A place that holds a handle of an object without a record before the first
step overlaps no place that the second one accesses, where the two do not
write at its root what the other accesses. -/
theorem noNew (absent : m.obj? o = none) {q : Place} (held : n.heldAt o (.place q) = true)
    {e : Event} (he : e ∈ stepEvents n m₂) {a : Access} (kind : e.kind = .access a)
    (over : ∀ w : Place, w.covers q = true → w.overlaps a.place = true)
    (clash : ∀ d ∈ stepEvents m m₁, ∀ b, d.kind = .access b → b.place.root = q.root → b.overlaps a = true →
      b.writes = false) : False := by
  have at_ : a.place.root = q.root := by
    have := over q (by simp [Place.covers])
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact h.1
    · exact h.1.symm
  obtain ⟨mem, es, under⟩ := T.eventAfter he kind
  rcases T.placed U absent held with ⟨d, hd, b, kb, wrote, cov⟩ | ⟨act, name, r, old, new⟩
  · have reads := clash d hd b kb (HandleOrder.covers_root cov).symm (over _ cov)
    rw [wrote] at reads
    cases reads
  · exact begunApart U.facts T.start T.first T.sides T.keeps mem es under kind (at_.trans r) old new

theorem faith₁ : RowsStayLocalIn c env.unordered m₁ :=
  (MemberRestriction.faithful ⟨T.reach₁, reaches_append T.path.reaches
    (.step _ _ _ _ T.second (.refl _))⟩ U.facts.faithful).stayLocal

omit U in
theorem keepsMid : Keeps m n :=
  (keepsStep T.start T.first T.live).trans (keepsCleanup T.path T.reach₁)

/-- The first step writes no place that holds a binding or a state from which
the second strand keeps an object alive by a borrow. Where the two strands run
under two siblings, the views keep the write from the place. A context apart
has none of the binding, and two contexts reach no common state. -/
theorem routeSpared {p : Place}
    (layers : FrozenBorrow.Order.Layers c env.unordered V den m₂ (n.originOf src'.concerns) p)
    (base : (∃ act name, p.root = .binding act name ∧ Ordinary.Same n src'.concerns act.1) ∨
      ∃ u x, p.root = .state u ∧ n.strand? src'.concerns = some x ∧ u ∈ x.reach.holding)
    {e : Event} (he : e ∈ stepEvents m m₁) {a : Access} (kind : e.kind = .access a) (write : a.writes = true) :
    a.place.covers p = false := by
  refine Bool.eq_false_iff.mpr fun over => ?_
  have same : p.root = a.place.root := (ov_covers_iff.mp over).1
  have keep := keepsStep T.reachN T.second T.live'
  obtain ⟨i, hi⟩ : ∃ i : Nat, m₂.trace[i]? = some e := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem
      (((keepsCleanup T.path T.reach₁).trans keep).trace.subset (List.mem_of_mem_drop he))
    exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩
  obtain ⟨es, eo⟩ : e.strand = src.concerns ∧ e.origin = m.originOf src.concerns := by
    rcases StepEvents.source T.first he with ⟨es, eo, _⟩ | ⟨_, v, other⟩
    · exact ⟨es, eo⟩
    · rw [kind] at other
      cases other
  have faithful := U.facts.faithful
  have siblings (program : m₂.objectReleaseAt i = false)
      (two : ∃ w v, Siblings m w v ∧ w <+: src.concerns ∧ v <+: src'.concerns) : False := by
    obtain ⟨w, v, ⟨k, k', hk, hk', taken, taken', origin, site, index⟩, pre, pre'⟩ := two
    have apart : Apart m₂ (n.originOf src'.concerns) e.origin := by
      refine ⟨k', k, ⟨v, ?_, T.keeps.members _ hk'⟩, ⟨w, ?_, T.keeps.members _ hk⟩, taken', taken, origin.symm,
        site.symm, index.symm⟩
      · exact Lineage.chain pre' (ObjectPlaces.originAlong (env' := env) T.reachN (.refl _) _)
      · rw [eo]
        exact Lineage.chain pre (ObjectPlaces.originAlong (env' := env) T.start (.refl _) _)
    have clear := FrozenBorrow.Order.sibling ⟨T.reach₂, U.facts.separation, faithful.positions, faithful.sites,
      U.facts.permitted, faithful.names⟩ layers hi kind write program
      (fun z l mem tk sub => faithful.covered i e a z l hi kind program mem tk sub) apart
    rw [over] at clear
    cases clear
  rcases base with ⟨act, name, root, loc⟩ | ⟨u, x, root, look, holds⟩
  · have at_ := same.symm.trans root
    rcases T.sides.apart with ⟨d, ne, ⟨y, hy, no⟩, sep⟩ | two
    · obtain ⟨y₂, hy₂, same₂, _⟩ := T.keeps.records _ _ hy
      obtain ⟨y₁, hy₁, same₁, _⟩ := T.keepsMid.records _ _ hy
      have iso := startedStrandIsolated C P c env.unordered m₂ U.facts.values U.facts.reached faithful.stayLocal
        d e a act.1 act.2 name ne ⟨y₂, hy₂, same₂.member.trans no⟩
        (by rw [← Array.getElem?_toList] at hi; exact List.mem_of_getElem? hi) kind at_
      rw [es] at iso
      exact sep (iso.trans (loc d ⟨y₁, hy₁, same₁.member.trans no⟩).symm)
    · exact siblings (noRelease hi kind (by simp [Machine.cleanupObject?, at_])) two
  · have at_ := same.symm.trans root
    obtain ⟨_, y', look', after, active, _⟩ := T.record look
    have before := earlier (t := src'.concerns) T.start T.first T.live
      (stateUse T.start T.first (U.receives m T.start) he kind at_)
    have later : Stands m src'.concerns src.concerns u False False :=
      .held look' active (by rw [← after.reach]; exact holds)
    have good := T.good m T.start
    have met : Meet m src.concerns src'.concerns u (m₁.obj? u ≠ none) (Owing m src u) False False := by
      rcases U.quiet with q | q
      · exact meet good T.sides q before later
      · exact (meet good T.sides.symm q later before).symm
    cases met with
    | fresh _ _ no => exact no
    | owed _ _ no => exact no
    | held _ look look' active active' holds holds' =>
      obtain ⟨h, hh, own, under, under'⟩ := commonHolder U.atomic T.start look look' active active' holds holds'
      obtain ⟨ob, found, live⟩ := T.lives hh own under under'
      exact siblings (noRelease hi kind (by simp [Machine.cleanupObject?, at_, found, live]))
        (heldSiblings T.start T.sides under under')

omit U in
/-- The first step begins no activation whose binding is one the second strand
keeps an object alive from. -/
theorem routeBegun {act : ActId} (loc : Ordinary.Same n src'.concerns act.1)
    (near : act.1 <+: n.originOf src'.concerns) (old : act ∉ m.store.acts) : act ∉ m₁.store.acts := by
  intro new
  obtain ⟨x, hx⟩ := T.sides.left
  have owner := ownerOf T.start hx
  have origin := begun_origin T.start T.first old new
  have below : m.originOf src.concerns <+: act.1 := by
    rcases origin with eq | ⟨q, eq, _⟩
    · rw [eq]
      exact List.prefix_refl _
    · exact ⟨[q], eq.symm⟩
  rcases T.sides.apart with ⟨d, _, ⟨y, hy, no⟩, sep⟩ | ⟨w, v, siblings, pre, pre'⟩
  · obtain ⟨y₁, hy₁, same₁, _⟩ := T.keepsMid.records _ _ hy
    have iso := loc d ⟨y₁, hy₁, same₁.member.trans no⟩
    refine sep ⟨fun left => iso.mpr (Lineage.chain left (Lineage.chain owner.under below)), fun right => ?_⟩
    have inside := iso.mp right
    rcases origin with eq | ⟨q, eq, fresh⟩
    · rw [eq] at inside
      exact owner.longest d ⟨y, hy⟩ inside
    · rw [eq] at inside
      rcases lastChild inside with h | h
      · exact owner.longest d ⟨y, hy⟩ h
      · exact absurd ⟨y, by rw [eq, ← h]; exact hy⟩ fresh
  · obtain ⟨k, k', hk, hk', taken, taken', origin, site, index⟩ := siblings
    obtain ⟨o', i', j', eq, eq', no⟩ := taken_edges T.start hk hk' taken taken' origin site index
    have left := Lineage.chain pre (Lineage.chain owner.under (Lineage.chain below near))
    have right := Lineage.chain pre' (ObjectPlaces.originAlong (env' := env) T.reachN (.refl _) src'.concerns)
    rw [eq] at left
    rw [eq'] at right
    exact no (one_edge left right)

omit U in
/-- What a frozen value holds at the second step it held when it was created,
so its handles are of objects no newer. -/
theorem storedOld {i : ObjId} {p : Place} {h : Held} (root : p.root = .frozen i) (alive : n.liveAt i = true)
    (get : n.store.get? p = some h) (has : o ∈ h.handleList) (old : m.obj? i ≠ none) : m.obj? o ≠ none := by
  obtain ⟨ob, found, live⟩ := HandleOrder.there_of_live alive
  have same : n.store.root? (.frozen i) = m.store.root? (.frozen i) :=
    frozenRootKept C P c env.unordered env.unordered m m n i T.start (.refl _) T.between old
      (by simp [found, live])
  have get' : m.store.get? p = some h :=
    (FrameStep.get?_of_root (t := m.store) (t' := n.store) (q := p) (by rw [root]; exact same)).symm.trans get
  obtain ⟨ob', found', _⟩ := stored_there (T.owned T.start) get' has
  rw [found']
  simp

omit U in
/-- `storedOld` along a route whose first object is no newer. -/
theorem routeOld {ls : List FrozenBorrow.Link} (chain : FrozenBorrow.Chain ls o) :
    (∀ l ∈ ls, l.atStore n.store ∧ n.liveAt l.obj = true) →
    (∀ l ∈ ls, ((∃ act x, l.place.root = .binding act x) ∨ ∃ u, l.place.root = .state u) →
      m.obj? l.obj ≠ none) → m.obj? o ≠ none := by
  induction chain with
  | first l base => exact fun _ first => first l List.mem_cons_self base
  | inner l outer root ih =>
    intro links first
    obtain ⟨x, mem, eq⟩ := outer.last
    have alive := (links x (List.mem_cons_of_mem _ mem)).2
    rw [eq] at alive
    exact T.storedOld root alive (links l List.mem_cons_self).1
      (List.mem_cons_self : l.obj ∈ (Held.owned (.handle l.obj)).handleList)
      (ih (fun y h => links y (List.mem_cons_of_mem _ h)) fun y h => first y (List.mem_cons_of_mem _ h))

/-- An object that the second strand keeps alive by a borrow existed before
the first step. -/
theorem keptOld (keeps : FrozenBorrow.Order.Supported c env.unordered V den m₂ n src'.concerns o) :
    m.obj? o ≠ none := by
  obtain ⟨ls, route, layers⟩ := keeps
  refine T.routeOld route.path.chain route.path.links fun l mem base absent => ?_
  have held : n.heldAt l.obj (.place l.place) = true := decide_eq_true (route.path.links l mem).1
  rcases T.placed U absent held with ⟨d, hd, b, kb, wrote, cov⟩ | ⟨act, name, root, old, new⟩
  · have clear := T.routeSpared U (layers l mem base) (by
      rcases base with ⟨act, x, root⟩ | ⟨u, root⟩
      · exact .inl ⟨act, x, root, (route.origin l mem).localRoot act x root⟩
      · obtain ⟨x, look, _, holds⟩ := route.holding l mem u root
        exact .inr ⟨u, x, root, look, holds⟩) hd kb wrote
    rw [cov] at clear
    cases clear
  · have origin := route.origin l mem
    exact T.routeBegun (origin.localRoot act name root) (origin.near act name root) old new

/-- An object whose handle the second step selects existed before the
first. -/
theorem selects_old
    (sel : SelectsHandle (FrozenBorrow.Order.Supported c env.unordered V den m₂ n src'.concerns) n.store y f source o)
    (reads : Reads n m₂ source)
    (links : ∀ p i, source p → p.root = .frozen i → n.liveAt i = true) : m.obj? o ≠ none := by
  induction sel with
  | @selected p h o from' _ get has root =>
    intro absent
    obtain ⟨q, cov, held⟩ := HandlePlaces.handle_place get has
    obtain ⟨e, he, kind⟩ := reads p from'
    have eq := HandleOrder.covers_root cov
    have at_ : e.kind = .access { kind := .read, place := p } := kind
    refine T.noNew U absent held he kind (fun w covers => JoinProtection.overlapsOfCommon covers cov)
      fun d hd b kb rb over => ?_
    rcases root with ⟨act, name, r⟩ | ⟨i, r, _⟩
    · exact (bindingsInTurn U.facts T.start T.first T.live T.path T.second T.live' T.ne T.sides.apart hd he
        kb at_ (by rw [rb, eq, r]; trivial) over).1
    · exact (T.states U.atomic U.facts U.receives U.quiet hd he kb at_ (rb.trans (eq.trans r)) r over).1
  | @frozen i p h o _ from' root get has ih => exact T.storedOld root (links p i from' root) get has ih
  | @field i p h o here from' root get has =>
    exact T.storedOld root (links p i from' root) get has (T.keptOld U here)

/-- A frozen value or word that the second step accesses, other than to clean
it up, is of an object that existed before the first, or that the second
creates. -/
theorem valueOld {e : Event} (he : e ∈ stepEvents n m₂) {a : Access} (kind : e.kind = .access a)
    (root : a.place.root = .frozen o) : m.obj? o ≠ none ∨ n.obj? o = none := by
  cases valueUse T.reachN T.second U.facts.faithful.stayLocal U.facts.faithful.layered T.own' he kind (.inl root) with
  | made _ absent _ => exact .inr absent
  | selected _ _ sel reads links =>
    exact .inl (sel.elim (fun sel => T.selects_old U sel reads links) fun keeps => T.keptOld U keeps.2)
  | guard _ _ _ source => simp [Machine.guardWordSource, root] at source

/-- The two steps access one frozen value only to read. -/
theorem frozen {e e' : Event} (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents n m₂) {a a' : Access} (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (root : a.place.root = .frozen o) (root' : a'.place.root = .frozen o) :
    a.writes = false ∧ a'.writes = false := by
  have faith := T.faith₁ U
  cases valueUse T.start T.first faith faith.keptBy T.own he kind (.inl root) with
  | made _ absent there =>
    rcases T.valueOld U he' kind' root' with old | none
    · exact absurd absent old
    · exact absurd none (HandlePlaces.stays T.reach₁ T.path.reaches there)
  | selected _ _ _ _ _ live _ frozen =>
    obtain ⟨ob, found, _⟩ := HandleOrder.there_of_live (HandleOrder.live_of_root live)
    cases valueUse T.reachN T.second U.facts.faithful.stayLocal U.facts.faithful.layered T.own' he' kind' (.inl root') with
    | made _ absent _ =>
      exact absurd absent (HandlePlaces.stays T.start T.between (by rw [found]; simp))
    | selected _ _ _ _ _ _ _ frozen' => exact ⟨frozen root, frozen' root'⟩
    | guard _ _ _ source => simp [Machine.guardWordSource, root'] at source
  | guard _ _ _ source => simp [Machine.guardWordSource, root] at source

end MemberStands.InTurn
end Kernel
