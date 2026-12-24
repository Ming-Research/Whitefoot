import Whitefoot.ConcurrencyProof.MemberWords

/-!
# A step uses no object that the step before it created (#1958)

Of two steps in turn by separated strands (`MemberStands.InTurn`), the later
uses only objects that existed before the earlier one, or that it creates
itself. An object's first handle is where the creating step wrote it or in a
binding of an activation that step began. The later step reads and writes no
such place (`InTurn.noNew`), so it selects no handle of the object
(`InTurn.selects_old`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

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
theorem begunApart {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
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
  {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {R : Place → Owned → Prop}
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
structure Uses (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q) (R : Place → Owned → Prop)
    (m m₂ : Machine P) (s t : StrandId) : Prop where
  atomic : AtomicExclusive
  moves : HandlesMove
  facts : MemberFacts c env.unordered J V den R m₂
  receives : ∀ u : Machine P, Reaches c env.unordered (Machine.start c) u → Receives u
  quiet : Quiet m s ∨ Quiet m t

variable (U : Uses c env J V den R m m₂ src.concerns src'.concerns)
include U

/-- A binding or a state that holds a handle of an object without a record
before the first step overlaps no place that the second one accesses. -/
theorem noNew (absent : m.obj? o = none) {q : Place} (held : n.heldAt o (.place q) = true)
    (root : (∃ act name, q.root = .binding act name) ∨ ∃ t, q.root = .state t)
    {e : Event} (he : e ∈ stepEvents n m₂) {a : Access} (kind : e.kind = .access a) :
    ¬ ∀ w : Place, w.covers q = true → w.overlaps a.place = true := by
  intro over
  have same : n.store.root? q.root = m₁.store.root? q.root := by
    refine T.rest.store _ ?_ ?_ <;>
      · intro i h
        rcases root with ⟨_, _, r⟩ | ⟨_, r⟩ <;> cases r.symm.trans h
  have get : n.store.get? q = some (.owned (.handle o)) := of_decide_eq_true held
  have get₁ : m₁.store.get? q = some (.owned (.handle o)) := by
    rw [← FrameStep.get?_of_root same]
    exact get
  have self : o ∈ Held.handleList (.owned (.handle o)) := List.mem_singleton.mpr rfl
  obtain ⟨ob, found, live⟩ := stored_there (T.owned T.reach₁) get₁ self
  have at_ : a.place.root = q.root := by
    have := over q (by simp [Place.covers])
    simp only [Place.overlaps, Place.covers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact h.1.symm
    · exact h.1
  obtain ⟨mem, es, under⟩ := T.eventAfter he kind
  rcases (U.moves C P c env.unordered m m₁ src T.start T.first (T.good m T.start).counted
    (T.good m₁ T.reach₁).counted o).1 (HandleOrder.live_of_there found live) _ (decide_eq_true get₁) with old | put
  · obtain ⟨ob', found', _⟩ := stored_there (T.owned T.start) (of_decide_eq_true old) self
    rw [absent] at found'
    cases found'
  · simp only [Machine.puts, Bool.or_eq_true] at put
    rcases put with wrote | begun
    · obtain ⟨d, hd, wrote⟩ := List.any_eq_true.mp wrote
      split at wrote
      · rename_i b kb
        simp only [Bool.and_eq_true, beq_iff_eq] at wrote
        have over : b.overlaps a = true := over _ wrote.2
        have writes : b.writes = true := by simp [Access.writes, wrote.1]
        have rb : b.place.root = q.root := (HandleOrder.covers_root wrote.2).symm
        have reads : b.writes = false := by
          rcases root with ⟨act, name, r⟩ | ⟨t, r⟩
          · exact (bindingsInTurn U.facts T.start T.first T.live T.path T.second T.live' T.ne T.sides.apart hd he
              kb kind (by rw [rb, r]; trivial) over).1
          · exact (T.states U.atomic U.facts U.receives U.quiet hd he kb kind (rb.trans r) (at_.trans r) over).1
        rw [writes] at reads
        cases reads
      · cases wrote
    · rcases root with ⟨act, name, r⟩ | ⟨t, r⟩
      · simp only [r, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at begun
        refine begunApart U.facts T.start T.first T.sides T.keeps mem es under kind (at_.trans r) ?_ begun.2
        simpa using begun.1
      · simp [r] at begun

/-- An object whose handle the second step selects existed before the
first. -/
theorem selects_old (sel : SelectsHandle n.store y f source o) (reads : Reads n m₂ source)
    (links : ∀ p i, source p → p.root = .frozen i → n.liveAt i = true) : m.obj? o ≠ none := by
  induction sel with
  | @selected p h o from' _ get has root =>
    intro absent
    obtain ⟨q, cov, held⟩ := HandlePlaces.handle_place get has
    obtain ⟨e, he, kind⟩ := reads p from'
    have eq := HandleOrder.covers_root cov
    refine T.noNew U absent held ?_ he kind fun w covers => JoinAvailable.overlapsOfCommon covers cov
    rcases root with ⟨act, name, r⟩ | ⟨i, r, _⟩
    · exact .inl ⟨act, name, eq.trans r⟩
    · exact .inr ⟨i, eq.trans r⟩
  | @frozen i p h o _ from' root get has ih =>
    obtain ⟨ob, found, live⟩ := HandleOrder.there_of_live (links p i from' root)
    have same : n.store.root? (.frozen i) = m.store.root? (.frozen i) :=
      frozenRootKept C P c env.unordered env.unordered m m n i T.start (.refl _) T.between ih
        (by simp [found, live])
    have get' : m.store.get? p = some h := by
      rw [← FrameStep.get?_of_root (by rw [root]; exact same)]
      exact get
    obtain ⟨ob', found', _⟩ := stored_there (T.owned T.start) get' has
    rw [found']
    simp

/-- A frozen value or word that the second step accesses, other than to clean
it up, is of an object that existed before the first, or that the second
creates. -/
theorem valueOld {e : Event} (he : e ∈ stepEvents n m₂) {a : Access} (kind : e.kind = .access a)
    (root : a.place.root = .frozen o) : m.obj? o ≠ none ∨ n.obj? o = none := by
  cases valueUse T.reachN T.second U.facts.faithful.stayLocal T.own' he kind (.inl root) with
  | made _ absent _ => exact .inr absent
  | selected _ _ sel reads links => exact .inl (T.selects_old U sel reads links)
  | guard _ _ _ source => simp [Machine.guardWordSource, root] at source

/-- The two steps access one frozen value only to read. -/
theorem frozen (own : m.sourceCleans src = false) {e e' : Event} (he : e ∈ stepEvents m m₁)
    (he' : e' ∈ stepEvents n m₂) {a a' : Access} (kind : e.kind = .access a) (kind' : e'.kind = .access a')
    (root : a.place.root = .frozen o) (root' : a'.place.root = .frozen o) :
    a.writes = false ∧ a'.writes = false := by
  have faith := (MemberRestriction.faithful ⟨T.reach₁, reaches_append T.path.reaches
    (.step _ _ _ _ T.second (.refl _))⟩ U.facts.faithful).stayLocal
  cases valueUse T.start T.first faith own he kind (.inl root) with
  | made _ absent there =>
    rcases T.valueOld U he' kind' root' with old | none
    · exact absurd absent old
    · exact absurd none (HandlePlaces.stays T.reach₁ T.path.reaches there)
  | selected _ _ _ _ _ live _ frozen =>
    obtain ⟨ob, found, _⟩ := HandleOrder.there_of_live (HandleOrder.live_of_root live)
    cases valueUse T.reachN T.second U.facts.faithful.stayLocal T.own' he' kind' (.inl root') with
    | made _ absent _ =>
      exact absurd absent (HandlePlaces.stays T.start T.between (by rw [found]; simp))
    | selected _ _ _ _ _ _ _ frozen' => exact ⟨frozen root, frozen' root'⟩
    | guard _ _ _ source => simp [Machine.guardWordSource, root'] at source
  | guard _ _ _ source => simp [Machine.guardWordSource, root] at source

end MemberStands.InTurn
end Kernel
