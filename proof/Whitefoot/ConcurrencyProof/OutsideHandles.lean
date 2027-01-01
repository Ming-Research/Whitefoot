module

public import Whitefoot.ConcurrencyProof.ChildObjectEvents
public import Whitefoot.ConcurrencyProof.JoinFrozen
public import Whitefoot.ConcurrencyProof.JoinLaunchInputs
public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.StarterPlaces

/-! # A member ends no handle of a shared object stored outside it

`membersEndNoOutsideShared_of` proves `MembersEndNoOutsideShared`
(`Concurrency.lean`) at a reached machine from the member premises, the two
premises on views (`ViewsTellHandles`, `LaunchValuesCovered`) and the two on
where handles come from (`HandlesNotMade`, `CreationsListHandles`).

A program access of a member that writes a place outside it is covered by an
access of its view, and `writesHandle` bars a member with such an access
where the place holds a handle of a shared object. What is left is the
release after an object's end of life, which the view does not cover: it
consumes the state of an object whose last handle the strand has just ended,
so no handle of the object is left. Along the execution from the member's
launch, each shared object created outside the member that has a handle in a
place of the member's has another, in a place outside the member that no other
strand writes (`Guarded.shield`): the place a member's share read it from. So
no strand below the member ends the last handle of such an object
(`Guarded.quiet`), and it releases no state but that of an object it created
or its context holds.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace OutsideHandles

open HandleLeaves (count_lt below)
open BesideObjects (Beside Turn held_open kinds_step)
open OwnedCleanup (recorded_passed live_passed kind_of_some kind_some kind_unique)
open RootChanges (KindIs)
open StarterPlaces
open StrandCount (hands)

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {T : CellDomain} {m u v w start : Machine P} {src : StepSource} {y : StrandId} {k : MemberKey}
  {x st : Strand P} {hz : List ObjId} {o : ObjId}

theorem ownBinding {act : ActId} {name : String} : OwnRoot y (.binding act name) ↔ y <+: act.1 :=
  List.isPrefixOf_iff_prefix

theorem ownState {t : ObjId} : OwnRoot y (.state t) ↔ y <+: t.1 :=
  List.isPrefixOf_iff_prefix

/-- An object whose state is in the store has a record. -/
theorem state_there (reach : Reaches c env (Machine.start c) u) {t : ObjId} {p : Place}
    (leaf : HandleLeaves.Leaf u.store o p) (root : p.root = .state t) : u.obj? t ≠ none := by
  intro gone
  obtain ⟨_, some_, _⟩ := rel_get?_owned leaf
  have empty := ((ObjectPlaces.reachedState (o := t) (ObjectPlaces.stepLaw c) reach).2
    ((ObjectPlaces.life_none u t).mpr gone)).2
  rw [root, empty] at some_
  cases some_

/-- The step that creates an object gives it the origin it runs at. -/
theorem created (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (gone : u.obj? o = none) (here : v.obj? o ≠ none) : o.1 = u.originOf src.concerns :=
  ((objectRootSteps C P c env env u u v src o reach (.refl _) step).2.2.1 gone here).1

/-! ## One step below a member -/

/-- A step to the unended `v` of an unfinished strand below member `y`. The
strand owes no end of life of a shared object created outside the member, and
releases the state of one only where its statement holds it. -/
structure Inner (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (u v : Machine P) (src : StepSource) (x : Strand P) (y : StrandId)
    (k : MemberKey) : Prop where
  given : Premised c env J V den T v
  openEnd : v.ended = none
  reach : Reaches c env (Machine.start c) u
  step : stepAt c env u src = some v
  taken : Lineage.Taken u y k
  look : u.strand? src.concerns = some x
  active : x.completed = false
  below : y <+: x.id
  quiet : ∀ o : ObjId, ¬ y <+: o.1 →
    (∀ r, Pending.endOfLife o r ∈ x.pending → ¬ KindIs u o .shared) ∧
      ∀ p f, Pending.release p f ∈ x.pending → p.root = .state o → o ∈ x.reach.holding

namespace Inner
variable (h : Inner c env J V den T u v src x y k)
include h

theorem path : PassesThrough c env v u := ⟨h.reach, .step _ _ _ _ h.step (.refl _)⟩

theorem past : PassesThrough c env v v := ⟨h.reach.tail h.step, .refl _⟩

theorem state : Lineage.State c env v u := (h.given.steps h.openEnd).state h.path

theorem adv : Ordinary.Advances c env v := Ordinary.advances h.given.facts h.openEnd

theorem move : Ordinary.Move v u v src.concerns :=
  h.adv v u v src h.reach h.step (.refl _) (Ordinary.stateAlong h.adv h.path)
    (Ordinary.compatibleAlong h.adv v h.past)

theorem self : u.strand? x.id = some x := Lineage.lookupSelf h.look

theorem origin : y <+: u.originOf src.concerns := by
  rw [ChildWrites.found_origin h.look]
  exact ov_prefix_trans h.below (h.state.get h.look).owner.under

/-- What the strand's statement holds is alive after the step: a context
above the strand holds it, and the step leaves that context as it was. -/
theorem held_alive (held : o ∈ x.reach.holding) : HeldLive.Alive v o := by
  obtain ⟨isMember, _⟩ := climbed h.state h.taken h.self h.active h.below
  obtain ⟨r, hr, _, own⟩ := h.state.holder h.self h.active o held
  have lookR := (Ordinary.stateAlong h.adv h.path).index.lookup r hr
  have ne : r.id ≠ src.concerns := fun eq => by
    rw [eq, h.look] at lookR
    cases lookR
    rw [(h.state.get h.look).empty isMember] at own
    cases own
  have same : v.strand? r.id = u.strand? r.id := Classical.byContradiction fun changed => by
    have none_ := ((frameRecords C P c env u v src h.reach h.step).1 r.id ne changed).1
    rw [lookR] at none_
    cases none_
  exact HeldLive.All.passed h.given.facts.faithful.counted h.past r
    (List.mem_of_find?_eq_some (same.trans lookR)) o (.inl own)

/-- The step writes and consumes no place outside the member that holds a
handle of a shared object. -/
theorem no_write {e : Event} (he : e ∈ stepEvents u v) {a : Access} (kind : e.kind = .access a)
    (writes : a.writes = true) (far : ¬ OwnRoot y a.place.root) {q : Place} (over : a.place.overlaps q = true)
    (leaf : HandleLeaves.Leaf u.store o q) (shared : KindIs u o .shared) : False := by
  have next := h.given.steps h.openEnd u v src h.reach h.step (.refl _) h.state
  obtain ⟨x', look', _, log⟩ := h.move.trace
  obtain rfl : x = x' := Option.some.inj (h.look.symm.trans look')
  obtain ⟨_, origin, allowed⟩ := log.events he
  rw [kind] at allowed
  have issued : Ordinary.Issued v u x a.place := allowed.2 writes
  have inside : y <+: e.origin := by
    rw [origin]
    exact h.origin
  obtain ⟨i, le, record⟩ := JoinSiblingsApart.mem_stepEvents he
  have listed : (y, k) ∈ v.members := next.records _ h.taken.1
  have root := JoinFrozen.overlaps_root over
  obtain ⟨_, s, lookY, liveY, _, _⟩ := climbed h.state h.taken h.self h.active h.below
  cases rel : v.objectReleaseAt i with
  | false =>
    obtain ⟨_, a', hw, own, wr, at_⟩ :=
      ((h.given.facts.faithful.covered i e a y k record kind rel listed h.taken.2 inside).ofWrite writes).resolve_left far
    have covers : CoversWrite den k a' a := ⟨own, wr writes, at_⟩
    by_cases tells : a'.defines = true ∨ J.holdsHandle a'.place = false
    · have no := h.given.tells u v src y k i e a h.reach h.step (.refl _) h.taken.1 h.taken.2 inside le record
        kind writes rel far a' hw covers tells q o over leaf
      rw [shared_iff.mpr ⟨o, List.mem_singleton.mpr rfl, shared⟩] at no
      cases no
    · obtain ⟨b, occurs, starts, _⟩ := h.state.launch s (Lineage.lookupSelf lookY) liveY k (by
        rw [Lineage.foundId lookY]
        exact h.taken)
      have free := MemberSite.unbarred occurs h.given.facts.faithful.sites h.given.facts.permitted
        starts.2.2.2.1
      rw [← starts.1, ← starts.2.1] at free
      have defines : a'.defines = false := Bool.eq_false_iff.mpr fun yes => tells (.inl yes)
      have holds : J.holdsHandle a'.place = true := by
        cases answer : J.holdsHandle a'.place with
        | true => rfl
        | false => exact absurd (.inr answer) tells
      rw [barred_of hw own (wr writes) defines holds] at free
      cases free
  | true =>
    obtain ⟨_, p, _, t, record', clean, _⟩ := ChildEvents.objectReleaseAt_cases rel
    rw [record] at record'
    cases record'
    have kind : EvKind.access ⟨.consume, p, false, false, []⟩ = .access a := kind
    cases kind
    obtain ⟨ob, found, dead, eq⟩ := OwnedCleanup.cleanup_place clean
    have place : p.root = ob.kind.root t := congrArg Place.root eq
    have root : p.root = q.root := root
    have isState : ob.kind = .shared := by
      have plain := BesideObjects.leaf_ordinary h.given.made h.given.lists h.given.facts.faithful.stayLocal
        h.path shared leaf
      cases kindO : ob.kind with
      | shared => rfl
      | frozen =>
        rw [kindO] at place
        exact absurd ⟨t, .inl (root.symm.trans place)⟩ plain
      | word =>
        rw [kindO] at place
        exact absurd ⟨t, .inr (root.symm.trans place)⟩ plain
    rw [isState] at place
    have place : p.root = .state t := place
    have foreign : ¬ y <+: t.1 := fun pre => far (by
      show OwnRoot y p.root
      rw [place]
      exact ownState.mpr pre)
    have held : t ∈ x.reach.holding := by
      rcases issued with ⟨_, own | ⟨x', head, rest, lookX, pending, how⟩⟩ | ⟨k', t', at_, gone⟩
      · exact own t place
      · obtain rfl : x = x' := Option.some.inj (h.self.symm.trans lookX)
        have first : head ∈ x.pending := by
          rw [pending]
          exact List.mem_cons_self
        rcases how with ⟨f, rfl⟩ | ⟨ob', t', r, found', rfl, at_⟩
        · exact (h.quiet t foreign).2 p f first place
        · have both : ob'.kind.root t' = .state t := (congrArg Place.root at_).symm.trans place
          cases kindO : ob'.kind with
          | shared =>
            rw [kindO] at both
            cases both
            exact absurd ⟨ob', found', kindO⟩ ((h.quiet t foreign).1 r first)
          | frozen | word =>
            rw [kindO] at both
            cases both
      · have both : k'.root t' = .state t := at_.symm.trans place
        have same : t' = t := by cases k' <;> cases both; rfl
        subst same
        exact absurd gone (state_there h.reach leaf (root.symm.trans place))
    obtain ⟨ob', found', alive⟩ := h.held_alive held
    cases Option.some.inj (found.symm.trans found')
    rw [dead] at alive
    cases alive

/-- So each handle of a shared object outside the member stays where it is. -/
theorem keeps {q : Place} (leaf : HandleLeaves.Leaf u.store o q) (shared : KindIs u o .shared)
    (far : ¬ OwnRoot y q.root) : HandleLeaves.Leaf v.store o q := by
  have same : v.store.get? q = u.store.get? q := Classical.byContradiction fun ne => by
    rcases frameWrites C P c env u v src q h.reach h.step ne with
      ⟨e, he, a, kind, writes, over⟩ | ⟨act, name, root, changed⟩
    · exact h.no_write he kind writes (by rw [JoinFrozen.overlaps_root over]; exact far) over leaf shared
    · refine far ?_
      rw [root]
      exact ownBinding.mpr (ov_prefix_trans h.origin (h.move.acts act changed).above)
  exact same.trans leaf

end Inner

/-! ## From the member's launch on -/

/-- Member `y`, unfinished at the unended `w` since its launch left `start`. -/
structure Side (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (T : CellDomain) (w start : Machine P) (y : StrandId) (k : MemberKey) (st : Strand P) : Prop where
  given : Premised c env J V den T w
  taken : k.taken = true
  hist : MemberHistory c env start w y k st

/-- What holds of the handles of shared objects created outside the member. A
place of the member's holds one only beside a place outside it, which no other
strand writes; and a strand below the member owes no such object's end of
life, nor the release of its state unless its statement holds the object. -/
structure Guarded (c : C) (env : Env) (w start : Machine P) (y : StrandId) (hz : List ObjId)
    (u : Machine P) : Prop where
  shield : ∀ o : ObjId, KindIs u o .shared → ¬ y <+: o.1 → ∀ p, HandleLeaves.Leaf u.store o p →
    OwnRoot y p.root →
      ∃ q, HandleLeaves.Leaf u.store o q ∧ ¬ OwnRoot y q.root ∧ OutsideFootprint c env start w y q
  quiet : ∀ t ∈ u.strands, y <+: t.id → ∀ o : ObjId, ¬ y <+: o.1 →
    (∀ r, Pending.endOfLife o r ∈ t.pending → ¬ KindIs u o .shared) ∧
      ∀ p f, Pending.release p f ∈ t.pending → p.root = .state o → o ∈ hz

namespace Side
variable (h : Side c env J V den T w start y k st)
include h

theorem steps : Lineage.Preserves c env w := h.given.steps h.hist.running

theorem adv : Ordinary.Advances c env w := Ordinary.advances h.given.facts h.hist.running

theorem born : Reaches c env (Machine.start c) start := by
  obtain ⟨_, s, reach, step, _⟩ := h.hist.birth
  exact reach.tail (s := .strand s) step

theorem onward : Reaches c env start w := by
  obtain ⟨_, _, _, _, path, _⟩ := h.hist.birth
  exact path

theorem listed : (y, k) ∈ start.members := by
  obtain ⟨_, _, _, _, _, _, listed, _⟩ := h.hist.birth
  exact listed

theorem takenAt (from_ : Reaches c env start u) (to : Reaches c env u w) : Lineage.Taken u y k :=
  ⟨(Ordinary.keepsAlong h.adv h.born from_ to).members _ h.listed, h.taken⟩

theorem beside : Beside c env w start y st.reach.holding where
  running := h.hist.running
  adv := h.adv
  steps := h.steps
  made := h.given.made
  lists := h.given.lists
  rows := h.given.facts.faithful.stayLocal
  counted := h.given.facts.faithful.counted
  birth := h.born
  live := fun u from_ to => by
    obtain ⟨t, look, live, reach, _⟩ := h.hist.live u from_ to
    have state := h.steps.state ⟨Lineage.append h.born from_, to⟩
    exact ⟨t, look, live, state.member look (h.takenAt from_ to), by rw [reach]⟩

theorem same_below {z : StrandId} (pre : y <+: z) : Ordinary.Same w y z := by
  obtain ⟨t, look, _, isMember, _⟩ := h.beside.live w h.onward (.refl _)
  exact h.beside.same_below ⟨t, look, isMember⟩ pre h.onward

/-- Before the launch no strand had started at the member's id. -/
theorem unused : ∃ b : MemberSite P, b.Occurs c env w ∧ b.start = start ∧ b.Starts y k ∧
    ∀ z, y <+: z → ¬ Lineage.Reserved b.before z := by
  obtain ⟨b, occurs, at_, starts⟩ := h.hist.launch
  refine ⟨b, occurs, at_, starts, fun z pre used => ?_⟩
  have less := used k.origin ((b.before.counts k.origin).started + k.index) (by
    rw [← starts.2.2.2.2.1]
    exact pre)
  omega

/-- At the launch no object created below the member exists. -/
theorem absent (pre : y <+: o.1) : start.obj? o = none := by
  obtain ⟨b, occurs, rfl, _, unused⟩ := h.unused
  refine Classical.byContradiction fun here => ?_
  have inv := FrameStep.inv_reaches occurs.1 (FrameStep.inv_start c)
  have step : stepAt c env b.before (.strand b.starter.id) = some b.start := occurs.2.2.2.2.2.2.2.1
  by_cases was : b.before.obj? o = none
  · refine unused o.1 pre ?_
    rw [created occurs.1 step was here]
    exact inv.origin occurs.2.1
  · have res := (ObjectPlaces.reachedRes (o := o) (ObjectPlaces.stepLaw c) occurs.1).2.2
    exact unused o.1 pre (res fun none_ => was ((ObjectPlaces.life_none _ _).mp none_))

theorem launch : Guarded c env w start y hz start := by
  obtain ⟨b, occurs, eq, starts, unused⟩ := h.unused
  have step : stepAt c env b.before (.strand b.starter.id) = some start := by
    rw [← eq]
    exact occurs.2.2.2.2.2.2.2.1
  have inv := FrameStep.inv_reaches occurs.1 (FrameStep.inv_start c)
  have path := h.beside.passes (.refl _) h.onward
  constructor
  · intro o kind foreign p leaf own
    exfalso
    have plain := h.beside.leaf_ordinary path kind leaf
    cases root : p.root with
    | binding act name =>
      rw [root] at own
      have pre := ownBinding.mp own
      obtain ⟨content, found, inside⟩ := Store.handleAtRoot leaf (List.mem_singleton.mpr rfl)
      have look := Store.root?_of_mem (recorded_passed h.given.made start path).store.unique found
      rw [root, ← eq] at look
      rcases launch_binding occurs look with used | ⟨i, _, _, at_, _⟩
      · exact unused act.1 pre used
      · have same : y = act.1 := Lineage.equal pre (by
          rw [at_, starts.2.2.2.2.1, starts.1]
          simp)
        have zero : act = (y, 0) := by
          rw [same, at_]
        rw [zero] at look
        have free := h.given.launched occurs starts look
        rw [eq, shared_iff.mpr ⟨o, inside, kind⟩] at free
        cases free
    | constant name =>
      rw [root] at own
      have own : false = true := own
      cases own
    | frozen t => exact plain ⟨t, .inl root⟩
    | word t => exact plain ⟨t, .inr root⟩
    | state t =>
      rw [root] at own
      exact state_there h.born leaf root (h.absent (ownState.mp own))
  · intro t ht pre o _
    have look := (Ordinary.stateAlong h.adv path).index.lookup t ht
    have idle : t.pending = [] := by
      rcases StrandOrigins.moved inv (StrandOrigins.everyone occurs.1) step with no | ⟨_, _, _, moved⟩
      · cases no
      · have ne : t.id ≠ b.starter.id := fun same =>
          unused t.id pre (by
            rw [same]
            exact inv.ids _ (List.mem_of_find?_eq_some occurs.2.1))
        rcases moved.others t.id t ne look with old | ⟨begun, _⟩
        · exact absurd (inv.ids _ (List.mem_of_find?_eq_some old)) (unused t.id pre)
        · exact begun.pending
    rw [idle]
    exact ⟨fun _ mem => absurd mem List.not_mem_nil, fun _ _ mem => absurd mem List.not_mem_nil⟩

section
variable (turn : Turn c env w start y st.reach.holding u v src x)
include turn

/-- A strand that is not below the member puts no handle of a shared object in
a place of the member's. -/
theorem outer_leaf (out : ¬ y <+: u.originOf src.concerns) (kind : KindIs v o .shared) {p : Place}
    (leaf : HandleLeaves.Leaf v.store o p) (own : OwnRoot y p.root) : HandleLeaves.Leaf u.store o p := by
  refine Classical.byContradiction fun new => ?_
  have ne : v.store.get? p ≠ u.store.get? p := fun eq => new (eq.symm.trans leaf)
  cases root : p.root with
  | binding act name =>
    rw [root] at own
    exact JoinLaunchInputs.outside_covered (Ordinary.privateBinding h.hist (ownBinding.mp own) name)
      (ov_covers_iff.mpr ⟨root, ⟨_, rfl⟩⟩) u v src turn.from_ turn.step turn.to out
      (frameWrites C P c env u v src p turn.before.1 turn.step ne)
  | constant name =>
    rw [root] at own
    have own : false = true := own
    cases own
  | frozen t => exact h.beside.leaf_ordinary turn.after kind leaf ⟨t, .inl root⟩
  | word t => exact h.beside.leaf_ordinary turn.after kind leaf ⟨t, .inr root⟩
  | state t =>
    rw [root] at own
    have pre := ownState.mp own
    have fresh : BesideObjects.Fresh w start y t := ⟨h.absent pre, h.same_below pre⟩
    have conf := h.beside.confined turn.from_ turn.rest
    have was : u.obj? t ≠ none := fun gone => out (by
      rw [← created turn.before.1 turn.step gone (state_there turn.after.1 leaf root)]
      exact pre)
    by_cases same : Ordinary.Same w y x.id
    · rcases turn.changes ne with ⟨q, eq, issued⟩ | ⟨act, name, eq, _⟩
      · rcases issued with ⟨_, holds | ⟨x', head, rest, look, pending, _⟩⟩ | ⟨k', t', at_, gone⟩
        · exact turn.fresh_unheld conf fresh turn.mem turn.active (holds t (eq.trans root))
        · obtain rfl : x = x' := Option.some.inj ((turn.state.index.lookup x turn.mem).symm.trans look)
          rcases turn.owed_leaf (turn.inner same).1 pending leaf with old | ⟨i, d, rfl, to⟩
          · exact new old
          · have owed := turn.state.pending x turn.mem (.endOfLife i (some d)) (by
              rw [pending]
              exact List.mem_cons_self)
            change _ ∧ (∀ q, some d = some q → Ordinary.Granted w u x q) at owed
            exact turn.fresh_unheld conf fresh turn.mem turn.active ((owed.2 d rfl).2 t (to.trans root))
        · have both : k'.root t' = .state t := at_.symm.trans (eq.trans root)
          have one : t' = t := by cases k' <;> cases both; rfl
          subst one
          exact was gone
      · rw [root] at eq
        cases eq
    · refine ne (turn.outer_keeps conf same (.inr ⟨t, root, .inr fresh⟩) fun t' eq => ?_)
      rw [root] at eq
      cases eq
      exact was

theorem outer (out : ¬ y <+: u.originOf src.concerns) (g : Guarded c env w start y st.reach.holding u) :
    Guarded c env w start y st.reach.holding v := by
  constructor
  · intro o kind foreign p leaf own
    have old := h.outer_leaf turn out kind leaf own
    have was := turn.kind_back kind ((recorded_passed h.given.made u turn.before).store.held o old.held)
    obtain ⟨q, lq, far, prot⟩ := g.shield o was foreign p old own
    have same : v.store.get? q = u.store.get? q := Classical.byContradiction fun ne =>
      prot u v src turn.from_ turn.step turn.to out (frameWrites C P c env u v src q turn.before.1 turn.step ne)
    exact ⟨q, same.trans lq, far, prot⟩
  · intro t ht pre o foreign
    have old : ∀ q ∈ t.pending, ∃ t₀ ∈ u.strands, t₀.id = t.id ∧ q ∈ t₀.pending := fun q hq => by
      rcases turn.queue ht hq with was | ⟨eq, _⟩
      · exact was
      · refine absurd ?_ out
        rw [eq] at pre
        rw [ChildWrites.found_origin turn.look]
        exact ov_prefix_trans pre ((h.steps.state turn.before).get turn.look).owner.under
    refine ⟨fun r mem kind => ?_, fun p f mem root => ?_⟩
    · obtain ⟨t₀, h₀, eq, was⟩ := old _ mem
      obtain ⟨⟨ob, found, _⟩, _⟩ := turn.state.pending t₀ h₀ _ was
      exact (g.quiet t₀ h₀ (by rw [eq]; exact pre) o foreign).1 r was
        (turn.kind_back kind (by rw [found]; simp))
    · obtain ⟨t₀, h₀, eq, was⟩ := old _ mem
      exact (g.quiet t₀ h₀ (by rw [eq]; exact pre) o foreign).2 p f was root

omit h in
/-- The counts of a live object about a step of a member. -/
theorem counts (isMember : x.member = true) {b b' : Obj} (look : u.obj? o = some b) (look' : v.obj? o = some b')
    (alive : b'.live = true) : b.handles = (storeHandles u.store).count o + hands u.strands o ∧
      b'.handles = (storeHandles v.store).count o + hands u.strands o := by
  have before : b.live = true := by
    have g := (OtherStep.Inv.step (OtherStep.Inv.path turn.before.1 (OtherStep.Inv.start c)) turn.step).life o
    rw [look, look'] at g
    simp only [OtherStep.Progress] at g
    cases live : b.live with
    | true => rfl
    | false =>
      rw [g.2.2.1 live] at alive
      cases alive
  have count := turn.beside.counted u turn.before o b look before
  have count' := turn.beside.counted v turn.after o b' look' alive
  rw [held_open (Ordinary.openBefore turn.rest turn.beside.running)] at count
  rw [held_open (Ordinary.openBefore turn.to turn.beside.running),
    StepHandles.memberHands turn.before.1 turn.step (turn.beside.steps.state turn.before)
      (turn.beside.steps.state turn.after) turn.look isMember] at count'
  exact ⟨count, count'⟩

/-- Where a strand below the member takes a further handle of a shared object,
the place its row read the handle from is one no other strand writes. -/
theorem source (pre : y <+: x.id) (kind : KindIs u o .shared) {b b' : Obj} (look : u.obj? o = some b)
    (look' : v.obj? o = some b') (more : b.handles < b'.handles) :
    ∃ q, HandleLeaves.Leaf u.store o q ∧ OutsideFootprint c env start w y q := by
  have onSide : Ordinary.Same w y x.id := h.same_below pre
  obtain ⟨x', f, fs, s, evs, ctl, src', here, mode, pending, frames, row, taken, adds⟩ :=
    StepHandles.rise turn.step look look' more
  subst src'
  obtain rfl : x = x' := Option.some.inj (turn.look.symm.trans here)
  have sources := h.beside.rows.1 u x f fs s evs ctl ⟨turn.before.1, v, taken, turn.to⟩ turn.mem mode pending
    frames row
  have selects : SelectsHandle (FrozenBorrow.Order.Keeps u x.id) u.store x f (ReadIn (RowEvent.accesses evs)) o := by
    have picked := sources.2.2.2.1
    rcases adds with ⟨d, next, rfl⟩ | ⟨t, hd, next, rfl, named⟩
    · exact picked
    · exact (picked o named).1
  cases selects with
  | @selected p held _ read local_ get has at_ =>
    cases held with
    | owned value =>
      obtain ⟨q, cover, leaf⟩ := below get has
      refine ⟨q, leaf, JoinLaunchInputs.outside_covered (p := p) ?_ cover⟩
      have read : ({ kind := .read, place := p } : Access) ∈ RowEvent.accesses evs := read
      obtain ⟨i, e, le, record, kindE⟩ := row_event turn.before.1 taken here turn.active mode pending frames row
        _ read
      have seen : w.trace[i]? = some e := by
        obtain ⟨more, eq⟩ := prefix_of_reaches turn.after.1 turn.to
        rw [← Array.getElem?_toList] at record ⊢
        rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp record).1]
        exact record
      have rel : w.objectReleaseAt i = false := by
        cases yes : w.objectReleaseAt i with
        | false => rfl
        | true =>
          obtain ⟨_, _, _, _, record', _⟩ := ChildEvents.objectReleaseAt_cases yes
          rw [seen] at record'
          cases record'
          cases kindE
      have inside : y <+: e.origin := by
        rw [(turn.trace.1.events (event_mem le record)).2.1, ChildWrites.found_origin turn.look]
        exact ov_prefix_trans pre ((h.steps.state turn.before).get turn.look).owner.under
      obtain ⟨r, eq⟩ := (PlaceSource.rowOperands (es := []) (by simp [PlaceSource.Operands, RowEvent.accesses])
        row).2 _ read
      have eq : p = x.reached r := eq
      obtain ⟨_, s', lookS, _, _, reaches⟩ := climbed (h.steps.state turn.before)
        (h.takenAt turn.from_ turn.rest) here turn.active pre
      obtain ⟨t, lookT, _, reachT, _⟩ := h.hist.live u turn.from_ turn.rest
      obtain rfl : t = s' := Option.some.inj (lookT.symm.trans lookS)
      refine Ordinary.protect h.given.facts (Ordinary.onPath h.given.facts h.adv) h.hist (n := w)
        (a := { kind := .read, place := p }) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (Ordinary.keepsAlong h.adv h.born h.onward (.refl _)).members
      · exact fun z l mem tk above =>
          h.given.facts.faithful.covered i e _ z l seen kindE rel mem tk (ov_prefix_trans above inside)
      · rcases reaches r with same | own
        · refine .inl ⟨r, ?_⟩
          have at_ : p = st.reached r := by
            rw [eq, same]
            unfold Strand.reached
            rw [reachT]
          show p.covers (st.reached r) = true
          rw [← at_]
          exact ov_covers_refl _
        · refine .inr ?_
          show OwnRoot y p.root
          rw [eq]
          exact own
      · have point := turn.state.point turn.all turn.contexts
        exact Ordinary.Local.change (point.selected x turn.mem f (by
          rw [frames]
          exact List.mem_cons_self) p local_) onSide
      · show OrdinaryRoot p.root
        rcases at_ with ⟨a, name, eq⟩ | ⟨t, eq, _⟩ <;> rw [eq] <;> trivial
      · intro t root
        have root : p.root = .state t := root
        rcases at_ with ⟨a, name, eq⟩ | ⟨t', eq, reach⟩
        · rw [eq] at root
          cases root
        · rw [eq] at root
          cases root
          rw [← (turn.inner onSide).2]
          exact reach
    | ref | range => simp [Held.handleList] at has
  | @frozen t p held _ _ _ root get has | @field t p held _ _ _ root get has =>
    cases held with
    | owned value =>
      obtain ⟨q, cover, leaf⟩ := below get has
      exact absurd ⟨t, .inl ((ov_covers_iff.mp cover).1.trans root)⟩ (h.beside.leaf_ordinary turn.before kind leaf)
    | ref | range => simp [Held.handleList] at has

theorem inner (inside : y <+: u.originOf src.concerns) (g : Guarded c env w start y st.reach.holding u) :
    Guarded c env w start y st.reach.holding v := by
  have state := h.steps.state turn.before
  have tk := h.takenAt turn.from_ turn.rest
  obtain ⟨child, look, _⟩ := state.taken _ _ tk
  have pre : y <+: x.id := under state ⟨_, look⟩ turn.look inside
  obtain ⟨isMember, holds⟩ := turn.inner (h.same_below pre)
  have within : Inner c env J V den T u v src x y k :=
    { given := h.given.restrict turn.after
      openEnd := Ordinary.openBefore turn.to h.hist.running
      reach := turn.before.1
      step := turn.step
      taken := tk
      look := turn.look
      active := turn.active
      below := pre
      quiet := fun o foreign => by
        rw [holds]
        exact g.quiet x turn.mem pre o foreign }
  have unique := (recorded_passed h.given.made u turn.before).store.unique
  have unique' := (recorded_passed h.given.made v turn.after).store.unique
  have back : ∀ o : ObjId, KindIs v o .shared → ¬ y <+: o.1 → KindIs u o .shared := fun o kind foreign =>
    turn.kind_back kind fun gone => foreign (by
      rw [created turn.before.1 turn.step gone (kind_some kind)]
      exact inside)
  constructor
  · intro o kind foreign p leaf own
    have was := back o kind foreign
    by_cases ex : ∃ p₀, HandleLeaves.Leaf u.store o p₀ ∧ OwnRoot y p₀.root
    · obtain ⟨p₀, l₀, own₀⟩ := ex
      obtain ⟨q, lq, far, prot⟩ := g.shield o was foreign p₀ l₀ own₀
      exact ⟨q, within.keeps lq was far, far, prot⟩
    · have none_ : ∀ q, HandleLeaves.Leaf u.store o q → ¬ OwnRoot y q.root := fun q lq oq => ex ⟨q, lq, oq⟩
      have few := count_lt unique unique' (fun q lq => within.keeps lq was (none_ q lq)) leaf
        (fun old => none_ p old own)
      obtain ⟨b', look', alive⟩ :=
        (live_passed h.given.made h.beside.counted v turn.after).store.held o leaf.held
      obtain ⟨b, look, shared⟩ := was
      obtain ⟨count, count'⟩ := counts turn isMember look look' alive
      obtain ⟨q, lq, prot⟩ := h.source turn pre ⟨b, look, shared⟩ look look' (by omega)
      exact ⟨q, within.keeps lq ⟨b, look, shared⟩ (none_ q lq), none_ q lq, prot⟩
  · intro t ht preT o foreign
    refine ⟨fun r mem kind => ?_, fun p f mem root => ?_⟩
    · have was := back o kind foreign
      rcases turn.queue ht mem with ⟨t₀, h₀, eq, old⟩ | ⟨_, added⟩
      · exact (g.quiet t₀ h₀ (by rw [eq]; exact preT) o foreign).1 r old was
      · -- the handle the strand ended was not the last: one is left outside the member
        obtain ⟨b', look', zero, alive⟩ := (reachableWellFormed C P c env v turn.after.1).2.2.2.2.2.2 t ht o r mem
        obtain ⟨b, look, shared⟩ := was
        obtain ⟨count, count'⟩ := counts turn isMember look look' alive
        have pos : b.handles ≠ 0 := fun none_ => added ⟨b, look, none_⟩
        have has : o ∈ storeHandles u.store := List.count_pos_iff.mp (by omega)
        obtain ⟨p, lp⟩ := HandleCells.storeAt unique has
        have outside : ∃ q, HandleLeaves.Leaf u.store o q ∧ ¬ OwnRoot y q.root := by
          by_cases own : OwnRoot y p.root
          · obtain ⟨q, lq, far, _⟩ := g.shield o ⟨b, look, shared⟩ foreign p lp own
            exact ⟨q, lq, far⟩
          · exact ⟨p, lp, own⟩
        obtain ⟨q, lq, far⟩ := outside
        have left_ := List.count_pos_iff.mpr (within.keeps lq ⟨b, look, shared⟩ far).held
        omega
    · rcases turn.queue ht mem with ⟨t₀, h₀, eq, old⟩ |
        ⟨eq, ⟨_, admitted⟩ | ⟨t₀, h₀, eq₀, o', r, rest, ob, pend, found, at_⟩⟩
      · exact (g.quiet t₀ h₀ (by rw [eq]; exact preT) o foreign).2 p f old root
      · have write : Ordinary.Writable w v t p := turn.state'.pending t ht _ mem
        have reach := (Ordinary.Granted.admitted (u := v) (a := { kind := .consume, place := p })
          write.loc rfl admitted).2 o root
        obtain ⟨t', look', cont⟩ := (h.steps u v src turn.before.1 turn.step turn.to state).strand
          src.concerns x turn.look
        obtain rfl : t = t' := Option.some.inj
          ((turn.state'.index.lookup t ht).symm.trans ((eq.trans turn.ident).symm ▸ look'))
        rw [cont.inheritReach isMember, holds] at reach
        exact reach
      · have both : ob.kind.root o' = .state o := by rw [← root, at_]
        cases kindO : ob.kind with
        | shared =>
          rw [kindO] at both
          cases both
          exact absurd ⟨ob, found, kindO⟩ ((g.quiet t₀ h₀ (by rw [eq₀]; exact preT) o foreign).1 r (by
            rw [pend]
            exact List.mem_cons_self))
        | frozen | word =>
          rw [kindO] at both
          cases both

end

/-- The handles of shared objects outside the member are guarded as long as
the member is unfinished. -/
theorem guarded (from_ : Reaches c env start u) (to : Reaches c env u w) :
    Guarded c env w start y st.reach.holding u := by
  have along : ∀ {a u : Machine P}, Reaches c env start a → Reaches c env a u → Reaches c env u w →
      Guarded c env w start y st.reach.holding a → Guarded c env w start y st.reach.holding u := by
    intro a u first path
    induction path with
    | refl => exact fun _ g => g
    | step m m' m'' src step tail ih =>
      intro to g
      obtain ⟨x, turn⟩ := h.beside.turn first step (Lineage.append tail to)
      refine ih (first.tail step) to ?_
      by_cases inside : y <+: m.originOf src.concerns
      · exact h.inner turn inside g
      · exact h.outer turn inside g
  exact along (.refl _) from_ to h.launch

end Side

/-! ## The premise -/

/-- A step below a member leaves the execution unended: no member takes a
waiting step, and the root context is no member. -/
theorem stepper (g : Premised c env J V den T u) (running : u.ended = none)
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (after : v.ended = none → Premised c env J V den T v) (tk : Lineage.Taken u y k)
    (pre : y <+: u.originOf src.concerns) {e : Event} (he : e ∈ stepEvents u v) {a : Access}
    (kind : e.kind = .access a) :
    v.ended = none ∧ ∃ x, u.strand? src.concerns = some x ∧ x.completed = false := by
  have state := (g.steps running).state ⟨reach, .refl _⟩
  obtain ⟨child, hc, _⟩ := state.taken _ _ tk
  cases ended : v.ended with
  | none =>
    have adv := Ordinary.advances (after ended).facts ended
    obtain ⟨x, look, active, _⟩ := (adv v u v src reach step (.refl _)
      (Ordinary.stateAlong adv ⟨reach, .step _ _ _ _ step (.refl _)⟩)
      (Ordinary.compatibleAlong adv v ⟨reach.tail step, .refl _⟩)).trace
    exact ⟨rfl, x, look, active⟩
  | some status =>
    exfalso
    rcases endsOnlyByItsSource C P c env u v src step running (by rw [ended]; simp) with
      rfl | ⟨t, callers, ctl, rfl, ⟨x, f, store, evs, look, pending, mode, frames, row⟩, how⟩
    · obtain ⟨_, _, _, _, _, _, _, trace⟩ := stepAt_terminate step
      have record := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
      unfold stepEvents at he
      rw [trace record] at he
      simp at he
      rw [he] at kind
      cases kind
    · have step : stepBy c env u t = some v := step
      obtain ⟨_, _, raw⟩ := stepBy_next step
      obtain ⟨_, ⟨x', look', active⟩, _⟩ := stepStrand_next_shape raw
      obtain rfl : x = x' := Option.some.inj (look.symm.trans look')
      have below : y <+: x.id := under state ⟨_, hc⟩ look pre
      obtain ⟨isMember, s, lookY, liveY, _⟩ := climbed state tk (Lineage.lookupSelf look) active below
      rcases how with ⟨rfl, _⟩ | ⟨fn, args, code, dest, rfl⟩
      · obtain ⟨b, _, starts, _⟩ := state.launch s (Lineage.lookupSelf lookY) liveY k (by
          rw [Lineage.foundId lookY]
          exact tk)
        have at_ := starts.2.2.2.2.1
        rw [Lineage.foundId lookY] at at_
        rw [Lineage.foundId look, at_] at below
        have := Lineage.lengthLe below
        simp at this
      · obtain ⟨m₂, eff, run, _⟩ := ReplaySteps.rowNextOfPlain step look pending mode frames row rfl
        simp [applyControl, isMember] at run

end OutsideHandles

open OutsideHandles StarterPlaces in
/-- No member of a taken site ends a handle of a shared object it was not
given a further one of, at a reached machine whose member premises hold with
views that tell the handles of shared objects. -/
theorem membersEndNoOutsideShared_of {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
    {den : Denotes Q} {T : CellDomain} {m : Machine P} (facts : MemberFacts c env J V den T m)
    (tells : ViewsTellHandles c env J V den m) (launch : LaunchValuesCovered c env J V den m)
    (made : HandlesNotMade c env m) (lists : CreationsListHandles c env m) :
    MembersEndNoOutsideShared c env m := by
  have g : Premised c env J V den T m := ⟨facts, tells, launch, made, lists⟩
  intro u v src reach step rest
  refine ⟨fun y k here new taken name h found => g.freshFree reach step rest here new taken found, ?_⟩
  intro y k listed taken pre e he a kind writes far h get
  have he : e ∈ stepEvents u v := he
  have g₀ := g.restrict ⟨reach, .step _ _ _ _ step rest⟩
  have g₁ := g.restrict ⟨reach.tail step, rest⟩
  have running : u.ended = none := by
    cases ended : u.ended with
    | none => rfl
    | some status =>
      have same : v = u := reaches_from_ended (.step _ _ _ _ step (.refl _)) (by rw [ended]; rfl)
      have none_ : u.trace.toList.drop u.trace.size = [] := List.drop_eq_nil_of_le (by simp)
      unfold stepEvents at he
      rw [same, none_] at he
      cases he
  have tk : Lineage.Taken u y k := ⟨listed, taken⟩
  obtain ⟨openEnd, x, look, active⟩ := stepper g₀ running reach step (fun _ => g₁) tk pre he kind
  have steps := g₀.steps running
  have state := steps.state ⟨reach, .refl _⟩
  obtain ⟨child, hc, _⟩ := state.taken _ _ tk
  have below : y <+: x.id := under state ⟨_, hc⟩ look pre
  obtain ⟨_, st, lookY, liveY, holds, _⟩ := climbed state tk (Lineage.lookupSelf look) active below
  obtain ⟨b, occurs, starts, since, _⟩ := state.launch st (Lineage.lookupSelf lookY) liveY k (by
    rw [Lineage.foundId lookY]
    exact tk)
  rw [Lineage.foundId lookY] at starts
  have birth : MemberStart c env u y k b.start := ⟨b.before, b.starter.id, occurs.1, occurs.2.2.2.2.2.2.2.1,
    since, starts.2.2.2.2.2.1, starts.2.2.2.2.2.2, taken⟩
  have side : Side c env J V den T u b.start y k st := ⟨g₀, taken, steps.history running lookY liveY birth⟩
  have guard := side.guarded since (.refl _)
  have inner : Inner c env J V den T u v src x y k :=
    { given := g₁, openEnd, reach, step, taken := tk, look, active, below
      quiet := fun o foreign => by
        rw [holds]
        exact guard.quiet x (List.mem_of_find?_eq_some look) below o foreign }
  refine Bool.eq_false_iff.mpr fun yes => ?_
  obtain ⟨o, has, shared⟩ := shared_iff.mp yes
  cases h with
  | owned value =>
    obtain ⟨q, cover, leaf⟩ := HandleLeaves.below get has
    exact inner.no_write he kind writes far (by unfold Place.overlaps; rw [cover]; rfl) leaf shared
  | ref | range => simp [Held.handleList] at has

end Kernel
