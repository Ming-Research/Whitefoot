module

public import Whitefoot.ConcurrencyProof.CleanupOwned
public import Whitefoot.ConcurrencyProof.GuardPoints
public import Whitefoot.CreationTypes
public import Whitefoot.ConcurrencyProof.HandleMoves
public import Whitefoot.ConcurrencyProof.MemberWords
public import Whitefoot.ConcurrencyProof.LateSteps

/-! # Tracing a decision operand back to its creation

Follow actual holders, including moves and shares. A call can receive
a handle through a part of an argument or through a reference. The type
test below uses the occupied path, including its actual variant.
-/

@[expose] public section


namespace Kernel.WordOrigins

open RootChanges HandleTypes

variable {C P T Q : Type} {tc : TypeCells T} {rootTy : Machine P → Root → Option T}
  {m n last : Machine P} {o : ObjId} {p : Place} {J : Judges Q} {calls : List BNode}

/-- A boundary place containing the operand. The reader supplies the
type of the argument or referent and the nodes reached from this call. -/
def Port (tc : TypeCells T) (rootTy : Machine P → Root → Option T)
    (J : Judges Q) (calls : List BNode) (m : Machine P) (p : Place) : Prop :=
  ∃ t v path b, rootTy m p.root = some t ∧ m.store.root? p.root = some (.owned v) ∧
    path <+: p.path ∧ typeAtPath tc t v path = some b ∧
    ∀ u, TypeReaches tc b u → ∀ state, tc.object u = some (.word, state) →
      ∃ i, BNode.type i ∈ J.reach calls ∧ J.oneWord i = true

theorem Port.visible {H : CreationList T} (port : Port tc rootTy J calls m p)
    (types : CreationTypesAt m H) (roots : HandleOrigin.RootEvidence tc rootTy m H)
    (held : m.heldAt o (.place p) = true) (word : KindIs m o .word) :
    J.reachesWord calls = true := by
  obtain ⟨t, v, path, b, decl, stored, ⟨r, eq⟩, first, nodes⟩ := port
  have get : m.store.get? p = some (.owned (.handle o)) := of_decide_eq_true held
  obtain ⟨w, root, atLeaf⟩ := rel_get?_owned (s := m.store) (r := p.root) (path := p.path) get
  cases Option.some.inj (root.symm.trans stored)
  rcases roots p.root t v decl root with empty | ⟨objects, good, holes, shape⟩
  · exact (bare_of_handles empty _ _ atLeaf).elim
  obtain ⟨u, ty, handle⟩ := shape.path root atLeaf
  obtain ⟨⟨k, a⟩, obj⟩ := objects u (SourceHandles.reaches _ _ _ _ _ (Nat.le_refl _) ty) handle
  have listed := good.root root o (k, a) (mem_typed.mpr ⟨_, _, atLeaf, ty, handle, obj⟩)
  obtain ⟨x, found, kind⟩ := types.kinds o k a listed
  obtain ⟨z, also, actual⟩ := word
  cases Option.some.inj (found.symm.trans also)
  rw [← kind, actual] at obj
  rw [← eq] at ty atLeaf
  rw [rel_at?_append] at atLeaf
  obtain ⟨part, atPart, _⟩ := Option.bind_eq_some_iff.mp atLeaf
  have rest := SourceHandles.split_at _ _ r _ _ _ _ _ (Nat.le_refl _) first atPart ty
  obtain ⟨i, seen, yes⟩ := nodes u (SourceHandles.reaches _ _ _ _ _ (Nat.le_refl _) rest) a obj
  exact List.any_eq_true.mpr ⟨.type i, seen, yes⟩

variable [Code C P] {c : C} {env : Env} {src : StepSource} {y : StrandId}

theorem birth (on : StepOn c env last m n src) (gone : m.obj? o = none) (there : n.obj? o ≠ none) :
    o.1 = m.originOf src.concerns := by
  exact ((objectRootSteps C P c env env m m n src o on.before (.refl _) on.step).2.2.1 gone there).1

theorem created {e : Event} (on : StepOn c env last m n src) (mem : e ∈ stepEvents m n)
    (kind : e.kind = .create o) : o.1 = e.origin := by
  obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
  obtain ⟨gone, there⟩ := HandleOrder.create_new on.before on.step low seen kind
  rcases StepEvents.source on.step mem with ⟨_, origin, _⟩ | ⟨_, _, host⟩
  · exact (birth on gone there).trans origin.symm
  · rw [kind] at host
    contradiction

/-- A read that supplies a handle, down to the occupied leaf. -/
def ReadLeaf (m n : Machine P) (p : Place) : Prop :=
  ∃ e ∈ stepEvents m n, ∃ a, e.kind = .access a ∧ a.kind = .read ∧ a.place.covers p = true

theorem selected {s : Strand P} {f : Frame P} {R : Place → Prop}
    (sel : SelectsHandle m.store s f R o) (reads : MemberWords.Reads m n R) :
    ∃ q, m.heldAt o (.place q) = true ∧ ReadLeaf m n q := by
  have one {r h} (a : R r) (get : m.store.get? r = some h) (has : o ∈ h.handleList) :
      ∃ q, m.heldAt o (.place q) = true ∧ ReadLeaf m n q := by
    obtain ⟨q, cover, held⟩ := HandlePlaces.handle_place get has
    obtain ⟨e, mem, kind⟩ := reads r a
    exact ⟨q, held, e, mem, _, kind, rfl, cover⟩
  cases sel with
  | selected a _ get has _ => exact one a get has
  | frozen _ a _ get has => exact one a get has

theorem readsOf {xs : List Access} {ks : List EvKind}
    (all : ∀ b ∈ xs, EvKind.access b ∈ ks)
    (seen : ∀ k ∈ ks, ∃ e ∈ stepEvents m n, e.kind = k) :
    MemberWords.Reads m n (ReadIn xs) := fun _ h => seen _ (all _ h)

theorem wordKind (live : m.liveRoot o (.word o) = true) : KindIs m o .word := by
  obtain ⟨ob, found, ok⟩ := (Option.any_eq_true _ _).mp live
  refine ⟨ob, found, ?_⟩
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  cases h : ob.kind <;> simp [h, ObjKind.root] at eq ⊢


theorem operand (locality : RowsStayLocalIn c env last) (guards : GuardsNameNoWord c)
    (on : StepOn c env last m n src) {e : Event} {a : Access} (mem : e ∈ stepEvents m n)
    (kind : e.kind = .access a) (root : a.place.root = .word o) (shared : a.shared = true) :
    m.liveRoot o (.word o) = true ∧ ∃ q, m.heldAt o (.place q) = true ∧ ReadLeaf m n q := by
  obtain ⟨_, low, hit⟩ := HandleOrder.step_index mem
  obtain ⟨s, x, before, rfl, look, here, seen, _⟩ := HandleOrder.origin (o := o) on.before on.step low hit
    (by rw [kind]; exact HandleOrder.access_uses (.inr root))
  have take : StepTaken c env last m x.id := by
    rw [StepWalk.found_id look]
    exact ⟨on.before, n, on.step, on.after⟩
  have logs : ∀ k ∈ before, ∃ d ∈ stepEvents m n, d.kind = k := by
    intro k hk
    obtain ⟨_, d, lo, _, get, eq⟩ := seen k hk
    exact ⟨d, StrandTrace.mem_events lo get, eq⟩
  have from_ := here.src
  rw [kind] at from_
  have hx := List.mem_of_find?_eq_some look
  cases from_ with
  | idle h => exact absurd (HandleOrder.access_uses (.inr root)) (by rw [h o]; decide)
  | row ran split prior =>
    have row := locality.1 m x _ _ _ _ _ take hx ran.mode ran.owes ran.frames ran.row
    have both := row.2.2.1.1 _ _ _ split
    simp only [HandleSource, root] at both
    exact ⟨both.2, selected both.1 (readsOf prior logs)⟩
  | made k => cases k <;> simp [Access.shared, ObjKind.root] at shared
  | word _ mode at_ =>
    rw [(GuardPoints.noWords guards on.before look mode).1] at at_
    simp at at_
  | @test i h seen' next reads prior _ rest _ mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ :=
      StepHistory.beganAt on.before s x _ _ _ _ look mode
    have size := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := (locality.2.2.2 m x f callers i h seen' next true reads
      ⟨on.before, .step _ _ _ _ on.step on.after⟩ hx mode frames size tested).1 take
    have both := sources.1 _ _ _ split
    simp only [HandleSource, root] at both
    exact ⟨both.2, selected both.1 (readsOf sn logs)⟩
  | release | emptied =>
    have no (p : Place) : ({kind := .consume, place := p} : Access).shared = false := by
      cases h : p.root <;> simp [Access.shared, h]
    rw [no] at shared
    contradiction

theorem share (locality : RowsStayLocalIn c env last) (on : StepOn c env last m n src)
    {e : Event} (mem : e ∈ stepEvents m n) (kind : e.kind = .share o ∨ e.kind = .atomicBegin o) :
    ∃ q, m.heldAt o (.place q) = true ∧ ReadLeaf m n q := by
  obtain ⟨_, low, hit⟩ := HandleOrder.step_index mem
  obtain ⟨s, x, before, rfl, look, here, seen, _⟩ := HandleOrder.origin (o := o) on.before on.step low hit
    (by rcases kind with h | h <;> simp [h, EvKind.usesObject, EvKind.objectUse])
  have take : StepTaken c env last m x.id := by
    rw [StepWalk.found_id look]
    exact ⟨on.before, n, on.step, on.after⟩
  have logs : ∀ k ∈ before, ∃ d ∈ stepEvents m n, d.kind = k := by
    intro k hk
    obtain ⟨_, d, lo, _, get, eq⟩ := seen k hk
    exact ⟨d, StrandTrace.mem_events lo get, eq⟩
  have h := here.src
  have hx := List.mem_of_find?_eq_some look
  rcases kind with eq | eq <;> rw [eq] at h
  · cases h with
    | idle no => have bad := no o; simp [EvKind.usesObject, EvKind.objectUse] at bad
    | share ran _ all =>
      have row := locality.1 m x _ _ _ _ _ take hx ran.mode ran.owes ran.frames ran.row
      exact selected row.2.2.2.1 (readsOf all logs)
  · cases h with
    | idle no => have bad := no o; simp [EvKind.usesObject, EvKind.objectUse] at bad
    | begin ran named all =>
      have row := locality.1 m x _ _ _ _ _ take hx ran.mode ran.owes ran.frames ran.row
      exact selected (row.2.2.2.1 _ named).1 (readsOf all logs)

/-- The places internal to calls in this member, for example bindings
of activations begun by those calls. An operand or an incoming transfer
from elsewhere needs a typed argument or referent. No write cover and
no fact about the origin of a stored object occur here. -/
structure Region (c : C) [Code C P] (env : Env) (last : Machine P) (y : StrandId)
    (tc : TypeCells T) (rootTy : Machine P → Root → Option T) (J : Judges Q)
    (calls : List BNode) (inside : Place → Prop) : Prop where
  initial : ∀ p, inside p → (Machine.start c : Machine P).store.get? p = none
  put : ∀ m n src, StepOn c env last m n src → ∀ o, KindIs n o .word →
    ∀ p, inside p → n.heldAt o (.place p) = true → m.puts n src o (.place p) = true →
      y <+: m.originOf src.concerns ∧
      ∀ h, m.heldAt o h = true → m.takes n src o h = true →
        ∃ q, h = .place q ∧ (inside q ∨ Port tc rootTy J calls m q)
  read : ∀ m n src, StepOn c env last m n src → y <+: m.originOf src.concerns →
    ∀ o, KindIs m o .word →
    (∃ e ∈ stepEvents m n, e.kind = .share o ∨ e.kind = .atomicBegin o ∨
      ∃ a, e.kind = .access a ∧ a.place.root = .word o ∧ a.shared = true) →
    ∀ q, m.heldAt o (.place q) = true → ReadLeaf m n q → inside q ∨ Port tc rootTy J calls m q

/-- The same creation history and occupied roots as in the shared
handle proof, at the source of each turn. The count is asked only of
machines that a step on the way leaves, so not of `last` itself. -/
structure History (c : C) [Code C P] (env : Env) (last : Machine P)
    (tc : TypeCells T) (rootTy : Machine P → Root → Option T) : Prop where
  made : HandlesNotMade c env last
  rows : RowsStayLocalIn c env last
  guards : GuardsNameNoWord c
  counts : ∀ m n src, StepOn c env last m n src → HandlesCountedIn m
  types : ∀ m n src, StepOn c env last m n src →
    ∃ H, CreationTypesAt m H ∧ HandleOrigin.RootEvidence tc rootTy m H

variable {inside : Place → Prop}

def LocalWords (m : Machine P) (inside : Place → Prop) (y : StrandId) : Prop :=
  ∀ o, KindIs m o .word → m.liveAt o = true →
    ∀ p, inside p → m.heldAt o (.place p) = true → y <+: o.1

theorem Region.localWords (r : Region c env last y tc rootTy J calls inside)
    (history : History c env last tc rootTy) (silent : J.reachesWord calls = false)
    (next : StepOn c env last m n src) : LocalWords m inside y := by
  have tail : Reaches c env m last := .step _ _ _ _ next.step next.after
  have counted : ∀ v, Reaches c env (Machine.start c) v → Reaches c env v m → HandlesCountedIn v := by
    intro v from_ path
    cases path with
    | refl => exact history.counts _ _ _ next
    | step _ w _ t first rest => exact history.counts _ _ _ ⟨from_, first, Lineage.append rest tail⟩
  refine SerialJoins.along (I := fun u => LocalWords u inside y) ?_ next.before (.refl _) ?_ (.refl _)
  · intro u v s before step after ih i kind live q inner held
    have on : StepOn c env last u v s := ⟨before, step, Lineage.append after tail⟩
    have pre : PassesThrough c env last u := ⟨before, .step _ _ _ _ step on.after⟩
    cases found : u.obj? i with
    | none =>
      obtain ⟨ob, present, _⟩ := id kind
      have org := birth on found (by rw [present]; simp)
      have put : u.puts v s i (.place q) = true := by
        rcases HandleSteps.holders_gain before step _ held with old | put
        · have leaf : HandleLeaves.Leaf u.store i q := by unfold HandleLeaves.Leaf; exact of_decide_eq_true old
          exact absurd found ((OwnedCleanup.recorded_passed history.made u pre).store.held i leaf.held)
        · exact put
      rw [org]
      exact (r.put u v s on i kind q inner held put).1
    | some ob =>
      have alive := HandleOrder.live_before before step live (by rw [found]; simp)
      have word : KindIs u i .word := by
        obtain ⟨b, get, k⟩ := kind
        have life := (OtherStep.Inv.step (OtherStep.Inv.path before (OtherStep.Inv.start c)) step).life i
        rw [found, get] at life
        exact ⟨_, found, life.1.symm.trans k⟩
      have use : ∀ z, u.heldAt i (.place z) = true →
          inside z ∨ Port tc rootTy J calls u z → y <+: i.1 := by
        intro z hz how
        rcases how with inn | port
        · exact ih i word alive z inn hz
        obtain ⟨_, types, roots⟩ := history.types _ _ _ on
        exact absurd (port.visible types roots hz word) (by rw [silent]; decide)
      rcases HandleSteps.holders_gain before step _ held with old | put
      · exact use q old (.inl inner)
      obtain ⟨under, moves⟩ := r.put u v s on i kind q inner held put
      by_cases taken : ∃ h, u.heldAt i h = true ∧ u.takes v s i h = true
      · obtain ⟨h, has, takes⟩ := taken
        obtain ⟨z, rfl, how⟩ := moves h has takes
        exact use z has how
      obtain ⟨e, mem, created' | copied⟩ := HandleSteps.put_makes before step
        (history.counts _ _ _ on) (counted v (before.tail step) after) live _ held put
        (fun h has => Bool.eq_false_iff.mpr fun ht => taken ⟨h, has, ht⟩)
      · obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
        have gone := (HandleOrder.create_new before step low seen created').1
        rw [found] at gone
        contradiction
      obtain ⟨z, hz, read⟩ := share history.rows on mem copied
      exact use z hz (r.read u v s on under i word ⟨e, mem, copied.imp_right Or.inl⟩ z hz read)
  · intro i _ _ q inner held
    have get : (Machine.start c : Machine P).store.get? q = some (.owned (.handle i)) :=
      of_decide_eq_true held
    rw [r.initial q inner] at get
    contradiction

/-- An actual access, in either execution order. Use the origin of
the activation, which need not equal the strand executing the step. -/
theorem Region.access (r : Region c env last y tc rootTy J calls inside)
    (history : History c env last tc rootTy) (silent : J.reachesWord calls = false)
    {e : Event} {a : Access} (path : PassesThrough c env last m)
    (mem : e ∈ m.trace.toList) (kind : e.kind = .access a) (under : y <+: e.origin)
    (root : a.place.root = .word o) (shared : a.shared = true) :
    OwnRoot y a.place.root ∧ KindIs m o .word := by
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at hit
  have low := HandlePlaces.of_step path.1 hit (by
    intro d hd eq
    obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event hd <;>
      rw [kind, k] at eq <;> contradiction)
  obtain ⟨u, v, s, turn, fresh, get⟩ := HandlePlaces.locate path.1 i e low hit
  have on : StepOn c env last u v s :=
    ⟨turn.before, turn.step, Lineage.append turn.after path.2⟩
  have event := StrandTrace.mem_events fresh get
  obtain ⟨live, q, held, read⟩ := operand history.rows history.guards on event kind root shared
  have org : y <+: u.originOf s.concerns := by
    rcases StepEvents.source turn.step event with ⟨_, eq, _⟩ | ⟨_, _, host⟩
    · exact eq ▸ under
    · rw [kind] at host
      contradiction
  have word := wordKind live
  constructor
  · rw [root]
    change y.isPrefixOf o.1 = true
    apply List.isPrefixOf_iff_prefix.mpr
    rcases r.read u v s on org o word ⟨_, event, .inr (.inr ⟨a, kind, root, shared⟩)⟩ q held read with inn | port
    · exact r.localWords history silent on
        o word (HandleOrder.live_of_root live) q inn held
    obtain ⟨_, types, roots⟩ := history.types _ _ _ on
    exact absurd (port.visible types roots held word) (by rw [silent]; decide)
  · obtain ⟨b, found, k⟩ := word
    obtain ⟨b', later, eq⟩ := LateSteps.kindKept turn.before (.step _ _ _ _ turn.step turn.after) found
    exact ⟨_, later, eq.trans k⟩

end Kernel.WordOrigins
