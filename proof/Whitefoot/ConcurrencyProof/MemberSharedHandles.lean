module

public import Whitefoot.ConcurrencyProof.MemberOutside
public import Whitefoot.ConcurrencyProof.ObjectRoots

/-!
# The shared handles that a member holds (#1958)

A taken member that has not completed holds a handle of a shared object for
one of two reasons (`SharedHandlesKept`). The object was created under the
member: then each of its holders is one of the member's or a place that the
member wrote, so no strand outside uses the object. Or it was created
elsewhere: then the member took its handle from another one, and a place
outside the member that the member accessed still holds one (`KeptOutside`).
No step outside takes a handle from such a place while the member runs, and
the member takes none itself (`MembersEndNoOutsideShared`).

So where the member and a strand outside it both use a shared object, neither
ends its last handle (`Inner.uses`, `Outer.keptStays`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberSharedHandles

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberStands MemberWords MemberHolders
open MemberOutside

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {R : CellDomain}
  {u m n : Machine P} {src : StepSource} {w z : StrandId} {k : MemberKey} {x y : Strand P}
  {o i : ObjId} {e d : Event} {a b : Access} {p q : Place}

/-! ## The invariant -/

/-- Strand `x` owes the end of life of `o`, or the release of the state that
`o` left at the end of its life. -/
def Owes (u : Machine P) (x : Strand P) (o : ObjId) : Prop :=
  (∃ r, Pending.endOfLife o r ∈ x.pending) ∨
    (∃ ob, u.obj? o = some ob ∧ ob.live = false) ∧ ∃ walk, Pending.release ⟨.state o, []⟩ walk ∈ x.pending

/-- A place that is not the member's own, and that a strand under the member
accessed, holds a handle of `o`. -/
def KeptOutside (u : Machine P) (z : StrandId) (o : ObjId) : Prop :=
  ∃ p, u.heldAt o (.place p) = true ∧ ¬ OwnRoot z p.root ∧ Near u z (fun _ => True) p

/-- What holds of shared objects while member `z` of a taken site runs. -/
structure SharedHandlesKept (u : Machine P) (z : StrandId) : Prop where
  traced : Traced u z
  known : Known u z
  kept : ∀ o, OfShared u o → u.liveAt o = true → ¬ z <+: o.1 → ∀ h, u.heldAt o h = true → Inside z h →
    KeptOutside u z o
  owed : ∀ x ∈ u.strands, ∀ o, OfShared u o → Owes u x o → (z <+: o.1 ↔ z <+: x.id)

theorem over_owes (h : Over u x o) : Owes u x o := by
  cases h with
  | life owes found live =>
    rename_i r _ _
    refine .inl ⟨r, ?_⟩
    rw [owes]
    exact List.mem_cons_self
  | release owes found dead =>
    rename_i walk _ _
    refine .inr ⟨⟨_, found, dead⟩, walk, ?_⟩
    rw [owes]
    exact List.mem_cons_self

theorem near_grow {ok : Access → Prop} (near : Near u z ok p) (keeps : Keeps u n) : Near n z ok p := by
  obtain ⟨d, hd, rest⟩ := near
  exact ⟨d, keeps.trace.subset hd, rest⟩

/-- An object with a handle at a place counts it. -/
theorem place_counted (counted : HandlesCountedIn u) (owned : StoredHandlesLive u)
    (held : u.heldAt o (.place p) = true) : HeldLive.Counted u o := by
  obtain ⟨ob, found, live⟩ := HandleOrder.there_of_live (live_place owned held)
  obtain ⟨v, stored, has⟩ := Store.handleAtRoot
    (show u.store.get? p = some (.owned (.handle o)) from of_decide_eq_true held)
    (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
  have count := counted o ob found live
  have pos : 0 < (u.store.roots.flatMap fun r => r.2.handleList).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(p.root, v), stored, has⟩)
  unfold handlesHeld at count
  exact ⟨ob, found, by omega⟩

/-! ## Objects over a step -/

section
variable (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
include reach step

/-- An object that is dead after a step had no handle before it. -/
theorem zero_before (there : u.obj? o ≠ none) {ob : Obj} (found : n.obj? o = some ob) (dead : ob.live = false) :
    OtherStep.Zero u o := by
  cases before : u.obj? o with
  | none => exact absurd before there
  | some ob' =>
    have life := ((inv reach).step step).life o
    rw [before, found] at life
    rcases life.2.2.2 dead with dead | zero
    · exact ⟨ob', before, (inv reach).dead _ _ before dead⟩
    · exact ⟨ob', before, zero⟩

theorem live_after (counted : HeldLive.Counted u o) : n.liveAt o = true := by
  have there := HandlePlaces.stays reach (.step _ _ _ _ step (.refl _)) (counted_there counted)
  cases later : n.obj? o with
  | none => exact absurd later there
  | some ob =>
    cases lives : ob.live with
    | true => exact HandleOrder.live_of_there later lives
    | false => exact absurd (zero_before reach step (counted_there counted) later lives) (not_zero counted)

/-- Every holder of an object that a step creates is one the step put its
handle at. -/
theorem fresh_holder (L : Law (P := P) c env J R) (running : n.ended = none) (absent : u.obj? o = none)
    (live : n.liveAt o = true) {h : HandleHolder} (held : n.heldAt o h = true) : u.puts n src o h = true := by
  have next := reach.tail step
  rcases (L.moves C P c env u n src reach step (L.counted reach) (L.counted next) o).1 live h held with old | put
  · exfalso
    cases h with
    | place p =>
      obtain ⟨_, found, _⟩ := HandleOrder.there_of_live (live_place (L.owned reach) old)
      rw [absent] at found
      cases found
    | result s =>
      obtain ⟨ob, found, _⟩ := HandleOrder.there_of_live live
      obtain ⟨_, e, he, made⟩ := (objectRootSteps C P c env env u u n src o reach (.refl _) step).2.2.1 absent
        (by rw [found]; simp)
      obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
      obtain ⟨ob, p, found, one, alive, stored⟩ := (HandleOrder.create_born reach step low hj made).2
      have count := L.counted next o ob found alive
      obtain ⟨v, at_, has⟩ := Store.handleAtRoot stored
        (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
      have places : 0 < (n.store.roots.flatMap fun r => r.2.handleList).count o :=
        List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(p.root, v), at_, has⟩)
      simp only [Machine.heldAt, Bool.and_eq_true] at held
      obtain ⟨later, held⟩ := held
      cases look : n.strand? s with
      | none => simp [look] at held
      | some st =>
        simp only [look, Option.any_some] at held
        cases res : st.result with
        | none => simp [res] at held
        | some v =>
          have has : o ∈ v.handleList := by simpa [res] using held
          have id : st.id = s := StepWalk.found_id look
          have mem : st ∈ n.strands.filter fun st => n.joinsLater st.id :=
            List.mem_filter.mpr ⟨List.mem_of_find?_eq_some look, by rw [id]; exact later⟩
          have results : 0 < ((n.strands.filter fun st => n.joinsLater st.id).flatMap fun st =>
              st.result.toList.flatMap Held.handleList).count o :=
            List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨st, mem, by
              rw [res]
              exact List.mem_flatMap.mpr ⟨v, List.mem_singleton.mpr rfl, has⟩⟩)
          unfold handlesHeld at count
          omega
    | statement s =>
      cases look : u.strand? s with
      | none => simp [Machine.heldAt, look] at old
      | some x =>
        obtain ⟨⟨_, found, _⟩, _⟩ := L.statement reach look (o := o)
          (by simpa [Machine.heldAt, look, HeldLive.Holds] using old)
        rw [absent] at found
        cases found
    | status => simp [Machine.heldAt, running] at held
  · exact put

/-- The end of life or state release that a strand owes after a step it owed
before, or the step was that strand's and left the object no handle. -/
theorem owed_before_of_counts (before : MemberStands.Good c env u) (after : MemberStands.Good c env n)
    (live : src ≠ .terminate)
    (mem : x ∈ n.strands) (owes : Owes n x o) :
    (∃ y ∈ u.strands, y.id = x.id ∧ OtherStep.Zero u o ∧ Owes u y o) ∨
      (x.id = src.concerns ∧ OtherStep.Zero n o ∧ ¬ OtherStep.Zero u o) := by
  have next := reach.tail step
  have later := OtherStep.newEntries reach step x mem
  have name {q : Pending} (entry : q ∈ x.pending)
      (new : ¬ ∃ y ∈ u.strands, y.id = x.id ∧ q ∈ y.pending) : x.id = src.concerns := by
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨_, _, mv⟩ := moves reach step live
    rcases mv.each _ x ne (strand?_of_nodup (strandIds_nodup next) mem) with old | ⟨_, arrived⟩
    · exact new ⟨x, List.mem_of_find?_eq_some old, rfl, entry⟩
    · rw [arrived.pending] at entry
      cases entry
  rcases owes with ⟨r, entry⟩ | ⟨⟨ob, found, dead⟩, walk, entry⟩
  · by_cases old : ∃ y ∈ u.strands, y.id = x.id ∧ Pending.endOfLife o r ∈ y.pending
    · obtain ⟨y, hy, id, was⟩ := old
      have zero : OtherStep.Zero u o := (inv reach).owes y hy _ was
      exact .inl ⟨y, hy, id, zero, .inl ⟨r, was⟩⟩
    · rcases later _ entry with was | fresh
      · exact absurd was old
      · exact .inr ⟨name entry old, (inv next).owes x mem _ entry, fresh⟩
  · rcases later _ entry with ⟨y, hy, id, was⟩ | ⟨active, adm⟩ | ⟨y, hy, id, i, r, was, kind, root⟩
    · have gone : ∃ ob, u.obj? o = some ob ∧ ob.live = false := by
        rcases (inv reach).owes y hy _ was with ⟨i, b, found', dead', _, eq⟩ | ⟨active, adm⟩
        · have root : Root.state o = b.kind.root i := congrArg Place.root eq
          have same : o = i := by
            cases k : b.kind <;> simp [k, ObjKind.root] at root
            exact root
          exact ⟨b, by rw [same]; exact found', dead'⟩
        · exfalso
          have held : o ∈ y.reach.holding :=
            ChildWrites.writeHolding_sub (StepUses.admitted_state adm (o := o) rfl)
          have counted := reach_counted reach before.counted before.all hy active held
          exact not_zero counted (zero_before reach step (counted_there counted) found dead)
      obtain ⟨ob', there, dead'⟩ := gone
      exact .inl ⟨y, hy, id, ⟨ob', there, (inv reach).dead _ _ there dead'⟩,
        .inr ⟨⟨ob', there, dead'⟩, walk, was⟩⟩
    · exfalso
      have held : o ∈ x.reach.holding :=
        ChildWrites.writeHolding_sub (StepUses.admitted_state adm (o := o) rfl)
      exact not_zero (reach_counted next after.counted after.all mem active held)
        ⟨ob, found, (inv next).dead _ _ found dead⟩
    · have same : i = o := by
        have root : Root.state o = kind.root i := root
        cases kind <;> simp [ObjKind.root] at root
        exact root.symm
      subst same
      have zero : OtherStep.Zero u i := (inv reach).owes y hy _ was
      exact .inl ⟨y, hy, id, zero, .inl ⟨r, was⟩⟩

theorem owed_before (L : Law (P := P) c env J R) (live : src ≠ .terminate) (shared : OfShared n o)
    (mem : x ∈ n.strands) (owes : Owes n x o) :
    (∃ y ∈ u.strands, y.id = x.id ∧ OfShared u o ∧ Owes u y o) ∨
      (x.id = src.concerns ∧ OtherStep.Zero n o ∧ ¬ OtherStep.Zero u o) :=
  (owed_before_of_counts reach step (L.good reach) (L.good (reach.tail step)) live mem owes).imp_left
    fun ⟨y, hy, id, zero, was⟩ => ⟨y, hy, id, sharedBefore reach step shared (zero_there zero), was⟩

/-- A step that lets a strand owe the cleanup of a shared object took each
handle the object had. -/
theorem none_left_of_counts (before : HandlesCountedIn u) (after : HandlesCountedIn n) (running : n.ended = none) (zero : OtherStep.Zero n o)
    (nonzero : ¬ OtherStep.Zero u o) (there : u.obj? o ≠ none) :
    u.liveAt o = true ∧ (∃ h, u.heldAt o h = true) ∧ ∀ h, n.heldAt o h = false := by
  cases found : u.obj? o with
  | none => exact absurd found there
  | some ob =>
    have counted : HeldLive.Counted u o := ⟨ob, found, fun h => nonzero ⟨ob, found, h⟩⟩
    have live : u.liveAt o = true := by
      cases lives : ob.live with
      | true => exact HandleOrder.live_of_there found lives
      | false => exact absurd ⟨ob, found, (inv reach).dead _ _ found lives⟩ nonzero
    refine ⟨live, holder reach before (runs step) live counted, fun h => ?_⟩
    cases held : n.heldAt o h with
    | false => rfl
    | true =>
      exact absurd zero
        (not_zero (live_counted (live_after reach step counted) after running held))

theorem none_left (L : Law (P := P) c env J R) (running : n.ended = none) (zero : OtherStep.Zero n o)
    (nonzero : ¬ OtherStep.Zero u o) (there : u.obj? o ≠ none) :
    u.liveAt o = true ∧ (∃ h, u.heldAt o h = true) ∧ ∀ h, n.heldAt o h = false :=
  none_left_of_counts reach step (L.counted reach) (L.counted (reach.tail step)) running zero nonzero there

/-- The accesses a member made over a step are those it had made and those of
the step. -/
theorem traced_step (live : src ≠ .terminate) (traced : Traced u z)
    (new : ∀ d ∈ stepEvents u n, z <+: d.origin → ∀ b, d.kind = .access b → ∀ i, b.place.root = .state i →
      z <+: i.1 ∨ ∃ st, u.strand? z = some st ∧ i ∈ st.within) : Traced n z := by
  have keeps := keepsStep reach step live
  intro d hd under b kind i root
  have here : z <+: i.1 ∨ ∃ st, u.strand? z = some st ∧ i ∈ st.within := by
    obtain ⟨es, eq⟩ := keeps.trace
    rw [← eq] at hd
    rcases List.mem_append.mp hd with old | made
    · exact traced d old under b kind i root
    · exact new d (by rw [StepCounts.stepEvents_append eq.symm]; exact made) under b kind i root
  refine here.imp id fun ⟨st, look, within⟩ => ?_
  obtain ⟨st', look', same, _⟩ := keeps.records _ _ look
  exact ⟨st', look', by rw [same.within]; exact within⟩

end

/-- A creation, a share and the begin of a statement use their object. -/
theorem puts_use (made : e.kind = .create o ∨ e.kind = .share o ∨ e.kind = .atomicBegin o) :
    ∃ f, e.kind.objectUse = some (o, f) := by
  rcases made with made | made | made
  · rw [made]
    exact ⟨_, rfl⟩
  · rw [made]
    exact ⟨_, rfl⟩
  · rw [made]
    exact ⟨_, rfl⟩

/-! ## A step under the member -/

/-- Member `z` of a taken site runs at `u`, and the step to `n` is one of a
strand under it. -/
structure Inner (c : C) (env : Env) (J : Judges Q) (R : CellDomain) (z : StrandId) (k : MemberKey)
    (u n : Machine P) (src : StepSource) : Prop where
  law : Law (P := P) c env J R
  reach : Reaches c env (Machine.start c) u
  mem : (z, k) ∈ u.members
  taken : k.taken = true
  busy : ∃ st, u.strand? z = some st ∧ st.completed = false
  step : stepAt c env u src = some n
  live : src ≠ .terminate
  origin : z <+: u.originOf src.concerns

namespace Inner

variable (I : Inner c env J R z k u n src)
include I

theorem next : Reaches c env (Machine.start c) n := I.reach.tail I.step

theorem state : Lineage.State c env u u := I.law.state I.reach (runs I.step)

theorem present : Present u z := by
  obtain ⟨st, look, _⟩ := I.busy
  exact ⟨st, look⟩

theorem inner : ∀ w x, z <+: w → u.strand? w = some x → x.member = true :=
  membersUnder I.state I.mem I.taken

theorem below : z <+: src.concerns := by
  obtain ⟨_, _, mv⟩ := moves I.reach I.step I.live
  exact (ownerOf I.reach mv.before).longest z I.present I.origin

theorem keeps : Keeps u n := keepsStep I.reach I.step I.live

/-- The strand is in no atomic statement of its own. -/
theorem noStatement (look : u.strand? src.concerns = some x) : ¬ HeldLive.Holds x o := by
  have member := I.inner _ x I.below look
  have sound := I.state.get look
  rintro (held | begun)
  · rw [sound.empty member] at held
    cases held
  · cases mode : x.mode with
    | atomic i h seen next =>
      rw [(sound.atomic i h seen next mode).1] at member
      cases member
    | _ => simp [mode, Mode.begun] at begun

theorem event (he : e ∈ stepEvents u n) (kind : e.kind = .access a) :
    e ∈ n.trace.toList ∧ z <+: e.origin := by
  rcases StepEvents.source I.step he with ⟨_, eo, _⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, by rw [eo]; exact I.origin⟩
  · rw [kind] at other
    cases other

/-- What the strand reaches it reaches through the member. -/
theorem within (look : u.strand? src.concerns = some x) (holds : i ∈ x.reach.holding) :
    ∃ st, u.strand? z = some st ∧ i ∈ st.within := by
  obtain ⟨_, _, mv⟩ := moves I.reach I.step I.live
  have under := underBelow (logged I.reach) I.present I.inner _ _ x (Nat.lt_succ_self _) look I.below
  obtain ⟨st, hz, eq⟩ := withinUnder (logged I.reach) (Invariants.Tree.reached I.reach)
    (fun w x pre look => (I.state.get look).empty (I.inner w x pre look)) under x look
    (mv.adds.active _ _ rfl look)
  exact ⟨st, hz, eq ▸ holds⟩

/-- The step joins only strands under the member. -/
theorem joins (he : e ∈ stepEvents u n) (kind : e.kind = .join w) : z <+: w := by
  obtain ⟨_, _, _, _, _, j, eq⟩ := joined I.state I.reach I.step he kind
  rw [eq]
  exact Lineage.chain I.origin ⟨[j], rfl⟩

/-- The step writes and consumes nothing over a place outside the member that
holds a handle of a shared object. -/
theorem outsideWrite (shared : OfShared u o) (held : u.heldAt o (.place p) = true) (out : ¬ OwnRoot z p.root)
    (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (wrote : a.writes = true)
    (cov : a.place.covers p = true) : False := by
  obtain ⟨h, get, has⟩ := whole cov held
  have none := ((I.law.handles n I.next).members u n src I.reach I.step (.refl _)).2 z k I.mem I.taken I.origin
    e he a kind wrote (by rw [← HandleOrder.covers_root cov]; exact out) h get
  rw [holds_shared shared has] at none
  cases none

/-- The step takes a handle of a shared object only from a holder of the
member's. -/
theorem takesInside (shared : OfShared u o) {h : HandleHolder} (held : u.heldAt o h = true)
    (taken : u.takes n src o h = true) : Inside z h := by
  cases h with
  | place p =>
    refine Classical.byContradiction fun out => ?_
    have out : ¬ OwnRoot z p.root := out
    simp only [Machine.takes, Bool.or_eq_true] at taken
    rcases taken with wrote | ends
    · obtain ⟨e, he, wrote⟩ := List.any_eq_true.mp wrote
      split at wrote
      · rename_i a kind
        simp only [Bool.and_eq_true] at wrote
        exact I.outsideWrite shared held out he kind wrote.1 wrote.2
      · cases wrote
    · split at ends
      · rename_i s l name root
        simp only [Bool.and_eq_true] at ends
        obtain ⟨e, he, kind⟩ := List.any_eq_true.mp ends.2
        refine out ?_
        rw [root]
        exact own_binding.mpr (I.joins he (by simpa using kind))
      · cases ends
  | result s =>
    obtain ⟨e, he, kind⟩ := List.any_eq_true.mp
      (show (stepEvents u n).any (·.kind == .join s) = true from taken)
    exact I.joins he (by simpa using kind)
  | statement s =>
    simp only [Machine.takes, Bool.and_eq_true, beq_iff_eq] at taken
    show z <+: s
    rw [taken.1]
    exact I.below
  | status => exact Bool.noConfusion (show false = true from taken)

/-- A place outside the member that holds a handle of a shared object holds it
after the step. -/
theorem stays (shared : OfShared u o) (held : u.heldAt o (.place p) = true) (out : ¬ OwnRoot z p.root) :
    n.heldAt o (.place p) = true := by
  have moved := I.law.moves C P c env u n src I.reach I.step (I.law.counted I.reach)
    (I.law.counted I.next) o
  rcases moved.2.1 (live_place (I.law.owned I.reach) held) _ held with still | taken
  · exact still
  · exact absurd (I.takesInside shared held taken) out

theorem keptStays (shared : OfShared u o) (kept : KeptOutside u z o) : KeptOutside n z o := by
  obtain ⟨p, held, out, near⟩ := kept
  exact ⟨p, I.stays shared held out, out, near_grow near I.keeps⟩

/-- Where the step puts a handle is the member's, or a place the step
writes. -/
theorem putNear (running : n.ended = none) {h : HandleHolder} (held : n.heldAt o h = true)
    (put : u.puts n src o h = true) :
    Inside z h ∨ ∃ p, h = .place p ∧ Near n z (fun b => b.kind = .write) p := by
  cases h with
  | place p =>
    simp only [Machine.puts, Bool.or_eq_true] at put
    rcases put with wrote | begun
    · obtain ⟨e, he, wrote⟩ := List.any_eq_true.mp wrote
      split at wrote
      · rename_i a kind
        simp only [Bool.and_eq_true, beq_iff_eq] at wrote
        obtain ⟨mem, under⟩ := I.event he kind
        exact .inr ⟨p, rfl, e, mem, under, a, kind, wrote.1, wrote.2⟩
      · cases wrote
    · split at begun
      · rename_i act name root
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at begun
        left
        show OwnRoot z p.root
        rw [root]
        refine own_binding.mpr ?_
        rcases begun_origin I.reach I.step (by simpa using begun.1) begun.2 with eq | ⟨q, eq, _⟩
        · rw [eq]
          exact I.origin
        · rw [eq]
          exact Lineage.chain I.origin ⟨[q], rfl⟩
      · cases begun
  | result s =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at put
    left
    show z <+: s
    rw [put.1]
    exact I.below
  | statement s =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at put
    left
    show z <+: s
    rw [put.1]
    exact I.below
  | status => simp [Machine.heldAt, running] at held

variable (K : SharedHandlesKept u z)
include K

/-- Where the step uses a shared object that was not created under the member,
a place outside it that the member accessed, or accesses in this step, holds a
handle of the object. -/
theorem usesPlace (shared : OfShared n o) (outer : ¬ z <+: o.1) (he : e ∈ stepEvents u n) {f : Bool}
    (use : e.kind.objectUse = some (o, f)) :
    OfShared u o ∧ ∃ q, u.heldAt o (.place q) = true ∧ ¬ OwnRoot z q.root ∧
      (Near u z (fun _ => True) q ∨
        ∃ d ∈ stepEvents u n, ∃ b, d.kind = .access b ∧ b.place.covers q = true) := by
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  have uses : e.kind.usesObject o = true := by
    unfold EvKind.usesObject
    split
    · rename_i eq
      rw [eq] at use
      cases use
    · simp [use]
  have there : u.obj? o ≠ none := by
    intro absent
    obtain ⟨_, found, _⟩ := shared
    refine outer ?_
    rw [born I.reach I.step absent (by rw [found]; simp)]
    exact I.origin
  have before := sharedBefore I.reach I.step shared there
  refine ⟨before, ?_⟩
  obtain ⟨s, x, prior, source, look, here, seen, _, _⟩ := HandleOrder.origin I.reach I.step low hj uses
  have name : src.concerns = s := by rw [source]; rfl
  have look' : u.strand? src.concerns = some x := by rw [name]; exact look
  have mem := List.mem_of_find?_eq_some look
  have id : x.id = s := StepWalk.found_id look
  have taken : StepTaken c env n u x.id := by
    have step := I.step
    rw [source] at step
    rw [id]
    exact ⟨I.reach, n, step, .refl _⟩
  have moved := I.law.moves C P c env u n src I.reach I.step (I.law.counted I.reach)
    (I.law.counted I.next) o
  have rows := (I.law.rows n I.next).1 u x
  have inside {h : HandleHolder} (live : u.liveAt o = true) (held : u.heldAt o h = true) (at_ : Inside z h) :
      ∃ q, u.heldAt o (.place q) = true ∧ ¬ OwnRoot z q.root ∧
        (Near u z (fun _ => True) q ∨
          ∃ d ∈ stepEvents u n, ∃ b, d.kind = .access b ∧ b.place.covers q = true) :=
    let ⟨q, held, out, near⟩ := K.kept o before live outer h held at_
    ⟨q, held, out, .inl near⟩
  have selects {g : Frame P} {accs : List Access} (all : ∀ b ∈ accs, .access b ∈ prior)
      (sel : SelectsHandle (FrozenBorrow.Order.Keeps u x.id) u.store x g (ReadIn accs) o) :
      ∃ q, u.heldAt o (.place q) = true ∧ ¬ OwnRoot z q.root ∧
        (Near u z (fun _ => True) q ∨
          ∃ d ∈ stepEvents u n, ∃ b, d.kind = .access b ∧ b.place.covers q = true) := by
    obtain ⟨p, q, from', cov, held⟩ := selectsPlace I.reach (I.law.handles u I.reach).frozen before sel
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ (all _ from')
    by_cases own : OwnRoot z q.root
    · exact inside (live_place (I.law.owned I.reach) held) held own
    · exact ⟨q, held, own, .inr ⟨d, mem_events low' hd, _, dk, cov⟩⟩
  have ending (ends : e.kind = .handleEnd o ∨ e.kind = .close o) :
      ∃ q, u.heldAt o (.place q) = true ∧ ¬ OwnRoot z q.root ∧
        (Near u z (fun _ => True) q ∨
          ∃ d ∈ stepEvents u n, ∃ b, d.kind = .access b ∧ b.place.covers q = true) := by
    obtain ⟨live, held | ⟨p, l, d, a, held, low', _, hd, dk, wrote, cov⟩⟩ :=
      moved.2.2.2.2 there j e low hj ends
    · exact inside live held I.below
    · by_cases own : OwnRoot z p.root
      · exact inside live held own
      · exact (I.outsideWrite before held own (mem_events low' hd) dk wrote cov).elim
  have from' := here.src
  generalize e.kind = ks at from' use uses ending
  have named {i : ObjId} {g : Bool} (h : ks.objectUse = some (i, g)) : i = o := by
    rw [h] at use
    cases use
    rfl
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | row | made | word | test | release | emptied => cases use
  | share ran _ all =>
    have eq := named rfl
    have sel := (rows _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2.2.2.1
    exact selects all (eq ▸ sel)
  | begin ran selected all =>
    have eq := named rfl
    have sel := ((rows _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).2.2.2.1 _ selected).1
    exact selects all (eq ▸ sel)
  | create absent =>
    have eq := named rfl
    exact absurd (eq ▸ absent) there
  | effect mode selected =>
    have eq := named rfl
    exact absurd (.inr (by rw [mode, ← eq]; exact List.contains_iff_mem.mpr selected)) (I.noStatement (o := o) look')
  | complete held =>
    have eq := named rfl
    exact absurd (.inl (eq ▸ held)) (I.noStatement (o := o) look')
  | close i =>
    have eq := named rfl
    exact ending (.inr (by rw [eq]))
  | handleEnd i =>
    have eq := named rfl
    exact ending (.inl (by rw [eq]))
  | life owes found live =>
    have eq := named rfl
    rw [eq] at owes found
    refine absurd ((K.owed x mem o before (over_owes (.life owes found live))).mpr ?_) outer
    rw [id, ← name]
    exact I.below

/-- After the step uses a shared object that was not created under the member,
a place outside it that the member accessed holds a handle of the object. -/
theorem uses (shared : OfShared n o) (outer : ¬ z <+: o.1) (he : e ∈ stepEvents u n) {f : Bool}
    (use : e.kind.objectUse = some (o, f)) : KeptOutside n z o := by
  obtain ⟨before, q, held, own, near | ⟨d, hd, b, dk, cov⟩⟩ := I.usesPlace K shared outer he use
  · exact ⟨q, I.stays before held own, own, near_grow near I.keeps⟩
  · obtain ⟨mem, under⟩ := I.event hd dk
    exact ⟨q, I.stays before held own, own, d, mem, under, b, dk, trivial, cov⟩

/-- A step under the member keeps the invariant. -/
theorem after (running : n.ended = none) : SharedHandlesKept n z where
  traced := by
    refine traced_step I.reach I.step I.live K.traced fun d hd _ b kind i root => ?_
    cases stateUse I.reach I.step (I.law.receives u I.reach) hd kind root with
    | made absent there =>
      left
      rw [born I.reach I.step absent there]
      exact I.origin
    | held look holds => exact .inr (I.within look holds)
    | test look mode named => exact absurd (begun_holds mode named) (I.noStatement look)
    | over owes shared =>
      obtain ⟨s, x, eq, look, over⟩ := owes
      refine .inl ((K.owed x (List.mem_of_find?_eq_some look) i shared (over_owes over)).mpr ?_)
      rw [foundId look, ← show src.concerns = s by rw [eq]; rfl]
      exact I.below
  known := by
    intro o shared live own h held
    have moved := I.law.moves C P c env u n src I.reach I.step (I.law.counted I.reach)
      (I.law.counted I.next) o
    by_cases absent : u.obj? o = none
    · exact I.putNear running held (fresh_holder I.reach I.step I.law running absent live held)
    · rcases moved.1 live h held with old | put
      · rcases K.known o (sharedBefore I.reach I.step shared absent) (HandleOrder.live_before I.reach I.step live absent) own h
          old with inside | ⟨p, eq, near⟩
        · exact .inl inside
        · exact .inr ⟨p, eq, near_grow near I.keeps⟩
      · exact I.putNear running held put
  kept := by
    intro o shared live outer h held inside
    have moved := I.law.moves C P c env u n src I.reach I.step (I.law.counted I.reach)
      (I.law.counted I.next) o
    have there : u.obj? o ≠ none := by
      intro absent
      obtain ⟨_, found, _⟩ := shared
      refine outer ?_
      rw [born I.reach I.step absent (by rw [found]; simp)]
      exact I.origin
    have before := sharedBefore I.reach I.step shared there
    have live' := HandleOrder.live_before I.reach I.step live there
    by_cases kept : KeptOutside u z o
    · exact I.keptStays before kept
    · have none : ∀ h', u.heldAt o h' = true → ¬ Inside z h' := fun h' held' at_ =>
        kept (K.kept o before live' outer h' held' at_)
      rcases moved.1 live h held with old | put
      · exact absurd inside (none h old)
      · obtain ⟨e, he, made⟩ := moved.2.2.1 live h held put fun h' held' => by
          cases taken : u.takes n src o h' with
          | false => rfl
          | true => exact absurd (I.takesInside before held' taken) (none h' held')
        obtain ⟨f, use⟩ := puts_use made
        exact I.uses K shared outer he use
  owed := by
    intro x mem o shared owes
    have moved := I.law.moves C P c env u n src I.reach I.step (I.law.counted I.reach)
      (I.law.counted I.next) o
    rcases owed_before I.reach I.step I.law I.live shared mem owes with
      ⟨y, hy, id, before, was⟩ | ⟨id, zero, nonzero⟩
    · rw [← id]
      exact K.owed y hy o before was
    · rw [id]
      refine ⟨fun _ => I.below, fun _ => ?_⟩
      by_cases absent : u.obj? o = none
      · obtain ⟨_, found, _⟩ := shared
        rw [born I.reach I.step absent (by rw [found]; simp)]
        exact I.origin
      · refine Classical.byContradiction fun outer => ?_
        have before := sharedBefore I.reach I.step shared absent
        obtain ⟨live, ⟨h, held⟩, none⟩ := none_left I.reach I.step I.law running zero nonzero absent
        by_cases inside : Inside z h
        · obtain ⟨p, held', _⟩ := I.keptStays before (K.kept o before live outer h held inside)
          rw [none] at held'
          cases held'
        · rcases moved.2.1 live h held with still | taken
          · rw [none] at still
            cases still
          · exact inside (I.takesInside before held taken)

end Inner

/-! ## A step outside the member -/

/-- A step of a strand outside the member from where the member runs, as
`Outer` has it. -/
theorem outer (L : Law (P := P) c env J R) (reach : Reaches c env (Machine.start c) u) (mem : (z, k) ∈ u.members)
    (taken : k.taken = true) (busy : ∃ st, u.strand? z = some st ∧ st.completed = false)
    (step : stepAt c env u src = some n) (live : src ≠ .terminate) (origin : ¬ z <+: u.originOf src.concerns)
    (K : SharedHandlesKept u z) : Outer c env J R u z k u n src := by
  obtain ⟨st, look, active⟩ := busy
  obtain ⟨x, _, mv⟩ := moves reach step live
  have out : ¬ z <+: src.concerns := fun h => origin (Lineage.chain h (ownerOf reach mv.before).under)
  refine {
    law := L, base := reach, running := runs step, mem := mem, taken := taken, busy := ⟨st, look, active⟩
    path := .refl _, keeps := .refl u, step := step, live := live, sides := ?_, outside := out
    others := fun _ _ _ _ h => h, holds := fun y o look holds => ⟨y, look, holds⟩
    stand := fun i a use => standsHere reach step live use
    known := K.known, places := K.known.places (L.owned reach), owed := ?_, traced := K.traced }
  · exact sides (logged reach) look active mv.before (mv.adds.active _ _ rfl mv.before)
      (fun under => out (under.pre (logged reach)))
      (fun under => out (by rw [noneBelow reach step live under look active]; exact Lineage.self _))
  · intro i shared owes own
    obtain ⟨s, x, eq, look, over⟩ := owes
    have below := (K.owed x (List.mem_of_find?_eq_some look) i shared (over_owes over)).mp own
    rw [foundId look, ← show src.concerns = s by rw [eq]; rfl] at below
    exact out below

section
variable (O : Outer c env J R m z k u n src)
include O

/-- A step outside leaves the handle at a place the member accessed. -/
theorem outerKept (shared : OfShared u o) (kept : KeptOutside u z o) : KeptOutside n z o := by
  obtain ⟨p, held, out, near⟩ := kept
  exact ⟨p, O.stillHeld (live_place (O.law.owned O.reach) held) shared held (.inr ⟨p, rfl, near⟩), out,
    near_grow near (keepsStep O.reach O.step O.live)⟩

/-- A step outside keeps the invariant. -/
theorem outerAfter (K : SharedHandlesKept u z) (running : n.ended = none) : SharedHandlesKept n z := by
  have moved := fun o => O.law.moves C P c env u n src O.reach O.step (O.law.counted O.reach)
    (O.law.counted O.next) o
  have fresh {o : ObjId} (shared : OfShared n o) (own : z <+: o.1) : u.obj? o ≠ none := by
    intro absent
    obtain ⟨_, found, _⟩ := shared
    refine O.out ?_
    rw [← born O.reach O.step absent (by rw [found]; simp)]
    exact own
  have accessed {o : ObjId} {h : HandleHolder}
      (at_ : Inside z h ∨ ∃ p, h = .place p ∧ Near u z (fun b => b.kind = .write) p) :
      Inside z h ∨ ∃ p, h = .place p ∧ Near u z (fun _ => True) p :=
    at_.imp id fun ⟨p, eq, d, hd, under, b, kind, _, cov⟩ => ⟨p, eq, d, hd, under, b, kind, trivial, cov⟩
  constructor
  · refine traced_step O.reach O.step O.live K.traced fun d hd under b kind i root => ?_
    rcases StepEvents.source O.step hd with ⟨_, eo, _⟩ | ⟨_, v, other⟩
    · rw [eo] at under
      exact absurd under O.out
    · rw [kind] at other
      cases other
  · intro o shared live own h held
    have there := fresh shared own
    have before := sharedBefore O.reach O.step shared there
    have near := K.known o before (HandleOrder.live_before O.reach O.step live there) own
    rcases (moved o).1 live h held with old | put
    · exact (near h old).imp id fun ⟨p, eq, near⟩ => ⟨p, eq, near_grow near (keepsStep O.reach O.step O.live)⟩
    · exfalso
      obtain ⟨e, he, made⟩ := (moved o).2.2.1 live h held put fun h' held' =>
        O.noTake before held' (accessed (o := o) (near h' held'))
      obtain ⟨f, use⟩ := puts_use made
      exact O.uses shared he use own
  · intro o shared live outer h held inside
    by_cases absent : u.obj? o = none
    · exact absurd inside (O.noPut shared held (fresh_holder O.reach O.step O.law running absent live held))
    · have before := sharedBefore O.reach O.step shared absent
      rcases (moved o).1 live h held with old | put
      · exact outerKept O before
          (K.kept o before (HandleOrder.live_before O.reach O.step live absent) outer h old inside)
      · exact absurd inside (O.noPut shared held put)
  · intro x mem o shared owes
    rcases owed_before O.reach O.step O.law O.live shared mem owes with
      ⟨y, hy, id, before, was⟩ | ⟨id, zero, nonzero⟩
    · rw [← id]
      exact K.owed y hy o before was
    · rw [id]
      refine ⟨fun own => ?_, fun below => absurd below O.outside⟩
      exfalso
      have there := fresh shared own
      have before := sharedBefore O.reach O.step shared there
      obtain ⟨live, ⟨h, held⟩, none⟩ := none_left O.reach O.step O.law running zero nonzero there
      have still := O.stillHeld live before held (accessed (o := o) (K.known o before live own h held))
      rw [none] at still
      cases still

end

/-! ## The start of the member -/

/-- The step that starts a member hands it no handle of a shared object, and
nothing under the member was there before. -/
theorem atBirth (L : Law (P := P) c env J R) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some n) (live : src ≠ .terminate)
    (mem : (z, k) ∈ n.members) (new : (z, k) ∉ u.members) (taken : k.taken = true) : SharedHandlesKept n z := by
  have next := reach.tail step
  have absent := Birth.bornAbsent reach step mem new taken
  obtain ⟨st, hz, _⟩ := Birth.bornFree reach step mem new taken
  have before {w : StrandId} (used : Reserved u w) : ¬ z <+: w := by
    intro pre
    obtain ⟨_, h⟩ := (growth reach (.step _ _ _ _ step (.refl _))).old z (used.above pre) ⟨st, hz⟩
    rw [absent] at h
    cases h
  obtain ⟨_, _, mv⟩ := moves reach step live
  have owner := ownerOf reach mv.before
  have out : ¬ z <+: u.originOf src.concerns := before owner.used
  have strand {w : StrandId} {y : Strand P} (look : u.strand? w = some y) : ¬ z <+: w :=
    before ((ownerOf reach look).used.above (ownerOf reach look).under)
  have past {d : Event} (hd : d ∈ u.trace.toList) (no : ∀ v, d.kind ≠ .hostTermination v) :
      ¬ z <+: d.origin := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact before ((logged reach).homes i d (by rw [← Array.getElem?_toList]; exact hi) no).used
  have noObject {o : ObjId} (there : n.obj? o ≠ none) : ¬ z <+: o.1 := by
    by_cases was : u.obj? o = none
    · rw [born reach step was there]
      exact out
    · obtain ⟨d, hd, made, from'⟩ := ((ObjectPlaces.reachedFacts (ObjectPlaces.stepLaw c) reach).2 o (.frozen o)
        (Or.inl rfl)).creation ((ObjectPlaces.life_ne _ _).mpr was)
      have no := past hd fun v h => by
        rw [made] at h
        cases h
      rw [from'] at no
      exact no
  have sharedThere {o : ObjId} (shared : OfShared n o) : n.obj? o ≠ none := by
    obtain ⟨_, found, _⟩ := shared
    rw [found]
    simp
  constructor
  · intro d hd under b kind
    exfalso
    have no : ∀ v, d.kind ≠ .hostTermination v := fun v h => by
      rw [kind] at h
      cases h
    obtain ⟨es, eq⟩ := (keepsStep reach step live).trace
    rw [← eq] at hd
    rcases List.mem_append.mp hd with old | made
    · exact past old no under
    · rcases StepEvents.source step (by rw [StepCounts.stepEvents_append eq.symm]; exact made) with
        ⟨_, eo, _⟩ | ⟨_, v, other⟩
      · rw [eo] at under
        exact out under
      · exact no v other
  · intro o shared _ own
    exact absurd own (noObject (sharedThere shared))
  · intro o shared lives _ h held inside
    exfalso
    have first := (L.moves C P c env u n src reach step (L.counted reach) (L.counted next) o).1 lives h held
    cases h with
    | place p =>
      have own : OwnRoot z p.root := inside
      obtain ⟨v, stored, has⟩ := Store.handleAtRoot
        (show n.store.get? p = some (.owned (.handle o)) from of_decide_eq_true held)
        (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
      have at_ := Store.root?_of_mem (reachableWellFormed C P c env n next).2.1 stored
      cases r : p.root with
      | binding act name =>
        rw [r] at own at_
        have pre := own_binding.mp own
        have exists' : act ∈ n.store.acts :=
          (FrameStep.inv_reaches next (FrameStep.inv_start c)).bound act name (by rw [at_]; rfl)
        have initial : act = (z, 0) := by
          rcases (StepActs.begins step).new act exists' with old | ⟨eq, _⟩ | ⟨q, _, _, eq⟩
          · have used := ((FrameStep.inv_reaches reach (FrameStep.inv_start c)).acts act old).2
            exact absurd pre (before fun o i pre => used o i pre)
          · rw [eq] at pre
            exact absurd pre out
          · rw [eq] at pre ⊢
            rcases lastChild pre with sub | same
            · exact absurd sub out
            · rw [same]
        have none := ((L.handles n next).members u n src reach step (.refl _)).1 z k mem new taken name v
          (by rw [← initial]; exact at_)
        rw [holds_shared shared has] at none
        cases none
      | state i =>
        rw [r] at own at_
        refine noObject (o := i) (fun gone => ?_) (own_state.mp own)
        obtain ⟨V, den, facts⟩ := L.facts n next
        rw [(absentStateRootsEmpty C P Q c env J V den R n facts i).1 n ⟨next, .refl _⟩ gone] at at_
        cases at_
      | frozen i =>
        rw [r] at own at_
        refine noObject (o := i) (fun gone => ?_) (List.isPrefixOf_iff_prefix.mp own)
        obtain ⟨V, den, facts⟩ := L.facts n next
        rw [((absentRootsEmpty C P Q c env J V den R n facts i).1 n ⟨next, .refl _⟩ gone).1] at at_
        cases at_
      | word i =>
        rw [r] at own at_
        refine noObject (o := i) (fun gone => ?_) (List.isPrefixOf_iff_prefix.mp own)
        obtain ⟨V, den, facts⟩ := L.facts n next
        rw [((absentRootsEmpty C P Q c env J V den R n facts i).1 n ⟨next, .refl _⟩ gone).2] at at_
        cases at_
      | constant _ =>
        rw [r] at own
        exact Bool.noConfusion (show false = true from own)
    | result s =>
      have pre : z <+: s := inside
      rcases first with old | put
      · cases look : u.strand? s with
        | none => simp [Machine.heldAt, look] at old
        | some y => exact strand look pre
      · simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at put
        rw [put.1] at pre
        exact strand mv.before pre
    | statement s =>
      have pre : z <+: s := inside
      rcases first with old | put
      · cases look : u.strand? s with
        | none => simp [Machine.heldAt, look] at old
        | some y => exact strand look pre
      · simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at put
        rw [put.1] at pre
        exact strand mv.before pre
    | status => exact inside
  · intro x hx o shared owes
    refine ⟨fun own => absurd own (noObject (sharedThere shared)), fun pre => ?_⟩
    exfalso
    rcases owed_before reach step L live shared hx owes with ⟨y, hy, id, _⟩ | ⟨id, _⟩
    · rw [← id] at pre
      exact strand (strand?_of_nodup (strandIds_nodup reach) hy) pre
    · rw [id] at pre
      exact strand mv.before pre

/-! ## Every reached machine -/

theorem not_terminate (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (running : n.ended = none) : src ≠ .terminate := by
  rintro rfl
  have recs := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  simp only [stepAt] at step
  split at step
  · obtain ⟨_, _, _, _, _, _, _, ended⟩ := StepCounts.terminated recs step
    rw [running] at ended
    cases ended
  · cases step

/-- The invariant holds of each member of a taken site while it runs. -/
theorem sharedHandlesKept (L : Law (P := P) c env J R) (reach : Reaches c env (Machine.start c) m) :
    m.ended = none → ∀ z k, (z, k) ∈ m.members → k.taken = true →
      (∃ st, m.strand? z = some st ∧ st.completed = false) → SharedHandlesKept m z := by
  refine reaches_invariant (fun m : Machine P => m.ended = none → ∀ z k, (z, k) ∈ m.members → k.taken = true →
    (∃ st, m.strand? z = some st ∧ st.completed = false) → SharedHandlesKept m z) ?_ ?_ reach
  · intro _ z k mem
    simp [Machine.start, Machine.startAt] at mem
  · intro a b src before ih step running z k mem taken busy
    have live := not_terminate before step running
    by_cases old : (z, k) ∈ a.members
    · obtain ⟨st, look⟩ := Birth.listed before z k old taken
      obtain ⟨st', look', _, back⟩ := (keepsStep before step live).records _ _ look
      obtain ⟨st'', hz, active⟩ := busy
      cases Option.some.inj (look'.symm.trans hz)
      have busy : ∃ st, a.strand? z = some st ∧ st.completed = false := ⟨st, look, back active⟩
      have K := ih (runs step) z k old taken busy
      by_cases origin : z <+: a.originOf src.concerns
      · exact Inner.after ⟨L, before, old, taken, busy, step, live, origin⟩ K running
      · exact outerAfter (outer L before old taken busy step live origin K) K running
    · exact atBirth L before step live mem old taken

end MemberSharedHandles
end Kernel
