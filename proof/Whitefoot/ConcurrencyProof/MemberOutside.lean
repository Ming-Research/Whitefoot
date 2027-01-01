module

public import Whitefoot.ConcurrencyProof.MemberHolders
public import Whitefoot.ConcurrencyProof.MemberFresh

/-!
# A step outside a member leaves what the member can reach (#1958)

A taken member `z` runs at a machine `m`, and a strand outside it takes a step
from `u`, which is `m` or comes after a step of the member (`Outer`). The step
accesses no binding of an activation and no state of an object that began
under the member (`Outer.noBinding`, `Outer.noState`). It overlaps an earlier
access of the member only where both read (`Outer.spares`). So it takes no
handle from a place of the member's or from one that the member accessed
(`Outer.noTake`), puts none at a place of the member's (`Outer.noPut`), and
uses no shared object that was created under the member and whose handles the
member did not write outside (`Outer.uses`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberOutside

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects MemberStands MemberWords MemberHolders

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {R : CellDomain}
  {u m n : Machine P} {src : StepSource} {w z : StrandId} {k : MemberKey} {x y : Strand P}
  {o i : ObjId} {e d : Event} {a b : Access} {p : Place}

/-! ## What the statements say of every machine of an execution -/

/-- What the proof uses of the statements about every machine that an
execution reaches. -/
structure Law (c : C) (env : Env) (J : Judges Q) (R : CellDomain) : Prop where
  atomic : AtomicExclusive
  moves : HandlesMove
  facts : ∀ u : Machine P, Reaches c env (Machine.start c) u →
    ∃ (V : Views Q) (den : Denotes Q), MemberFacts c env J V den R u
  handles : ∀ u : Machine P, Reaches c env (Machine.start c) u → HandleFacts c env u
  receives : ∀ u : Machine P, Reaches c env (Machine.start c) u → Receives u

namespace Law

variable (L : Law (P := P) c env J R)
include L

theorem counted (reach : Reaches c env (Machine.start c) u) : HandlesCountedIn u := by
  obtain ⟨_, _, facts⟩ := L.facts u reach
  exact facts.faithful.counted u ⟨reach, .refl _⟩

theorem rows : ∀ v : Machine P, Reaches c env (Machine.start c) v → RowsStayLocalIn c env v := by
  intro v reach
  obtain ⟨_, _, facts⟩ := L.facts v reach
  exact facts.faithful.stayLocal

theorem good (reach : Reaches c env (Machine.start c) u) : MemberStands.Good c env u :=
  ⟨reach, L.counted reach, All.passed (fun _ pass => L.counted pass.1) ⟨reach, .refl _⟩⟩

theorem state (reach : Reaches c env (Machine.start c) u) (running : u.ended = none) :
    Lineage.State c env u u := by
  obtain ⟨_, _, facts⟩ := L.facts u reach
  exact stateOf facts running

theorem owned (reach : Reaches c env (Machine.start c) u) : StoredHandlesLive u := (L.handles u reach).owed.live

/-- What an atomic statement is on is shared, lives and has a holder. -/
theorem statement (reach : Reaches c env (Machine.start c) u) (look : u.strand? w = some x)
    (holds : HeldLive.Holds x o) :
    OfShared u o ∧ u.liveAt o = true ∧ u.heldAt o (.statement w) = true := by
  have mem := List.mem_of_find?_eq_some look
  obtain ⟨ob, found, live⟩ := (L.good reach).all x mem o holds
  refine ⟨heldShared L.rows reach x mem o holds, HandleOrder.live_of_there found live, ?_⟩
  simp only [Machine.heldAt, look, Option.any_some, Bool.or_eq_true, List.contains_iff_mem]
  exact holds

end Law

/-- A machine that takes a step has not ended. -/
theorem runs (step : stepAt c env u src = some n) : u.ended = none := by
  cases h : u.ended with
  | none => rfl
  | some v =>
    have none := endedTakesNoStep C P c env u src (by rw [h]; rfl)
    rw [step] at none
    cases none

/-! ## What a member holds and what it accessed -/

/-- A holder of member `z`: a place of its own, or the result or the
statement of a strand under it. -/
def Inside (z : StrandId) : HandleHolder → Prop
  | .place p => OwnRoot z p.root
  | .result s => z <+: s
  | .statement s => z <+: s
  | .status => False

theorem own_binding {act : ActId} {name : String} : OwnRoot z (.binding act name) ↔ z <+: act.1 := by
  obtain ⟨o, l⟩ := act
  simp [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix]

theorem own_state : OwnRoot z (.state i) ↔ z <+: i.1 := by
  obtain ⟨o, l⟩ := i
  simp [OwnRoot, ownRootB, List.isPrefixOf_iff_prefix]

/-- An access that a strand under `z` made, and of which `ok` holds, covers
the place. -/
def Near (u : Machine P) (z : StrandId) (ok : Access → Prop) (p : Place) : Prop :=
  ∃ d ∈ u.trace.toList, z <+: d.origin ∧ ∃ b, d.kind = .access b ∧ ok b ∧ b.place.covers p = true

/-- Each object whose state a strand under `z` accessed was created under `z`,
or is one that `z` was started within a statement on. -/
def Traced (u : Machine P) (z : StrandId) : Prop :=
  ∀ d ∈ u.trace.toList, z <+: d.origin → ∀ b, d.kind = .access b → ∀ i, b.place.root = .state i →
    z <+: i.1 ∨ ∃ st, u.strand? z = some st ∧ i ∈ st.within

/-- Every holder of a shared object that was created under `z` is one of the
member's, or a place that a strand under `z` wrote. -/
def Known (u : Machine P) (z : StrandId) : Prop :=
  ∀ o, OfShared u o → u.liveAt o = true → z <+: o.1 → ∀ h, u.heldAt o h = true →
    Inside z h ∨ ∃ p, h = .place p ∧ Near u z (fun b => b.kind = .write) p

/-- As `Known`, of the places alone. -/
def KnownPlaces (u : Machine P) (z : StrandId) : Prop :=
  ∀ o, OfShared u o → z <+: o.1 → ∀ p, u.heldAt o (.place p) = true →
    OwnRoot z p.root ∨ Near u z (fun b => b.kind = .write) p

theorem live_place (owned : StoredHandlesLive u) (held : u.heldAt o (.place p) = true) :
    u.liveAt o = true := by
  obtain ⟨ob, found, live⟩ := MemberFresh.stored_there owned
    (show u.store.get? p = some (.owned (.handle o)) from of_decide_eq_true held) (List.mem_singleton.mpr rfl)
  exact HandleOrder.live_of_there found live

theorem Known.places (known : Known u z) (owned : StoredHandlesLive u) : KnownPlaces u z := by
  intro o shared own p held
  rcases known o shared (live_place owned held) own _ held with inside | ⟨p', eq, near⟩
  · exact .inl inside
  · cases eq
    exact .inr near

/-! ## The step outside -/

/-- Member `z` of a taken site runs at `m`, and the step from `u` to `n` is of
a strand that runs outside it at `m`. From `m` to `u` only the member and that
strand took steps. -/
structure Outer (c : C) (env : Env) (J : Judges Q) (R : CellDomain) (m : Machine P) (z : StrandId)
    (k : MemberKey) (u n : Machine P) (src : StepSource) : Prop where
  law : Law (P := P) c env J R
  base : Reaches c env (Machine.start c) m
  running : m.ended = none
  mem : (z, k) ∈ m.members
  taken : k.taken = true
  busy : ∃ st, m.strand? z = some st ∧ st.completed = false
  path : Reaches c env m u
  keeps : Keeps m u
  step : stepAt c env u src = some n
  live : src ≠ .terminate
  sides : Sides m z src.concerns
  outside : ¬ z <+: src.concerns
  others : ∀ w y, w ≠ src.concerns → ¬ z <+: w → m.strand? w = some y → u.strand? w = some y
  holds : ∀ y o, u.strand? src.concerns = some y → HeldLive.Holds y o →
    ∃ y', m.strand? src.concerns = some y' ∧ HeldLive.Holds y' o
  stand : ∀ i a, StateUse u n src i a → (u.obj? i = none ∧ n.obj? i ≠ none) ∨
    Stands m src.concerns z i False (Owing u src i ∧ OfShared u i)
  known : Known m z
  places : KnownPlaces u z
  owed : ∀ i, OfShared u i → Owing u src i → ¬ z <+: i.1
  traced : Traced u z

namespace Outer

variable (O : Outer c env J R m z k u n src)
include O

theorem reach : Reaches c env (Machine.start c) u := reaches_append O.base O.path

theorem next : Reaches c env (Machine.start c) n := O.reach.tail O.step

theorem state : Lineage.State c env m m := O.law.state O.base O.running

theorem stateU : Lineage.State c env u u := O.law.state O.reach (runs O.step)

theorem present : Present u z := by
  obtain ⟨st, look, _⟩ := O.busy
  obtain ⟨st', look', _⟩ := O.keeps.records _ _ look
  exact ⟨st', look'⟩

theorem inner : ∀ w x, z <+: w → m.strand? w = some x → x.member = true :=
  membersUnder O.state O.mem O.taken

theorem owner : Owner u src.concerns (u.originOf src.concerns) := by
  obtain ⟨_, _, mv⟩ := moves O.reach O.step O.live
  exact ownerOf O.reach mv.before

/-- The step runs in no origin under the member. -/
theorem out : ¬ z <+: u.originOf src.concerns :=
  fun pre => O.outside (O.owner.longest z O.present pre)

theorem whole : Keeps m n := O.keeps.trans (keepsStep O.reach O.step O.live)

theorem beside : Beside c env m z k z src.concerns := by
  obtain ⟨st, look, busy⟩ := O.busy
  obtain ⟨y, hy⟩ := O.sides.right
  exact ⟨O.base, O.state, O.mem, O.taken, ⟨st, look, busy⟩, (ownerOf O.base look).under,
    fun pre => O.outside ((ownerOf O.base hy).longest z ⟨st, look⟩ pre), O.sides⟩

/-- Where an access of the step stands in the trace. -/
theorem event (he : e ∈ stepEvents u n) (kind : e.kind = .access a) :
    e ∈ n.trace.toList ∧ e.strand = src.concerns ∧ src.concerns <+: e.origin := by
  rcases StepEvents.source O.step he with ⟨es, eo, _⟩ | ⟨_, v, other⟩
  · exact ⟨List.mem_of_mem_drop he, es, by rw [eo]; exact O.owner.under⟩
  · rw [kind] at other
    cases other

/-- The step accesses no binding of an activation begun under the member. -/
theorem noBinding (he : e ∈ stepEvents u n) (kind : e.kind = .access a) {act : ActId} {name : String}
    (root : a.place.root = .binding act name) : ¬ z <+: act.1 := by
  obtain ⟨_, _, facts⟩ := O.law.facts n O.next
  obtain ⟨mem, es, under⟩ := O.event he kind
  exact O.beside.noInside facts O.whole mem es under kind root

/-- No strand above the one outside holds an object created under the
member. -/
theorem noHolder {h : Strand P} (look : m.strand? w = some h) (holds : HeldLive.Holds h i)
    (above : w <+: src.concerns) : ¬ z <+: i.1 := by
  intro own
  obtain ⟨shared, live, held⟩ := O.law.statement O.base look holds
  rcases O.known i shared live own _ held with inside | ⟨_, eq, _⟩
  · exact O.outside (Lineage.chain inside above)
  · cases eq

/-- The step accesses no state of an object created under the member. -/
theorem noState (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (root : a.place.root = .state i) :
    ¬ z <+: i.1 := by
  have use := stateUse O.reach O.step (O.law.receives u O.reach) he kind root
  rcases O.stand i a use with ⟨absent, there⟩ | stands
  · rw [born O.reach O.step absent there]
    exact O.out
  · cases stands with
    | fresh _ no => exact no.elim
    | held look active holds =>
      obtain ⟨h, hh, own, under⟩ := holderUnder O.base _ _ (Nat.lt_succ_self _)
        (List.mem_of_find?_eq_some look) active i holds
      rw [foundId look] at under
      exact O.noHolder (strand?_of_nodup (strandIds_nodup O.base) hh) (.inl own) (under.pre (logged O.base))
    | test look mode named _ => exact O.noHolder look (begun_holds mode named) (Lineage.self _)
    | owed _ own => exact O.owed i own.2 own.1

/-- An event of the member before the step, seen from the machine after it. -/
theorem earlier (hd : d ∈ u.trace.toList) (under : z <+: d.origin) (kind : d.kind = .access b) :
    d ∈ n.trace.toList ∧ z <+: d.strand ∧ d.strand <+: d.origin ∧ d.strand ≠ src.concerns ∧
      Separated m d.strand src.concerns := by
  obtain ⟨i, hi⟩ : ∃ i : Nat, u.trace[i]? = some d := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩
  have own := (logged O.reach).homes i d hi fun v h => by
    rw [kind] at h
    cases h
  have pre := own.longest z O.present under
  exact ⟨(keepsStep O.reach O.step O.live).trace.subset hd, pre, own.under,
    fun eq => O.outside (eq ▸ pre), separatedBelow O.inner pre O.sides.apart⟩

/-- An access of the step to a binding, a named constant or a state overlaps
an earlier access of the member only where both read. -/
theorem spares (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (hd : d ∈ u.trace.toList)
    (under : z <+: d.origin) (kind' : d.kind = .access b) (over : a.overlaps b = true)
    (root : ¬ ∃ i, a.place.root = .frozen i ∨ a.place.root = .word i) :
    a.writes = false ∧ b.writes = false := by
  obtain ⟨V, den, facts⟩ := O.law.facts n O.next
  obtain ⟨mem, es, above⟩ := O.event he kind
  obtain ⟨mem', pre, home, ne, sep⟩ := O.earlier hd under kind'
  have same : a.place.root = b.place.root := HandleOrder.roots_eq over
  have others (free : a.place.root.ofNoObject) : a.writes = false ∧ b.writes = false :=
    bindingsApart facts (sep.symm.carry O.whole) (Ne.symm ne) mem mem' es rfl above home kind kind' free over
  cases r : a.place.root with
  | binding act name => exact others (by rw [r]; trivial)
  | constant name => exact others (by rw [r]; trivial)
  | frozen i => exact absurd ⟨i, .inl r⟩ root
  | word i => exact absurd ⟨i, .inr r⟩ root
  | state i =>
    have use := stateUse O.reach O.step (O.law.receives u O.reach) he kind r
    rcases O.traced d hd under b kind' i (same.symm.trans r) with own | ⟨st, look, within⟩
    · exact absurd own (O.noState he kind r)
    · obtain ⟨st₀, look₀, busy⟩ := O.busy
      obtain ⟨st₁, look₁, keep, _⟩ := O.keeps.records _ _ look₀
      rw [Option.some.inj (look.symm.trans look₁), keep.within] at within
      have empty : st₀.holding = [] := (O.state.get look₀).empty (O.inner z st₀ (Lineage.self z) look₀)
      have reaches : i ∈ st₀.reach.holding := by simpa [Strand.reach, empty] using within
      have good := O.law.good O.base
      have counted := good.reached look₀ busy reaches
      rcases O.stand i a use with ⟨absent, _⟩ | stands
      · exact absurd absent (HandlePlaces.stays O.base O.path (counted_there counted))
      · cases meet good O.sides O.beside.quiet (.held look₀ busy reaches : Stands m z src.concerns i False False)
          stands with
        | fresh _ no => exact no.elim
        | owed _ no => exact no.elim
        | held _ look look' active active' holds holds' =>
          obtain ⟨h, hh, own, below, below'⟩ := commonHolder O.law.atomic O.base look look' active active'
            holds holds'
          obtain ⟨v, v', ⟨k, k', hk, hk', rest⟩, up, up'⟩ := heldSiblings O.base O.sides below below'
          have found := strand?_of_nodup (strandIds_nodup O.base) hh
          have notT : h.id ≠ src.concerns := fun eq => O.sides.up (eq ▸ below)
          have notZ : ¬ z <+: h.id := by
            intro sub
            have eq : h.id = z := Lineage.equal (below.pre (logged O.base)) (Lineage.lengthLe sub)
            rw [eq] at found
            rw [Option.some.inj (found.symm.trans look₀), empty] at own
            cases own
          obtain ⟨_, _, mv⟩ := moves O.reach O.step O.live
          have later := mv.adds.kept _ _ notT (O.others _ _ notT notZ found)
          obtain ⟨ob, there, lives⟩ := (O.law.good O.next).all h (List.mem_of_find?_eq_some later) i (.inl own)
          have still {b : Access} (at' : b.place.root = .state i) : n.cleanupObject? b.place = none := by
            simp [Machine.cleanupObject?, at', there, lives]
          obtain ⟨j, hj⟩ : ∃ j : Nat, n.trace[j]? = some e := by
            obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
            exact ⟨j, by rw [← Array.getElem?_toList]; exact hj⟩
          obtain ⟨l, hl⟩ : ∃ l : Nat, n.trace[l]? = some d := by
            obtain ⟨l, hl⟩ := List.getElem?_of_mem mem'
            exact ⟨l, by rw [← Array.getElem?_toList]; exact hl⟩
          have back : b.overlaps a = true := by
            simpa only [Access.overlaps, Place.overlaps, Bool.or_comm] using over
          exact (siblingsApart facts hl hj (by rw [es]; exact ne)
            ⟨k, k', O.whole.members _ hk, O.whole.members _ hk', rest⟩ (Lineage.chain up under)
            (Lineage.chain up' above) kind' kind (noRelease hl kind' (still (same.symm.trans r)))
            (noRelease hj kind (still r)) back (by rw [same.symm.trans r]; rfl)).symm

/-! ## Joins -/

/-- The step joins no strand under the member. -/
theorem noJoin (he : e ∈ stepEvents u n) (kind : e.kind = .join w) : ¬ z <+: w := by
  intro pre
  obtain ⟨_, _, _, _, _, j, eq⟩ := joined O.stateU O.reach O.step he kind
  rcases lastChild (eq ▸ pre) with sub | same
  · exact O.out sub
  · obtain ⟨st, look, _⟩ := O.busy
    obtain ⟨st', look', keep, _⟩ := O.keeps.records _ _ look
    have is := O.inner z st (Lineage.self z) look
    obtain ⟨q, j', edge, own⟩ := (logged O.reach).parent look' (keep.member.trans is)
    obtain ⟨rfl, _⟩ := Lineage.sameEdge (edge.symm.trans same)
    have starter : st'.starter = src.concerns := by
      obtain ⟨_, _, b⟩ := (logged O.reach).begun z st' look'
        ((logged O.reach).apart look' (keep.member.trans is)).2.1
      obtain ⟨_, _, mv⟩ := moves O.reach O.step O.live
      exact own.unique O.owner (b.starter (keep.member.trans is) ▸ (logged O.reach).known _ _ b.here)
        ⟨_, mv.before⟩
    exact O.sides.up (.member look is (by rw [← keep.starter, starter]; exact .self))

/-- The member accesses no binding of a strand that the step joins, in any
trace that the two are in or that follows the member's first machine. -/
theorem noJoinedAt {N : Machine P} {V : Views Q} {den : Denotes Q} (facts : MemberFacts c env J V den R N)
    (keep : Keeps m N) (he : e ∈ stepEvents u n) (kind : e.kind = .join w) (mem : d ∈ N.trace.toList)
    (pre : z <+: d.strand) (home : d.strand <+: d.origin) (kind' : d.kind = .access b) {act : ActId}
    {name : String} (root : b.place.root = .binding act name) : act.1 ≠ w := by
  intro eq
  obtain ⟨x, look, owes, joins, ⟨yw, hw⟩, j, edge⟩ := joined O.stateU O.reach O.step he kind
  have sep := separatedBelow O.inner pre O.sides.apart
  have log := logged O.base
  have longer : ¬ w <+: src.concerns := by
    intro sub
    have := Lineage.lengthLe sub
    have := Lineage.lengthLe O.owner.under
    have := congrArg List.length edge
    simp at this
    omega
  rcases side facts keep sep.symm mem rfl home kind' root with
    ⟨d', _, ⟨y, hy, no⟩, apart, iso⟩ | ⟨v, _, _, up, _, no⟩
  · have there : Present u d' := by
      obtain ⟨y', hy', _⟩ := O.keeps.records _ _ hy
      exact ⟨y', hy'⟩
    by_cases left : d' <+: src.concerns
    · refine apart ⟨fun _ => iso.mpr ?_, fun _ => left⟩
      rw [eq, edge]
      exact Lineage.chain (Lineage.chain left O.owner.under) ⟨[j], rfl⟩
    · have right : d' <+: d.strand :=
        Classical.byContradiction fun out => apart ⟨fun h => absurd h left, fun h => absurd h out⟩
      have inside := iso.mp right
      rw [eq, edge] at inside
      rcases lastChild inside with sub | same
      · exact left (O.owner.longest d' there sub)
      · have whole : d' = w := same.trans edge.symm
        have above : d' <+: z := by
          rcases List.prefix_or_prefix_of_prefix right pre with h | h
          · exact h
          · have is := O.inner d' y h hy
            rw [no] at is
            cases is
        obtain ⟨st, lookz, busy⟩ := O.busy
        obtain ⟨c₀, context, below⟩ := top log _ z (Nat.le_refl _) ⟨st, lookz⟩
        have high := below.above log ⟨y, hy, no⟩ above
        have long : c₀ ≠ [] := by
          rintro rfl
          have nil := List.prefix_nil.mp high
          rw [nil] at same
          simp at same
        obtain ⟨y₀, hy₀, no₀⟩ := context
        obtain ⟨y₁, hy₁, keep₁, _⟩ := keep.records _ _ hy₀
        have iso₀ := startedStrandIsolated C P c env N facts.values facts.reached facts.faithful.stayLocal c₀ d b
          act.1 act.2 name long ⟨y₁, hy₁, keep₁.member.trans no₀⟩ mem kind' root
        have low := iso₀.mp (Lineage.chain (below.pre log) pre)
        rw [eq] at low
        have one : c₀ = w := Lineage.equal low (Lineage.lengthLe (whole ▸ high))
        have same₀ := O.others c₀ y₀ (fun eq => longer (by rw [← one, eq]; exact Lineage.self _))
          (fun sub => by
            have is := O.inner c₀ y₀ sub hy₀
            rw [no₀] at is
            cases is) hy₀
        have record := (FrameStep.inv_reaches O.reach (FrameStep.inv_start c)).record
        have done := (joinsFirst record O.step O.live look owes joins).1 y₀ (by rw [← one]; exact same₀)
        rw [doneBelow log below hy₀ done st lookz] at busy
        cases busy
  · refine no (Lineage.chain up ?_)
    rw [eq, edge]
    exact Lineage.chain O.owner.under ⟨[j], rfl⟩

/-- The member accessed no binding of a strand that the step joins. -/
theorem noJoined (he : e ∈ stepEvents u n) (kind : e.kind = .join w) (hd : d ∈ u.trace.toList)
    (under : z <+: d.origin) (kind' : d.kind = .access b) {act : ActId} {name : String}
    (root : b.place.root = .binding act name) : act.1 ≠ w := by
  obtain ⟨V, den, facts⟩ := O.law.facts n O.next
  obtain ⟨mem, pre, home, _⟩ := O.earlier hd under kind'
  exact O.noJoinedAt facts O.whole he kind mem pre home kind' root

/-! ## Handles -/

/-- The step accesses nothing over a place of the member's own, outside frozen
values and words. -/
theorem noOwn (none : ¬ ∃ i, p.root = .frozen i ∨ p.root = .word i) (own : OwnRoot z p.root)
    (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (cov : a.place.covers p = true) : False := by
  have root := HandleOrder.covers_root cov
  cases r : p.root with
  | binding act name => exact O.noBinding he kind (root.symm.trans r) (own_binding.mp (r ▸ own))
  | state i => exact O.noState he kind (root.symm.trans r) (own_state.mp (r ▸ own))
  | frozen i => exact none ⟨i, .inl r⟩
  | word i => exact none ⟨i, .inr r⟩
  | constant name =>
    rw [r] at own
    simp [OwnRoot, ownRootB] at own

/-- A place of the member's that holds a handle of a shared object, or one
that the member accessed, is no place the step writes or consumes. -/
theorem noWrite (shared : OfShared u o) (held : u.heldAt o (.place p) = true)
    (at_ : OwnRoot z p.root ∨ Near u z (fun _ => True) p) (he : e ∈ stepEvents u n) (kind : e.kind = .access a)
    (cov : a.place.covers p = true) : a.writes = false := by
  have root := HandleOrder.covers_root cov
  have none := heldRoot O.reach (O.law.handles u O.reach).frozen shared
    (show u.store.get? p = some (.owned (.handle o)) from of_decide_eq_true held) (List.mem_singleton.mpr rfl)
  rcases at_ with own | ⟨d, hd, under, b, kind', _, cov'⟩
  · exact (O.noOwn none own he kind cov).elim
  · exact (O.spares he kind hd under kind' (JoinProtection.overlapsOfCommon cov cov')
      (by rw [← root]; exact none)).1

/-- The step takes no handle of a shared object from the member's holders, nor
from a place that the member accessed. -/
theorem noTake (shared : OfShared u o) {h : HandleHolder} (held : u.heldAt o h = true)
    (at_ : Inside z h ∨ ∃ p, h = .place p ∧ Near u z (fun _ => True) p) : u.takes n src o h = false := by
  cases h with
  | place p =>
    have at_ : OwnRoot z p.root ∨ Near u z (fun _ => True) p := by
      rcases at_ with inside | ⟨p', eq, near⟩
      · exact .inl inside
      · cases eq
        exact .inr near
    cases taken : u.takes n src o (.place p) with
    | false => rfl
    | true =>
      exfalso
      simp only [Machine.takes, Bool.or_eq_true] at taken
      rcases taken with wrote | ends
      · obtain ⟨e, he, wrote⟩ := List.any_eq_true.mp wrote
        split at wrote
        · rename_i a kind
          simp only [Bool.and_eq_true] at wrote
          rw [O.noWrite shared held at_ he kind wrote.2] at wrote
          cases wrote.1
        · cases wrote
      · split at ends
        · rename_i s l name root
          simp only [Bool.and_eq_true] at ends
          obtain ⟨e, he, kind⟩ := List.any_eq_true.mp ends.2
          have kind : e.kind = .join s := by simpa using kind
          rcases at_ with own | ⟨d, hd, under, b, kind', _, cov⟩
          · exact O.noJoin he kind (own_binding.mp (root ▸ own))
          · exact O.noJoined he kind hd under kind' ((HandleOrder.covers_root cov).symm.trans root) rfl
        · cases ends
  | result s =>
    rcases at_ with inside | ⟨_, eq, _⟩
    · cases taken : u.takes n src o (.result s) with
      | false => rfl
      | true =>
        obtain ⟨e, he, kind⟩ := List.any_eq_true.mp
          (show (stepEvents u n).any (·.kind == .join s) = true from taken)
        exact absurd inside (O.noJoin he (by simpa using kind))
    · cases eq
  | statement s =>
    rcases at_ with inside | ⟨_, eq, _⟩
    · have inside : z <+: s := inside
      have ne : (s == src.concerns) = false := beq_eq_false_iff_ne.mpr fun eq => O.outside (eq ▸ inside)
      simp [Machine.takes, ne]
    · cases eq
  | status => rfl

/-- A holder that the step does not take from holds after it. -/
theorem stillHeld (live : u.liveAt o = true) (shared : OfShared u o) {h : HandleHolder}
    (held : u.heldAt o h = true)
    (at_ : Inside z h ∨ ∃ p, h = .place p ∧ Near u z (fun _ => True) p) : n.heldAt o h = true := by
  rcases (O.law.moves C P c env u n src O.reach O.step (O.law.counted O.reach) (O.law.counted O.next) o).2.1
    live h held with still | taken
  · exact still
  · rw [O.noTake shared held at_] at taken
    cases taken

/-- The step puts no handle of a shared object at a holder of the member's. -/
theorem noPut (shared : OfShared n o) {h : HandleHolder} (held : n.heldAt o h = true)
    (puts : u.puts n src o h = true) : ¬ Inside z h := by
  intro inside
  cases h with
  | place p =>
    have none := heldRoot O.next (O.law.handles n O.next).frozen shared
      (show n.store.get? p = some (.owned (.handle o)) from of_decide_eq_true held) (List.mem_singleton.mpr rfl)
    have own : OwnRoot z p.root := inside
    simp only [Machine.puts, Bool.or_eq_true] at puts
    rcases puts with wrote | begun
    · obtain ⟨e, he, wrote⟩ := List.any_eq_true.mp wrote
      split at wrote
      · rename_i a kind
        simp only [Bool.and_eq_true] at wrote
        exact O.noOwn none own he kind wrote.2
      · cases wrote
    · split at begun
      · rename_i act name root
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at begun
        have own : z <+: act.1 := own_binding.mp (root ▸ own)
        rcases begun_origin O.reach O.step (by simpa using begun.1) begun.2 with eq | ⟨q, eq, absent⟩
        · exact O.out (eq ▸ own)
        · rcases lastChild (eq ▸ own) with sub | same
          · exact O.out sub
          · exact absent (by rw [eq, ← same]; exact O.present)
      · cases begun
  | result s =>
    have inside : z <+: s := inside
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    exact O.outside (puts.1 ▸ inside)
  | statement s =>
    have inside : z <+: s := inside
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at puts
    exact O.outside (puts.1 ▸ inside)
  | status => exact inside

/-- A place that holds a handle of a shared object created under the member
is no place above which the step accesses. -/
theorem noSource (shared : OfShared u o) (own : z <+: o.1) {q : Place} (held : u.heldAt o (.place q) = true)
    (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (cov : a.place.covers q = true) : False := by
  have root := HandleOrder.covers_root cov
  have none := heldRoot O.reach (O.law.handles u O.reach).frozen shared
    (show u.store.get? q = some (.owned (.handle o)) from of_decide_eq_true held) (List.mem_singleton.mpr rfl)
  rcases O.places o shared own q held with inside | ⟨d, hd, under, b, kind', wrote, cov'⟩
  · exact O.noOwn none inside he kind cov
  · have reads := (O.spares he kind hd under kind' (JoinProtection.overlapsOfCommon cov cov')
      (by rw [← root]; exact none)).2
    simp [Access.writes, wrote] at reads

/-- The step uses no shared object that was created under the member. -/
theorem uses (shared : OfShared n o) (he : e ∈ stepEvents u n) {f : Bool}
    (use : e.kind.objectUse = some (o, f)) : ¬ z <+: o.1 := by
  intro own
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  have uses : e.kind.usesObject o = true := by
    unfold EvKind.usesObject
    split
    · rename_i eq
      rw [eq] at use
      cases use
    · simp [use]
  have fresh (absent : u.obj? o = none) : False := by
    obtain ⟨_, found, _⟩ := shared
    exact O.out (born O.reach O.step absent (by rw [found]; simp) ▸ own)
  have there : u.obj? o ≠ none := fun absent => fresh absent
  have before := sharedBefore O.reach O.step shared there
  obtain ⟨s, x, prior, source, look, here, seen, _, _⟩ := HandleOrder.origin O.reach O.step low hj uses
  have name : src.concerns = s := by rw [source]; rfl
  have look' : u.strand? src.concerns = some x := by rw [name]; exact look
  have mem := List.mem_of_find?_eq_some look
  have id : x.id = s := StepWalk.found_id look
  have taken : StepTaken c env n u x.id := by
    have step := O.step
    rw [source] at step
    rw [id]
    exact ⟨O.reach, n, step, .refl _⟩
  have rows := (O.law.rows n O.next).1 u x
  have selects {g : Frame P} {accs : List Access} (all : StepUses.ReadsIn prior accs)
      (sel : SelectsHandle (FrozenBorrow.Order.Keeps u x.id) u.store x g (ReadIn accs) o) : False := by
    obtain ⟨p, q, from', cov, held⟩ := selectsPlace O.reach (O.law.handles u O.reach).frozen before sel
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ (all _ from')
    exact O.noSource before own held (mem_events low' hd) dk cov
  have statement (holds : HeldLive.Holds x o) : False := by
    obtain ⟨y', look'', holds'⟩ := O.holds x o look' holds
    exact O.noHolder look'' holds' (Lineage.self _) own
  have ending (ends : e.kind = .handleEnd o ∨ e.kind = .close o) : False := by
    rcases ((O.law.moves C P c env u n src O.reach O.step (O.law.counted O.reach) (O.law.counted O.next)
      o).2.2.2.2 there j e low hj ends).2 with held | ⟨p, l, d, a, held, low', _, hd, dk, _, cov⟩
    · simp only [Machine.heldAt, look', Option.any_some, Bool.or_eq_true, List.contains_iff_mem] at held
      exact statement held
    · exact O.noSource before own held (mem_events low' hd) dk cov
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
    exact fresh (eq ▸ absent)
  | effect mode selected =>
    have eq := named rfl
    exact statement (.inr (by rw [mode, ← eq]; exact List.contains_iff_mem.mpr selected))
  | complete held =>
    have eq := named rfl
    exact statement (.inl (eq ▸ held))
  | close i =>
    have eq := named rfl
    exact ending (.inr (by rw [eq]))
  | handleEnd i =>
    have eq := named rfl
    exact ending (.inl (by rw [eq]))
  | life owes found live =>
    have eq := named rfl
    rw [eq] at owes found
    exact O.owed o before ⟨s, x, source, look, .life owes found live⟩ own

end Outer

/-- How the state of an object that a step from `u` accesses stands at `u` for
a strand beside it. -/
theorem standsHere (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (live : src ≠ .terminate) (use : StateUse u n src i a) :
    (u.obj? i = none ∧ n.obj? i ≠ none) ∨ Stands u src.concerns z i False (Owing u src i ∧ OfShared u i) := by
  cases use with
  | made absent there => exact .inl ⟨absent, there⟩
  | held look holds =>
    obtain ⟨_, _, mv⟩ := moves reach step live
    exact .inr (.held look (mv.adds.active _ _ rfl look) holds)
  | test look mode named _ alone => exact .inr (.test look mode named fun w hw ne _ => alone w hw ne)
  | over owes shared =>
    have zero : OtherStep.Zero u i := by
      obtain ⟨s, x, _, look, over⟩ := owes
      exact over.zero reach (List.mem_of_find?_eq_some look)
    exact .inr (.owed zero ⟨owes, shared⟩)

end MemberOutside
end Kernel
