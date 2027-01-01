module

public import Whitefoot.ConcurrencyProof.MemberStands

/-!
# Words and own bindings of a member beside a step outside it (#1958)

A program access to a frozen value or a word is the write that creates it, a
read or claim whose handle the step selected, or a guard's read
(`ValueUse`). A member that a site launched reads or claims only words that
are confined to it (`SitesFaithfulIn`), so each word it accesses was created
under it (`Beside.wordInside`). A step outside the member selects no handle
that is confined to it, so it accesses no such word (`Beside.wordOutside`). The
two steps of a `MemberPair` therefore never access one word.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

@[expose] public section


namespace Kernel
namespace MemberWords

open Lineage HeldLive StrandTrace StrandOrder MemberBeside MemberObjects StepUses

variable {C P : Type} [Code C P] {c : C} {env : Env} {u m n N : Machine P}
  {src : StepSource} {s t v w z d : StrandId} {k : MemberKey} {st x y : Strand P} {o : ObjId}
  {e : Event} {a : Access}

/-! ## Program accesses to a frozen value or a word -/

/-- Each place `source` names is one the step from `u` to `n` reads. -/
def Reads (u n : Machine P) (source : Place → Prop) : Prop :=
  ∀ p, source p → ∃ e ∈ stepEvents u n, e.kind = .access { kind := .read, place := p }

/-- How a step that is no cleanup accesses the frozen value or the word of
object `o`. The step reads the object's handle, or `kept` holds of a frozen
object. -/
inductive ValueUse (kept : ObjId → Prop) (u n : Machine P) (src : StepSource) (o : ObjId) (a : Access) : Prop
  | made (own : o.1 = u.originOf src.concerns) (absent : u.obj? o = none) (there : n.obj? o ≠ none)
  | selected {x y : Strand P} {f : Frame P} {source : Place → Prop} (look : u.strand? src.concerns = some x)
      (reach : ∀ i ∈ y.reach.holding, i ∈ x.reach.holding ∨ x.mode.begun i = true)
      (sel : SelectsHandle kept u.store y f source o ∨ a.place.root = .frozen o ∧ kept o)
      (reads : Reads u n source)
      (links : ∀ p i, source p → p.root = .frozen i → u.liveAt i = true)
      (live : u.liveRoot o a.place.root = true) (word : a.place.root = .word o → a.shared = true)
      (frozen : a.place.root = .frozen o → a.writes = false)
  | guard {x : Strand P} {f : Frame P} {callers : List (Frame P)} {i : ObjId} {h : Atomic}
      {seen : List (Held × Nat)} {next : P} (look : u.strand? src.concerns = some x)
      (mode : x.mode = .atomic i h seen next) (frames : x.frames = f :: callers)
      (source : u.guardWordSource f.act a.place = true) (read : a.kind = .read)

theorem cleans_end {x : Strand P} {ob : Obj} {r : Option Place} {rest : List Pending}
    (look : u.strand? s = some x) (active : x.completed = false) (owes : x.pending = .endOfLife o r :: rest)
    (found : u.obj? o = some ob) (kind : ob.kind ≠ .shared) : u.sourceCleans (.strand s) = true := by
  simp [Machine.sourceCleans, Machine.cleansNext, look, active, owes, Machine.cleanupEntry, Machine.unshared,
    found, kind]

theorem cleans_release {x : Strand P} {ob : Obj} {p : Place} {walk : Owned → List ObjId} {rest : List Pending}
    (look : u.strand? s = some x) (active : x.completed = false) (owes : x.pending = .release p walk :: rest)
    (found : u.obj? o = some ob) (dead : ob.live = false) (zero : ob.handles = 0)
    (eq : p = ⟨ob.kind.root o, []⟩) (kind : ob.kind ≠ .shared) : u.sourceCleans (.strand s) = true := by
  have here : u.cleanupObject? p = some o := by
    subst eq
    cases k : ob.kind <;> simp [Machine.cleanupObject?, ObjKind.root, found, dead, zero, k]
  simp [Machine.sourceCleans, Machine.cleansNext, look, active, owes, Machine.cleanupEntry, here,
    Machine.unshared, found, kind]

theorem kind_of_root {k : ObjKind} {i : ObjId} (h : k.root i = .frozen o ∨ k.root i = .word o) :
    k ≠ .shared ∧ i = o := by
  cases k <;> simp [ObjKind.root] at h ⊢ <;> exact h

theorem valueUse (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (faith : RowsStayLocalIn c env n) {kept : Machine P → StrandId → ObjId → Prop} (rows : RowsKeptBy kept c env n)
    (own : u.sourceCleans src = false) (he : e ∈ stepEvents u n)
    (kind : e.kind = .access a) (root : a.place.root = .frozen o ∨ a.place.root = .word o) :
    ValueUse (kept u src.concerns) u n src o a := by
  obtain ⟨j, low, hj⟩ := HandleOrder.step_index he
  have uses : e.kind.usesObject o = true := by rw [kind]; exact HandleOrder.access_uses root
  obtain ⟨s, x, before, rfl, look, here, seen, _, _⟩ := HandleOrder.origin reach step low hj uses
  have id : x.id = s := StepWalk.found_id look
  have mem := List.mem_of_find?_eq_some look
  have taken : StepTaken c env n u x.id := by
    rw [id]
    exact ⟨reach, n, step, .refl _⟩
  obtain ⟨_, _, mv⟩ := moves reach step (by intro h; cases h)
  have active : x.completed = false := mv.adds.active _ _ rfl look
  have reads {prior : List Access} (all : StepUses.ReadsIn before prior) : Reads u n (ReadIn prior) := by
    intro p h
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ (all _ h)
    exact ⟨d, mem_events low' hd, dk⟩
  have from' := here.src
  rw [kind] at from' uses
  cases from' with
  | idle h =>
    rw [h o] at uses
    cases uses
  | @row f _ _ _ _ prior _ rest deferred ran split all =>
    have sources := (rows.1 u x _ _ _ _ _ taken mem ran.mode ran.owes ran.frames ran.row).1
    rw [id] at sources
    have here := sources.1 _ _ _ split
    have links := HandleOrder.links_of sources
    have adm := ReplayMatch.rowAdmittedFrom x.reach _ ran.row (by simp [RowEvent.accesses]) { a with deferred }
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    have both : HandleSource _ _ _ _ prior a.place := here
    refine .selected (y := x) (f := f) look (fun _ h => .inl h) (source := ReadIn prior) ?_ (reads all)
      (fun q t' h r => links q t' (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r) ?_
      (fun r => ReplayMatch.word_shared adm r) fun r => ?_
    · rcases root with r | r <;> simp only [HandleSource, r] at both
      · exact both.1.imp (fun h => h) fun h => ⟨r, h⟩
      · exact .inl both.1
    · rcases root with r | r <;>
        · simp only [HandleSource, r] at both
          rw [r]
          exact both.2
    · simp only [Access.admitted, r, beq_iff_eq] at adm
      simp [Access.writes, adm]
  | made kind' after =>
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
    obtain ⟨_, rfl⟩ := kind_of_root root
    obtain ⟨absent, there⟩ := HandleOrder.create_new reach step low' hd dk
    have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
    have valid (i : ObjId) := (ObjectPlaces.reachedFacts law reach).2 i (.frozen i) (Or.inl rfl)
    exact .made ((law (valid _) step).born ((ObjectPlaces.life_none _ _).mpr absent)
      ((ObjectPlaces.life_ne _ _).mpr there)) absent there
  | @word o' h seen' next p w owes mode at_ root' =>
    obtain ⟨_, _, _, _, f, callers, _, _, _, _, _, frames⟩ := StepHistory.beganAt reach s x _ _ _ _ look mode
    exact .guard look mode frames (faith.2.2.1 u x f callers _ _ _ _ _ taken mem mode owes frames at_) rfl
  | @test o' h seen' next reads' prior _ rest owes mode all tested split sn =>
    obtain ⟨le, _, _, _, f, callers, _, _, _, _, _, frames⟩ :=
      StepHistory.beganAt reach s x _ _ _ _ look mode
    have size : seen'.length = h.words.length := Nat.le_antisymm le (List.getElem?_eq_none_iff.mp all)
    have sources := rows.2 u x f callers o' h seen' next true reads' taken mem mode frames size tested
    have side : kept u x.id = kept u (StepSource.strand s).concerns := congrArg (kept u) id
    rw [side] at sources
    have both := sources.1 _ _ _ split
    have links := HandleOrder.links_of sources
    have k := HandleOrder.test_kind _ tested (fun _ h => absurd h List.not_mem_nil) a
      (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    refine .selected (y := { x with holding := h.held o' }) (f := f) look (fun i held => .inr ?_)
      (source := ReadIn prior) ?_ (reads sn)
      (fun q t' h r => links q t' (by unfold ReadIn at h ⊢; rw [split]; exact List.mem_append_left _ h) r) ?_
      (fun r => by simp [Access.shared, r, k]) (fun _ => by simp [Access.writes, k])
    · have held : i ∈ h.held o' := by simpa [Strand.reach, Atomic.held] using held
      rw [mode]
      exact List.contains_iff_mem.mpr held
    · rcases root with r | r <;> simp only [HandleSource, r] at both
      · exact both.1.imp (fun h => h) fun h => ⟨r, h⟩
      · exact .inl both.1
    · rcases root with r | r <;>
        · simp only [HandleSource, r] at both
          rw [r]
          exact both.2
  | @release p walk rest owes =>
    exfalso
    rcases (inv reach).owes x mem (.release p walk) (by rw [owes]; exact List.mem_cons_self) with
      ⟨i, b, found, dead, zero, eq⟩ | ⟨_, adm⟩
    · subst eq
      obtain ⟨shared, _⟩ := kind_of_root root
      rw [cleans_release look active owes found dead zero rfl shared] at own
      cases own
    · have r : p.root = .frozen o ∨ p.root = .word o := root
      rcases r with r | r <;> simp [Access.admitted, r] at adm
  | @emptied o' b ob found after =>
    exfalso
    obtain ⟨l, d, low', _, hd, dk⟩ := seen _ after
    obtain ⟨shared, rfl⟩ := kind_of_root root
    obtain ⟨s', x', r, rest, ob', eq, look', owes, found', _⟩ := HandleOrder.life_new reach step low' hd dk
    cases eq
    cases Option.some.inj (look.symm.trans look')
    rw [cleans_end look active owes found shared] at own
    cases own

/-! ## A binding on one side of two separated strands -/

/-- An access of strand `t` to a binding of `act` puts `act` on the side of
`t` of what separates `s` and `t`. -/
theorem side {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}
    (facts : MemberFacts c env J V den T N) (keeps : Keeps m N) (sep : Separated m s t)
    (he : e ∈ N.trace.toList) (es : e.strand = t) (under : t <+: e.origin) (kind : e.kind = .access a)
    {act : ActId} {name : String} (root : a.place.root = .binding act name) :
    (∃ d, d ≠ [] ∧ IsContext m d ∧ ¬ (d <+: s ↔ d <+: t) ∧ (d <+: t ↔ d <+: act.1)) ∨
      ∃ w v, Siblings m w v ∧ w <+: s ∧ v <+: t ∧ ¬ w <+: act.1 := by
  rcases sep with ⟨d, ne, context, sep⟩ | ⟨w, v, siblings, pre, pre'⟩
  · obtain ⟨y, hy, no⟩ := context
    obtain ⟨y', hy', same, _⟩ := keeps.records _ _ hy
    have iso := startedStrandIsolated C P c env N facts.values facts.reached facts.faithful.stayLocal
      d e a act.1 act.2 name ne ⟨y', hy', same.member.trans no⟩ he kind root
    rw [es] at iso
    exact .inl ⟨d, ne, ⟨y, hy, no⟩, sep, iso⟩
  · refine .inr ⟨w, v, siblings, pre, pre', fun inside => ?_⟩
    obtain ⟨k, k', hk, hk', taken, taken', origin, site, index⟩ := siblings
    obtain ⟨i, hi⟩ : ∃ i : Nat, N.trace[i]? = some e := by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem he
      exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩
    rcases facts.faithful.covered i e a v k' hi kind
      (noRelease hi kind (by simp [Machine.cleanupObject?, root])) (keeps.members _ hk') taken'
      (Lineage.chain pre' under) with own | ⟨others, _⟩
    · have own : v <+: act.1 := by
        obtain ⟨o', n'⟩ := act
        simpa [OwnRoot, ownRootB, root, List.isPrefixOf_iff_prefix] using own
      obtain ⟨o', i', j', eq, eq', no⟩ := taken_edges facts.reached (keeps.members _ hk) (keeps.members _ hk')
        taken taken' origin site index
      rw [eq] at inside
      rw [eq'] at own
      exact no (one_edge inside own)
    · refine others w k (keeps.members _ hk) origin site ?_
      obtain ⟨o', n'⟩ := act
      simpa [OwnRoot, ownRootB, root, List.isPrefixOf_iff_prefix] using inside

/-! ## A member beside a step outside it -/

theorem membersAlong (path : Reaches c env u n) (reach : Reaches c env (Machine.start c) u)
    (p : StrandId × MemberKey) (old : p ∈ u.members)
    (live : ∀ a, Reaches c env u a → Reaches c env a n → Lineage.Active a p.1) : p ∈ n.members := by
  have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have ok := (ObjectPlaces.reachedFacts law reach).2 ([], 0) (.frozen ([], 0)) (Or.inl rfl)
  exact (ObjectPlaces.along law ok path).2.1 (FrameStep.inv_reaches reach (FrameStep.inv_start c)) p old live

/-- Member `z` of a taken site has not completed, strand `s` runs under it and
strand `t` outside it. -/
structure Beside (c : C) (env : Env) (m : Machine P) (z : StrandId) (k : MemberKey) (s t : StrandId) : Prop where
  reach : Reaches c env (Machine.start c) m
  state : Lineage.State c env m m
  mem : (z, k) ∈ m.members
  taken : k.taken = true
  busy : ∃ st, m.strand? z = some st ∧ st.completed = false
  inside : z <+: m.originOf s
  outside : ¬ z <+: m.originOf t
  sides : Sides m s t

namespace Beside

variable (B : Beside c env m z k s t)
include B

theorem below : z <+: s := by
  obtain ⟨x, hx⟩ := B.sides.left
  obtain ⟨st, look, _⟩ := B.busy
  exact (ownerOf B.reach hx).longest z ⟨st, look⟩ B.inside

theorem notBelow : ¬ z <+: t := by
  obtain ⟨y, hy⟩ := B.sides.right
  exact fun h => B.outside (Lineage.chain h (ownerOf B.reach hy).under)

/-- No context is under a member. -/
theorem noContext (pre : z <+: d) : ¬ IsContext m d := by
  rintro ⟨y, hy, no⟩
  obtain ⟨st, look, _⟩ := B.busy
  obtain ⟨st', look', no'⟩ := B.state.contexts y (lookupSelf hy) no z ⟨st, look⟩ (by rw [foundId hy]; exact pre)
  rw [B.state.member look' ⟨B.mem, B.taken⟩] at no'
  cases no'

/-- A strand under the member is a member. -/
theorem member {x : Strand P} (pre : z <+: d) (look : m.strand? d = some x) : x.member = true := by
  cases h : x.member with
  | true => rfl
  | false => exact absurd ⟨x, look, h⟩ (B.noContext pre)

theorem quiet : MemberStands.Quiet m s := by
  intro x look
  have member := B.member B.below look
  have sound := B.state.get look
  refine ⟨sound.empty member, fun o h seen next mode => ?_⟩
  rw [(sound.atomic o h seen next mode).1] at member
  cases member

/-- What separates the two strands as contexts has the origins under the
member on its own side. -/
theorem context_side {act : StrandId} (context : IsContext m d) (sep : ¬ (d <+: s ↔ d <+: t))
    (iso : d <+: t ↔ d <+: act) : ¬ z <+: act := by
  intro inside
  by_cases right : d <+: t
  · have left : ¬ d <+: s := fun h => sep ⟨fun _ => right, fun _ => h⟩
    rcases List.prefix_or_prefix_of_prefix (iso.mp right) inside with h | h
    · exact left (Lineage.chain h B.below)
    · exact B.noContext h context
  · have left : d <+: s := Classical.byContradiction fun no => sep ⟨fun h => absurd h no, fun h => absurd h right⟩
    rcases List.prefix_or_prefix_of_prefix left B.below with h | h
    · exact right (iso.mpr (Lineage.chain h inside))
    · exact B.noContext h context

section
variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

/-- The strand outside accesses no binding of an activation begun under the
member. -/
theorem noInside (facts : MemberFacts c env J V den T N) (keeps : Keeps m N) (he : e ∈ N.trace.toList)
    (es : e.strand = t) (under : t <+: e.origin) (kind : e.kind = .access a) {act : ActId} {name : String}
    (root : a.place.root = .binding act name) : ¬ z <+: act.1 := by
  intro inside
  rcases side facts keeps B.sides.apart he es under kind root with
    ⟨d, _, context, sep, iso⟩ | ⟨w, v, siblings, pre, pre', no⟩
  · exact B.context_side context sep iso inside
  · rcases List.prefix_or_prefix_of_prefix pre B.below with h | h
    · exact no (Lineage.chain h inside)
    · obtain ⟨k₁, k₂, hk, hk', taken, taken', origin, site, index⟩ := siblings
      obtain ⟨o', i, j, eq, eq', _⟩ := taken_edges B.reach hk hk' taken taken' origin site index
      rw [eq] at h
      rcases lastChild h with h | h
      · exact B.notBelow (Lineage.chain h (Lineage.chain ⟨[j], eq'.symm⟩ pre'))
      · exact no (by rw [eq, ← h]; exact inside)

/-- The member's calls reach no word outside it. -/
theorem unbarred (faithful : StepsFaithful c env J V den m) (permitted : PermittedChoice J V env) :
    J.reachesWord ((V k.origin k.site).member k.index).calls = false := by
  obtain ⟨st, look, busy⟩ := B.busy
  obtain ⟨b, occurs, ⟨origin, site, _, index, _⟩, _⟩ :=
    B.state.launch st (lookupSelf look) busy k (by rw [foundId look]; exact ⟨B.mem, B.taken⟩)
  have free := MemberSite.unbarred occurs faithful.sites permitted index
  rw [← origin, ← site] at free
  cases h : J.reachesWord ((V k.origin k.site).member k.index).calls with
  | false => rfl
  | true => simp [Member.barred, h] at free

/-- A word that an event made under the member uses is confined to it. -/
theorem confined (facts : MemberFacts c env J V den T N) (path : Reaches c env m N)
    (mem : (z, k) ∈ N.members) (he : e ∈ N.trace.toList) (under : z <+: e.origin)
    (use : (e.kind = .create o ∧ (N.obj? o).any (·.kind == .word) = true) ∨
      ∃ a, e.kind = .access a ∧ a.shared = true ∧ a.place.root = .word o) : N.privateWord z (.word o) = true := by
  have calls := facts.faithful.sites.2.2 N ⟨facts.reached, .refl _⟩
  unfold wordCallsIn at calls
  have here := List.all_eq_true.mp calls e he
  have free := B.unbarred (MemberRestriction.faithful ⟨B.reach, path⟩ facts.faithful) facts.permitted
  have visible : (N.members.all fun (y, k) => !y.isPrefixOf e.origin || N.privateWord y (.word o) ||
      J.reachesWord ((V k.origin k.site).member k.index).calls) = true := by
    rcases use with ⟨made, word⟩ | ⟨a, kind, shared, root⟩
    · simpa [made, word] using here
    · simpa [kind, shared, root] using here
  have pref : z.isPrefixOf e.origin = true := List.isPrefixOf_iff_prefix.mpr under
  simpa [pref, free] using List.all_eq_true.mp visible (z, k) mem

end

end Beside

/-- A word that is confined to a member was created under it. -/
theorem private_own (h : u.privateWord z (.word o) = true) : z <+: o.1 := by
  simp only [Machine.privateWord, Bool.and_eq_true, List.contains_iff_mem, Machine.handlesConfined] at h
  have here := List.all_eq_true.mp h.2 o h.1.2
  simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix] at here
  exact here.1.1.1

/-- A strand that reaches the state of none of the objects confined to `z`,
and reads no binding under `z`, selects no handle confined to `z`. -/
theorem selects_none {kept : ObjId → Prop} {f : Frame P} {source : Place → Prop} {os : List ObjId}
    (closed : u.handlesConfined z os = true)
    (away : ∀ i ∈ y.reach.holding, ∃ h ∈ u.strands, ¬ z <+: h.id ∧ (i ∈ h.reach.holding ∨ h.mode.begun i = true))
    (noRead : ∀ p, source p → ∀ act name, p.root = .binding act name → ¬ z <+: act.1)
    (borrowed : ∀ i, kept i → i ∉ os)
    (sel : SelectsHandle kept u.store y f source o) (listed : o ∈ os) : False := by
  unfold Machine.handlesConfined at closed
  have entry {p : Place} {h : Held} {i : ObjId} (get : u.store.get? p = some h) (has : i ∈ h.handleList)
      (mem : i ∈ os) : (∀ act name, p.root = .binding act name → z <+: act.1) ∧
        ∀ t, p.root = .state t ∨ p.root = .frozen t → t ∈ os := by
    obtain ⟨w, stored, contains⟩ := Store.handleAtRoot get has
    have info := List.all_eq_true.mp closed i mem
    simp only [Bool.and_eq_true] at info
    have here := List.all_eq_true.mp info.1.1.2 (p.root, w) stored
    constructor
    · intro act name r
      simpa [contains, r, ownRootB, List.isPrefixOf_iff_prefix] using here
    · rintro t (r | r) <;> simpa [contains, r] using here
  induction sel with
  | @selected p h i source' _ get has root =>
    have here := entry get has listed
    rcases root with ⟨act, name, at'⟩ | ⟨t, at', held⟩
    · exact noRead p source' act name at' (here.1 act name at')
    · have inside : t ∈ os := here.2 t (.inl at')
      obtain ⟨h', mem, out, own⟩ := away t held
      have container := List.all_eq_true.mp closed t inside
      simp only [Bool.and_eq_true] at container
      have none := List.all_eq_true.mp container.1.2 h' mem
      have out' : z.isPrefixOf h'.id = false := by
        cases b : z.isPrefixOf h'.id with
        | false => rfl
        | true => exact absurd (List.isPrefixOf_iff_prefix.mp b) out
      rcases own with own | own <;> simp [out', own] at none
  | @frozen t p h i _ source' root get has ih =>
    exact ih ((entry get has listed).2 t (.inr root))
  | @field t p h i here source' root get has =>
    exact borrowed t here ((entry get has listed).2 t (.inr root))

section
variable {Q : Type} {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : CellDomain}

/-- Each word that a step of a strand under the member accesses, other than
to clean it up, was created under the member. -/
theorem Beside.wordInside (B : Beside c env m z k s t) (facts : MemberFacts c env J V den T n)
    (path : Reaches c env m u) (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some n)
    (key : (z, k) ∈ u.members) (busy : Lineage.Active u z)
    (eq : src.concerns = s) (origin : z <+: u.originOf s) (own : u.sourceCleans src = false)
    (he : e ∈ stepEvents u n) (kind : e.kind = .access a) (root : a.place.root = .word o) : z <+: o.1 := by
  have origin' : e.origin = u.originOf s := by
    rcases StepEvents.source step he with ⟨_, eo, _⟩ | ⟨_, v, other⟩
    · rw [eo, eq]
    · rw [kind] at other
      cases other
  obtain ⟨owner, found, live⟩ := busy
  have records := (FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start c)) step).records
  have shared (h : a.shared = true) : z <+: o.1 :=
    private_own (B.confined facts (path.tail step) (records.activeKey key found live)
      (List.mem_of_mem_drop he) (by rw [origin']; exact origin)
      (.inr ⟨a, kind, h, root⟩))
  cases valueUse reach step facts.faithful.stayLocal facts.faithful.stayLocal.keptBy own he kind (.inr root) with
  | made own' _ _ => rw [own', eq]; exact origin
  | selected _ _ _ _ _ _ word => exact shared (word root)
  | guard _ _ _ _ read => exact shared (by simp [Access.shared, root, read])

/-- A step of the strand outside accesses no word that was created under the
member, other than to clean it up. -/
theorem Beside.wordOutside (B : Beside c env m z k s t) (facts : MemberFacts c env J V den T n)
    (path : Reaches c env m u) (reach : Reaches c env (Machine.start c) u) (keeps : Keeps m u)
    (step : stepAt c env u src = some n) (go : src ≠ .terminate) (eq : src.concerns = t) (origin : ¬ z <+: u.originOf t)
    (own : u.sourceCleans src = false) (he : e ∈ stepEvents u n) (kind : e.kind = .access a)
    (root : a.place.root = .word o) : ¬ z <+: o.1 := by
  intro inside
  have confined (live : u.liveRoot o a.place.root = true) : u.privateWord z (.word o) = true := by
    have word : (u.obj? o).any (·.kind == .word) = true := by
      rw [root] at live
      cases ho : u.obj? o with
      | none => simp [Machine.liveRoot, ho] at live
      | some ob => cases hk : ob.kind <;> simp [Machine.liveRoot, ho, hk, ObjKind.root] at *
    have there : u.obj? o ≠ none := by
      intro none
      simp [none] at word
    have law : ObjectPlaces.StepLaw (P := P) c := ObjectPlaces.stepLaw c
    obtain ⟨d, mem, made, from'⟩ := ((ObjectPlaces.reachedFacts law reach).2 o (.frozen o) (Or.inl rfl)).creation
      ((ObjectPlaces.life_ne _ _).mpr there)
    have faithful := MemberRestriction.faithful ⟨reach, .step _ _ _ _ step (.refl _)⟩ facts.faithful
    have calls := faithful.sites.2.2 u ⟨reach, .refl _⟩
    unfold wordCallsIn at calls
    have here := List.all_eq_true.mp calls d mem
    simp only [made, word, Bool.not_true, Bool.false_or] at here
    have free := B.unbarred (MemberRestriction.faithful ⟨B.reach, path⟩ faithful) facts.permitted
    have pref : z.isPrefixOf d.origin = true := List.isPrefixOf_iff_prefix.mpr (by rw [from']; exact inside)
    simpa [pref, free] using List.all_eq_true.mp here (z, k) (keeps.members _ B.mem)
  have under : ∀ {d : Event}, d ∈ stepEvents u n → (∀ v, d.kind ≠ .hostTermination v) →
      d ∈ n.trace.toList ∧ d.strand = t ∧ t <+: d.origin := by
    intro d hd no
    rcases StepEvents.source step hd with ⟨es, eo, x, hx⟩ | ⟨_, v, other⟩
    · exact ⟨List.mem_of_mem_drop hd, es.trans eq, by rw [eo, ← eq]; exact (ownerOf reach hx).under⟩
    · exact absurd other (no v)
  cases valueUse reach step facts.faithful.stayLocal facts.faithful.stayLocal.keptBy own he kind (.inr root) with
  | made own' _ _ =>
    rw [own', eq] at inside
    exact origin inside
  | @selected x y f source look holds sel reads _ live =>
    have priv := confined live
    simp only [Machine.privateWord, Bool.and_eq_true, List.contains_iff_mem] at priv
    have below : ¬ z <+: src.concerns := by
      rw [eq]
      exact fun h => origin (Lineage.chain h (by rw [← eq]; exact (ownerOf reach look).under))
    have above : ¬ z <+: u.originOf src.concerns := by rw [eq]; exact origin
    have sel := sel.resolve_right fun h => by rw [root] at h; cases h.1
    refine selects_none priv.2 (fun i h => ⟨x, List.mem_of_find?_eq_some look, ?_, holds i h⟩) ?_
      (fun i => ObjectPlaces.keepsOutside priv.2 below above) sel priv.1.2
    · rw [foundId look, eq]
      exact fun h => origin (Lineage.chain h (by rw [← eq]; exact (ownerOf reach look).under))
    · intro p from' act name at'
      obtain ⟨d, hd, dk⟩ := reads p from'
      obtain ⟨mem, es, un⟩ := under hd (fun v h => by rw [dk] at h; cases h)
      exact B.noInside facts (keeps.trans (keepsStep reach step go)) mem es un dk at'
  | @guard x f callers i h seen next look mode frames source =>
    have source' := source
    simp only [Machine.guardWordSource, root, Bool.and_eq_true] at source'
    have priv := confined (by rw [root]; exact source'.1)
    simp only [Machine.privateWord, Bool.and_eq_true, List.contains_iff_mem] at priv
    have closed := List.all_eq_true.mp priv.2 o priv.1.2
    simp only [Bool.and_eq_true] at closed
    have stores := List.all_eq_true.mp closed.1.1.2
    have home : f.act.1 = u.originOf t := by
      rw [StrandOrigins.homes reach _ _ look f (by rw [frames]; exact List.mem_cons_self), ← eq]
      simp only [Machine.originOf, look, Strand.origin, frames]
    obtain ⟨⟨r, held⟩, stored, here⟩ := List.any_eq_true.mp source'.2
    cases r with
    | binding act name =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at here
      obtain ⟨rfl, has | through⟩ := here
      · have own := stores _ stored
        simp only [has, Bool.not_true, Bool.false_or, ownRootB] at own
        have own := List.isPrefixOf_iff_prefix.mp own
        rw [home] at own
        exact origin own
      · obtain ⟨q, target, here⟩ := List.any_eq_true.mp through
        cases rq : q.root with
        | binding act' name' =>
          simp only [rq] at here
          cases get : u.store.get? q with
          | none => simp [get] at here
          | some v =>
            have has : o ∈ v.handleList := by simpa [get] using here
            obtain ⟨w', stored', contains⟩ := Store.handleAtRoot get has
            have own := stores _ stored'
            have own : z <+: act'.1 := by
              simpa [contains, rq, ownRootB, List.isPrefixOf_iff_prefix] using own
            have look' : u.store.root? (.binding f.act name) = some held :=
              Store.root?_of_mem (reachableWellFormed C P c env u reach).2.1 stored
            have running : u.ended = none := by
              cases h : u.ended with
              | none => rfl
              | some v =>
                have stop := endedTakesNoStep C P c env u src (by rw [h]; rfl)
                rw [step] at stop
                cases stop
            have state := MemberBeside.stateAt (MemberRestriction.faithful ⟨reach, .step _ _ _ _ step (.refl _)⟩ facts.faithful)
              facts.permitted reach running
            have waits : x.member = false := ((state.get look).atomic _ _ _ _ mode).1
            obtain ⟨y, hy⟩ := B.sides.right
            obtain ⟨y', hy', same, _⟩ := keeps.records _ _ hy
            rw [← eq] at hy'
            cases Option.some.inj (look.symm.trans hy')
            have waits : y.member = false := same.member.symm.trans waits
            rcases B.sides.apart with ⟨d, ne, context, sep⟩ | ⟨w, v', ⟨_, k', _, hk', _, taken', _⟩, _, pre⟩
            · obtain ⟨z', hz, no⟩ := context
              obtain ⟨z'', hz', same', _⟩ := keeps.records _ _ hz
              have iso := (referencesStayInContext C P c env u facts.values reach
                (MemberRestriction.faithful ⟨reach, .step _ _ _ _ step (.refl _)⟩ facts.faithful).stayLocal d ne
                ⟨z'', hz', same'.member.trans no⟩).1 f.act name held look' q
                (List.mem_append_left _ target) act' name' rq
              rw [home] at iso
              have owner := ownerOf reach look
              rw [eq] at owner
              exact B.context_side ⟨z', hz, no⟩ sep
                ⟨fun h => iso.mp (Lineage.chain h owner.under), fun h => owner.longest d ⟨z'', hz'⟩ (iso.mpr h)⟩ own
            · obtain ⟨st, look, no⟩ := B.state.taken v' k' ⟨hk', taken'⟩
              obtain ⟨st', look', no'⟩ := B.state.contexts y (lookupSelf hy) waits v' ⟨st, look⟩
                (by rw [foundId hy]; exact pre)
              cases Option.some.inj (look.symm.trans look')
              rw [no] at no'
              cases no'
        | _ => simp [rq] at here
    | _ => cases here

end

end MemberWords
end Kernel
