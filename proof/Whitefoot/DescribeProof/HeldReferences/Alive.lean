module

public import Whitefoot.DescribeProof.HeldReferences.Targets
public import Whitefoot.DescribeProof.HeldReferences.Known
public import Whitefoot.DescribeProof.ClauseReads.Selected
public import Whitefoot.StateProof.Values
public import Whitefoot.StateProof.Writes

/-!
# What a run keeps of the references an activation holds

At each arrival of a run some places of the store are ones the activation reads through
(`Alive`): the place of each ordinary root, the places each valid reference refers to,
and those the parameters were passed. Steps of types lead from each such place to those
below it, so a write at one of them that ends no reference moves none of the ways to
their targets (`settled_put`).

- `Settled` is of one reference and its selected target: the target resolves to what the
  reference holds, and the places it resolves through are among those places, or are
  words, to which a parameter that is only read may refer.
- `settled_move` carries it to another state and valuation that read the target alike.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing ReferencesSelect ClauseReads

variable {σ : StateSetting}

/-! ## A write that ends no reference to what is held -/

/-- A write at `p` that leaves `y` there ends no reference that holds `h`. -/
structure Spares (p : Place) (y h : Option Held) : Prop where
  anchor : ∀ g, h = some g → ∀ x ∈ anchors g, p.covers x = true → p = x
  run : ∀ b es ks, h = some (.range b es ks) → p.covers b.toPlace = false
  held : ∀ g, h = some g → ∀ x ∈ heldPlaces g, p.covers x = true → p = x
  out : y = none → ∀ g, h = some g → ∀ x, x ∈ anchors g ∨ x ∈ heldPlaces g → p.covers x = false

theorem write_apart {p x : Place} (kept : invalidates machineRel (.write p) x = false) (over : p.covers x = true) :
    p = x := by
  obtain ⟨root, pre⟩ := covers_iff.1 over
  have same : p.path = x.path := by
    refine pre.eq_of_length (Nat.le_antisymm pre.length_le (Nat.le_of_not_lt fun less => ?_))
    have : invalidates machineRel (.write p) x = true := by
      simp only [invalidates, machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isPrefixOf_iff_prefix]
      exact ⟨⟨root.symm, less⟩, pre⟩
    rw [kept] at this
    cases this
  cases p
  cases x
  simp only at root same
  rw [root, same]

/-- A change that spares what the reference selects (`Held.spared`) spares it. -/
theorem spares_of_spared {p : Place} {y : Option Held} {h : Held} (kept : h.spared p y.isNone = true) :
    Spares p y (some h) := by
  unfold Held.spared at kept
  rw [Bool.and_eq_true] at kept
  obtain ⟨run, each⟩ := kept
  have one : ∀ x ∈ heldPlaces h, p.covers x = true → p = x ∧ y.isNone = false := by
    intro x mem over
    have at_ := List.all_eq_true.1 each x mem
    rw [over, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at at_
    exact at_
  have base : ∀ b es ks, h = .range b es ks → p.covers b.toPlace = false := by
    rintro b es ks rfl
    simpa using run
  have anchor : ∀ x ∈ anchors h, x ∈ heldPlaces h ∨ p.covers x = false := by
    cases h with
    | owned _ => intro x mem; cases mem
    | ref _ _ => exact fun _ mem => .inl mem
    | range b es ks =>
      intro x mem
      rw [List.mem_singleton.1 mem]
      exact .inr (base b es ks rfl)
  refine ⟨?_, fun b es ks eq => base b es ks (Option.some.inj eq), ?_, ?_⟩
  · rintro g ⟨⟩ x mem over
    rcases anchor x mem with at_ | at_
    · exact (one x at_ over).1
    · rw [over] at at_
      cases at_
  · rintro g ⟨⟩ x mem over
    exact (one x mem over).1
  · rintro rfl g ⟨⟩ x mem
    have off : ∀ x ∈ heldPlaces h, p.covers x = false := fun x at_ =>
      Bool.eq_false_iff.2 fun over => nomatch (one x at_ over).2
    rcases mem with mem | mem
    · exact (anchor x mem).elim (off x) id
    · exact off x mem

theorem any_none {α : Type} {f : α → Bool} {l : List α} (h : l.any f = false) {x : α} (mem : x ∈ l) : f x = false := by
  refine Bool.eq_false_iff.2 fun one => ?_
  rw [List.any_eq_true.2 ⟨x, mem, one⟩] at h
  cases h

theorem spares_of_event {p : Place} {w : WriteKind} {y : Option Held} {h : Held}
    (gone : y = none → w = .consumed) (kept : h.endedBy (w.event p) = false) : Spares p y (some h) := by
  unfold Held.endedBy at kept
  rw [Bool.or_eq_false_iff] at kept
  obtain ⟨targets, support⟩ := kept
  -- What a consumption leaves out, and what a write does.
  have each : ∀ x ∈ h.targets.getD [], (p.covers x = true → p = x) ∧ (w = .consumed → p.covers x = false) := by
    intro x mem
    have one := any_none targets mem
    cases w with
    | consumed =>
      have none_ : p.covers x = false := one
      exact ⟨fun over => absurd over (Bool.eq_false_iff.1 none_), fun _ => none_⟩
    | value _ => exact ⟨write_apart one, fun e => nomatch e⟩
    | effect => exact ⟨write_apart one, fun e => nomatch e⟩
  have base : ∀ b es ks, h = .range b es ks → p.covers b.toPlace = false := by
    intro b es ks eq
    subst eq
    have mem : b.toPlace ∈ (Held.range b es ks).support.places := List.mem_append_left _ List.mem_cons_self
    cases w <;> exact any_none (f := rangePathEnds _) support mem
  have places : ∀ x ∈ heldPlaces h, x ∈ h.targets.getD [] := by
    cases h with
    | owned _ => intro x mem; cases mem
    | ref _ _ => exact fun _ mem => mem
    | range _ _ _ => exact fun _ mem => mem
  have anchor : ∀ x ∈ anchors h, x ∈ h.targets.getD [] ∨ p.covers x = false := by
    cases h with
    | owned _ => intro x mem; cases mem
    | ref _ _ => exact fun _ mem => .inl mem
    | range b es ks =>
      intro x mem
      rw [List.mem_singleton.1 mem]
      exact .inr (base b es ks rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro g ⟨⟩ x mem over
    rcases anchor x mem with one | one
    · exact (each x one).1 over
    · rw [over] at one
      cases one
  · rintro b es ks eq
    exact base b es ks (Option.some.inj eq)
  · rintro g ⟨⟩ x mem
    exact (each x (places x mem)).1
  · rintro empty g ⟨⟩ x (mem | mem)
    · rcases anchor x mem with one | one
      · exact (each x one).2 (gone empty)
      · exact one
    · exact (each x (places x mem)).2 (gone empty)

/-! ## A reference and the target it selects -/

/-- The row of a referent root writes nothing through it. -/
def ReadOnly (st : State σ) (root : String) : Prop :=
  ∃ d, st.formal? root = some d ∧ d.writes = []

/-- The target of a reference `h` to a word that no steps lead to: one of a parameter that is
only read, or one of a single place that a loop's header saved below a cover that a length
of selected entries may lie under. No write goes through the second
(`RefTarget.writable`). -/
def WordTarget (st : State σ) (tg : RefTarget) (h : Held) : Prop :=
  ReadOnly st tg.root ∨ tg.lengths = true ∧ tg.capture ≠ .plain ∧ ∃ q ks, h = .ref q ks

theorem WordTarget.readOnly {st : State σ} {tg : RefTarget} {h : Held} (word : WordTarget st tg h) (writes : tg.writable = true) :
    ReadOnly st tg.root := by
  rcases word with only | ⟨mark, _⟩
  · exact only
  · simp [RefTarget.writable, mark] at writes

/-- A target taken of another keeps what the other says of its root and of lengths. -/
theorem WordTarget.part {st : State σ} {tg tg' : RefTarget} {h : Held} {q : Place} {ks : List Place}
    (word : WordTarget st tg h) (root : tg'.root = tg.root) (lengths : tg'.lengths = tg.lengths)
    (saved : tg.capture ≠ .plain → tg'.capture ≠ .plain) : WordTarget st tg' (.ref q ks) :=
  word.imp (fun only => by rw [root]; exact only) fun ⟨mark, other, _⟩ => ⟨lengths.trans mark, saved other, q, ks, rfl⟩

/-- What is left of the path of `q` below the place the target's path names, with the type
there. -/
def pastAt (σ : StateSetting) (st : State σ) (v : SValuation) (tg : RefTarget) (q : Place) : Option (σ.Ty × Path) :=
  tg.past σ (contentIndex (evalAll σ v st)) (v.place tg.root) (tg.projection.bind (contentIn (evalAll σ v st)))
    ((st.rootVer tg.root).bind st.tyOf) q

/-- Each subscript on a path as a state names it is a value of `u64` [OP-4]. -/
def CountedPath (σ : StateSetting) (st : State σ) (v : SValuation) (path : SPath) : Prop :=
  ∀ x ∈ path.subscripts, ∃ z, contentIn (evalAll σ v st) x = some (.owned (.int 64 false z)) ∧
    typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true

theorem CountedPath.append {st : State σ} {v : SValuation} {p q : SPath} (hp : CountedPath σ st v p)
    (hq : CountedPath σ st v q) : CountedPath σ st v (p ++ q) := by
  intro x mem
  have both : x ∈ p.subscripts ++ q.subscripts := by
    unfold SPath.subscripts at mem ⊢
    rwa [List.filterMap_append] at mem
  exact (List.mem_append.1 both).elim (hp x) (hq x)

/-- What is known of a reference that holds `h` and of its target whatever the store holds.

- `proj`: a target has the projection its root has, but for the run a parameter was passed
  itself.
- `proper`: no element of a run is the whole that the run is taken of.
- `apart`, `source`: the elements of the run held, or of the one a part is taken of, lie
  apart.
- `slots`: the elements of a run lie in slots of the storage the target's path names.
- `sunk`: so does the one place held, unless it is the place the path names.
- `counted`: the subscripts of the target's path are values of `u64`.
- `noLength`: the target names no length of selected entries, which
  `Reader.NoLengthReferences` leaves out. -/
structure Fixed (σ : StateSetting) (st : State σ) (v : SValuation) (tg : RefTarget) (h : Held) (ty : σ.Ty) : Prop where
  proj : ((∃ m, tg.capture = .formal m) ∧ tg.path = [] ∧ (st.projectionOf tg.root).isSome = true) ∨
    tg.projection = st.projectionOf tg.root
  proper : ∀ b es ks, h = .range b es ks → ∀ e ∈ es, b.toPlace ≠ e
  apart : ∀ b es ks, h = .range b es ks → placesApart es = true
  source : ∀ par way b es ks, tg.capture = .element par way → contentIn (evalAll σ v st) par = some (.range b es ks) →
    placesApart es = true
  slots : ∀ b es ks, h = .range b es ks → ∀ e ∈ es, ∀ el r, pastAt σ st v tg e = some (el, r) →
    r ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el r).isSome = true)
  sunk : ∀ q ks, h = .ref q ks → ∀ el r, pastAt σ st v tg q = some (el, r) →
    (r = [] ∧ el = ty) ∨ (r ≠ [] ∧ (σ.element el = none ∨ (slotUnder σ el r).isSome = true))
  counted : CountedPath σ st v tg.path
  noLength : tg.entriesLength = false

theorem Fixed.move {A B : State σ} {u w : SValuation} {tg : RefTarget} {h : Held} {ty : σ.Ty}
    (alike : TargetAlike A B u w tg) (was : Fixed σ A u tg h ty) : Fixed σ B w tg h ty := by
  have past : ∀ q, pastAt σ B w tg q = pastAt σ A u tg q := alike.past_
  refine ⟨by rw [alike.proj]; exact was.proj, was.proper, was.apart, ?_, ?_, ?_, fun x mem => ?_, was.noLength⟩
  · intro par way b es ks hc hg
    rw [(alike.taken par (by rw [hc]; exact List.mem_append_right _ List.mem_cons_self)).1] at hg
    exact was.source par way b es ks hc hg
  · intro b es ks eq e among el r one
    exact was.slots b es ks eq e among el r ((past e).symm.trans one)
  · intro q ks eq el r one
    exact was.sunk q ks eq el r ((past q).symm.trans one)
  · obtain ⟨z, eq, ok⟩ := was.counted x mem
    exact ⟨z, (alike.path x mem).trans eq, ok⟩

/-- A reference holds `h`, to a value of the type `ty`, and `tg` is the target it selects:
the target resolves to what it holds, and what it holds and the places the target
resolves through are of the set `A`, or words. -/
structure Settled (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop)
    (tg : RefTarget) (h : Held) (ty : σ.Ty) : Prop where
  at_ : targetAt σ st v s tg h ty = true
  places : ∀ x ∈ h.typedPlaces ty, Placed σ s A x
  word : ∀ x ∈ h.typedPlaces ty, Wordlike σ s A x.1 → WordTarget st tg h
  base : ∀ p ver baseTy parent, v.place tg.root = some p → st.rootVer tg.root = some ver →
    st.tyOf ver = some baseTy → parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent →
    ∀ y ∈ parent.typedPlaces baseTy, (∃ x, (x ∈ anchors h ∨ x ∈ heldPlaces h) ∧ y.1.covers x = true) → Placed σ s A y
  source : ∀ par way sourceTy g, tg.capture = .element par way → (st.tyOf par).bind σ.referent = some sourceTy →
    contentIn (evalAll σ v st) par = some g → ∀ y ∈ g.typedPlaces sourceTy,
      (∃ x ∈ anchors h, y.1.covers x = true) → Placed σ s A y
  fixed : Fixed σ st v tg h ty

/-- Which choice selects a target says nothing of where it leads. -/
theorem Settled.rechosen {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (was : Settled σ st v s A tg h ty) (choice : Option TargetChoice) :
    Settled σ st v s A { tg with choice } h ty :=
  ⟨was.at_, was.places, was.word, was.base, was.source, ⟨was.fixed.proj, was.fixed.proper, was.fixed.apart,
    was.fixed.source, was.fixed.slots, was.fixed.sunk, was.fixed.counted, was.fixed.noLength⟩⟩

theorem covers_antisymm {p q : Place} (h : p.covers q = true) (h' : q.covers p = true) : p = q := by
  obtain ⟨r, a⟩ := covers_iff.1 h
  obtain ⟨_, b⟩ := covers_iff.1 h'
  cases p
  cases q
  simp only at r a b
  rw [r, a.eq_of_length (Nat.le_antisymm a.length_le b.length_le)]

/-- What lies above a place that a write ends no reference to stays, unless it is what is
written. -/
theorem spared_above {p x y : Place} (off : p.covers x = true → p = x) (above : y.covers x = true)
    (over : p.covers y = true) : p = y := by
  have eq := off (covers_through over above)
  rw [← eq] at above
  exact covers_antisymm over above

theorem places_held {h : Held} {ty : σ.Ty} {x : Place × σ.Ty} (mem : x ∈ h.typedPlaces ty) : x.1 ∈ heldPlaces h := by
  cases h with
  | owned _ => cases mem
  | ref p ks =>
    rw [List.mem_singleton.1 mem]
    exact List.mem_singleton.2 rfl
  | range b es ks =>
    obtain ⟨el, _, one⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, among, eq⟩ := List.mem_map.1 one
    rw [← eq]
    exact among

/-- A place that is a word after a write at a place steps lead to, and that the write does
not lie above, was one before it. -/
theorem word_before {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {x : Place × σ.Ty} (at_ : Placed σ s A x)
    (off : p.covers x.1 = true → p = x.1) (word : Wordlike σ t (Spared p A) x.1) : Wordlike σ s A x.1 := by
  rcases at_ with one | one
  · have still : Reached σ t (Spared p A) x.1 x.2 := ⟨x.1, x.2, ⟨one, off⟩, ledFrom_self t _ _⟩
    have := word x.1 x.2 still
    rw [covers_self] at this
    cases this
  · exact one.beside

theorem settled_put (laws : StateLaws σ) {st : State σ} {v : SValuation} {s t : Store} {A : Place → σ.Ty → Prop}
    (al : Aligned σ s A) {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {y : Option Held}
    (put : s.put p y = some t) {tg : RefTarget} {h : Held} {ty : σ.Ty} (spares : Spares p y (some h))
    (was : Settled σ st v s A tg h ty) : Settled σ st v t (Spared p A) tg h ty := by
  refine ⟨targetAt_moved ?_ ?_ ?_ was.fixed.noLength was.at_, fun x mem => placed_put led put (was.places x mem)
    (spares.held h rfl x.1 (places_held mem)), fun x mem word => was.word x mem
      (word_before (was.places x mem) (spares.held h rfl x.1 (places_held mem)) word), ?_, ?_, was.fixed⟩
  · intro p0 ver baseTy parent q0 x hp hr hty hb ne sel mem over
    refine source_kept laws al led put sel (fun _ z hz above =>
      was.base p0 ver baseTy parent hp hr hty hb z hz ⟨x, .inl mem, covers_through above over⟩)
      (spared_above (spares.anchor h rfl x mem) over) fun empty => Bool.eq_false_iff.2 fun c => ?_
    have := spares.out empty h rfl x (.inl mem)
    rw [covers_through c over] at this
    cases this
  · intro par way sourceTy g q ks hc hrt hg eq sel
    subst eq
    have mem : q ∈ anchors (.ref q ks) := List.mem_cons_self
    exact source_kept laws al led put sel (fun _ z hz above => was.source par way sourceTy g hc hrt hg z hz ⟨q, mem, above⟩)
      (spares.anchor _ rfl q mem) fun empty => spares.out empty _ rfl q (.inl mem)
  · intro b above off here
    obtain ⟨x, mem, over⟩ := above
    by_cases c : p.covers b = true
    · have eq := spared_above (spares.anchor h rfl x mem) over c
      cases h with
      | owned _ => cases mem
      | ref q ks =>
        rw [List.mem_singleton.1 mem] at over
        refine absurd (covers_antisymm over ?_) (off q ks rfl)
        rw [← spares.anchor _ rfl q List.mem_cons_self (covers_through c over), ← eq]
        exact covers_self _
      | range b' es ks =>
        have away := spares.run b' es ks rfl
        rw [List.mem_singleton.1 mem] at over
        rw [covers_through c over] at away
        cases away
    · rw [(inRange_put put (Bool.eq_false_iff.2 c) ty).1]
      exact here
  · intro p0 ver baseTy parent hp hr hty hb z hz over
    obtain ⟨x, mem, above⟩ := over
    exact placed_put led put (was.base p0 ver baseTy parent hp hr hty hb z hz ⟨x, mem, above⟩)
      (spared_above (mem.elim (spares.anchor h rfl x) (spares.held h rfl x)) above)
  · intro par way sourceTy g hc hrt hg z hz over
    obtain ⟨x, mem, above⟩ := over
    exact placed_put led put (was.source par way sourceTy g hc hrt hg z hz ⟨x, mem, above⟩)
      (spared_above (spares.anchor h rfl x mem) above)

/-! ## Another state that reads the target alike -/

theorem settled_move {A B : State σ} {u w : SValuation} {s : Store} {S : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (alike : TargetAlike A B u w tg) (was : Settled σ A u s S tg h ty) :
    Settled σ B w s S tg h ty := by
  obtain ⟨k, k', b, hk, hk', _, _, tk, tk'⟩ := alike.ver
  refine ⟨(alike.at_ s h ty).trans was.at_, was.places, fun x mem word => ?_, ?_, ?_, was.fixed.move alike⟩
  · exact (was.word x mem word).imp (fun ⟨d, formal, none_⟩ => ⟨d, alike.formal.trans formal, none_⟩) id
  · intro p ver baseTy parent hp hr hty hb
    rw [hk'] at hr
    obtain rfl := Option.some.inj hr
    rw [tk'] at hty
    obtain rfl := Option.some.inj hty
    refine was.base p k b parent (alike.place.symm.trans hp) hk tk ?_
    rw [alike.proj] at hb
    cases hc : A.projectionOf tg.root with
    | none =>
      rw [hc] at hb
      exact hb
    | some c =>
      rw [hc] at hb
      exact (alike.parent c hc).symm.trans hb
  · intro par way sourceTy g hc hrt hg
    have one := alike.taken par (by rw [hc]; exact List.mem_append_right _ List.mem_cons_self)
    rw [one.2] at hrt
    rw [one.1] at hg
    exact was.source par way sourceTy g hc hrt hg

/-- The reference the name `x` has as its content selects one target, where each path gives
it a known place, and is settled. -/
def Tracked (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop) (x : String) :
    Prop :=
  ∀ h t ty, contentIn (evalAll σ v st) x = some h → st.tyOf x = some t → σ.referent t = some ty →
    st.placesKnown x = true → ∃ tg,
      (st.targetsOf st.nodes.length x).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧ Settled σ st v s A tg h ty

/-- The name does not yet hold a reference whose places are known. -/
def Inactive (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ h t ty, contentIn (evalAll σ v st) x = some h → st.tyOf x = some t → σ.referent t = some ty →
    st.placesKnown x = true → False

theorem Inactive.tracked {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {x : String}
    (no : Inactive st v x) : Tracked σ st v s A x :=
  fun h t ty hv ht hr hk => (no h t ty hv ht hr hk).elim

theorem inactive_unknown {st : State σ} {v : SValuation} {x : String} (no : st.placesKnown x = false) :
    Inactive st v x := fun _ _ _ _ _ _ known => by cases no.symm.trans known

/-- A name tracked in a state is so in one that grew from it, under a valuation that keeps
what the state held, where the target's root has a version of one type in both. -/
theorem tracked_move {S T : State σ} (wS : S.WellFormed = true) (wT : T.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ T.nodes) (formals : ∀ r, T.formal? r = S.formal? r) {u w : SValuation}
    (keeps : KeepsInputs S u w) (took : w.took = u.took)
    (place : ∀ r, (S.rootVer r).isSome = true → w.place r = u.place r) {x : String} (has : S.has x = true) {s : Store}
    {A : Place → σ.Ty → Prop}
    (roots : ∀ tg h ty, contentIn (evalAll σ u S) x = some h → targetAt σ S u s tg h ty = true → ∀ k b,
      S.rootVer tg.root = some k → S.tyOf k = some b → ∃ k', T.rootVer tg.root = some k' ∧ T.tyOf k' = some b)
    (was : Tracked σ S u s A x) : Tracked σ T w s A x := by
  intro h t ty content typed ref known
  obtain ⟨n, hn, rfl⟩ := node_of_has has
  rw [content_sub w wS wT sub n hn, ← keeps n hn] at content
  rw [tyOf_cases wS wT sub (.inl has)] at typed
  rw [known_in wS wT sub has] at known
  obtain ⟨tg, one, settled⟩ := was h t ty content typed ref known
  obtain ⟨one', alike⟩ := target_move wS wS wT (fun _ h => h) sub (fun _ => rfl) formals keeps took (place tg.root) has
    (roots tg h ty content settled.at_) one settled.at_
  exact ⟨tg, one', settled_move alike settled⟩

/-- The places of a set that steps lead to from another, with that one: what is settled
among the one is so among both. -/
theorem settled_more {st : State σ} {v : SValuation} {s : Store} {A B : Place → σ.Ty → Prop}
    (sub : ∀ x tx, A x tx → B x tx) (reach : ∀ x tx, B x tx → Reached σ s A x tx) {tg : RefTarget} {h : Held}
    {ty : σ.Ty} (was : Settled σ st v s A tg h ty) : Settled σ st v s B tg h ty := by
  have up : ∀ x tx, Reached σ s B x tx → Reached σ s A x tx := by
    rintro x tx ⟨y, ty, one, way⟩
    obtain ⟨z, tz, two, way'⟩ := reach y ty one
    exact ⟨z, tz, two, ledFrom_trans way' way⟩
  have down : ∀ x tx, Reached σ s A x tx → Reached σ s B x tx := by
    rintro x tx ⟨y, ty, one, way⟩
    exact ⟨y, ty, sub y ty one, way⟩
  have placed : ∀ x, Placed σ s A x → Placed σ s B x := by
    rintro x (one | word)
    · exact .inl (sub _ _ one)
    · exact .inr (word.map fun _ _ one y ty at_ => one y ty (up y ty at_))
  exact ⟨was.at_, fun x mem => placed x (was.places x mem),
    fun x mem word => was.word x mem fun y ty at_ => word y ty (down y ty at_),
    fun p ver baseTy parent hp hr hty hb y hy over => placed y (was.base p ver baseTy parent hp hr hty hb y hy over),
    fun par way sourceTy g hc hrt hg y hy over => placed y (was.source par way sourceTy g hc hrt hg y hy over),
    was.fixed⟩

/-- A name of a reference type whose places the state knows has a content, also where its
use has ended. -/
def Present (σ : StateSetting) (st : State σ) (v : SValuation) (x : String) : Prop :=
  ∀ t, st.tyOf x = some t → (σ.referent t).isSome = true → st.placesKnown x = true →
    (contentIn (evalAll σ v st) x).isSome = true

/-! ## An arrival -/

/-- The places `A`, each with its type, are ones the activation reads the arrival's store
through, and each valid reference it holds is settled among them.

- `inside`: the state covers them (`coverPlaces`), so no other activation changes what
  lies at one while this one stands at a point.
- `root`: the place of each ordinary root is one.
- `passed`: what a parameter was passed is among them while its binding is valid and holds
  that still. It may be a word where the row writes nothing through it.
- `held`: the reference a valid binding holds, where each path gives it a known place.
- `refers`: the version of a binding of a reference type holds a reference, valid or not.
- `clean`: no version of a referent root, or of a shared object's state, is itself such a
  reference [REF-1].
- `plain`: a root's version is no write of a value to a whole older one, which only a write
  through a reference makes, for another version to choose [STATE-3].
- `own`: a parameter's binding is no referent root, nor has the name of one.
- `apart`: no parameter was passed a reference into a binding of a reference type.
- `filled`: the version of a binding of a reference type has a content, valid or not.
- `saved`: each reference the first write of an exchange saved for the second, which its
  binding may no longer be valid for [OP-11], while the state has the roots it had there. -/
structure AliveWith (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop)
    (track : String → Prop) :
    Prop where
  aligned : Aligned σ a.store A
  inside : ∀ x tx, A x tx → ∃ y ∈ coverPlaces σ st v a, y.covers x = true
  root : ∀ r ver p ty, (r, ver) ∈ st.roots → st.formal? r = none → a.place r = some p → st.tyOf ver = some ty →
    p.path = [] ∧ A p ty
  passed : ∀ r ver d p h ty, (r, ver) ∈ st.roots → st.formal? r = some d →
    st.rootVer d.parameter = some (entryVerName d.parameter) → a.place d.parameter = some p →
    σ.refValid a.history p.root = true → a.capture d = some h → st.tyOf ver = some ty →
    ∀ x ∈ h.typedPlaces ty, Placed σ a.store A x ∧ (Wordlike σ a.store A x.1 → d.writes = [])
  held : ∀ r ver p, (r, ver) ∈ st.roots → a.place r = some p → σ.refValid a.history p.root = true →
    track ver
  refers : ∀ r ver t, (r, ver) ∈ st.roots → st.tyOf ver = some t → (σ.referent t).isSome = true →
    st.placesKnown ver = true → ∀ w, contentIn (evalAll σ v st) ver ≠ some (.owned w)
  clean : ∀ r ver t, (r, ver) ∈ st.roots →
    (st.formal? r).isSome = true ∨ (referentBinding r).isSome = true → st.tyOf ver = some t →
      (σ.referent t).isSome = true → st.placesKnown ver = false
  plain : ∀ r ver n old y, (r, ver) ∈ st.roots → st.node? ver = some n → n.kind ≠ .ver (.write old [] (.value y))
  own : ∀ r d, st.formal? r = some d → st.formal? d.parameter = none ∧ referentBinding d.parameter = none
  apart : ∀ r ver t r' ver' p p', (r, ver) ∈ st.roots → st.formal? r = none → st.tyOf ver = some t →
    (σ.referent t).isSome = true → (r', ver') ∈ st.roots → (st.formal? r').isSome = true → a.place r = some p →
    a.place r' = some p' → p.root ≠ p'.root
  filled : ∀ r ver, (r, ver) ∈ st.roots → Present σ st v ver
  saved : ∀ xs rs, a.saved = some (xs, rs) → (∀ r, (st.rootVer r).isSome = true → r ∈ rs) ∧
    ((∀ r ∈ rs, (st.rootVer r).isSome = true) → ∀ x ∈ xs, st.has x = true ∧ track x)

abbrev Alive (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (A : Place → σ.Ty → Prop) :=
  AliveWith σ st v a A (Tracked σ st v a.store A)

/-- What a path selects from what a reference holds is a place steps lead to from one it
selects. -/
theorem source_led {s : Store} {idx : String → Option Int} {g : Held} {ty : σ.Ty} {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx ty g path = some q) : ∃ y ∈ g.typedPlaces ty, ∃ el, LedFrom σ s y.1 y.2 q el := by
  have one : ∀ (y : Place) (ks : List Place) (ty : σ.Ty) (path : SPath),
      selectedPlace σ s idx ty (.ref y ks) path = some q → ∃ el, LedFrom σ s y ty q el := by
    intro y ks ty path sel
    unfold selectedPlace at sel
    dsimp only at sel
    cases path with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at sel
      subst sel
      exact ⟨ty, ledFrom_self s _ _⟩
    | cons step rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at sel
      obtain ⟨w, held, sel⟩ := Option.bind_eq_some_iff.1 sel
      obtain ⟨⟨r, t⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
      have eq : (⟨y.root, y.path ++ r⟩ : Place) = q := Option.some.inj eq
      subst eq
      refine ⟨t, r, rfl, ?_⟩
      rw [tagsAt_owned held]
      exact leads_of_walk (step :: rest) w ty _ r walk
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks => exact ⟨(y, ty), List.mem_cons_self, one y ks ty path sel⟩
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    exact ⟨(e, el), List.mem_flatMap.2 ⟨el, by rw [hel]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨e, List.mem_of_getElem? hq, rfl⟩⟩, one e [] el rest sel⟩

theorem ownedAt_some {s : Store} {p : Place} {w : Owned} (h : s.get? p = some (.owned w)) : ownedAt s p = some w := by
  unfold ownedAt
  rw [h]

/-- The place a write names is one steps of types lead to. -/
theorem write_led {st : State σ} (wf : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation}
    {A : Place → σ.Ty → Prop} {track : String → Prop} (alive : AliveWith σ st v a A track) (covers : CoversUnder σ st a v) {root ver : String}
    {place : SPath} {w : WriteKind} (formed : (Act.write root place w ver).formedIn st = true)
    (valid : formalValid st a root = true) {p : Place} (under : placeUnder σ st v root place = some p)
    (attributed : attributedWrite st a root p true = true) (alike : leadsAlike σ st v a root place = true) :
    ∃ tp, Reached σ a.store A p tp := by
  cases formal : st.formal? root with
  | none =>
    have proj : st.projectionOf root = none := by
      unfold State.projectionOf
      rw [formal]
      rfl
    rw [ValueActs.placeUnder_eq, covers.2.1] at under
    cases hp : a.place root with
    | none => simp [hp] at under
    | some p0 =>
    cases hv : st.rootVer root with
    | none => simp [hp, hv] at under
    | some old =>
    rw [hp, hv] at under
    dsimp only at under
    rw [proj] at under
    dsimp only at under
    obtain ⟨ty, typed⟩ := Writes.version_typed (Extend.wellFormed_iff.1 wf) hv
    have mem := mem_of_lookup _ hv
    have spot := (alive.root root old p0 ty mem formal hp typed).2
    by_cases empty : (place.canonical st.canon).isEmpty = true
    · rw [ite_eq_left empty] at under
      obtain rfl := Option.some.inj under
      exact ⟨ty, _, ty, spot, ledFrom_self _ _ _⟩
    · rw [ite_eq_right empty, typed] at under
      obtain ⟨p1, at_, agrees⟩ := covers.2.2.2.1 (root, old) mem
      rw [show a.place root = some p1 from at_] at hp
      obtain rfl := Option.some.inj hp
      dsimp only at agrees
      unfold RootAgreement at agrees
      simp only [formal] at agrees
      cases content : contentIn (evalAll σ v st) old with
      | none => simp [content] at under
      | some h =>
      cases h with
      | ref _ _ => simp [content] at under
      | range _ _ _ => simp [content] at under
      | owned u =>
        rw [content] at under
        dsimp only at under
        obtain ⟨⟨q, t⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 under
        dsimp only at eq
        split at eq
        case isFalse => cases eq
        case isTrue =>
          obtain rfl := Option.some.inj eq
          refine ⟨t, _, ty, spot, q, rfl, ?_⟩
          rw [tagsAt_owned (ownedAt_some (agrees.1.trans content))]
          exact leads_of_walk _ u ty t q walk
  | some d =>
    have same : placeUnder σ st v root place = formalPlace σ st v a root place := by
      unfold leadsAlike at alike
      rw [formal] at alike
      simpa using alike
    rw [same] at under
    unfold formalPlace at under
    rw [formal] at under
    obtain ⟨_, eq, under⟩ := Option.bind_eq_some_iff.1 under
    obtain rfl := Option.some.inj eq
    obtain ⟨ty, typed, under⟩ := Option.bind_eq_some_iff.1 under
    obtain ⟨old, hv, typed⟩ := Option.bind_eq_some_iff.1 typed
    obtain ⟨h, captured, sel⟩ := Option.bind_eq_some_iff.1 under
    obtain ⟨y, mem, el, led⟩ := source_led sel
    have kept : st.passedKept root = true := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      exact formed.1.2.2
    have entered : st.rootVer d.parameter = some (entryVerName d.parameter) := by
      unfold State.passedKept at kept
      rw [formal] at kept
      exact beq_iff_eq.1 kept
    obtain ⟨p0, at_, refValid⟩ : ∃ p0, a.place d.parameter = some p0 ∧ σ.refValid a.history p0.root = true := by
      unfold formalValid at valid
      rw [formal] at valid
      exact (Option.any_eq_true _ _).1 valid
    have writes : d.writes ≠ [] := by
      intro none_
      unfold attributedWrite at attributed
      rw [formal] at attributed
      dsimp only at attributed
      rw [captured, hv] at attributed
      simp [typed, none_] at attributed
    obtain ⟨spot, word⟩ := alive.passed root old d p0 h ty (mem_of_lookup _ hv) formal entered at_ refValid captured typed
      y mem
    rcases spot with one | one
    · exact ⟨el, y.1, y.2, one, led⟩
    · exact absurd (word one.beside) writes

end HeldReferences
end DescribeProof
end Kernel
