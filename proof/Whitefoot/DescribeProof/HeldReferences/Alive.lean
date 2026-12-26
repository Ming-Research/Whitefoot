import Whitefoot.DescribeProof.HeldReferences.Targets
import Whitefoot.DescribeProof.ClauseReads.Selected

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

namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof ReferencesSelect ClauseReads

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

/-- A reference holds `h`, to a value of the type `ty`, and `tg` is the target it selects:
the target resolves to what it holds, and what it holds and the places the target
resolves through are of the set `A`, or words. -/
structure Settled (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (A : Place → σ.Ty → Prop)
    (tg : RefTarget) (h : Held) (ty : σ.Ty) : Prop where
  at_ : targetAt σ st v s tg h ty = true
  places : ∀ x ∈ h.typedPlaces ty, Placed σ s A x
  word : ∀ x ∈ h.typedPlaces ty, Wordlike σ s A x.1 → ReadOnly st tg.root
  base : tg.path ≠ [] → ∀ p ver baseTy parent, v.place tg.root = some p → st.rootVer tg.root = some ver →
    st.tyOf ver = some baseTy → parentIn (evalAll σ v st) (st.projectionOf tg.root) p = some parent →
    ∀ y ∈ parent.typedPlaces baseTy, (∃ x ∈ anchors h, y.1.covers x = true) → Placed σ s A y
  source : ∀ par way sourceTy g, tg.capture = .element par way → (st.tyOf par).bind σ.referent = some sourceTy →
    contentIn (evalAll σ v st) par = some g → ∀ y ∈ g.typedPlaces sourceTy,
      (∃ x ∈ anchors h, y.1.covers x = true) → Placed σ s A y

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
theorem word_before {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp)
    {y : Option Held} (put : s.put p y = some t) {x : Place × σ.Ty} (at_ : Placed σ s A x)
    (off : p.covers x.1 = true → p = x.1) (word : Wordlike σ t (Spared p A) x.1) : Wordlike σ s A x.1 := by
  rcases at_ with one | one
  · have still : Reached σ t (Spared p A) x.1 x.2 := ⟨x.1, x.2, ⟨one, off⟩, ledFrom_self t _ _⟩
    have := word x.1 x.2 still
    rw [covers_self] at this
    cases this
  · exact one

theorem settled_put (laws : StateLaws σ) {st : State σ} {v : SValuation} {s t : Store} {A : Place → σ.Ty → Prop}
    (al : Aligned σ s A) {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {y : Option Held}
    (put : s.put p y = some t) {tg : RefTarget} {h : Held} {ty : σ.Ty} (spares : Spares p y (some h))
    (was : Settled σ st v s A tg h ty) : Settled σ st v t (Spared p A) tg h ty := by
  refine ⟨targetAt_moved ?_ ?_ ?_ was.at_, fun x mem => placed_put led put (was.places x mem)
    (spares.held h rfl x.1 (places_held mem)), fun x mem word => was.word x mem
      (word_before led put (was.places x mem) (spares.held h rfl x.1 (places_held mem)) word), ?_, ?_⟩
  · intro p0 ver baseTy parent q0 x hp hr hty hb ne sel mem over
    refine source_kept laws al led put sel (fun _ z hz above =>
      was.base ne p0 ver baseTy parent hp hr hty hb z hz ⟨x, mem, covers_through above over⟩)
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
  · intro ne p0 ver baseTy parent hp hr hty hb z hz over
    obtain ⟨x, mem, above⟩ := over
    exact placed_put led put (was.base ne p0 ver baseTy parent hp hr hty hb z hz ⟨x, mem, above⟩)
      (spared_above (spares.anchor h rfl x mem) above)
  · intro par way sourceTy g hc hrt hg z hz over
    obtain ⟨x, mem, above⟩ := over
    exact placed_put led put (was.source par way sourceTy g hc hrt hg z hz ⟨x, mem, above⟩)
      (spared_above (spares.anchor h rfl x mem) above)

/-! ## Another state that reads the target alike -/

theorem settled_move {A B : State σ} {u w : SValuation} {s : Store} {S : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (alike : TargetAlike A B u w tg) (was : Settled σ A u s S tg h ty) :
    Settled σ B w s S tg h ty := by
  obtain ⟨k, k', b, hk, hk', _, _, tk, tk'⟩ := alike.ver
  refine ⟨(alike.at_ s h ty).trans was.at_, was.places, fun x mem word => ?_, ?_, ?_⟩
  · obtain ⟨d, formal, none_⟩ := was.word x mem word
    exact ⟨d, alike.formal.trans formal, none_⟩
  · intro ne p ver baseTy parent hp hr hty hb
    rw [hk'] at hr
    obtain rfl := Option.some.inj hr
    rw [tk'] at hty
    obtain rfl := Option.some.inj hty
    refine was.base ne p k b parent (alike.place.symm.trans hp) hk tk ?_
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

end HeldReferences
end DescribeProof
end Kernel
