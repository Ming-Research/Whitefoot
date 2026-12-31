module

public import Whitefoot.DescribeProof.WaysKept.Heads
public import Whitefoot.DescribeProof.WaysKept.Walks
public import Whitefoot.DescribeStatements

/-!
# Following a reference after a call (#2136)

A target can lead to a place above the one selected, or to a range's
base, even when the range is empty. At all the strict ancestors of
such a place the history keeps the head. At a base it keeps the head
too. This leaves only the slot lookups along the path and the presence
of values at the selected places for `target_moves`.
-/

@[expose] public section


namespace Kernel.WaysKept

open StateProof StateProof.Writes

variable {σ : StateSetting} {s t : Store} {h : Held}

/-- The strict ancestors of the targets and the whole paths to the
range base and selecting sets keep their heads. -/
def HeadsKept (s t : Store) (h : Held) : Prop :=
  ∀ z d : Place, d.covers z = true → (z ∈ heldPlaces h ∧ d ≠ z) ∨ z ∈ h.support.places →
    RowKept.SameHead (s.get? d) (t.get? d)

theorem HeadsKept.along (heads : HeadsKept s t h) {q d : Place} (along : LiesAlong h q)
    (above : d.covers q = true) (off : d ∉ heldPlaces h ∨ d ≠ q) :
    RowKept.SameHead (s.get? d) (t.get? d) := by
  rcases along with ⟨z, mem, over⟩ | ⟨b, es, ks, rfl, over⟩
  · refine heads z d (ov_covers_trans above over) (.inl ⟨mem, ?_⟩)
    rintro rfl
    exact off.elim (fun no => no mem) (fun ne => ne (covers_antisymm above over))
  · exact heads b.toPlace d (ov_covers_trans above over) (.inr (List.mem_append_left _ List.mem_cons_self))

/-- In particular, every tag the type steps read on the way is unchanged. -/
theorem HeadsKept.tags (heads : HeadsKept s t h) (z : Place) (mem : z ∈ heldPlaces h)
    (d : Place) (above : d.covers z = true) (ne : d ≠ z) : tagAt t d = tagAt s d :=
  StepHeads.head_tag (heads z d above (.inl ⟨mem, ne⟩))

/-- Support includes the base even for an empty range. Its own tag
and the tags above it are preserved. -/
theorem HeadsKept.support_tags (heads : HeadsKept s t h) (z : Place) (mem : z ∈ h.support.places)
    (d : Place) (above : d.covers z = true) : tagAt t d = tagAt s d :=
  StepHeads.head_tag (heads z d above (.inr mem))

/-- What the two walks compare at each place before taking a step. -/
theorem head_eq {d : Place} (same : RowKept.SameHead (s.get? d) (t.get? d)) :
    (ownedAt t d).map (fun w => (w.tag?, w.partCount)) =
    (ownedAt s d).map (fun w => (w.tag?, w.partCount)) := by
  unfold ownedAt
  generalize s.get? d = x at same ⊢
  generalize t.get? d = y at same ⊢
  cases same with
  | same => rfl
  | agg len => simp [Owned.tag?, Owned.partCount, len]
  | keyed => rfl

theorem HeadsKept.above (heads : HeadsKept s t h) {p : Place} {r : Path} {a b : Owned}
    (along : LiesAlong h (p.below r)) (here : ownedAt s p = some a) (there : ownedAt t p = some b) :
    HeadsAbove a b r := by
  intro u pre ne
  have over : (p.below u).covers (p.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
  have diff : p.below u ≠ p.below r := fun eq => ne (List.append_cancel_left (congrArg Place.path eq))
  have eq := head_eq (heads.along along over (.inr diff))
  unfold Place.below at eq
  rwa [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some] at eq

/-- A place along the reference holds a value where it did, given that each
place the reference names does. -/
theorem HeadsKept.holds (heads : HeadsKept s t h)
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (q : Place) (along : LiesAlong h q) (old : (ownedAt s q).isSome = true) : (ownedAt t q).isSome = true := by
  by_cases mem : q ∈ heldPlaces h
  · exact present q mem old
  have eq := congrArg Option.isSome (head_eq (heads.along along (ov_covers_refl q) (.inl mem)))
  simpa only [Option.isSome_map, old] using eq

/-- For a nonempty walk the initial value and each intermediate value
are strict ancestors. Only the final place may itself have been written. -/
theorem HeadsKept.paths (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget}
    {anchorAt : Place → Prop} (alongOf : ∀ q, anchorAt q → LiesAlong h q)
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → path ≠ [] → anchorAt (p.below r) → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    : ∀ (baseTy : σ.Ty) (parent : Held) (full : SPath) (q : Place),
      SelectionSource st v tg baseTy parent full →
      selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent full = some q →
      anchorAt q → selectedPlace σ t (contentIndex (evalAll σ v st)) baseTy parent full = some q := by
  have holds := heads.holds present
  intro baseTy parent full _ source found anchor
  refine selected_same_from found ?_
  intro p el tp tail a r start here walk eq nonempty
  subst eq
  have along := alongOf _ anchor
  have diff : p ≠ p.below r := by
    intro same
    have paths : p.path = p.path ++ r := congrArg Place.path same
    exact walk_ne_nil nonempty walk (by simpa using paths.symm)
  have keep := head_eq (heads.along along (ov_covers_below p r) (.inr diff))
  rw [here, Option.map_some] at keep
  obtain ⟨b, there, _⟩ := Option.map_eq_some_iff.mp keep
  refine ⟨b, there, walk_same tail a b el tp r (heads.above along here there)
    (slots p a b el tp tail r ⟨baseTy, parent, full, source, start⟩ nonempty anchor here there along walk) (fun old => .inl ?_) walk⟩
  have full := holds (p.below r) along
  unfold Place.below at full
  rw [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some] at full
  exact full old

theorem HeadsKept.selected_from (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → path ≠ [] → AboveAnchor h (p.below r) → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    {baseTy : σ.Ty} {parent : Held} {full : SPath} {q : Place}
    (source : SelectionSource st v tg baseTy parent full)
    (found : selectedPlace σ s (contentIndex (evalAll σ v st)) baseTy parent full = some q)
    (anchor : AboveAnchor h q) :
    selectedPlace σ t (contentIndex (evalAll σ v st)) baseTy parent full = some q := by
  exact heads.paths (anchorAt := AboveAnchor h) (fun _ a => a.along) present slots _ _ _ _ source found anchor

theorem HeadsKept.target_from (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget} {ty : σ.Ty}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → path ≠ [] → AboveAnchor h (p.below r) → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    (noLength : tg.entriesLength = false) (at_ : targetAt σ st v s tg h ty = true) : targetAt σ st v t tg h ty = true := by
  exact target_moves_from (fun _ _ _ _ => heads.selected_from present slots)
    (fun b above => heads.holds present b above.along) noLength at_

/-- The unrestricted slot comparison is sufficient too. -/
theorem HeadsKept.target (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget} {ty : σ.Ty}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    (noLength : tg.entriesLength = false) (at_ : targetAt σ st v s tg h ty = true) : targetAt σ st v t tg h ty = true := by
  exact heads.target_from present (fun p a b el tp path r _ _ _ => slots p a b el tp path r) noLength at_

/-- It suffices to keep the type at each selected place. The order and
distinctness of a range belong to the capture itself. -/
theorem referent_moves {ty : σ.Ty}
    (keep : ∀ q el, (q, el) ∈ h.typedPlaces ty → ∀ a, ownedAt s q = some a → typedHeld σ (.owned a) el = true →
      ∃ b, ownedAt t q = some b ∧ typedHeld σ (.owned b) el = true)
    (there : ReferentThere σ s ty h) : ReferentThere σ t ty h := by
  obtain ⟨w, at_, typed⟩ := there
  cases h with
  | owned => cases at_
  | ref q ks =>
    obtain ⟨b, found, fits⟩ := keep q ty List.mem_cons_self w at_ typed
    exact ⟨b, found, fits⟩
  | range base es ks =>
    obtain ⟨unique, below, el, element, values⟩ := typed
    refine ⟨projectRange t es, rfl, unique, below, el, element, fun q mem => ?_⟩
    obtain ⟨a, ha, fa⟩ := values q mem
    refine keep q el ?_ a ha fa
    simp only [Held.typedPlaces, element, Option.toList_some, List.flatMap_singleton]
    exact List.mem_map.mpr ⟨q, mem, rfl⟩

/-- A nonempty walk above the reference starts in the aligned set
or at a descriptor word. -/
def WalkPlaced {σ : StateSetting} (st : State σ) (v : SValuation) (s : Store)
    (A : Place → σ.Ty → Prop) (tg : RefTarget) (held : Held) : Prop :=
  ∀ {base el path r}, WalkOrigin st v tg base el path → path ≠ [] → AboveAnchor held (base.below r) →
    DescribeProof.HeldReferences.Placed σ s A (base, el)

end Kernel.WaysKept
