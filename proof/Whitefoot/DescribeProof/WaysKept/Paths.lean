import Whitefoot.DescribeProof.WaysKept.Heads
import Whitefoot.DescribeProof.WaysKept.Walks
import Whitefoot.DescribeStatements

/-!
# Following a reference after a call (#2136)

A target can lead to a place above the one selected, or to a range's
base, even when the range is empty. At all the strict ancestors of
such a place the history keeps the head. At a base it keeps the head
too. This leaves only the slot lookups along the path and the presence
of values at the selected places for `target_moves_from`.
-/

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

/-- For a nonempty walk the initial value and each intermediate value
are strict ancestors. Only the final place may itself have been written. -/
theorem HeadsKept.paths (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r) :
    (∀ (ty' : σ.Ty) (g : Held) (path : SPath) (q : Place),
      SelectionSource st v tg ty' g path → selectedPlace σ s (contentIndex (evalAll σ v st)) ty' g path = some q →
      LiesAlong h q → selectedPlace σ t (contentIndex (evalAll σ v st)) ty' g path = some q) ∧
    ∀ q, LiesAlong h q → (ownedAt s q).isSome = true → (ownedAt t q).isSome = true := by
  have holds : ∀ q, LiesAlong h q → (ownedAt s q).isSome = true → (ownedAt t q).isSome = true := by
    intro q along old
    by_cases mem : q ∈ heldPlaces h
    · exact present q mem old
    have eq := congrArg Option.isSome (head_eq (heads.along along (ov_covers_refl q) (.inl mem)))
    simpa only [Option.isSome_map, old] using eq
  refine ⟨?_, holds⟩
  intro baseTy parent full _ source found along
  refine selected_same_from found ?_
  intro p el tp tail a r start here walk eq nonempty
  subst eq
  have diff : p ≠ p.below r := by
    intro same
    have paths : p.path = p.path ++ r := congrArg Place.path same
    exact walk_ne_nil nonempty walk (by simpa using paths.symm)
  have keep := head_eq (heads.along along (ov_covers_below p r) (.inr diff))
  rw [here, Option.map_some] at keep
  obtain ⟨b, there, _⟩ := Option.map_eq_some_iff.mp keep
  refine ⟨b, there, walk_same tail a b el tp r (heads.above along here there)
    (slots p a b el tp tail r ⟨baseTy, parent, full, source, start⟩ here there along walk) (fun old => .inl ?_) walk⟩
  have full := holds (p.below r) along
  unfold Place.below at full
  rw [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some] at full
  exact full old

theorem HeadsKept.target_from (heads : HeadsKept s t h) {st : State σ} {v : SValuation} {tg : RefTarget} {ty : σ.Ty}
    (present : ∀ q ∈ heldPlaces h, (ownedAt s q).isSome = true → (ownedAt t q).isSome = true)
    (slots : ∀ (p : Place) (a b : Owned) (el tp : σ.Ty) (path : SPath) (r : Path),
      WalkOrigin st v tg p el path → ownedAt s p = some a → ownedAt t p = some b → LiesAlong h (p.below r) →
      walkPath σ (contentIndex (evalAll σ v st)) a el path = some (r, tp) → SlotsAbove σ el a b r)
    (ordinary : tg.entriesLength = false)
    (at_ : targetAt σ st v s tg h ty = true) : targetAt σ st v t tg h ty = true := by
  obtain ⟨selected, owned⟩ := heads.paths present slots
  exact target_moves_from selected owned ordinary at_

end Kernel.WaysKept
