module

public import Whitefoot.StateProof.Header.Names

/-!
# The steps a header's location names a place by (REF-1, STATE-5)

`HeaderLoc.names` reads a path with the tag of each value on it and asks whether
the location's steps lead along it. It looks up no part, so the same steps
answer for an entry of a map and for a slot, stored or not. Here the executable
walk is related to the steps (`TagSteps`), in both directions.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

variable {σ : StateSetting}

theorem TagSteps.length_le {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    P.length ≤ s.length := by
  induction h with
  | here => exact Nat.le_refl _
  | field _ _ ih => exact Nat.succ_le_succ ih
  | payload _ _ _ _ ih => exact Nat.succ_le_succ ih
  | index _ _ _ ih =>
    simp only [List.length_append, List.length_cons]
    omega

/-- No steps lead nowhere else. -/
theorem steps_nil {projected : Bool} {ty t : σ.Ty} {P : SPath} (h : TagSteps σ projected ty P [] t) : t = ty := by
  have empty := h.empty
  cases P with
  | nil =>
    cases h
    rfl
  | cons => simp at empty

/-- A value the steps of types lead to below another keeps its slots beside its
descriptor. -/
theorem TagSteps.slots (laws : StateLaws σ) {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged}
    (h : TagSteps σ projected ty P s t) : s ≠ [] → (σ.wildElement t).isSome = true → σ.slotsPath t ≠ [] := by
  induction h with
  | here => exact fun ne => absurd rfl ne
  | @field _ _ _ _ f _ i _ s hf steps ih =>
    intro _ wild
    by_cases nil : s = []
    · subst nil
      obtain rfl := steps_nil steps
      exact laws.wild_part_slots _ _ (.inl ⟨f, i, hf⟩) wild
    · exact ih nil wild
  | @payload _ _ _ _ vn f _ _ i _ s _ hf _ steps ih =>
    intro _ wild
    by_cases nil : s = []
    · subst nil
      obtain rfl := steps_nil steps
      exact laws.wild_part_slots _ _ (.inr (.inl ⟨vn, f, i, hf⟩)) wild
    · exact ih nil wild
  | @index _ _ _ _ _ _ _ _ s he _ steps ih =>
    intro _ wild
    by_cases nil : s = []
    · subst nil
      obtain rfl := steps_nil steps
      exact laws.wild_part_slots _ _ (.inr (.inr he)) wild
    · exact ih nil wild

/-- The walk finds the steps it took, with what is left of the path. -/
theorem stepsAfter_steps : ∀ (P : SPath) {projected : Bool} {ty : σ.Ty} {s : Tagged} {x : Bool × σ.Ty × Tagged},
    stepsAfter σ projected ty P s = some x →
      ∃ s1, s = s1 ++ x.2.2 ∧ TagSteps σ projected ty P s1 x.2.1 ∧ x.1 = (projected && s1.isEmpty)
  | [], projected, ty, s, x, h => by
    rw [stepsAfter] at h
    cases h
    exact ⟨[], rfl, .here _ _, by simp⟩
  | .field f :: rest, projected, ty, s, x, h => by
    rw [stepsAfter] at h
    cases hf : σ.field ty f with
    | none =>
      rw [hf] at h
      cases h
    | some r =>
      obtain ⟨i, el⟩ := r
      rw [hf] at h
      cases s with
      | nil => cases h
      | cons e s =>
        obtain ⟨g, j⟩ := e
        have walk : (if j = i then stepsAfter σ false el rest s else none) = some x := h
        clear h
        split at walk
        · next eq =>
          subst eq
          obtain ⟨s1, rfl, steps, flag⟩ := stepsAfter_steps rest walk
          exact ⟨(g, j) :: s1, rfl, .field hf steps, by simpa using flag⟩
        · cases walk
  | .payload vn f :: rest, projected, ty, s, x, h => by
    rw [stepsAfter] at h
    cases hv : σ.variants ty with
    | none =>
      rw [hv] at h
      cases h
    | some vs =>
      rw [hv] at h
      cases hf : σ.payloadField ty vn f with
      | none =>
        rw [hf] at h
        cases h
      | some r =>
        obtain ⟨i, el⟩ := r
        rw [hf] at h
        cases s with
        | nil => cases h
        | cons e s =>
          obtain ⟨g, j⟩ := e
          have walk : (if j = i ∧ g.isSome = true ∧ indexIn vn vs = g then stepsAfter σ false el rest s else none) =
            some x := h
          clear h
          split at walk
          · next eq =>
            obtain ⟨rfl, some_, tag⟩ := eq
            obtain ⟨n, rfl⟩ := Option.isSome_iff_exists.1 some_
            obtain ⟨s1, rfl, steps, flag⟩ := stepsAfter_steps rest walk
            exact ⟨(some n, j) :: s1, rfl, .payload hv hf tag steps, by simpa using flag⟩
          · cases walk
  | .index y :: rest, projected, ty, s, x, h => by
    rw [stepsAfter] at h
    cases he : σ.wildElement ty with
    | none =>
      rw [he] at h
      cases h
    | some el =>
      rw [he] at h
      cases hd : s.drop (slotsBelow σ projected ty).length with
      | nil =>
        rw [hd] at h
        cases h
      | cons e s' =>
        rw [hd] at h
        have h : (if (s.take (slotsBelow σ projected ty).length).map Prod.snd = slotsBelow σ projected ty then
          stepsAfter σ false el rest s' else none) = some x := h
        split at h
        · next front =>
          obtain ⟨s1, eq, steps, flag⟩ := stepsAfter_steps rest h
          refine ⟨s.take (slotsBelow σ projected ty).length ++ e :: s1, ?_, .index he front steps, ?_⟩
          · rw [List.append_assoc, List.cons_append, ← eq, ← hd, List.take_append_drop]
          · rw [flag, empty_append, List.isEmpty_cons, Bool.and_false, Bool.and_false, Bool.false_and]
        · cases h

/-- Steps along the start of a path are walked, whatever follows. -/
theorem stepsAfter_of {projected : Bool} {ty t : σ.Ty} {P : SPath} {s : Tagged} (h : TagSteps σ projected ty P s t) :
    ∀ r : Tagged, stepsAfter σ projected ty P (s ++ r) = some (projected && s.isEmpty, t, r) := by
  induction h with
  | here projected ty =>
    intro r
    simp [stepsAfter]
  | @field projected ty el t f g i rest s hf _ ih =>
    intro r
    rw [List.cons_append, stepsAfter, hf]
    show (if i = i then stepsAfter σ false el rest (s ++ r) else none) = _
    rw [ite_eq_left rfl, ih]
    simp
  | @payload projected ty el t vn f vs n i rest s hv hf hn _ ih =>
    intro r
    rw [List.cons_append, stepsAfter, hv, hf]
    show (if i = i ∧ (some n).isSome = true ∧ indexIn vn vs = some n then stepsAfter σ false el rest (s ++ r) else none) = _
    rw [ite_eq_left ⟨rfl, rfl, hn⟩, ih]
    simp
  | @index projected ty el t x b e rest s he hb _ ih =>
    intro r
    have len : (slotsBelow σ projected ty).length = b.length := by rw [← hb, List.length_map]
    rw [show (b ++ e :: s) ++ r = b ++ e :: (s ++ r) by simp, stepsAfter, he]
    simp only [len, List.drop_left, List.take_left]
    rw [ite_eq_left hb, ih]
    simp

/-- A step of the types is among those a tail tries. -/
theorem TagSteps.listed (laws : StateLaws σ) {p : SStep} {projected : Bool} {ty t : σ.Ty} {s : Tagged}
    (h : TagSteps σ projected ty [p] s t) :
    ∃ p' ∈ (σ.partSteps ty).map Prod.fst ++ [SStep.index "*"], TagSteps σ projected ty [p'] s t := by
  cases h with
  | field hf rest =>
    exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, laws.steps_fields _ _ _ _ hf, rfl⟩), .field hf rest⟩
  | payload hv hf hn rest =>
    exact ⟨_, List.mem_append_left _ (List.mem_map.2 ⟨_, laws.steps_payloads _ _ _ _ _ hf, rfl⟩),
      .payload hv hf hn rest⟩
  | index he hb rest =>
    exact ⟨.index "*", List.mem_append_right _ (List.mem_singleton.2 rfl), .index he hb rest⟩

theorem tailsAfter_of (laws : StateLaws σ) : ∀ (T : SPath) {projected : Bool} {ty t : σ.Ty} {s : Tagged} (n : Nat)
    (r : Tagged), TagSteps σ projected ty T s t → T.length ≤ n →
      (projected && s.isEmpty, t, r) ∈ tailsAfter σ n projected ty (s ++ r)
  | [], projected, ty, t, s, n, r, h, _ => by
    cases h
    cases n <;> simp [tailsAfter]
  | p :: T, projected, ty, t, s, n, r, h, le => by
    cases n with
    | zero => exact absurd le (by simp)
    | succ n =>
      obtain ⟨s1, s2, u, rfl, first, rest⟩ := TagSteps.split [p] (show TagSteps σ projected ty ([p] ++ T) s t from h)
      obtain ⟨p', mem, first'⟩ := first.listed laws
      have more := tailsAfter_of laws T n r rest (Nat.le_of_succ_le_succ le)
      rw [tailsAfter]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p', mem,
        List.mem_flatMap.2 ⟨(projected && s1.isEmpty, u, s2 ++ r), ?_, ?_⟩⟩)
      · rw [List.append_assoc, stepsAfter_of first' (s2 ++ r)]
        exact List.mem_singleton.2 rfl
      · rw [empty_append, ← Bool.and_assoc]
        exact more

theorem tailsAfter_steps : ∀ (n : Nat) {projected : Bool} {ty : σ.Ty} {s : Tagged} {x : Bool × σ.Ty × Tagged},
    x ∈ tailsAfter σ n projected ty s →
      ∃ T s1, s = s1 ++ x.2.2 ∧ TagSteps σ projected ty T s1 x.2.1 ∧ x.1 = (projected && s1.isEmpty)
  | 0, projected, ty, s, x, h => by
    rw [tailsAfter, List.mem_singleton] at h
    subst h
    exact ⟨[], [], rfl, .here _ _, by simp⟩
  | n + 1, projected, ty, s, x, h => by
    rw [tailsAfter] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact ⟨[], [], rfl, .here _ _, by simp⟩
    · obtain ⟨p, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
      obtain ⟨s1, eq, first, flag⟩ := stepsAfter_steps [p] (Option.mem_toList.1 hy)
      obtain ⟨T, s2, eq', rest, flag'⟩ := tailsAfter_steps n h
      rw [flag] at rest flag'
      exact ⟨[p] ++ T, s1 ++ s2, by rw [eq, eq', List.append_assoc], first.append rest,
        by rw [flag', empty_append, Bool.and_assoc]⟩

theorem stepsEnd_steps (laws : StateLaws σ) {at_ : σ.Ty} {P : SPath} {x : Bool × σ.Ty × Tagged}
    (h : stepsEnd σ at_ P x = true) : TagSteps σ x.1 x.2.1 P x.2.2 at_ := by
  unfold stepsEnd at h
  obtain ⟨y, hy, ok⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨nil, same⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨s1, eq, steps, _⟩ := stepsAfter_steps P hy
  rw [List.isEmpty_iff.1 nil, List.append_nil] at eq
  rw [laws.same_ty _ _ same] at steps
  rw [eq]
  exact steps

theorem stepsEnd_of (laws : StateLaws σ) {projected : Bool} {ty at_ : σ.Ty} {P : SPath} {s : Tagged}
    (h : TagSteps σ projected ty P s at_) : stepsEnd σ at_ P (projected, ty, s) = true := by
  have walk := stepsAfter_of h []
  rw [List.append_nil] at walk
  unfold stepsEnd
  exact (Option.any_eq_true _ _).2 ⟨_, walk, by rw [laws.same_ty_refl]; rfl⟩

end HeaderPlaces

namespace NamedPlaces

open HeaderPlaces

variable {σ : StateSetting}

/-- The step from a run to one of its elements. -/
def lastOf (m : Option RangeMode) : SPath := if m.isSome then [.index "*"] else []

/-- The steps to a place of the location, `T` those after a known prefix. -/
def trail (l : HeaderLoc) (T : SPath) : SPath :=
  l.storage ++ ((if l.cover then T ++ shapeStorage l.suffix else []) ++ lastOf l.mode)

/-- A location names a place its steps lead to. -/
theorem names_of_trail (laws : StateLaws σ) {l : HeaderLoc} {projected : Bool} {w : Owned} {ty el : σ.Ty} {T : SPath}
    {q : Path} (h : TagSteps σ projected ty (trail l T) (tagsTo (some w) q) el) :
    l.names σ projected w ty el q = true := by
  unfold HeaderLoc.names
  dsimp only
  by_cases cover : l.cover = true
  · rw [ite_eq_left cover]
    have path : trail l T = l.storage ++ (T ++ (shapeStorage l.suffix ++ lastOf l.mode)) := by
      simp [trail, cover]
    rw [path] at h
    obtain ⟨s1, s2, u, eq, first, rest⟩ := TagSteps.split _ h
    obtain ⟨s3, s4, u', eq', second, last⟩ := TagSteps.split _ rest
    subst eq'
    rw [eq]
    refine (Option.any_eq_true _ _).2 ⟨_, stepsAfter_of first _, ?_⟩
    refine List.any_eq_true.2 ⟨_, tailsAfter_of laws T _ s4 second ?_, stepsEnd_of laws last⟩
    have le := second.length_le
    show T.length ≤ (s3 ++ s4).length
    rw [List.length_append]
    omega
  · rw [ite_eq_right cover]
    have path : trail l T = l.storage ++ lastOf l.mode := by simp [trail, cover]
    rw [path] at h
    exact stepsEnd_of laws h

end NamedPlaces
end StateProof
end Kernel
