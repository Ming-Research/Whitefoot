import Whitefoot.LedPlaces
import Whitefoot.Realizes
import Whitefoot.StateProof.Basics

/-!
# Chapter 7's typed places are places steps of a type lead to

Chapter 7 types a place of a store by its cells (`RowEdit.addressTy`), from the
types of the roots and the variants the values above the place hold. The state
follows a place by steps of the types of its setting (`PlaceLed`). `ownType` gives
chapter 7's type for a type of the setting, and `StepsCover` says that each step
of the first is one of the second, so a place typed by the first is led to by the
second (`addressTy_led`), and a descriptor word by the first is one by the second
(`wordPos_word`).
-/

namespace Kernel
namespace DescribeProof
namespace WaysKept

variable {σ : StateSetting} {Ty : Type}

/-- Each part chapter 7's cells give a type is one that a step of the setting's type
leads to, and each descriptor word is one the setting names. `TypesMatch` says the
converse of the parts.

- `parts`: a field, or a payload field of the variant the value holds.
- `slots`: an element, or a map's entry.
- `words`: a word a reference may refer to [TYPE-2].
- `one`: no two types of the setting are one type of chapter 7, so the type steps lead to
  is the one a parameter's reference names. -/
structure StepsCover (σ : StateSetting) (tc : TypeCells Ty) (ownType : σ.Ty → Option Ty) : Prop where
  parts : ∀ (t : σ.Ty) (s v : Ty) (w : Owned) (i : Nat), ownType t = some s →
    (tc.primitive s || tc.handle s) = false → tc.elem s = none → partTy tc s w i = some v →
    ∃ u, ownType u = some v ∧ TypeStep σ w.tag? t [i] u
  slots : ∀ (t : σ.Ty) (s v : Ty) (tag : Option Nat) (k : Nat), ownType t = some s →
    (tc.primitive s || tc.handle s) = false → tc.elem s = some v →
    ∃ u, ownType u = some v ∧ TypeStep σ tag t [Layout.slots, k] u
  words : ∀ (t : σ.Ty) (s : Ty) (z : Path), ownType t = some s → wordPath tc s z = true → σ.word t z = true
  one : ∀ (t u : σ.Ty) (s : Ty), ownType t = some s → ownType u = some s → t = u

theorem tagsAt_below (st : Store) (q : Place) (a : Path) :
    tagsAt st (q.below a) = fun r => tagsAt st q (a ++ r) := by
  funext r
  simp [tagsAt, Place.below, List.append_assoc]

theorem tagsAt_here (st : Store) (q : Place) : tagsAt st q [] = tagAt st q := by
  simp [tagsAt, Place.below]

variable {tc : TypeCells Ty} {ownType : σ.Ty → Option Ty} {st : Store}

/-- A route of chapter 7 is by steps of the setting's types. -/
theorem route_led (cover : StepsCover σ tc ownType) : ∀ (path : Path) (q : Place) (t : σ.Ty) (s v : Ty),
    ownType t = some s → RowEdit.route tc st q s path = some v →
    ∃ el, ownType el = some v ∧ TypeLeads σ (tagsAt st q) t path el
  | [], q, t, s, v, known, h => by
    simp only [RowEdit.route, Option.some.injEq] at h
    subst h
    exact ⟨t, known, .nil _ _⟩
  | i :: rest, q, t, s, v, known, h => by
    unfold RowEdit.route at h
    split at h
    · cases h
    · rename_i open_
      have open_ : (tc.primitive s || tc.handle s) = false := Bool.eq_false_iff.2 open_
      cases elem : tc.elem s with
      | none =>
        simp only [elem] at h
        split at h
        · rename_i w got
          obtain ⟨a, part, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨mid, is, step⟩ := cover.parts t s a w i known open_ elem part
          obtain ⟨el, last, leads⟩ := route_led cover rest (q.below [i]) mid a v is h
          have tag : tagsAt st q [] = w.tag? := by rw [tagsAt_here]; simp [tagAt, ownedAt, got]
          rw [tagsAt_below] at leads
          rw [← tag] at step
          exact ⟨el, last, .cons [i] rest mid el step leads⟩
        · cases h
      | some e =>
        simp only [elem] at h
        cases rest with
        | nil => cases h
        | cons j tail =>
          dsimp only at h
          split at h
          · rename_i here
            obtain rfl : i = Layout.slots := eq_of_beq here
            obtain ⟨mid, is, step⟩ := cover.slots t s e (tagsAt st q []) j known open_ elem
            obtain ⟨el, last, leads⟩ := route_led cover tail (q.below [Layout.slots, j]) mid e v is h
            rw [tagsAt_below] at leads
            exact ⟨el, last, .cons [Layout.slots, j] tail mid el step leads⟩
          · cases h
termination_by path => path.length

/-- The types `T` gives the roots are, by `ownType`, those `rt` gives them. -/
def RootsMatch (ownType : σ.Ty → Option Ty) (rt : Root → Option Ty) (T : Root → Option σ.Ty) : Prop :=
  ∀ r s, rt r = some s → ∃ t, T r = some t ∧ ownType t = some s

variable {rt : Root → Option Ty} {T : Root → Option σ.Ty}

/-- A place chapter 7 types is one that steps of its root's type lead to. -/
theorem addressTy_led (cover : StepsCover σ tc ownType) (roots : RootsMatch ownType rt T) {q : Place} {v : Ty}
    (h : RowEdit.addressTy tc st rt q = some v) : ∃ el, ownType el = some v ∧ PlaceLed σ T st q el := by
  obtain ⟨s, root, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, typed, known⟩ := roots _ _ root
  obtain ⟨el, last, leads⟩ := route_led cover _ _ t s v known h
  exact ⟨el, last, t, typed, leads⟩

/-- A descriptor word of chapter 7 that the store holds is a word of a value that
steps lead to. -/
theorem wordPos_word (cover : StepsCover σ tc ownType) (roots : RootsMatch ownType rt T) {q : Place}
    (there : (ownedAt st q).isSome = true) (h : RowEdit.wordPos tc st rt q = true) : PlaceWord σ T st q := by
  obtain ⟨n, _, h⟩ := List.any_eq_true.1 h
  cases typed : RowEdit.addressTy tc st rt ⟨q.root, q.path.take n⟩ with
  | none => rw [typed] at h; cases h
  | some s =>
    rw [typed] at h
    have word : wordPath tc s (q.path.drop n) = true := h
    obtain ⟨el, known, led⟩ := addressTy_led cover roots typed
    have split_ := StateProof.ownedAt_suffix st ⟨q.root, q.path.take n⟩ (q.path.drop n)
    rw [List.take_append_drop] at split_
    cases above : ownedAt st ⟨q.root, q.path.take n⟩ with
    | none =>
      rw [above] at split_
      have none_ : ownedAt st q = none := split_
      rw [none_] at there
      cases there
    | some w =>
      refine ⟨_, el, w, q.path.drop n, led, above, .inr (cover.words _ _ _ known word), ?_⟩
      show q = ⟨q.root, q.path.take n ++ q.path.drop n⟩
      rw [List.take_append_drop]

end WaysKept
end DescribeProof
end Kernel
