module

public import Whitefoot.DescribeProof.Expressions.SelectedTypes

/-!
# The type of each place an operand's acts pass

The acts of a place can form a reference to a part, or a run of elements, and go on from
it. What each of these reference values refers to is a place steps of the setting's types
lead to, at a type chapter 7 has too (`TypedHere`), and so is what a path selects below
it (`TypedHere.selected`) and each slot of it (`TypedHere.slot`). Such a place starts at
what a binding holds, as chapter 7 types the row's read of the binding (`reference_typed`). At
the end chapter 7 types the place by its own rule, and the two types are one
(`TypedHere.same`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SelectedTypes

open StateProof StateProof.Writes ReferencesSelect HeldReferences

variable {σ : StateSetting} {Ty : Type} {sp : SourceStateParams σ} {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {T : Root → Option σ.Ty} {idx : String → Option Int}

/-- Steps lead to the place `p` in the store `e` at the type `t`, or `p` is a descriptor
word, past a part that no step reaches. Both maps give the type one of chapter 7. -/
def TypedHere (σ : StateSetting) {Ty : Type} (tc : TypeCells Ty) (ownType placeTy : σ.Ty → Option Ty)
    (T : Root → Option σ.Ty) (e : Store) (p : Place) (t : σ.Ty) : Prop :=
  (PlaceLed σ T e p t ∨ ∃ d ty i rest, PlaceLed σ T e d ty ∧ p = d.below (i :: rest) ∧
    (∀ tag q el, TypeStep σ tag ty q el → pathsApart q [i] = true) ∧ placeTy t = some tc.word) ∧
  ∃ v, Same ownType placeTy t v

/-- What a path selects from a reference value has the path's type, where the one place
it goes through has its type. -/
theorem TypedHere.selected (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy)
    (law : LawfulCells tc) {w e : Store} {t u : σ.Ty} {h : Held} {path : SPath} {a : Place}
    (here : ∀ x ∈ h.typedPlaces t, x.1.covers a = true → TypedHere σ tc ownType placeTy T e x.1 x.2)
    (sel : selectedPlace σ w idx t h path = some a) (last : pathTy σ t path = some u) (tags : TagsAbove w e a) :
    TypedHere σ tc ownType placeTy T e a u := by
  have one : ∀ {t : σ.Ty} {g : Place} {ks : List Place} {path : SPath}, TypedHere σ tc ownType placeTy T e g t →
      selectedPlace σ w idx t (.ref g ks) path = some a → pathTy σ t path = some u →
      TypedHere σ tc ownType placeTy T e a u := by
    intro t g ks path here sel last
    obtain ⟨led | ⟨d, ty, i, rest, base, eq, apart, placedW⟩, v, same⟩ := here
    · obtain ⟨led, same⟩ := selected_led types within led same sel last tags
      exact ⟨.inl led, same⟩
    · rcases selected_from sel with ⟨rfl, rfl⟩ | ⟨some_, _, _, _, _, walk, _⟩
      · cases (show some t = some u from last)
        exact ⟨.inr ⟨d, ty, i, rest, base, eq, apart, placedW⟩, v, same⟩
      · exact absurd (word_path within law placedW walk) some_
  cases h with
  | owned _ => simp [selectedPlace] at sel
  | ref g ks => exact one (here (g, t) (List.mem_singleton_self _) (selected_over sel)) sel last
  | range b es ks =>
    obtain ⟨i, rest, n, el, g, rfl, _, _, elem, at_, sel⟩ := selected_run.1 sel
    have last : pathTy σ el rest = some u := by simpa only [pathTy, elem, Option.bind_some] using last
    have mem : (g, el) ∈ (Held.range b es ks).typedPlaces t :=
      List.mem_flatMap.2 ⟨el, by simp [elem], List.mem_map.2 ⟨g, List.mem_of_getElem? at_, rfl⟩⟩
    exact one (here (g, el) mem (selected_over sel)) sel last

/-- Each slot of a place that has its type has the type of an element. -/
theorem TypedHere.slot (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {e : Store} {b : Place} {t l : σ.Ty} (here : TypedHere σ tc ownType placeTy T e b t) (elem : σ.element t = some l)
    (k : Nat) : TypedHere σ tc ownType placeTy T e (b.below (σ.toRelSetting.slotPath t k)) l := by
  obtain ⟨way, v, own, placed⟩ := here
  obtain ⟨v', placedL, open_, at_⟩ := within t v none _ _ placed (.slot k l elem)
  rcases way with ⟨ty, top, way⟩ | ⟨_, _, _, _, _, _, _, placedW⟩
  · refine ⟨.inl ⟨ty, top, leads_append way ?_⟩, ?_⟩
    · have step := TypeLeads.cons (σ := σ) (tags := fun r => tagsAt e ⟨b.root, []⟩ (b.path ++ r))
        (σ.toRelSetting.slotPath t k) [] l l (.slot k l elem) (.nil _ _)
      rwa [List.append_nil] at step
    · obtain ⟨v₁, known, names⟩ := types.elements t l v own elem
      rcases at_ with ⟨_, _, none_, _⟩ | ⟨_, _, names'⟩
      · rw [none_] at names
        cases names
      · exact ⟨v₁, known, placedL.trans (names'.symm.trans names)⟩
  · obtain rfl : v = tc.word := Option.some.inj (placed.symm.trans placedW)
    simp [law.word_primitive] at open_

variable [DecidableEq Ty] {rt : Root → Option Ty}

/-- What a reference holds has its type where chapter 7 types the row's read of it as the
source declares it. -/
theorem reference_typed (types : TypesMatch sp tc ownType) (cover : StepsCover σ tc placeTy) (beside : WordsApart σ)
    (word_ : ∃ u, placeTy u = some tc.word) (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u)
    (roots : WaysKept.RootsMatch placeTy rt T) {s e : Store} {h : Held} {z : Sel} {declared : Ty} {t : σ.Ty}
    (holds : h.sel? = some z) (known : ownType t = some declared)
    (read : RowEdit.selectionPlaced tc s rt declared z = true) {x : Place × σ.Ty} (mem : x ∈ h.typedPlaces t)
    (tags : TagsAbove s e x.1) : TypedHere σ tc ownType placeTy T e x.1 x.2 := by
  cases h with
  | owned _ => cases holds
  | ref g ks =>
    obtain rfl : Sel.one g = z := Option.some.inj holds
    obtain rfl := List.mem_singleton.1 mem
    have tags : TagsAbove s e g := tags
    rcases selectionPlaced_one.1 read with typed | ⟨is, word⟩
    · obtain ⟨t', placedT, led⟩ := WaysKept.addressTy_led cover roots typed
      obtain rfl := one t t' declared known placedT
      exact ⟨.inl (led_more led tags), declared, known, placedT⟩
    · subst is
      obtain ⟨t', placedT⟩ := word_
      obtain rfl := one t t' _ known placedT
      obtain ⟨d, ty, i, rest, base, rfl, apart⟩ := wordPos_apart cover beside roots word
      exact ⟨.inr ⟨d, ty, i, rest, led_more base (tags.above (covers_iff.2 ⟨rfl, List.prefix_append _ _⟩)), rfl,
        apart, placedT⟩, _, known, placedT⟩
  | range b es ks =>
    obtain rfl : Sel.elems b es = z := Option.some.inj holds
    obtain ⟨el, elem, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨g, there, rfl⟩ := List.mem_map.1 mem
    obtain ⟨v, knownE, names⟩ := types.elements t el declared known (Option.mem_toList.1 elem)
    rw [selectionPlaced_elems] at read
    obtain ⟨led, placedE⟩ := WaysKept.elements_led cover one roots knownE names read g there
    exact ⟨.inl (led_more led tags), v, knownE, placedE⟩

/-- Where chapter 7 types such a place, it gives it the same type. -/
theorem TypedHere.same (laws : StateLaws σ) (cover : StepsCover σ tc placeTy) (beside : WordsApart σ)
    (roots : WaysKept.RootsMatch placeTy rt T) {e : Store} {a : Place} {u : σ.Ty} {want : Ty}
    (here : TypedHere σ tc ownType placeTy T e a u)
    (placed : RowEdit.selectionPlaced tc e rt want (.one a) = true) : Same ownType placeTy u want := by
  obtain ⟨led | ⟨d, ty, i, rest, base, rfl, apart, placedW⟩, v, same⟩ := here
  · exact placed_type laws cover beside roots led same placed
  · rcases selectionPlaced_one.1 placed with typed | ⟨is, _⟩
    · obtain ⟨_, _, led⟩ := WaysKept.addressTy_led cover roots typed
      exact (no_word laws base apart led).elim
    · subst is
      obtain rfl : v = tc.word := Option.some.inj (same.2.symm.trans placedW)
      exact same

end SelectedTypes
end DescribeProof
end Kernel
