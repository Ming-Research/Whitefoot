module

public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.DescribeProof.WaysKept.Bridge
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.WordPlaces

/-!
# The places a call may pass a reference to (#2136)

Chapter 7 admits for a reference parameter a place of the parameter's type, slots of
a storage of its element type, or, where the row does not write through the parameter,
a descriptor word [TYPE-2] (`argPlaced`). Each such place is one that steps lead to
from the type of its root, or a word of such a place (`argument_led`,
`arguments_led`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace WaysKept

variable {σ : StateSetting} {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty} {st : Store}
  {rt : Root → Option Ty} {T : Root → Option σ.Ty} {b : Body Ty} {x : String} {t : Ty}

omit [DecidableEq Ty] in
/-- The values of a descriptor word's type are the unsigned 64-bit integers. -/
theorem word_values (law : LawfulCells tc) (v : Owned) : fitsTy tc tc.word v = v.isInt 64 false := by
  have prim := law.word_primitive
  have plain : tc.handle tc.word = false := law.primitive_not_handle _ prim
  cases v with
  | int | float | unit =>
    rw [← law.word_scalar]
    simp [fitsTy, fitsF, prim]
  | agg => simp [fitsTy, fitsF, prim, Owned.isInt]
  | keyed => simp [fitsTy, fitsF, Owned.isInt]
  | handle => simp [fitsTy, fitsF, plain, Owned.isInt]

omit [DecidableEq Ty] in
/-- The setting's type of a descriptor word is a word's type. -/
theorem word_type (within : StepsWithin σ tc placeTy) (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u)
    (word : ∃ u, placeTy u = some tc.word) (law : LawfulCells tc)
    (typed : ∀ ty s, ownType ty = some s → ∀ v, σ.typed v ty = fitsTy tc s v) {ty : σ.Ty}
    (known : ownType ty = some tc.word) : WordType σ ty := by
  refine ⟨fun tag p el step => ?_, fun v => (typed ty _ known v).trans (word_values law v)⟩
  obtain ⟨u, is⟩ := word
  obtain rfl := one ty u _ known is
  obtain ⟨_, _, open_, _⟩ := within ty _ tag p el is step
  simp [law.word_primitive] at open_

/-- The place of a single reference that a call may pass. -/
theorem argument_led (cover : StepsCover σ tc placeTy) (words : ∀ ty, ownType ty = some tc.word → WordType σ ty)
    (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u) (roots : RootsMatch placeTy rt T) {q : Place} {ty : σ.Ty}
    (known : ownType ty = some t) (there : (ownedAt st q).isSome = true)
    (placed : argPlaced tc st rt b x t (.one q) = true) :
    PlaceLed σ T st q ty ∨ (b.writesParam x = false ∧ PlaceWord σ T st q ∧ WordType σ ty) := by
  have typed : RowEdit.addressTy tc st rt q = some t → PlaceLed σ T st q ty := fun at_ => by
    obtain ⟨el, is, led⟩ := addressTy_led cover roots at_
    rw [one ty el t known is]
    exact led
  rcases Bool.or_eq_true_iff.1 placed with part | word
  · exact .inl (typed (eq_of_beq part))
  · obtain ⟨unwritten, word⟩ := Bool.and_eq_true_iff.1 word
    rcases selectionPlaced_one.1 word with part | ⟨is, word⟩
    · exact .inl (typed part)
    · exact .inr ⟨by simpa using unwritten, wordPos_word cover roots there word, words ty (by rw [known, is])⟩

/-- A run cannot be a descriptor word, even for a read-only parameter. -/
theorem run_typed {base : RunBase} {es : List Place}
    (placed : argPlaced tc st rt b x t (.elems base es) = true) :
    RowEdit.selectionTyped tc st rt t (.elems base es) = true := by
  rcases Bool.or_eq_true_iff.1 placed with part | word
  · exact part
  · rw [← selectionPlaced_elems]
    exact (Bool.and_eq_true_iff.1 word).2

/-- Steps lead to each element of a run chapter 7 types, and the element's type is one
of a value in a place. -/
theorem elements_led (cover : StepsCover σ tc placeTy)
    (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u) (roots : RootsMatch placeTy rt T) {base : RunBase}
    {es : List Place} {el : σ.Ty} {v : Ty} (is : ownType el = some v) (names : tc.elem t = some v)
    (typed : RowEdit.selectionTyped tc st rt t (.elems base es) = true) :
    ∀ p ∈ es, PlaceLed σ T st p el ∧ placeTy el = some v := by
  intro p mem
  obtain ⟨storage, slots⟩ := Bool.and_eq_true_iff.1 typed
  obtain ⟨k, rfl⟩ := (ov_range_ok slots).1 p mem
  obtain ⟨s, at_, same⟩ := (Option.any_eq_true _ _).1 storage
  obtain ⟨s', address, open_⟩ := Option.bind_eq_some_iff.1 at_
  obtain ⟨leaf, v', elem, rfl⟩ : (tc.primitive s' || tc.handle s') = false ∧ ∃ v', tc.elem s' = some v' ∧ s' = s := by
    split at open_
    · cases open_
    · next leaf =>
      obtain ⟨v', elem, eq⟩ := Option.map_eq_some_iff.1 open_
      exact ⟨Bool.eq_false_iff.2 leaf, v', elem, eq⟩
  obtain rfl : v' = v := by
    have agree := eq_of_beq (Bool.and_eq_true_iff.1 same).1
    rw [elem] at agree
    unfold TypeCells.rangeElem? at agree
    split at agree
    · cases agree
    · exact Option.some.inj (agree.trans names)
  obtain ⟨u, isBase, root, typedRoot, leads⟩ := addressTy_led cover roots address
  obtain ⟨el', is', step⟩ := cover.slots u s' v' (tagsAt st ⟨base.toPlace.root, []⟩ (base.toPlace.path ++ [])) k isBase leaf elem
  obtain rfl := one el el' v' is is'
  exact ⟨⟨root, typedRoot, ReferencesSelect.leads_append leads (.cons [Layout.slots, k] [] _ _ step (.nil _ _))⟩, is'⟩

/-- The places of a reference to a run of elements that a call may pass. -/
theorem arguments_led (cover : StepsCover σ tc placeTy)
    (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u) (roots : RootsMatch placeTy rt T) {base : RunBase}
    {es : List Place} {el : σ.Ty} (known : ∃ v, ownType el = some v ∧ tc.elem t = some v)
    (placed : argPlaced tc st rt b x t (.elems base es) = true) : ∀ p ∈ es, PlaceLed σ T st p el := by
  obtain ⟨v, is, names⟩ := known
  exact fun p mem => (elements_led cover one roots is names (run_typed placed) p mem).1

omit [DecidableEq Ty] in
/-- The elements of a run a call may pass lie in slots below the run's base, where the
layout of the type `ty` keeps its slots below the value or, for a run, in the value. -/
theorem elements_slots {ty : σ.Ty} (layout : σ.slotsPath ty = [] ∨ σ.slotsPath ty = [Layout.slots]) {r : Root}
    {base : RunBase} {es ks : List Place} (slots : rangeHeldOk (r, .range base es ks) = true) : ∀ e ∈ es,
      base.toPlace.covers e = true ∧ (slotUnder σ ty (e.path.drop base.toPlace.path.length)).isSome = true := by
  intro e mem
  obtain ⟨k, rfl⟩ := (ov_range_ok slots).1 e mem
  refine ⟨ov_covers_below _ _, ?_⟩
  have below : (base.toPlace.below [Layout.slots, k]).path.drop base.toPlace.path.length = [Layout.slots, k] :=
    List.drop_left
  rw [below]
  unfold slotUnder
  rcases layout with none_ | one
  · rw [none_]
    rfl
  · rw [one]
    simp

end WaysKept
end DescribeProof
end Kernel
