module

public import Whitefoot.CallProof.KeptPaths
public import Whitefoot.DescribeProof.WaysKept.ContainerTypes
public import Whitefoot.StateProof.TypedPath

/-! # Occupied slots along a replacement's entry path -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

open StateProof.TypedPath RegionReads

variable {T : Type} {tc : TypeCells T} {s : Store} {v : Valuation}

private theorem stored_word {q : Place} {a : Owned} {i n : Nat}
    (get : s.get? q = some (.owned a)) (word : a.wordAt i = some n) :
    wordAt s q i = some n := by
  obtain ⟨z, at_, _, rfl⟩ := Kernel.WaysKept.word_read word
  simp [wordAt, ov_get_below get, at_]

/-- The subscript law is injective only inside capacity. Beyond capacity
a slot may wrap back onto a live element. -/
def SlotsVacant (tc : TypeCells T) (s : Store) (q : Place) (step : StepR T) : Prop :=
  ∀ t, step.baseTy? = some t → tc.segmented t = false →
    ∀ n h c, descriptor s q = some (n, h, c) → ∀ j, n ≤ j →
      s.get? (q.below (Layout.slotPath ((tc.subscript t).slot h c j))) = none ∨
        (c ≤ j ∧ ∃ i, i < n ∧ (tc.subscript t).slot h c i = (tc.subscript t).slot h c j)

variable [DecidableEq T] {x : Sel} {u : T} {pre post : List (StepR T)} {step : StepR T} {q : Place}

private theorem prefix_origin (typed : FromTyped tc u x (pre ++ step :: post))
    (nd : .deref ∉ pre) (stood : StandsFrom tc v s x pre (.one q)) :
    ∃ p ∈ x.places, p.covers q = true := by
  cases x with
  | one p => exact ⟨p, List.mem_cons_self, StateProof.MidRow.stands_under nd stood q List.mem_cons_self⟩
  | elems base es =>
    change RunTyped tc u (pre ++ step :: post) at typed
    cases pre with
    | nil => cases (show some (Sel.elems base es) = some (.one q) from stood.2)
    | cons a pre =>
      rw [List.cons_append] at typed
      have nonempty : pre ++ step :: post ≠ [] := by simp
      generalize pre ++ step :: post = xs at typed nonempty
      cases typed with
      | range | measure => exact (nonempty rfl).elim
      | @index b k rest path =>
        obtain ⟨y, first, tail⟩ := stands_step stood
        obtain ⟨p, found, rfl⟩ := Option.map_eq_some_iff.mp (show es[v k]?.map Sel.one = some y from first)
        exact ⟨p, List.mem_of_getElem? found, StateProof.MidRow.stands_under
          (fun mem => nd (List.mem_cons_of_mem _ mem)) tail q List.mem_cons_self⟩

/-- Use the entry copy's own element even when the original reference
was a run. No access in the returning activation is assumed to stand. -/
theorem vacant_at_cut {rt : Root → Option T} (laws : LawfulCells tc)
    (fit : ∀ p ∈ x.places, ∀ c b a, p.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some a → ∃ m, fitsF tc m b a [] = true)
    {ts : List (StepR T)} (typed : FromTyped tc u x ts)
    (comes : ∀ p ∈ x.places, Comes tc rt s s p u) (eq : ts = pre ++ step :: post)
    (nd : .deref ∉ pre) (tags : VariantsHeld tc v s x pre) (stood : StandsFrom tc v s x pre (.one q)) :
    SlotsVacant tc s q step := by
  subst ts
  obtain ⟨p, mem, above⟩ := prefix_origin typed nd stood
  have path := comes_from (val := v) .none fit typed comes pre.length (c := q)
    (by simpa using tags) (by simpa using stood)
  rw [List.drop_left] at path
  rcases path with nil | ⟨_, bad, _⟩ | ⟨b, here, rest⟩
  · cases nil
  · exact absurd bad List.not_mem_nil
  intro t base single n h c desc j low
  have info : b = t ∧ (tc.primitive b || tc.handle b) = false ∧
      (tc.elem b).isSome = true ∧ tc.keyed b = false := by
    cases rest with
    | field | payload | measure => cases base
    | index plain elem unkeyed =>
      exact ⟨Option.some.inj base, plain, by rw [elem]; rfl, unkeyed⟩
    | many plain elem unkeyed kind =>
      exact ⟨Option.some.inj (kind.symm.trans base), plain, by rw [elem]; rfl, unkeyed⟩
  obtain ⟨same, plain, elem, unkeyed⟩ := info
  subst t
  obtain ⟨a, get⟩ := CallProof.desc_owned desc
  have stored : ownedAt s q = some a := by simp [ownedAt, get]
  rcases here with addr | ⟨empty, _⟩ | leaf
  · obtain ⟨_, full⟩ := fit p mem q _ a above addr stored
    obtain ⟨shape, head, cap, len, hh, hc, hn⟩ := Kernel.WaysKept.window_shape laws full plain elem unkeyed
    unfold descriptor at desc
    rw [stored_word get hn, stored_word get hh, stored_word get hc] at desc
    have eq : (len, head, cap) = (n, h, c) := Option.some.inj desc
    obtain ⟨en, rest⟩ := Prod.mk.inj eq
    obtain ⟨eh, ec⟩ := Prod.mk.inj rest
    subst n h c
    rw [ov_get_path get]
    cases found : a.at? (Layout.slotPath ((tc.subscript b).slot head cap j)) with
    | none => exact .inl rfl
    | some w =>
      have held : (a.at? [Layout.slots, (tc.subscript b).slot head cap j]).isSome = true := by
        simp only [Layout.slotPath] at found
        rw [found]
        rfl
      obtain ⟨i, live, high, sameSlot⟩ := Kernel.WaysKept.held_slot_origin shape hh hc hn held
      simp only [filledEnd, single, Bool.false_eq_true, ↓reduceIte] at live
      refine .inr ⟨?_, i, live, sameSlot⟩
      apply Nat.le_of_not_gt
      intro inside
      have eq := laws.slot_inj b elem head cap i j high inside sameSlot
      omega
  · rw [stored] at empty
    cases empty
  · rw [plain] at leaf
    cases leaf

def EntryVacancies (tc : TypeCells T) (v : Valuation) (s : Store) (x : Sel) (ts : List (StepR T)) : Prop :=
  ∀ pre step post q, ts = pre ++ step :: post → .deref ∉ pre → VariantsHeld tc v s x pre →
    StandsFrom tc v s x pre (.one q) → SlotsVacant tc s q step

end Kernel.DescribeProof.Returns
