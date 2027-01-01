module

public import Whitefoot.Sparse
public import Whitefoot.StateProof.Header.Differs

/-! # Wildcard writes below map entries [STATE-3, STATE-5]

A write below an entry retains the entry's variant. A key absent from
both maps has no payload to change. Visit the union of their stored keys,
including holes, and read both inputs at the original index even when
both lists contain it. A whole table replacement can take the new table
directly and need not have this property.
-/

@[expose] public section

namespace Kernel.Sparse

def gather (d : EntryDefault) (read : Nat → Option Owned) : List Nat → Option Sparse
  | [] => some (.nil d)
  | i :: rest => (pack d i (read i)).bind fun ps =>
      (gather d read rest).map fun tail => tail.put i ps

/-- Combine the two logical entries at each key. Packing can reject an
ill-shaped result. The outer option distinguishes this from a hole. -/
def overlay (a b : Sparse) (combine : Option Owned → Option Owned → Option Owned) : Option Sparse :=
  gather a.numbers (fun i => combine (a.get i) (b.get i)) (a.keys ++ b.keys)

private theorem gather_spec (d : EntryDefault) (read : Nat → Option Owned) :
    ∀ keys s, gather d read keys = some s →
      s.numbers = d ∧ ∀ j, s.get j = if j ∈ keys then read j else some (absent d j)
  | [], _, h => by
    simp only [gather, Option.some.injEq] at h
    subst_vars
    exact ⟨rfl, fun j => by simp [get, find?, unpack, numbers]⟩
  | i :: rest, _, h => by
    rw [gather] at h
    obtain ⟨ps, packed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, done, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨num, reads⟩ := gather_spec d read rest tail done
    refine ⟨(numbers_put tail i ps).trans num, fun j => ?_⟩
    simp only [get, numbers_put, find_put, List.mem_cons]
    by_cases eq : j = i
    · subst j
      simp only [num, ↓reduceIte, true_or]
      exact unpack_pack packed
    · simp only [eq, ↓reduceIte, false_or]
      exact reads j

/-- The result is correct even at keys outside the finite traversal.
The condition compares the two actual defaults at the same index. -/
theorem overlay_get {a b s : Sparse} {combine : Option Owned → Option Owned → Option Owned}
    (defaults : ∀ i, combine (some (absent a.numbers i)) (some (absent b.numbers i)) =
      some (absent a.numbers i))
    (made : overlay a b combine = some s) (j : Nat) :
    s.get j = combine (a.get j) (b.get j) := by
  have reads := (gather_spec a.numbers (fun i => combine (a.get i) (b.get i)) (a.keys ++ b.keys) s made).2
  rw [reads]
  split
  · rfl
  · next outside =>
    have left : a.find? j = none := Classical.byContradiction fun h =>
      outside (List.mem_append_left _ (mem_keys.mpr h))
    have right : b.find? j = none := Classical.byContradiction fun h =>
      outside (List.mem_append_right _ (mem_keys.mpr h))
    rw [get_unstored left, get_unstored right, defaults]

private theorem gather_complete (d : EntryDefault) (read : Nat → Option Owned)
    (fits : ∀ i, ∃ ps, pack d i (read i) = some ps) :
    ∀ keys, ∃ s, gather d read keys = some s
  | [] => ⟨_, rfl⟩
  | i :: rest => by
    obtain ⟨ps, packed⟩ := fits i
    obtain ⟨tail, done⟩ := gather_complete d read fits rest
    exact ⟨tail.put i ps, by simp [gather, packed, done]⟩

/-- If the pointwise update describes a representable map, the finite
construction succeeds and gives exactly that map. -/
theorem overlay_eq {a b s : Sparse} {combine : Option Owned → Option Owned → Option Owned}
    (defaults : ∀ i, combine (some (absent a.numbers i)) (some (absent b.numbers i)) =
      some (absent a.numbers i))
    (layout : s.numbers = a.numbers)
    (reads : ∀ i, s.get i = combine (a.get i) (b.get i)) :
    overlay a b combine = some s := by
  obtain ⟨t, made⟩ := gather_complete a.numbers (fun i => combine (a.get i) (b.get i))
    (fun i => ⟨s.find? i, by rw [← reads, ← layout]; exact pack_unpack _ _ _⟩) (a.keys ++ b.keys)
  have eq : t = s := get_ext fun i => (overlay_get (a := a) (b := b) (combine := combine) defaults made i).trans
    (reads i).symm
  rw [← eq]
  exact made

/-- A payload suffix starts with the field of Some. Neither a hole nor
the value None has that field. -/
def payloadFrom (rest : Path) : Option Owned → Option Owned → Option Owned
  | some a, some b =>
    if a.tag? == some 1 && b.tag? == some 1 then some (takeFrom b a (0 :: rest)) else some a
  | old, _ => old

theorem payload_default (rest : Path) (i : Nat) :
    payloadFrom rest (some (absent (.map false) i)) (some (absent (.map false) i)) =
      some (absent (.map false) i) := rfl

theorem overlay_payload {a b s : Sparse} (rest : Path)
    (old : a.numbers = .map false) (new : b.numbers = .map false)
    (made : overlay a b (payloadFrom rest) = some s) (i : Nat) :
    s.get i = payloadFrom rest (a.get i) (b.get i) :=
  overlay_get (fun j => by rw [old, new]; exact payload_default rest j) made i

open StateProof

theorem payload_tag (rest : Path) (a b : Option Owned) :
    (payloadFrom rest a b).bind Owned.tag? = a.bind Owned.tag? := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      rw [payloadFrom]
      split
      · show (takeFrom y x (0 :: rest)).tag? = x.tag?
        unfold takeFrom
        split
        · show ((x.setAt (0 :: rest) (y.at? (0 :: rest))).getD x).tag? = x.tag?
          cases set : x.setAt (0 :: rest) (y.at? (0 :: rest)) with
          | none => rfl
          | some z => exact (setAt_shape set).1.symm
        · rfl
      · rfl

/-- At each logical slot the comparison descends through Some to the
listed payload suffix. An absent entry and a hole each stay as they are. -/
theorem overlay_payload_differs {a b s : Sparse} {N R : PlaceSet} (rest : Path)
    (old : a.numbers = .map false) (new : b.numbers = .map false)
    (made : overlay a b (payloadFrom rest) = some s) (i : Nat)
    (listed : ∀ x, a.get i = some x → x.tag? = some 1 → N (tagsTo (some x) (0 :: rest))) :
    SlotDiffers N R (a.get i) (s.get i) := by
  rw [overlay_payload rest old new made]
  cases h : a.get i with
  | none =>
    cases b.get i <;> exact .inr (.inl ⟨rfl, rfl⟩)
  | some x =>
    cases b.get i with
    | none => exact .inr (.inr ⟨x, x, rfl, rfl, .same x⟩)
    | some y =>
      rw [payloadFrom]
      split
      · next tags =>
        exact .inr (.inr ⟨x, _, rfl, rfl, HeaderPlaces.take_differs (.same x)
          (listed x h (eq_of_beq (Bool.and_eq_true_iff.mp tags).1))⟩)
      · exact .inr (.inr ⟨x, x, rfl, rfl, .same x⟩)

/-- A wildcard payload update only changes the listed suffixes. The
default and the tags above those suffixes remain fixed. -/
theorem payload_differs {a b s : Sparse} {N R : PlaceSet} (rest : Path)
    (old : a.numbers = .map false) (new : b.numbers = .map false)
    (made : overlay a b (payloadFrom rest) = some s)
    (listed : ∀ i x, a.get i = some x → x.tag? = some 1 → N ((none, i) :: tagsTo (some x) (0 :: rest))) :
    DiffersAt N R (.keyed a) (.keyed s) := by
  have layout := (gather_spec a.numbers (fun i => payloadFrom rest (a.get i) (b.get i))
    (a.keys ++ b.keys) s made).1
  exact .of_slots layout.symm fun i => overlay_payload_differs rest old new made i (listed i)

end Kernel.Sparse
