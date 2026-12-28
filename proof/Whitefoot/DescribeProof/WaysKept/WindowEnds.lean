import Whitefoot.DescribeProof.WaysKept.WindowLayout
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RowSteps

/-!
# A slot that still holds a value [WIN-1, REF-2]

A window's shape says which slots hold a value: those of the offsets below its
length. So where a reference still selects a value in a window that fits its
type, the offset it was formed at is below the window's length, whatever wrote
that length. This compares only the two values of the window, and needs no list
of what a call consumed.

The capacity is the number of the slots, which is part of the head of the slots
part, a strict ancestor of every slot. The start of a ring is not told by the
shape. That it is the same at both ends is a premise here.
-/

namespace Kernel.WaysKept

variable {T : Type} {tc : TypeCells T}

private theorem word_value {a : Owned} {i n : Nat} (h : a.wordAt i = some n) :
    ∃ z, a.at? [i] = some (.int 64 false z) ∧ 0 ≤ z ∧ z.toNat = n := by
  unfold Owned.wordAt at h
  split at h
  · rename_i z at_
    split at h
    · rename_i inside
      exact ⟨z, at_, inside.1, Option.some.inj h⟩
    · cases h
  · cases h

/-- The slots of a value of a window's shape: their number is the capacity, no
filled offset lies past it, and a slot that holds a value is a filled one. -/
theorem shaped_slots {u : T} {a : Owned} (shape : windowShaped tc u a = true) {h c l : Nat}
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) :
    ∃ sh st xs, a.at? [Layout.slots] = some (.agg sh st xs) ∧ xs.length = c ∧ filledEnd tc u l c ≤ c ∧
      ∀ j w, xs.get? j = some (some w) →
        j ∈ (offsets 0 (filledEnd tc u l c)).map ((tc.subscript u).slot h c) := by
  unfold windowShaped at shape
  obtain ⟨hp, tag, b1, s1, n, b2, s2, m, b3, s3, d, sh, st, xs, rest, rfl⟩ := window_form shape
  rw [window_iff] at shape
  obtain ⟨⟨count, bound, _⟩, filled⟩ := shape
  obtain ⟨_, atHead, _, rfl⟩ := word_value head
  obtain ⟨_, atCap, _, rfl⟩ := word_value cap
  obtain ⟨_, atLen, _, rfl⟩ := word_value len
  simp only [Layout.head, Layout.cap, Layout.len, Owned.at?, Parts.get?, Option.some.injEq,
    Owned.int.injEq] at atHead atCap atLen
  obtain ⟨_, _, rfl⟩ := atHead
  obtain ⟨_, _, rfl⟩ := atCap
  obtain ⟨_, _, rfl⟩ := atLen
  refine ⟨sh, st, xs, by simp [Layout.slots, Owned.at?, Parts.get?], count, bound, fun j w found => ?_⟩
  have inside := rel_parts_get?_lt _ _ _ found
  rw [count] at inside
  have hit := filled j inside
  simp only [Bool.false_or, found] at hit
  exact List.contains_iff_mem.mp hit

/-- The offset of a slot that holds a value is below the length, whatever the
length was before. -/
theorem held_offset (laws : LawfulCells tc) {u : T} (window : tc.window u = true)
    (element : (tc.elem u).isSome = true) {b : Owned} (shape : windowShaped tc u b = true) {h c l j : Nat}
    (head : b.wordAt Layout.head = some h) (cap : b.wordAt Layout.cap = some c)
    (len : b.wordAt Layout.len = some l) (inside : j < c)
    (held : (b.at? [Layout.slots, (tc.subscript u).slot h c j]).isSome = true) : j < l := by
  obtain ⟨sh, st, xs, slots, _, bound, filled⟩ := shaped_slots shape head cap len
  obtain ⟨w, value⟩ := Option.isSome_iff_exists.mp held
  rw [show [Layout.slots, (tc.subscript u).slot h c j] = [Layout.slots] ++ [(tc.subscript u).slot h c j] from rfl,
    ov_at?_append, slots, Option.bind_some] at value
  have found : ∃ x, xs.get? ((tc.subscript u).slot h c j) = some (some x) := by
    simp only [Owned.at?] at value
    split at value
    · rename_i x at_
      exact ⟨x, at_⟩
    · cases value
  obtain ⟨x, at_⟩ := found
  obtain ⟨i, mem, same⟩ := List.mem_map.mp (filled _ x at_)
  have lt := (mem_offsets.mp mem).2
  have eq := laws.slot_inj u element h c i j (Nat.lt_of_lt_of_le lt bound) inside same
  rw [eq] at lt
  simpa only [filledEnd, (laws.window_slots u window).2, Bool.false_eq_true, ↓reduceIte] using lt

/-- Where the slots part keeps its head, the capacity word is the same. -/
theorem capacity_kept {u : T} {a b : Owned} (left : windowShaped tc u a = true) (right : windowShaped tc u b = true)
    {h c l h' c' l' : Nat} (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) (head' : b.wordAt Layout.head = some h')
    (cap' : b.wordAt Layout.cap = some c') (len' : b.wordAt Layout.len = some l')
    (count : (b.at? [Layout.slots]).map Owned.partCount = (a.at? [Layout.slots]).map Owned.partCount) :
    a.at? [Layout.cap] = b.at? [Layout.cap] := by
  obtain ⟨_, _, xs, slots, size, _⟩ := shaped_slots left head cap len
  obtain ⟨_, _, ys, slots', size', _⟩ := shaped_slots right head' cap' len'
  rw [slots, slots'] at count
  have eq : ys.length = xs.length := Option.some.inj count
  obtain ⟨z, at_, low, num⟩ := word_value cap
  obtain ⟨z', at', low', num'⟩ := word_value cap'
  have same : z = z' := by omega
  rw [at_, at', same]

/-- **A selection that still holds a value keeps its slot.** The window has its
type's shape at both ends, and what holds a value is the slot the offset chose
at the first. -/
theorem window_kept {σ : StateSetting} {placeTy : σ.Ty → Option T} (laws : StateLaws σ) (cells : LawfulCells tc)
    (layout : WindowSteps σ tc placeTy) {t : σ.Ty} {u : T} (known : placeTy t = some u)
    (window : tc.window u = true) (element : (tc.elem u).isSome = true) {a b : Owned} {z : Int} {k : Nat}
    (selected : σ.slot t a z = some k) (left : windowShaped tc u a = true) (right : windowShaped tc u b = true)
    {h c l h' c' l' : Nat} (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) (head' : b.wordAt Layout.head = some h')
    (cap' : b.wordAt Layout.cap = some c') (len' : b.wordAt Layout.len = some l')
    (tag : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (slots : (b.at? [Layout.slots]).map Owned.partCount = (a.at? [Layout.slots]).map Owned.partCount)
    (start : a.at? [Layout.head] = b.at? [Layout.head])
    (held : (b.at? (σ.toRelSetting.slotPath t k)).isSome = true) : σ.slot t b z = some k := by
  have capacity := capacity_kept left right head cap len head' cap' len' slots
  obtain ⟨path, _, physical, inside⟩ := layout.physical t u a z k known selected
  obtain ⟨_, _, _, _, _, bound, _⟩ := shaped_slots left head cap len
  have below : z.toNat < c := by
    have lt := inside window l len
    simp only [filledEnd, (cells.window_slots u window).2, Bool.false_eq_true, ↓reduceIte] at bound
    omega
  have sameHead : b.wordAt Layout.head = some h := (Owned.wordAt_eq start).symm.trans head
  have sameCap : b.wordAt Layout.cap = some c := (Owned.wordAt_eq capacity).symm.trans cap
  have after : z.toNat < l' := by
    refine held_offset cells window element right sameHead sameCap len' below ?_
    rw [physical h c head cap, ← path]
    exact held
  refine window_slot_same laws layout known window selected len len' tag count (fun d mem => ?_) after
  rcases layout.support t a z d mem with rfl | rfl
  · exact capacity
  · exact start

end Kernel.WaysKept
