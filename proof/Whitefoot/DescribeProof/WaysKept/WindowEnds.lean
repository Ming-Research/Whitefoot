module

public import Whitefoot.DescribeProof.WaysKept.WindowLayout
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.RowSteps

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

@[expose] public section


namespace Kernel.WaysKept

variable {T : Type} {tc : TypeCells T}

/-- A word is an integer the value holds. -/
theorem word_read {a : Owned} {i n : Nat} (h : a.wordAt i = some n) :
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
filled offset lies past it, and a slot holds a value just where it is a filled one. -/
theorem shaped_slots {u : T} {a : Owned} (shape : windowShaped tc u a = true) {h c l : Nat}
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) :
    ∃ sh st xs, a.at? [Layout.slots] = some (.agg sh st xs) ∧ xs.length = c ∧ filledEnd tc u l c ≤ c ∧
      (∀ j w, xs.get? j = some (some w) →
        j ∈ (offsets 0 (filledEnd tc u l c)).map ((tc.subscript u).slot h c)) ∧
      ∀ j, j < c → j ∈ (offsets 0 (filledEnd tc u l c)).map ((tc.subscript u).slot h c) →
        ∃ w, xs.get? j = some (some w) := by
  unfold windowShaped at shape
  obtain ⟨hp, tag, b1, s1, n, b2, s2, m, b3, s3, d, sh, st, xs, rest, rfl⟩ := window_form shape
  rw [window_iff] at shape
  obtain ⟨⟨count, bound, _⟩, filled⟩ := shape
  obtain ⟨_, atHead, _, rfl⟩ := word_read head
  obtain ⟨_, atCap, _, rfl⟩ := word_read cap
  obtain ⟨_, atLen, _, rfl⟩ := word_read len
  simp only [Layout.head, Layout.cap, Layout.len, Owned.at?, Parts.get?, Option.some.injEq,
    Owned.int.injEq] at atHead atCap atLen
  obtain ⟨_, _, rfl⟩ := atHead
  obtain ⟨_, _, rfl⟩ := atCap
  obtain ⟨_, _, rfl⟩ := atLen
  refine ⟨sh, st, xs, by simp [Layout.slots, Owned.at?, Parts.get?], count, bound, fun j w found => ?_,
    fun j inside mem => ?_⟩
  · have inside := rel_parts_get?_lt _ _ _ found
    rw [count] at inside
    have hit := filled j inside
    simp only [Bool.false_or, found] at hit
    exact List.contains_iff_mem.mp hit
  · have hit := filled j inside
    have listed := List.contains_iff_mem.mpr mem
    cases found : xs.get? j with
    | none =>
      simp only [found] at hit
      cases hit
    | some o =>
      cases o with
      | some w => exact ⟨w, rfl⟩
      | none =>
        simp only [found, Bool.false_or] at hit
        rw [listed] at hit
        cases hit

/-- Recover a filled offset even if the supplied offset was outside capacity. -/
theorem held_slot_origin {u : T} {b : Owned} (shape : windowShaped tc u b = true) {h c l j : Nat}
    (head : b.wordAt Layout.head = some h) (cap : b.wordAt Layout.cap = some c)
    (len : b.wordAt Layout.len = some l)
    (held : (b.at? [Layout.slots, (tc.subscript u).slot h c j]).isSome = true) :
    ∃ i, i < filledEnd tc u l c ∧ i < c ∧ (tc.subscript u).slot h c i = (tc.subscript u).slot h c j := by
  obtain ⟨sh, st, xs, slots, _, bound, filled, _⟩ := shaped_slots shape head cap len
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
  exact ⟨i, lt, Nat.lt_of_lt_of_le lt bound, same⟩

/-- The offset of a slot that holds a value is below the length, whatever the
length was before. -/
theorem held_offset_plain (laws : LawfulCells tc) {u : T} (single : tc.segmented u = false)
    (element : (tc.elem u).isSome = true) {b : Owned} (shape : windowShaped tc u b = true) {h c l j : Nat}
    (head : b.wordAt Layout.head = some h) (cap : b.wordAt Layout.cap = some c)
    (len : b.wordAt Layout.len = some l) (inside : j < c)
    (held : (b.at? [Layout.slots, (tc.subscript u).slot h c j]).isSome = true) : j < l := by
  obtain ⟨i, lt, high, same⟩ := held_slot_origin shape head cap len held
  have eq := laws.slot_inj u element h c i j high inside same
  rw [eq] at lt
  simpa only [filledEnd, single, Bool.false_eq_true, ↓reduceIte] using lt

theorem held_offset (laws : LawfulCells tc) {u : T} (window : tc.window u = true)
    (element : (tc.elem u).isSome = true) {b : Owned} (shape : windowShaped tc u b = true) {h c l j : Nat}
    (head : b.wordAt Layout.head = some h) (cap : b.wordAt Layout.cap = some c)
    (len : b.wordAt Layout.len = some l) (inside : j < c)
    (held : (b.at? [Layout.slots, (tc.subscript u).slot h c j]).isSome = true) : j < l :=
  held_offset_plain laws (laws.window_slots u window).2 element shape head cap len inside held

/-- A window holds a value at each offset below its length. -/
theorem filled_slot (laws : LawfulCells tc) {u : T} (window : tc.window u = true)
    (element : (tc.elem u).isSome = true) {a : Owned} (shape : windowShaped tc u a = true) {h c l j : Nat}
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) (below : j < l) :
    (a.at? [Layout.slots, (tc.subscript u).slot h c j]).isSome = true := by
  obtain ⟨sh, st, xs, slots, _, bound, _, filled⟩ := shaped_slots shape head cap len
  have whole : filledEnd tc u l c = l := by
    simp only [filledEnd, (laws.window_slots u window).2, Bool.false_eq_true, ↓reduceIte]
  rw [whole] at bound filled
  obtain ⟨w, at_⟩ := filled _ (laws.slot_lt u element h c j (Nat.lt_of_lt_of_le below bound))
    (List.mem_map.mpr ⟨j, mem_offsets.mpr ⟨Nat.zero_le _, below⟩, rfl⟩)
  rw [show [Layout.slots, (tc.subscript u).slot h c j] = [Layout.slots] ++ [(tc.subscript u).slot h c j] from rfl,
    ov_at?_append, slots, Option.bind_some]
  simp [Owned.at?, at_]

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
  obtain ⟨z, at_, low, num⟩ := word_read cap
  obtain ⟨z', at', low', num'⟩ := word_read cap'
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

/-- A stored window has its type's shape and its words at both ends, and starts at
the same slot. Its length may differ. -/
def WindowStands {σ : StateSetting} (tc : TypeCells T) (placeTy : σ.Ty → Option T)
    (t : σ.Ty) (a b : Owned) : Prop :=
  ∃ u h c l h' c' l', placeTy t = some u ∧ tc.window u = true ∧ (tc.elem u).isSome = true ∧
    windowShaped tc u a = true ∧ windowShaped tc u b = true ∧
    (a.wordAt Layout.head = some h ∧ a.wordAt Layout.cap = some c ∧ a.wordAt Layout.len = some l) ∧
    (b.wordAt Layout.head = some h' ∧ b.wordAt Layout.cap = some c' ∧ b.wordAt Layout.len = some l') ∧
    a.at? [Layout.head] = b.at? [Layout.head]

/-- Along a path whose heads are kept, and which ends at a value if it did before, each slot
is the one the first value selected: the words of its lookup are the same, or it
is a slot of a window that stands. -/
theorem slots_standing {σ : StateSetting} {placeTy : σ.Ty → Option T} (laws : StateLaws σ) (cells : LawfulCells tc)
    (layout : WindowSteps σ tc placeTy) {ty : σ.Ty} {a b : Owned} {r : Path} (heads : HeadsAbove a b r)
    (full : (a.at? r).isSome = true → (b.at? r).isSome = true)
    (words : ∀ (u : Path) (el : σ.Ty) (c d : Owned) (z : Int) (k : Nat),
      TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d →
      (σ.element el).isSome = true → σ.slot el c z = some k → (u ++ σ.toRelSetting.slotPath el k) <+: r →
      (∀ path ∈ layoutPaths σ el c (.slot z), c.at? path = d.at? path) ∨
        WindowStands (σ := σ) tc placeTy el c d) :
    SlotsAbove σ ty a b r := by
  intro u el c d z k leads left right element selected pre
  have strict : u ≠ r := by
    have le := pre.length_le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    intro eq
    rw [eq] at le
    omega
  obtain ⟨d', at_, tag, count⟩ := headIn_some (heads u ((List.prefix_append _ _).trans pre) strict) left
  have eq := Option.some.inj (at_.symm.trans right)
  subst d'
  rcases words u el c d z k leads left right element selected pre with same | stands
  · exact (laws.layout_stable el c d (.slot z) tag.symm count.symm same).2.symm.trans selected
  obtain ⟨t, h, n, l, h', n', l', known, window, elem, before, after, ⟨head, cap, len⟩, ⟨head', cap', len'⟩,
    start⟩ := stands
  have path := (layout.physical el t c z k known selected).1
  have base : u ++ [Layout.slots] <+: r := by
    refine List.IsPrefix.trans ⟨[k], ?_⟩ pre
    rw [path, List.append_assoc]
    rfl
  have diff : u ++ [Layout.slots] ≠ r := by
    have le := pre.length_le
    rw [path] at le
    simp only [List.length_append, List.length_cons, List.length_nil] at le
    intro eq
    have size := congrArg List.length eq
    simp only [List.length_append, List.length_cons, List.length_nil] at size
    omega
  have slots : (d.at? [Layout.slots]).map Owned.partCount = (c.at? [Layout.slots]).map Owned.partCount := by
    have eq := congrArg (Option.map Prod.snd) (heads _ base diff)
    unfold headIn at eq
    rw [rel_at?_append, rel_at?_append, left, right, Option.bind_some, Option.bind_some, Option.map_map,
      Option.map_map] at eq
    exact eq
  refine window_kept laws cells layout known window elem selected before after head cap len head' cap' len'
    tag.symm count.symm slots start ?_
  have before_ : (a.at? (u ++ σ.toRelSetting.slotPath el k)).isSome = true := by
    obtain ⟨_, _, physical, inside⟩ := layout.physical el t c z k known selected
    rw [rel_at?_append, left, Option.bind_some, path, ← physical h n head cap]
    exact filled_slot cells window elem before head cap len (inside window l len)
  have after_ : (b.at? (u ++ σ.toRelSetting.slotPath el k)).isSome = true := by
    by_cases eq : u ++ σ.toRelSetting.slotPath el k = r
    · rw [eq] at before_ ⊢
      exact full before_
    · have keep := congrArg Option.isSome (heads _ pre eq)
      unfold headIn at keep
      rw [Option.isSome_map, Option.isSome_map, before_] at keep
      exact keep
  rwa [rel_at?_append, right, Option.bind_some] at after_

end Kernel.WaysKept
