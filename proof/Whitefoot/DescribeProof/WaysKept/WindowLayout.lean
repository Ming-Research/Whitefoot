module

public import Whitefoot.PlaceTypes
public import Whitefoot.ChapterSettingProof.Windows
public import Whitefoot.ObligationProblem.WindowProof
public import Whitefoot.OwnProofs.EntryOccupancy
public import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Reading an offset of a stored window in both chapters [WIN-1]

The state can bound a measure by the constant capacity. The machine
keeps the actual length. Only the implication from successful lookup
to admission by the actual length is needed at the first store.
-/

@[expose] public section


namespace Kernel

variable {T : Type}

namespace WaysKept

/-- Recover a logical bound from the occupied physical slot at the
return. This also applies when the argument only names a part of the
element. A temporary vacancy elsewhere is immaterial. -/
theorem occupied_offset {tc : TypeCells T} (laws : LawfulCells tc)
    {s : Store} {rt : Root → Option T} {p : Place} {u : T} {n h c j : Nat}
    (base : RowEdit.storageAt tc s rt p = some u) (ordinary : tc.keyed u = false)
    (single : tc.segmented u = false) (words : descriptor s p = some (n, h, c))
    (length : n ≤ c) (inside : j < c)
    (filled : slotFilled tc s rt (p.below [Layout.slots, (tc.subscript u).slot h c j]) = true) :
    j < n := by
  have self : (⟨p.root, p.path⟩ : Place) = p := by cases p; rfl
  simp only [slotFilled, Place.below, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse,
    show (Layout.slots != Layout.slots) = false from rfl, Bool.false_eq_true, ↓reduceIte, self, base,
    ordinary, Bool.false_or, words, filledEnd, single] at filled
  obtain ⟨i, mem, same⟩ := List.mem_map.mp (List.contains_iff_mem.mp filled)
  have lt := (mem_offsets.mp mem).2
  obtain ⟨_, _, e, elem⟩ := RowEdit.storage_facts base
  have eq := laws.slot_inj u (by rw [elem]; rfl) h c i j (Nat.lt_of_lt_of_le lt length) inside same
  exact eq ▸ lt

/-- The original physical slot is the one a shortening would have to
consume. Even where the symbolic length is capped, the machine length
after the call still admits the offset of a surviving reference. -/
theorem window_survives {σ : StateSetting} {tc : TypeCells T} {placeTy : σ.Ty → Option T}
    (layout : WindowSteps σ tc placeTy) {history : History} {root : Root} {i : Nat} {held : Held}
    (valid : refValid history root = true) (bound : lastBind history root = some (i, heldPlaces held, held.support))
    {p q : Place} (along : LiesAlong held q) {t : σ.Ty} {u : T} (known : placeTy t = some u)
    (window : tc.window u = true) {a : Owned} {z : Int} {k h c l l' : Nat}
    (selected : σ.slot t a z = some k) (above : (p.below (σ.toRelSetting.slotPath t k)).covers q = true)
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l)
    (lost : ∀ j, l' ≤ j → j < l →
      ConsumedSince history i root held (p.below [Layout.slots, (tc.subscript u).slot h c j])) :
    z.toNat < l' := by
  obtain ⟨path, _, physical, inside⟩ := layout.physical t u a z k known selected
  refine Nat.lt_of_not_ge fun le => ?_
  have gone := lost z.toNat le (inside window l len)
  rw [physical h c head cap, ← path] at gone
  exact not_consumed valid bound along above gone

/-- An offset below the actual length at both ends selects the same slot, if
the other words of the lookup are the same. The measures may be smaller than
the lengths, by the bounds the setting puts on them. -/
theorem window_slot_same {σ : StateSetting} {tc : TypeCells T} {placeTy : σ.Ty → Option T}
    (laws : StateLaws σ) (layout : WindowSteps σ tc placeTy) {t : σ.Ty} {u : T} (known : placeTy t = some u)
    (window : tc.window u = true) {a b : Owned} {z : Int} {k l l' : Nat} (selected : σ.slot t a z = some k)
    (len : a.wordAt Layout.len = some l) (len' : b.wordAt Layout.len = some l')
    (tag : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (support : ∀ d ∈ σ.layoutSupport t a (.slot z), a.at? d = b.at? d) (after : z.toNat < l') :
    σ.slot t b z = some k := by
  obtain ⟨_, nonneg, _, before⟩ := layout.physical t u a z k known selected
  have same : SameLayout σ t a b (.slot z) := by
    refine laws.slot_admitted t a b z tag count (fun d hd => ?_) (fun d hd ne => ?_)
    · rw [layout.len t a d hd, ← Owned.numberAt_admits, ← Owned.numberAt_admits,
        Owned.wordAt_number len, Owned.wordAt_number len']
      simp [offsetBelow, nonneg, before window l len, after]
    · rcases List.mem_append.mp hd with word | word
      · exact absurd (Option.mem_toList.mp word) ne
      · exact support d word
  have eq : σ.slot t a z = σ.slot t b z := same.2
  exact eq.symm.trans selected

/-- A decrease past the selected offset consumes its slot. Thus the
actual length word admits the offset at both ends, even if the measure
cell imposes a smaller bound. -/
theorem window_length_change {σ : StateSetting} {tc : TypeCells T} {placeTy : σ.Ty → Option T}
    (laws : StateLaws σ) (layout : WindowSteps σ tc placeTy)
    {history : History} {root : Root} {i : Nat} {held : Held}
    (valid : refValid history root = true) (bound : lastBind history root = some (i, heldPlaces held, held.support))
    {p q : Place} (along : LiesAlong held q) {t el : σ.Ty} {u : T} (known : placeTy t = some u)
    (window : tc.window u = true) (element : σ.element t = some el) {a b : Owned} {z : Int} {k h c l l' : Nat}
    (selected : σ.slot t a z = some k) (above : (p.below (σ.toRelSetting.slotPath t k)).covers q = true)
    (head : a.wordAt Layout.head = some h) (cap : a.wordAt Layout.cap = some c)
    (len : a.wordAt Layout.len = some l) (len' : b.wordAt Layout.len = some l')
    (tag : a.tag? = b.tag?) (count : a.partCount = b.partCount)
    (support : ∀ d ∈ σ.layoutSupport t a (.slot z), a.at? d = b.at? d)
    (lost : ∀ j, l' ≤ j → j < l →
      ConsumedSince history i root held (p.below [Layout.slots, (tc.subscript u).slot h c j])) :
    LengthChange σ history i root held (p.below (σ.toRelSetting.slotPath t k)) t a b z := by
  have after := window_survives layout valid bound along known window selected above head cap len lost
  have there := window_slot_same laws layout known window selected len len' tag count support after
  obtain ⟨n, hn, _, lt⟩ := ObligationProblem.slot_within laws element selected
  obtain ⟨n', hn', _, lt'⟩ := ObligationProblem.slot_within laws element there
  exact .inr ⟨n, n', hn, hn', lt, fun le => False.elim (Int.not_le.mpr lt' le)⟩

/-- What a change to a descriptor leaves at a stored window. All
indices and lengths here are the machine's, before applying the
setting's bounds on measures. -/
def WindowEdit {σ : StateSetting} (tc : TypeCells T) (placeTy : σ.Ty → Option T)
    (history : History) (i : Nat) (root : Root) (held : Held) (p : Place) (t : σ.Ty) (a b : Owned) : Prop :=
  ∃ u h c l l', placeTy t = some u ∧ tc.window u = true ∧
    a.wordAt Layout.head = some h ∧ a.wordAt Layout.cap = some c ∧
    a.wordAt Layout.len = some l ∧ b.wordAt Layout.len = some l' ∧
    a.at? [Layout.cap] = b.at? [Layout.cap] ∧ a.at? [Layout.head] = b.at? [Layout.head] ∧
    ∀ j, l' ≤ j → j < l →
      ConsumedSince history i root held (p.below [Layout.slots, (tc.subscript u).slot h c j])

/-- A changed lookup word on this walk can only be the length. The
walk supplies strict ancestry at this step, including when its endpoint
is the base of an empty range. -/
theorem WindowEdit.keeps {σ : StateSetting} {tc : TypeCells T} {placeTy : σ.Ty → Option T}
    (laws : StateLaws σ) (layout : WindowSteps σ tc placeTy)
    {history : History} {root : Root} {i : Nat} {held : Held}
    (valid : refValid history root = true) (bound : lastBind history root = some (i, heldPlaces held, held.support))
    {s t : Store} (heads : HeadsKept s t held) {p q : Place} (along : LiesAlong held q)
    {ty : σ.Ty} {a b : Owned} {z : Int} {k : Nat}
    (left : ownedAt s p = some a) (right : ownedAt t p = some b)
    (element : (σ.element ty).isSome = true) (selected : σ.slot ty a z = some k)
    (above : (p.below (σ.toRelSetting.slotPath ty k)).covers q = true)
    {word : Path} (lookup : word ∈ layoutPaths σ ty a (.slot z)) (diff : a.at? word ≠ b.at? word)
    (edit : WindowEdit (σ := σ) tc placeTy history i root held p ty a b) :
    σ.measurePath ty a "len" = some word ∧
    LengthChange σ history i root held (p.below (σ.toRelSetting.slotPath ty k)) ty a b z := by
  obtain ⟨u, h, c, l, l', known, window, head, cap, len, len', sameCap, sameHead, lost⟩ := edit
  have support : ∀ d ∈ σ.layoutSupport ty a (.slot z), a.at? d = b.at? d := by
    intro d mem
    rcases layout.support ty a z d mem with rfl | rfl
    · exact sameCap
    · exact sameHead
  refine ⟨?_, ?_⟩
  · rcases List.mem_append.mp lookup with path | path
    · exact Option.mem_toList.mp path
    · exact absurd (support word path) diff
  have over := ov_covers_trans (ov_covers_below p _) above
  have ne : p ≠ q := by
    have le := (ov_covers_iff.mp above).2.length_le
    simp only [Place.below, RelSetting.slotPath, List.length_append, List.length_singleton] at le
    rintro rfl
    omega
  have eq := head_eq (heads.along along over (.inr ne))
  rw [left, right, Option.map_some, Option.map_some] at eq
  obtain ⟨tag, count⟩ := Prod.mk.inj (Option.some.inj eq.symm)
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.mp element
  exact window_length_change laws layout valid bound along known window he selected above head cap len len'
    tag count support lost

end WaysKept
end Kernel
