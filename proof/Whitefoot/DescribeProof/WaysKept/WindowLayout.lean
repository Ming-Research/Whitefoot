import Whitefoot.PlaceTypes
import Whitefoot.ChapterSettingProof.Windows
import Whitefoot.ObligationProblem.WindowProof
import Whitefoot.OwnProofs.EntryOccupancy
import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Reading an offset of a stored window in both chapters [WIN-1]

The state can bound a measure by the constant capacity. The machine
keeps the actual length. Only the implication from successful lookup
to admission by the actual length is needed at the first store.
-/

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
      ConsumedSince history i (p.below [Layout.slots, (tc.subscript u).slot h c j])) :
    z.toNat < l' := by
  obtain ⟨path, _, physical, inside⟩ := layout.physical t u a z k known selected
  refine Nat.lt_of_not_ge fun le => ?_
  have gone := lost z.toNat le (inside window l len)
  rw [physical h c head cap, ← path] at gone
  exact not_consumed valid bound along above gone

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
      ConsumedSince history i (p.below [Layout.slots, (tc.subscript u).slot h c j])) :
    LengthChange σ history i (p.below (σ.toRelSetting.slotPath t k)) t a b z := by
  have after := window_survives layout valid bound along known window selected above head cap len lost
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
  obtain ⟨n, hn, _, lt⟩ := ObligationProblem.slot_within laws element selected
  obtain ⟨n', hn', _, lt'⟩ := ObligationProblem.slot_within laws element (eq.symm.trans selected)
  exact .inr ⟨n, n', hn, hn', lt, fun le => False.elim (Int.not_le.mpr lt' le)⟩

end WaysKept
end Kernel
