import Whitefoot.ChapterSettingProof.OwnSteps
import Whitefoot.ChapterSettingProof.Windows
import Whitefoot.DescribeProof.WaysKept.Slots

/-!
# Reading an offset of a stored window in both chapters [WIN-1]

The state can bound a measure by the constant capacity. The machine
keeps the actual length. Only the implication from successful lookup
to admission by the actual length is needed at the first store.
-/

namespace Kernel

variable {T : Type}

/-- The locations and index calculation that connect a lookup on a stored
type to chapter 7. The slot of a projected range has no such descriptor. -/
structure WindowSteps (σ : StateSetting) (tc : TypeCells T) (placeTy : σ.Ty → Option T) : Prop where
  len : ∀ t a p, σ.measurePath t a "len" = some p → p = [Layout.len]
  support : ∀ t a z p, p ∈ σ.layoutSupport t a (.slot z) → p = [Layout.cap] ∨ p = [Layout.head]
  physical : ∀ t u a z k, placeTy t = some u → σ.slot t a z = some k →
    σ.toRelSetting.slotPath t k = [Layout.slots, k] ∧ 0 ≤ z ∧
    (∀ h c, a.wordAt Layout.head = some h → a.wordAt Layout.cap = some c →
      (tc.subscript u).slot h c z.toNat = k) ∧
    (tc.window u = true → ∀ l, a.wordAt Layout.len = some l → z.toNat < l)

namespace ChapterInput

theorem windowSteps (I : ChapterInput) : WindowSteps I.chapterSetting I.cells I.placeTy where
  len t _ _ path := len_word (I := I) (ty := t) path
  support t _ z p mem := by
    have words : p ∈ I.layoutWords t (.slot z) := mem
    unfold layoutWords at words
    split at words
    · cases words
    · exact headWords_word words
  physical t u a z k known selected := by
    obtain ⟨rfl, ok⟩ := placeTy_spec known
    have slot : I.slot (.owned u) a z = some k := selected
    obtain ⟨n, measure, nonneg, inside, position⟩ := slot_spec slot
    refine ⟨slotPath_stored (I := I) (partMode_some (ok u (.here u)).1).2 k, nonneg, ?_, ?_⟩
    · intro h c head cap
      rcases position with ⟨plain, eq⟩ | ⟨_, c', h', cap', head', _, eq⟩
      · exact (plain_slot plain h c _).trans eq.symm
      · cases cap.symm.trans cap'
        cases head.symm.trans head'
        exact eq.symm
    · intro window l len
      exact Nat.lt_of_lt_of_le inside (window_len window measure len)

end ChapterInput

namespace WaysKept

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

end WaysKept
end Kernel
