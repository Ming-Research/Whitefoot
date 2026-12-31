module

public import Whitefoot.SyntaxProof.TablesPacked

/-!
# Checking the two helper masks of each set

The sparse witnesses list occupied positions. The one-symbol list must
reproduce the one-symbol mask. Filling each listed row with ones must cover
all pairs, and each listed row must contain a pair. Thus the witness proves
both inclusions even when the same index occurs more than once.
-/

@[expose] public section


namespace Kernel.TablesProof

def maskAt (w : Nat) (xs : List Nat) (init : Nat := 0) : Nat :=
  xs.foldl (fun m i => m ||| 2 ^ (w * i)) init

theorem masksK_eq (w : Nat) : ∀ (xs : List Nat) (m s : Nat) (k : Nat → Nat → Bool),
    masksK w xs m s k = k (maskAt 1 xs m) (maskAt w xs s)
  | [], _, _, _ => rfl
  | i :: is, m, s, k => by
    rw [masksK, forceNat_eq, forceNat_eq, masksK_eq w is]
    simp only [maskAt, List.foldl_cons, Nat.one_mul]

theorem maskAt_bit (w : Nat) (xs : List Nat) (k : Nat) :
    (maskAt w xs).testBit k = true ↔ ∃ i ∈ xs, w * i = k := by
  rw [maskAt, testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.testBit_two_pow, decide_eq_true_eq]

theorem maskAt_one (xs : List Nat) (k : Nat) : (maskAt 1 xs).testBit k = true ↔ k ∈ xs := by
  simp [maskAt_bit]

theorem maskAt_spread {w : Nat} (hw : 0 < w) {xs : List Nat} (hm : maskAt 1 xs < 2 ^ w) :
    maskAt w xs = spreadUpTo w (maskAt 1 xs) w := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [spread_testBit hw]
  apply bool_eq_of
  · intro h
    obtain ⟨i, hi, rfl⟩ := (maskAt_bit w xs k).mp h
    have hb := (maskAt_one xs i).mpr hi
    rw [Nat.mul_div_cancel_left i hw, Nat.mul_mod_right, decide_eq_true (lt_of_testBit_of_lt hm hb), hb]
    rfl
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, maskAt_one] at h
    refine (maskAt_bit w xs k).mpr ⟨k / w, h.1.2, ?_⟩
    have he := Nat.div_add_mod k w
    rw [h.2, Nat.add_zero] at he
    exact he

theorem verifySet_sound {w o t s h : Nat} {ones rows : List Nat} (hw : 0 < w)
    (ok : verifySet w o t s h ones rows = true) :
    s = spreadUpTo w o w ∧ h = headsGo w t w 0 := by
  simp only [verifySet, masksK_eq, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hm, hr⟩, rfl⟩, rfl⟩, rfl⟩, cover⟩, nonempty⟩ := ok
  refine ⟨maskAt_spread hw hm, Nat.eq_of_testBit_eq fun i => ?_⟩
  rw [headsGo_testBit, Nat.zero_testBit, Bool.false_or]
  apply bool_eq_of
  · intro hi
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (lt_of_testBit_of_lt hr hi),
      List.all_eq_true.mp nonempty i ((maskAt_one rows i).mp hi)⟩
  · intro hi
    rw [Bool.and_eq_true, bne_iff_ne] at hi
    obtain ⟨j, hj, ht⟩ := (rowAt_ne_zero w t i).mp hi.2
    have hb : (maskAt w rows * (2 ^ w - 1)).testBit (w * i + j) = true := by
      rw [← cover, Nat.testBit_or, ht, Bool.true_or]
    have hlt : 2 ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    rw [maskAt_spread hw hr, (spread_mul _ hlt w).2 i j hj, Bool.and_eq_true, Bool.and_eq_true] at hb
    exact hb.1.2

/-- Once the helper check passes, a lookup using the supplied numbers reads
exactly the same set as computing them from every position. -/
theorem verifyAux_sound {w : Nat} (hw : 0 < w) : ∀ {l aux is : List Nat},
    verifyAux w l aux is = true → cachedL l aux = unpackL w l
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | [_, _], _, _, _ => rfl
  | _ :: _ :: _ :: _, [], _, h => by simp [verifyAux] at h
  | _ :: _ :: _ :: _, _ :: _, [], h => by simp [verifyAux] at h
  | _ :: _ :: _ :: _, [_], _ :: _, h => by simp [verifyAux] at h
  | e :: o :: t :: rest, s :: a :: aux, n :: ns, h => by
    rw [verifyAux, takeK_eq] at h
    cases ht : ns.drop n with
    | nil => simp [ht] at h
    | cons m ms =>
      simp only [ht, takeK_eq, Bool.and_eq_true] at h
      obtain ⟨hs, ha⟩ := verifySet_sound hw h.1
      rw [cachedL, unpackL, verifyAux_sound hw h.2, hs, ha]
      rfl

end Kernel.TablesProof
