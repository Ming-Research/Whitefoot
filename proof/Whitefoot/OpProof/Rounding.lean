import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: the rounding of a float value and the float conversions' Domains

The finite candidates of OP-17 are read through `decode`. The binary
exponent used to choose their spacing comes from the same `floorLog`
that `roundBinary` uses for float literals.
-/

namespace Kernel
namespace Rounding

/-! ### The finite encodings -/

private theorem exp_limit (f : FloatFmt) :
    2 ^ f.ebits - 1 = 2 * f.bias + 1 := by cases f <;> decide

private theorem prec_twice (f : FloatFmt) :
    2 ^ f.prec = 2 ^ f.mbits + 2 ^ f.mbits :=
  Nat.two_pow_succ f.mbits

/-- The significand includes the implicit bit. Only at the least quantum
can that bit be clear, including for either signed zero. -/
private structure Fits (f : FloatFmt) (m : Nat) (q : Int) : Prop where
  lower : f.qmin ≤ q
  upper : q ≤ f.emax - f.mbits
  bound : m < 2 ^ f.prec
  leading : q = f.qmin ∨ 2 ^ f.mbits ≤ m

private theorem finite_fields (f : FloatFmt) (b : Nat) (h : isNonFinite f b = false) :
    ∃ s m q, decode f b = .fin s m q ∧ Fits f m q := by
  cases hd : decode f b with
  | nan | inf _ => simp [isNonFinite, hd] at h
  | fin s m q =>
    refine ⟨s, m, q, rfl, ?_⟩
    have he := Nat.mod_lt (b / 2 ^ f.mbits) (Nat.two_pow_pos f.ebits)
    have hr := Nat.mod_lt b (Nat.two_pow_pos f.mbits)
    have hb : 0 < f.bias := by cases f <;> decide
    have hlim := exp_limit f
    have hp := prec_twice f
    have hmin : f.qmin = 1 - (f.bias : Int) - f.mbits := rfl
    have hmax : f.emax = (f.bias : Int) := rfl
    simp only [decode, beq_iff_eq] at hd
    split at hd
    · split at hd <;> contradiction
    · split at hd <;> simp only [FVal.fin.injEq] at hd <;> constructor <;> omega

private def pack (f : FloatFmt) (s : Bool) (ex fr : Nat) : Nat :=
  zeroBits f s + ex * 2 ^ f.mbits + fr

private theorem pack_fields (f : FloatFmt) (s : Bool) (ex fr : Nat)
    (he : ex < 2 ^ f.ebits) (hr : fr < 2 ^ f.mbits) :
    let b := pack f s ex fr
    b < 2 ^ f.width ∧ (b / 2 ^ (f.width - 1) % 2 == 1) = s ∧
      b / 2 ^ f.mbits % 2 ^ f.ebits = ex ∧ b % 2 ^ f.mbits = fr ∧ b % 2 = fr % 2 := by
  cases f <;> cases s <;>
    simp [pack, zeroBits, signBit, FloatFmt.width, FloatFmt.ebits, FloatFmt.mbits] at he hr ⊢ <;>
    omega

private theorem decode_pack (f : FloatFmt) (s : Bool) (ex fr : Nat)
    (he : ex < 2 ^ f.ebits - 1) (hr : fr < 2 ^ f.mbits) :
    let b := pack f s ex fr
    b < 2 ^ f.width ∧ b % 2 = fr % 2 ∧
      decode f b = if ex == 0 then .fin s fr f.qmin
        else .fin s (2 ^ f.mbits + fr) ((ex : Int) - f.bias - f.mbits) := by
  obtain ⟨hb, hs, hx, hf, hp⟩ := pack_fields f s ex fr (by omega) hr
  refine ⟨hb, hp, ?_⟩
  simp only [decode, hs, hx, hf, beq_iff_eq, if_neg (Nat.ne_of_lt he)]

/-! ### The binary exponent of a positive ratio -/

/-- Use a difference of natural exponents so that the comparison with a
power of two works also for negative exponents. -/
private theorem power_test (x : Ratio) (g : Int) (a b : Nat) (h : g = (a : Int) - b) :
    (Ratio.ofBinary 1 g).le x = true ↔ x.den * 2 ^ a ≤ x.num * 2 ^ b := by
  unfold Ratio.le Ratio.ofBinary pow2
  by_cases hg : 0 ≤ g
  · have ha : a = g.toNat + b := by omega
    rw [if_pos hg, ha, Nat.pow_add, ← Nat.mul_assoc x.den (2 ^ g.toNat) (2 ^ b),
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos b)]
    simp [Nat.mul_comm]
  · have hb : b = (-g).toNat + a := by omega
    rw [if_neg hg, hb, Nat.pow_add, ← Nat.mul_assoc x.num (2 ^ (-g).toNat) (2 ^ a),
      Nat.mul_le_mul_right_iff (Nat.two_pow_pos a)]
    simp

private def binaryLog (x : Ratio) : Int :=
  floorLog (fun g => Ratio.ofBinary 1 g) x ((x.num.log2 : Int) - x.den.log2)

/-- The difference of the two integer logarithms either hits the desired
exponent or overshoots by one. After the first down step, both kinds of
step are fixed points. -/
private theorem binaryLog_bounds (x : Ratio) (hn : 0 < x.num) (hd : 0 < x.den) :
    (Ratio.ofBinary 1 (binaryLog x)).le x = true ∧
      (Ratio.ofBinary 1 (binaryLog x + 1)).le x ≠ true := by
  let g := (x.num.log2 : Int) - x.den.log2
  have lo : (Ratio.ofBinary 1 (g - 1)).le x = true := by
    rw [power_test x (g - 1) x.num.log2 (x.den.log2 + 1) (by dsimp [g]; omega)]
    calc
      _ ≤ x.den * x.num := Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))
      _ = x.num * x.den := Nat.mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)
  have hi : (Ratio.ofBinary 1 (g + 1)).le x ≠ true := by
    intro h
    have bad := (power_test x (g + 1) (x.num.log2 + 1) x.den.log2 (by dsimp [g]; omega)).mp h
    refine Nat.not_le_of_lt ?_ bad
    calc
      _ ≤ x.num * x.den := Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hd))
      _ = x.den * x.num := Nat.mul_comm _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self hd
  by_cases h : (Ratio.ofBinary 1 g).le x = true
  · have hl : binaryLog x = g := by
      change floorLog (fun k => Ratio.ofBinary 1 k) x g = g
      simp only [floorLog, if_pos h, if_neg hi]
    rw [hl]
    exact ⟨h, hi⟩
  · have cancel : g - 1 + 1 = g := by omega
    have hl : binaryLog x = g - 1 := by
      change floorLog (fun k => Ratio.ofBinary 1 k) x g = g - 1
      simp only [floorLog, if_neg h, if_pos lo, cancel]
    rw [hl, cancel]
    exact ⟨lo, h⟩

end Rounding

end Kernel
