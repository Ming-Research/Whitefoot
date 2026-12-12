import Whitefoot.OpProof.Groups

/-!
# The proofs of part L5: the Result facts of the exact integer rows

The file of item 857. It proves `ResultFactsSoundExact` as an implication
from `CornerHullExact` (`resultFactsSoundExact_of_cornerHullExact`);
`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs", names the statements this file may take as premises. Its lemmas are
in the namespace `Kernel.FactsExact`, apart from the other pieces' files.

- integer arithmetic: the truncating quotient and its remainder, abs, the
  floor quotient by a power of two and the product by one, each with its
  bounds and its monotonicity;
- the monotonicity `CornerHullExact` asks for, of each hull's expression on
  its parts, and the operand values drawn from those parts;
- the value of a term in an application's environment, a row term's
  included, and what a comparison of two such terms means;
- each exact row's facts at its value, then the domain queries and the
  checked rows, and `ResultFactsSoundExact`.
-/

namespace Kernel
namespace FactsExact

/-! ## An integer type's range -/

theorem lo_of_signed {t : IntTy} (hs : t.signed = true) : t.lo = -t.hi - 1 := by
  simp [IntTy.lo, IntTy.hi, hs] <;> omega

theorem lo_of_unsigned {t : IntTy} (hs : t.signed = false) : t.lo = 0 := by
  simp [IntTy.lo, hs]

theorem hi_of_unsigned {t : IntTy} (hs : t.signed = false) : t.hi = ((2 ^ t.bits : Nat) : Int) - 1 := by
  simp [IntTy.hi, hs]

theorem one_le_hi (t : IntTy) : 1 ≤ t.hi := by
  cases t <;> first | decide | simp [IntTy.hi, IntTy.signed, IntTy.bits]

theorem lo_le_zero (t : IntTy) : t.lo ≤ 0 := by
  have h := one_le_hi t
  cases hs : t.signed
  · rw [lo_of_unsigned hs]; omega
  · rw [lo_of_signed hs]; omega

/-- A value between a value of T and 0 is a value of T. -/
theorem mem_between {t : IntTy} {a z : Int} (ha : t.mem a = true)
    (h : (0 ≤ a ∧ 0 ≤ z ∧ z ≤ a) ∨ (a ≤ z ∧ z ≤ 0)) : t.mem z = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp ha
  have h3 := lo_le_zero t
  have h4 := one_le_hi t
  exact IntTy.mem_iff.mpr (by omega)

/-! ## Absolute values -/

theorem natAbs_of_nonneg' {a : Int} (h : 0 ≤ a) : ((a.natAbs : Nat) : Int) = a :=
  Int.natAbs_of_nonneg h

theorem natAbs_of_neg' {a : Int} (h : a < 0) : ((a.natAbs : Nat) : Int) = -a := by
  have e := Int.natAbs_of_nonneg (show 0 ≤ -a by omega)
  rw [Int.natAbs_neg] at e
  exact e

/-- abs(a) of a signed T, a != m, is a value of T. -/
theorem natAbs_mem {t : IntTy} {a : Int} (hs : t.signed = true) (ha : t.mem a = true) (hne : a ≠ t.lo) :
    t.mem ((a.natAbs : Nat) : Int) = true := by
  obtain ⟨h1, h2⟩ := IntTy.mem_iff.mp ha
  have hlo := lo_of_signed hs
  apply IntTy.mem_iff.mpr
  by_cases h : 0 ≤ a
  · rw [natAbs_of_nonneg' h]; omega
  · rw [natAbs_of_neg' (by omega)]; omega

/-! ## Natural division -/

theorem natDiv_le_of_le {m m' : Nat} (d : Nat) (h : m ≤ m') : m / d ≤ m' / d := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  · exact (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (Nat.div_mul_le_self m d) h)

theorem natDiv_le_of_ge {m d d' : Nat} (hd : 0 < d) (h : d ≤ d') : m / d' ≤ m / d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) h) (Nat.div_mul_le_self m d')

/-- The rounded-up quotient (m + d - 1) / d, d > 0, is at most m. -/
theorem ceilDiv_le {m d : Nat} (hd : 0 < d) : (m + d - 1) / d ≤ m := by
  have h1 : m * 1 ≤ m * d := Nat.mul_le_mul (Nat.le_refl m) (show 1 ≤ d from hd)
  have h2 : (m + d - 1) / d < m + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.add_mul]
    omega)
  omega

/-- The rounded-up quotient does not grow with the divisor. -/
theorem ceilDiv_anti {m d d' : Nat} (hd : 0 < d) (h : d ≤ d') : (m + d' - 1) / d' ≤ (m + d - 1) / d := by
  have k1 := Nat.div_add_mod (m + d - 1) d
  have k2 := Nat.mod_lt (m + d - 1) hd
  generalize (m + d - 1) / d = q at k1 ⊢
  generalize (m + d - 1) % d = r at k1 k2
  have k3 : q * d ≤ q * d' := Nat.mul_le_mul (Nat.le_refl q) h
  have k4 : d * q = q * d := Nat.mul_comm d q
  have k5 : (m + d' - 1) / d' < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le hd h)).mpr (by
    rw [Nat.add_mul]
    omega)
  omega

/-! ## The truncating quotient and its remainder -/

theorem tquot_of_signs (a b : Int) :
    (0 ≤ a → 0 ≤ b → tquot a b = ((a.natAbs / b.natAbs : Nat) : Int)) ∧
    (0 ≤ a → b < 0 → tquot a b = -((a.natAbs / b.natAbs : Nat) : Int)) ∧
    (a < 0 → 0 ≤ b → tquot a b = -((a.natAbs / b.natAbs : Nat) : Int)) ∧
    (a < 0 → b < 0 → tquot a b = ((a.natAbs / b.natAbs : Nat) : Int)) := by
  refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · simp [tquot, show ¬ a < 0 by omega, show ¬ b < 0 by omega]
  · simp [tquot, show ¬ a < 0 by omega, hb]
  · simp [tquot, ha, show ¬ b < 0 by omega]
  · simp [tquot, ha, hb]

/-- At a nonnegative a and a positive b, q = tquot(a, b) is the natural
quotient: 0 <= q <= a and b * q <= a < b * q + b. -/
theorem div_spec_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ tquot a b ∧ tquot a b ≤ a ∧ b * tquot a b ≤ a ∧ a < b * tquot a b + b := by
  have hD : 0 < b.natAbs := Int.natAbs_pos.mpr (by omega)
  have e1 : ((b.natAbs : Nat) : Int) * ((a.natAbs / b.natAbs : Nat) : Int) +
      ((a.natAbs % b.natAbs : Nat) : Int) = ((a.natAbs : Nat) : Int) := by
    exact_mod_cast Nat.div_add_mod a.natAbs b.natAbs
  have e2 : ((a.natAbs % b.natAbs : Nat) : Int) < ((b.natAbs : Nat) : Int) := by
    exact_mod_cast Nat.mod_lt a.natAbs hD
  have e3 : ((a.natAbs / b.natAbs : Nat) : Int) ≤ ((a.natAbs : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.div_le_self _ _)
  have e4 : (0 : Int) ≤ ((a.natAbs % b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have e5 : (0 : Int) ≤ ((a.natAbs / b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  rw [(tquot_of_signs a b).1 ha (by omega)]
  have ea := natAbs_of_nonneg' ha
  have eb := natAbs_of_nonneg' (show 0 ≤ b by omega)
  rw [ea, eb] at e1
  generalize ((a.natAbs / b.natAbs : Nat) : Int) = Q at e1 e3 e5 ⊢
  generalize ((a.natAbs % b.natAbs : Nat) : Int) = R at e1 e2 e4
  omega

/-- The remainder a - b * tquot(a, b), b != 0, is zero or of a's sign, no
greater than a in absolute value and smaller than b. -/
theorem rem_spec {a b : Int} (hb : b ≠ 0) :
    (0 ≤ a → 0 ≤ remValue a b ∧ remValue a b ≤ a ∧ remValue a b < ((b.natAbs : Nat) : Int)) ∧
    (a < 0 → a ≤ remValue a b ∧ remValue a b ≤ 0 ∧ -((b.natAbs : Nat) : Int) < remValue a b) := by
  have hD : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have e1 : ((b.natAbs : Nat) : Int) * ((a.natAbs / b.natAbs : Nat) : Int) +
      ((a.natAbs % b.natAbs : Nat) : Int) = ((a.natAbs : Nat) : Int) := by
    exact_mod_cast Nat.div_add_mod a.natAbs b.natAbs
  have e2 : ((a.natAbs % b.natAbs : Nat) : Int) < ((b.natAbs : Nat) : Int) := by
    exact_mod_cast Nat.mod_lt a.natAbs hD
  have e3 : ((a.natAbs % b.natAbs : Nat) : Int) ≤ ((a.natAbs : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.mod_le _ _)
  have e4 : (0 : Int) ≤ ((a.natAbs % b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  obtain ⟨p1, p2, p3, p4⟩ := tquot_of_signs a b
  have hr : remValue a b = a - b * tquot a b := rfl
  rw [hr]
  generalize ((a.natAbs / b.natAbs : Nat) : Int) = Q at e1 p1 p2 p3 p4
  generalize ((a.natAbs % b.natAbs : Nat) : Int) = R at e1 e2 e3 e4
  by_cases ha : 0 ≤ a <;> by_cases hb' : 0 < b
  · have ea := natAbs_of_nonneg' ha
    have eb := natAbs_of_nonneg' (show 0 ≤ b by omega)
    rw [ea, eb] at e1
    rw [p1 ha (by omega)]
    refine ⟨fun _ => by omega, fun h => absurd h (by omega)⟩
  · have ea := natAbs_of_nonneg' ha
    have eb := natAbs_of_neg' (show b < 0 by omega)
    rw [ea, eb] at e1
    rw [p2 ha (by omega)]
    simp only [Int.neg_mul, Int.mul_neg] at e1 ⊢
    refine ⟨fun _ => by omega, fun h => absurd h (by omega)⟩
  · have ea := natAbs_of_neg' (show a < 0 by omega)
    have eb := natAbs_of_nonneg' (show 0 ≤ b by omega)
    rw [ea, eb] at e1
    rw [p3 (by omega) (by omega)]
    simp only [Int.neg_mul, Int.mul_neg] at e1 ⊢
    refine ⟨fun h => absurd h (by omega), fun _ => by omega⟩
  · have ea := natAbs_of_neg' (show a < 0 by omega)
    have eb := natAbs_of_neg' (show b < 0 by omega)
    rw [ea, eb] at e1
    rw [p4 (by omega) (by omega)]
    simp only [Int.neg_mul, Int.mul_neg] at e1 ⊢
    refine ⟨fun h => absurd h (by omega), fun _ => by omega⟩

/-- The quotient of `/` lies in T where `/`'s Domain holds. -/
theorem tquot_mem {t : IntTy} {a b : Int} (ha : t.mem a = true) (hb : t.mem b = true)
    (hd : divDomain t a b = true) : t.mem (tquot a b) = true := by
  have hb0 : b ≠ 0 := by
    intro h
    subst h
    simp [divDomain] at hd
  have hd' : t.signed = true → a = t.lo → b ≠ -1 := by
    intro hs hal hb1
    subst hal
    subst hb1
    simp [divDomain, hs] at hd
  obtain ⟨hal, hah⟩ := IntTy.mem_iff.mp ha
  obtain ⟨hbl, hbh⟩ := IntTy.mem_iff.mp hb
  apply IntTy.mem_iff.mpr
  obtain ⟨p1, p2, p3, p4⟩ := tquot_of_signs a b
  have hQa : ((a.natAbs / b.natAbs : Nat) : Int) ≤ ((a.natAbs : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.div_le_self _ _)
  have hQ0 : (0 : Int) ≤ ((a.natAbs / b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have h1 := one_le_hi t
  cases hs : t.signed
  · have hlo := lo_of_unsigned hs
    have ea := natAbs_of_nonneg' (show 0 ≤ a by omega)
    rw [p1 (by omega) (by omega)]
    omega
  · have hlo := lo_of_signed hs
    by_cases ha0 : 0 ≤ a
    · have ea := natAbs_of_nonneg' ha0
      by_cases hb' : 0 ≤ b
      · rw [p1 ha0 hb']; omega
      · rw [p2 ha0 (by omega)]; omega
    · have ea := natAbs_of_neg' (show a < 0 by omega)
      by_cases hb' : 0 ≤ b
      · rw [p3 (by omega) hb']; omega
      · rw [p4 (by omega) (by omega)]
        have eb := natAbs_of_neg' (show b < 0 by omega)
        by_cases hal' : a = t.lo
        · have hb2 : b ≤ -2 := by
            have := hd' hs hal'
            omega
          have k : 2 * (a.natAbs / b.natAbs) ≤ a.natAbs := by
            have := natDiv_le_of_ge (m := a.natAbs) (show 0 < 2 by omega) (show 2 ≤ b.natAbs by omega)
            omega
          have k' : 2 * ((a.natAbs / b.natAbs : Nat) : Int) ≤ ((a.natAbs : Nat) : Int) := by
            exact_mod_cast k
          omega
        · omega

/-- tquot(a, -b) = -tquot(a, b) for b != 0. -/
theorem tquot_neg_right (a b : Int) (hb : b ≠ 0) : tquot a (-b) = -tquot a b := by
  obtain ⟨p1, p2, p3, p4⟩ := tquot_of_signs a b
  obtain ⟨q1, q2, q3, q4⟩ := tquot_of_signs a (-b)
  rw [Int.natAbs_neg] at q1 q2 q3 q4
  by_cases ha : 0 ≤ a <;> by_cases hb' : 0 < b
  · rw [q2 ha (by omega), p1 ha (by omega)]
  · rw [q1 ha (by omega), p2 ha (by omega), Int.neg_neg]
  · rw [q4 (by omega) (by omega), p3 (by omega) (by omega), Int.neg_neg]
  · rw [q3 (by omega) (by omega), p4 (by omega) (by omega)]

/-- tquot(a, b) does not decrease with a, for b > 0. -/
theorem tquot_mono_left {a a' b : Int} (hb : 0 < b) (h : a ≤ a') : tquot a b ≤ tquot a' b := by
  obtain ⟨p1, -, p3, -⟩ := tquot_of_signs a b
  obtain ⟨q1, -, q3, -⟩ := tquot_of_signs a' b
  have z1 : (0 : Int) ≤ ((a.natAbs / b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have z2 : (0 : Int) ≤ ((a'.natAbs / b.natAbs : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  by_cases ha : 0 ≤ a
  · have ha' : 0 ≤ a' := by omega
    rw [p1 ha (by omega), q1 ha' (by omega)]
    apply Int.ofNat_le.mpr
    apply natDiv_le_of_le
    have e1 := natAbs_of_nonneg' ha
    have e2 := natAbs_of_nonneg' ha'
    omega
  · by_cases ha' : 0 ≤ a'
    · rw [p3 (by omega) (by omega), q1 ha' (by omega)]
      omega
    · rw [p3 (by omega) (by omega), q3 (by omega) (by omega)]
      have k : a'.natAbs / b.natAbs ≤ a.natAbs / b.natAbs := by
        apply natDiv_le_of_le
        have e1 := natAbs_of_neg' (show a < 0 by omega)
        have e2 := natAbs_of_neg' (show a' < 0 by omega)
        omega
      have k' := Int.ofNat_le.mpr k
      omega

/-- tquot(a, b) on one sign part of b: it does not grow with b where a >= 0,
and does not shrink where a < 0. -/
theorem tquot_mono_right {a b b' : Int} (hp : 1 ≤ b ∨ b' ≤ -1) (h : b ≤ b') :
    (0 ≤ a → tquot a b' ≤ tquot a b) ∧ (a < 0 → tquot a b ≤ tquot a b') := by
  obtain ⟨p1, p2, p3, p4⟩ := tquot_of_signs a b
  obtain ⟨q1, q2, q3, q4⟩ := tquot_of_signs a b'
  rcases hp with hp | hp
  · have eb := natAbs_of_nonneg' (show 0 ≤ b by omega)
    have eb' := natAbs_of_nonneg' (show 0 ≤ b' by omega)
    have k : a.natAbs / b'.natAbs ≤ a.natAbs / b.natAbs := natDiv_le_of_ge (by omega) (by omega)
    have k' := Int.ofNat_le.mpr k
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [p1 ha (by omega), q1 ha (by omega)]
      exact k'
    · rw [p3 ha (by omega), q3 ha (by omega)]
      omega
  · have eb := natAbs_of_neg' (show b < 0 by omega)
    have eb' := natAbs_of_neg' (show b' < 0 by omega)
    have k : a.natAbs / b.natAbs ≤ a.natAbs / b'.natAbs := natDiv_le_of_ge (by omega) (by omega)
    have k' := Int.ofNat_le.mpr k
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · rw [p2 ha (by omega), q2 ha (by omega)]
      omega
    · rw [p4 ha (by omega), q4 ha (by omega)]
      exact k'

/-- tquot(a, b) does not increase with a, for b < 0. -/
theorem tquot_anti_left {a a' b : Int} (hb : b < 0) (h : a ≤ a') : tquot a' b ≤ tquot a b := by
  have e1 := tquot_neg_right a (-b) (by omega)
  have e2 := tquot_neg_right a' (-b) (by omega)
  rw [Int.neg_neg] at e1 e2
  rw [e1, e2]
  have := tquot_mono_left (show 0 < -b by omega) h
  omega

/-! ## The floor quotient by a positive divisor -/

theorem fdivNat_of_nonneg {a : Int} (d : Nat) (h : 0 ≤ a) : fdivNat a d = ((a.toNat / d : Nat) : Int) := by
  simp [fdivNat, h]

theorem fdivNat_of_neg {a : Int} (d : Nat) (h : a < 0) :
    fdivNat a d = -((((-a).toNat + d - 1) / d : Nat) : Int) := by
  simp [fdivNat, show ¬ 0 ≤ a by omega]

/-- floor(a / d), d > 0, lies between a and 0. -/
theorem fdivNat_between (a : Int) {d : Nat} (hd : 0 < d) :
    (0 ≤ a ∧ 0 ≤ fdivNat a d ∧ fdivNat a d ≤ a) ∨ (a ≤ fdivNat a d ∧ fdivNat a d ≤ 0) := by
  by_cases h : 0 ≤ a
  · left
    rw [fdivNat_of_nonneg d h]
    have e := Int.toNat_of_nonneg h
    have k : ((a.toNat / d : Nat) : Int) ≤ ((a.toNat : Nat) : Int) := Int.ofNat_le.mpr (Nat.div_le_self _ _)
    have k0 : (0 : Int) ≤ ((a.toNat / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  · right
    rw [fdivNat_of_neg d (by omega)]
    have e := Int.toNat_of_nonneg (show 0 ≤ -a by omega)
    have k : (((-a).toNat + d - 1) / d : Nat) ≤ (-a).toNat := ceilDiv_le hd
    have k' := Int.ofNat_le.mpr k
    have k0 : (0 : Int) ≤ ((((-a).toNat + d - 1) / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega

/-- floor(a / d) does not decrease with a. -/
theorem fdivNat_mono_left {a a' : Int} (d : Nat) (h : a ≤ a') : fdivNat a d ≤ fdivNat a' d := by
  have z1 : (0 : Int) ≤ ((a.toNat / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have z2 : (0 : Int) ≤ ((a'.toNat / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have z3 : (0 : Int) ≤ ((((-a).toNat + d - 1) / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  have z4 : (0 : Int) ≤ ((((-a').toNat + d - 1) / d : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  by_cases ha : 0 ≤ a
  · rw [fdivNat_of_nonneg d ha, fdivNat_of_nonneg d (show 0 ≤ a' by omega)]
    apply Int.ofNat_le.mpr
    apply natDiv_le_of_le
    have e1 := Int.toNat_of_nonneg ha
    have e2 := Int.toNat_of_nonneg (show 0 ≤ a' by omega)
    omega
  · by_cases ha' : 0 ≤ a'
    · rw [fdivNat_of_neg d (by omega), fdivNat_of_nonneg d ha']
      omega
    · rw [fdivNat_of_neg d (by omega), fdivNat_of_neg d (by omega)]
      have k : ((-a').toNat + d - 1) / d ≤ ((-a).toNat + d - 1) / d := by
        apply natDiv_le_of_le
        have e1 := Int.toNat_of_nonneg (show 0 ≤ -a by omega)
        have e2 := Int.toNat_of_nonneg (show 0 ≤ -a' by omega)
        omega
      have k' := Int.ofNat_le.mpr k
      omega

/-- floor(a / d) over d > 0: it does not grow with d where a >= 0, and does
not shrink where a < 0. -/
theorem fdivNat_mono_right {a : Int} {d d' : Nat} (hd : 0 < d) (h : d ≤ d') :
    (0 ≤ a → fdivNat a d' ≤ fdivNat a d) ∧ (a < 0 → fdivNat a d ≤ fdivNat a d') := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [fdivNat_of_nonneg d ha, fdivNat_of_nonneg d' ha]
    exact Int.ofNat_le.mpr (natDiv_le_of_ge hd h)
  · rw [fdivNat_of_neg d ha, fdivNat_of_neg d' ha]
    have k' := Int.ofNat_le.mpr (ceilDiv_anti (m := (-a).toNat) hd h)
    omega

/-! ## Powers of two -/

theorem one_le_two_pow (k : Nat) : 1 ≤ 2 ^ k := by
  have h := Nat.pow_le_pow_right (show 2 > 0 by omega) (Nat.zero_le k)
  simpa using h

theorem two_pow_le_two_pow {k k' : Nat} (h : k ≤ k') : 2 ^ k ≤ 2 ^ k' :=
  Nat.pow_le_pow_right (by omega) h

/-- 2^b for b <= K - 1 is below 2^K. -/
theorem two_pow_lt_bits {t : IntTy} {b : Nat} (hb : b + 1 ≤ t.bits) : 2 ^ b < 2 ^ t.bits := by
  have h1 := two_pow_le_two_pow hb
  have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := by
    first | rfl | exact Nat.pow_succ | rw [Nat.pow_succ]
  have h3 := one_le_two_pow b
  omega

/-- The Int power the hulls of the shifts read, at a shift amount given as an
integer. -/
theorem intPow_toNat (b : Nat) : (2 : Int) ^ ((b : Int).toNat) = ((2 ^ b : Nat) : Int) := by
  first | simp | norm_cast

theorem intPow_cast (k : Nat) : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by
  first | simp | norm_cast

/-- 1 * 2^b for an unsigned T and b <= K - 1 is a value of T, so `ishl`
gives 2^b at (1, b). -/
theorem ishlValue_one {t : IntTy} (hs : t.signed = false) {b : Nat} (hb : b + 1 ≤ t.bits) :
    ishlValue t 1 b = ((2 ^ b : Nat) : Int) := by
  have h := two_pow_lt_bits hb
  have hm : t.mem (1 * ((2 ^ b : Nat) : Int)) = true := by
    apply IntTy.mem_iff.mpr
    rw [lo_of_unsigned hs, hi_of_unsigned hs, Int.one_mul]
    have h' : ((2 ^ b : Nat) : Int) < ((2 ^ t.bits : Nat) : Int) := Int.ofNat_lt.mpr h
    have h0 : (0 : Int) ≤ ((2 ^ b : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  unfold ishlValue
  rw [wrap_of_mem hm, Int.one_mul]

/-! ## Monotone expressions on their parts -/

/-- An expression of one operand is monotone on the parts where it is
monotone on each part. -/
theorem monotoneOnParts1 {g : Int → Int} {ps : List Itv}
    (h0 : ∀ P ∈ ps,
      (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g x ≤ g y) ∨
      (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g y ≤ g x)) :
    MonotoneOnParts (fun xs => g (arg xs 0)) [ps] := by
  intro k p P base hk hP hin
  obtain ⟨hl, _⟩ := hin
  rcases base with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp at hl
  · rcases k with _ | k
    · simp at hk
      subst hk
      exact h0 P hP
    · simp at hk
  · simp at hl <;> omega

/-- An expression of two operands is monotone on the parts where it is
monotone in each operand on each of its parts, whatever the other operand's
value drawn from its parts. -/
theorem monotoneOnParts2 {g : Int → Int → Int} {ps qs : List Itv}
    (h0 : ∀ P ∈ ps, ∀ v, (∃ Q ∈ qs, Q.mem v = true) →
      (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g x v ≤ g y v) ∨
      (∀ x y, P.mem x = true → P.mem y = true → x ≤ y → g y v ≤ g x v))
    (h1 : ∀ Q ∈ qs, ∀ u, (∃ P ∈ ps, P.mem u = true) →
      (∀ x y, Q.mem x = true → Q.mem y = true → x ≤ y → g u x ≤ g u y) ∨
      (∀ x y, Q.mem x = true → Q.mem y = true → x ≤ y → g u y ≤ g u x)) :
    MonotoneOnParts (fun xs => g (arg xs 0) (arg xs 1)) [ps, qs] := by
  intro k p P base hk hP hin
  obtain ⟨hl, hall⟩ := hin
  rcases base with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
  · simp at hl
  · simp at hl
  · have hu : ∃ i ∈ ps, i.mem u = true := hall (u, ps) (by simp)
    have hv : ∃ i ∈ qs, i.mem v = true := hall (v, qs) (by simp)
    rcases k with _ | _ | k
    · simp at hk
      subst hk
      exact h0 P hP v hv
    · simp at hk
      subst hk
      exact h1 P hP u hu
    · simp at hk
  · simp at hl <;> omega

theorem singleton_nonempty {I : Itv} (h : I.lo ≤ I.hi) : ∀ i ∈ [I], i.lo ≤ i.hi := by
  intro i hi
  rw [List.mem_singleton] at hi
  subst hi
  exact h

theorem parts2_nonempty' {ps qs : List Itv} (h1 : ∀ i ∈ ps, i.lo ≤ i.hi) (h2 : ∀ i ∈ qs, i.lo ≤ i.hi) :
    ∀ p ∈ [ps, qs], ∀ i ∈ p, i.lo ≤ i.hi := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h1
  · exact h2

/-- `CornerHullExact` at one operand: the hull holds the expression's value at
a value of one of the parts. -/
theorem hull_mem1 (hc : CornerHullExact) {g : Int → Int} {ps : List Itv} {i P : Itv} {x : Int}
    (hm : MonotoneOnParts (fun xs => g (arg xs 0)) [ps]) (hne : ∀ j ∈ ps, j.lo ≤ j.hi)
    (hH : hull1 g ps = some i) (hP : P ∈ ps) (hx : P.mem x = true) : i.mem (g x) = true :=
  (hc _ _ i hm (fun p hp => by
    rw [List.mem_singleton] at hp
    subst hp
    exact hne) hH).1 [x] (inParts1 hP hx)

/-- `CornerHullExact` at two operands. -/
theorem hull_mem2 (hc : CornerHullExact) {g : Int → Int → Int} {ps qs : List Itv} {i P Q : Itv}
    {x y : Int} (hm : MonotoneOnParts (fun xs => g (arg xs 0) (arg xs 1)) [ps, qs])
    (hne1 : ∀ j ∈ ps, j.lo ≤ j.hi) (hne2 : ∀ j ∈ qs, j.lo ≤ j.hi)
    (hH : hull2 g ps qs = some i) (hP : P ∈ ps) (hQ : Q ∈ qs) (hx : P.mem x = true)
    (hy : Q.mem y = true) : i.mem (g x y) = true :=
  (hc _ _ i hm (parts2_nonempty' hne1 hne2) hH).1 [x, y] (inParts2 hP hQ hx hy)

/-! ### The splits -/

theorem splitDivisor_part {J P : Itv} (h : P ∈ splitDivisor J) : 1 ≤ P.lo ∨ P.hi ≤ -1 := by
  simp only [splitDivisor, List.mem_append] at h
  rcases h with h | h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inr (Int.min_le_right _ _)
    · simp at h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inl (Int.le_max_right _ _)
    · simp at h

theorem splitDivisor_nonempty {J : Itv} (hJ : J.lo ≤ J.hi) : ∀ i ∈ splitDivisor J, i.lo ≤ i.hi := by
  intro i h
  simp only [splitDivisor, List.mem_append] at h
  rcases h with h | h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Int.le_min.mpr ⟨hJ, by assumption⟩
    · simp at h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Int.max_le.mpr ⟨hJ, by assumption⟩
    · simp at h

/-- A nonzero divisor in J lies in a part of J's split. -/
theorem mem_splitDivisor {J : Itv} {y : Int} (hy : J.mem y = true) (h0 : y ≠ 0) :
    ∃ P ∈ splitDivisor J, P.mem y = true := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hy
  by_cases hn : y ≤ -1
  · refine ⟨⟨J.lo, min J.hi (-1)⟩, ?_, Itv.mem_iff.mpr ⟨h1, Int.le_min.mpr ⟨h2, hn⟩⟩⟩
    simp only [splitDivisor, List.mem_append]
    left
    rw [ite_eq_left (by omega)]
    exact List.mem_singleton_self _
  · refine ⟨⟨max J.lo 1, J.hi⟩, ?_, Itv.mem_iff.mpr ⟨Int.max_le.mpr ⟨h1, by omega⟩, h2⟩⟩
    simp only [splitDivisor, List.mem_append]
    right
    rw [ite_eq_left (by omega)]
    exact List.mem_singleton_self _

theorem splitSigned_part {I P : Itv} (h : P ∈ splitSigned I) : P.hi ≤ -1 ∨ 0 ≤ P.lo := by
  simp only [splitSigned, List.mem_append] at h
  rcases h with h | h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inl (Int.min_le_right _ _)
    · simp at h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inr (Int.le_max_right _ _)
    · simp at h

theorem splitSigned_nonempty {I : Itv} (hI : I.lo ≤ I.hi) : ∀ i ∈ splitSigned I, i.lo ≤ i.hi := by
  intro i h
  simp only [splitSigned, List.mem_append] at h
  rcases h with h | h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Int.le_min.mpr ⟨hI, by assumption⟩
    · simp at h
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact Int.max_le.mpr ⟨hI, by assumption⟩
    · simp at h

/-- A value in I lies in a part of I's split. -/
theorem mem_splitSigned {I : Itv} {x : Int} (hx : I.mem x = true) : ∃ P ∈ splitSigned I, P.mem x = true := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hx
  by_cases hn : x ≤ -1
  · refine ⟨⟨I.lo, min I.hi (-1)⟩, ?_, Itv.mem_iff.mpr ⟨h1, Int.le_min.mpr ⟨h2, hn⟩⟩⟩
    simp only [splitSigned, List.mem_append]
    left
    rw [ite_eq_left (by omega)]
    exact List.mem_singleton_self _
  · refine ⟨⟨max I.lo 0, I.hi⟩, ?_, Itv.mem_iff.mpr ⟨Int.max_le.mpr ⟨h1, by omega⟩, h2⟩⟩
    simp only [splitSigned, List.mem_append]
    right
    rw [ite_eq_left (by omega)]
    exact List.mem_singleton_self _

/-- A shift amount b <= K - 1 in J lies in s, the interval the shifts' hulls
read. -/
theorem mem_shiftItv {t : IntTy} {J : Itv} {b : Nat} (hJ : J.mem (b : Int) = true) (hb : b + 1 ≤ t.bits) :
    (shiftItv t J).mem (b : Int) = true := by
  unfold shiftItv
  split
  · exact hJ
  · exact Itv.mem_iff.mpr ⟨show (0 : Int) ≤ (b : Int) by omega, show (b : Int) ≤ (t.bits : Int) - 1 by omega⟩

theorem shiftItv_nonempty {t : IntTy} {J : Itv} (hJ : J.lo ≤ J.hi) :
    ∀ i ∈ [shiftItv t J], i.lo ≤ i.hi := by
  apply singleton_nonempty
  unfold shiftItv
  split
  · exact hJ
  · show (0 : Int) ≤ (t.bits : Int) - 1
    have : 1 ≤ t.bits := by cases t <;> decide
    omega

/-! ### Each hull's expression -/

theorem mono_mul (ps qs : List Itv) : MonotoneOnParts (fun xs => arg xs 0 * arg xs 1) [ps, qs] := by
  apply monotoneOnParts2 (g := fun x y => x * y)
  · intro P _ v _
    by_cases hv : 0 ≤ v
    · left
      intro x y _ _ hxy
      exact Int.mul_le_mul_of_nonneg_right hxy hv
    · right
      intro x y _ _ hxy
      show y * v ≤ x * v
      have := Int.mul_le_mul_of_nonneg_right hxy (show 0 ≤ -v by omega)
      simp only [Int.mul_neg] at this
      omega
  · intro Q _ u _
    by_cases hu : 0 ≤ u
    · left
      intro x y _ _ hxy
      exact Int.mul_le_mul_of_nonneg_left hxy hu
    · right
      intro x y _ _ hxy
      show u * y ≤ u * x
      have := Int.mul_le_mul_of_nonneg_left hxy (show 0 ≤ -u by omega)
      simp only [Int.neg_mul] at this
      omega

theorem mono_div (ps : List Itv) (J : Itv) :
    MonotoneOnParts (fun xs => divValue (arg xs 0) (arg xs 1)) [ps, splitDivisor J] := by
  apply monotoneOnParts2 (g := divValue)
  · intro P _ v hv
    obtain ⟨Q, hQ, hvQ⟩ := hv
    obtain ⟨hv1, hv2⟩ := Itv.mem_iff.mp hvQ
    rcases splitDivisor_part hQ with hp | hp
    · left
      intro x y _ _ hxy
      exact tquot_mono_left (by omega) hxy
    · right
      intro x y _ _ hxy
      exact tquot_anti_left (by omega) hxy
  · intro Q hQ u _
    have hp := splitDivisor_part hQ
    have side : ∀ x y, Q.mem x = true → Q.mem y = true → 1 ≤ x ∨ y ≤ -1 := by
      intro x y hx hy
      obtain ⟨hx1, _⟩ := Itv.mem_iff.mp hx
      obtain ⟨_, hy2⟩ := Itv.mem_iff.mp hy
      omega
    by_cases hu : 0 ≤ u
    · right
      intro x y hx hy hxy
      exact (tquot_mono_right (side x y hx hy) hxy).1 hu
    · left
      intro x y hx hy hxy
      exact (tquot_mono_right (side x y hx hy) hxy).2 (by omega)

theorem mono_abs (I : Itv) : MonotoneOnParts (fun xs => (((arg xs 0).natAbs : Nat) : Int)) [splitSigned I] := by
  apply monotoneOnParts1 (g := fun x => ((x.natAbs : Nat) : Int))
  intro P hP
  rcases splitSigned_part hP with hp | hp
  · right
    intro x y hx hy hxy
    obtain ⟨_, hx2⟩ := Itv.mem_iff.mp hx
    obtain ⟨_, hy2⟩ := Itv.mem_iff.mp hy
    show ((y.natAbs : Nat) : Int) ≤ ((x.natAbs : Nat) : Int)
    rw [natAbs_of_neg' (by omega), natAbs_of_neg' (by omega)]
    omega
  · left
    intro x y hx hy hxy
    obtain ⟨hx1, _⟩ := Itv.mem_iff.mp hx
    obtain ⟨hy1, _⟩ := Itv.mem_iff.mp hy
    show ((x.natAbs : Nat) : Int) ≤ ((y.natAbs : Nat) : Int)
    rw [natAbs_of_nonneg' (by omega), natAbs_of_nonneg' (by omega)]
    exact hxy

theorem mono_shl (ps qs : List Itv) :
    MonotoneOnParts (fun xs => arg xs 0 * 2 ^ (arg xs 1).toNat) [ps, qs] := by
  apply monotoneOnParts2 (g := fun x s => x * 2 ^ s.toNat)
  · intro P _ v _
    left
    intro x y _ _ hxy
    show x * 2 ^ v.toNat ≤ y * 2 ^ v.toNat
    rw [intPow_cast]
    exact Int.mul_le_mul_of_nonneg_right hxy (Int.ofNat_le.mpr (Nat.zero_le _))
  · intro Q _ u _
    have key : ∀ x y : Int, x ≤ y → ((2 ^ x.toNat : Nat) : Int) ≤ ((2 ^ y.toNat : Nat) : Int) :=
      fun x y h => Int.ofNat_le.mpr (two_pow_le_two_pow (by first | exact Int.toNat_le_toNat h | omega))
    by_cases hu : 0 ≤ u
    · left
      intro x y _ _ hxy
      show u * 2 ^ x.toNat ≤ u * 2 ^ y.toNat
      rw [intPow_cast, intPow_cast]
      exact Int.mul_le_mul_of_nonneg_left (key x y hxy) hu
    · right
      intro x y _ _ hxy
      show u * 2 ^ y.toNat ≤ u * 2 ^ x.toNat
      rw [intPow_cast, intPow_cast]
      have := Int.mul_le_mul_of_nonneg_left (key x y hxy) (show 0 ≤ -u by omega)
      simp only [Int.neg_mul] at this
      omega

theorem mono_shr (ps qs : List Itv) :
    MonotoneOnParts (fun xs => fdivNat (arg xs 0) (2 ^ (arg xs 1).toNat)) [ps, qs] := by
  apply monotoneOnParts2 (g := fun x s => fdivNat x (2 ^ s.toNat))
  · intro P _ v _
    left
    intro x y _ _ hxy
    exact fdivNat_mono_left _ hxy
  · intro Q _ u _
    have key : ∀ x y : Int, x ≤ y → 2 ^ x.toNat ≤ 2 ^ y.toNat :=
      fun x y h => two_pow_le_two_pow (by first | exact Int.toNat_le_toNat h | omega)
    by_cases hu : 0 ≤ u
    · right
      intro x y _ _ hxy
      exact (fdivNat_mono_right (one_le_two_pow _) (key x y hxy)).1 hu
    · left
      intro x y _ _ hxy
      exact (fdivNat_mono_right (one_le_two_pow _) (key x y hxy)).2 (by omega)

/-- The hull of a * 2^s at a = 1 holds 2^b, b a shift amount the parts hold. -/
theorem shl_one_mem (hc : CornerHullExact) {t : IntTy} {pc : FactCtx} {i : Itv} {k : Nat}
    (h1 : (iv pc 0).mem 1 = true) (hk1 : (iv pc 1).mem (k : Int) = true) (hkb : k + 1 ≤ t.bits)
    (hH : shlHull t pc = some i) : i.mem ((2 ^ k : Nat) : Int) = true := by
  have hm : i.mem (1 * 2 ^ ((k : Int).toNat)) = true :=
    hull_mem2 hc (g := fun a s => a * 2 ^ s.toNat) (mono_shl _ _) (singleton_nonempty (Itv.lo_le_hi h1))
      (shiftItv_nonempty (Itv.lo_le_hi hk1)) hH (List.mem_singleton_self _) (List.mem_singleton_self _)
      h1 (mem_shiftItv hk1 hkb)
  rw [intPow_toNat, Int.one_mul] at hm
  exact hm

/-- The operand 1_T of ishl(1_T, b) lies in its interval [1, 1]. -/
theorem pc_one_mem (c : FactCtx) (J : Itv) : (iv { c with itvs := [some ⟨1, 1⟩, some J] } 0).mem 1 = true := by
  first
    | rfl
    | exact Itv.mem_iff.mpr ⟨Int.le_refl 1, Int.le_refl 1⟩
    | simp [iv, FactCtx.itv, Itv.mem]

/-! ## Small facts the rows' facts read -/

theorem toNat_cast (k : Nat) : ((k : Int)).toNat = k := by simp

theorem le_natAbs' (a : Int) : a ≤ ((a.natAbs : Nat) : Int) := by
  by_cases h : 0 ≤ a
  · rw [natAbs_of_nonneg' h]
    exact Int.le_refl a
  · rw [natAbs_of_neg' (by omega)]
    omega

theorem one_mem (t : IntTy) : t.mem 1 = true := by
  have h1 := lo_le_zero t
  have h2 := one_le_hi t
  exact IntTy.mem_iff.mpr ⟨by omega, h2⟩

/-- 2^b, b <= K - 1, is a value of an unsigned T. -/
theorem pow_mem_unsigned {t : IntTy} {k : Nat} (hs : t.signed = false) (hkb : k + 1 ≤ t.bits) :
    t.mem ((2 ^ k : Nat) : Int) = true := by
  apply IntTy.mem_iff.mpr
  rw [lo_of_unsigned hs, hi_of_unsigned hs]
  have h1 : ((2 ^ k : Nat) : Int) < ((2 ^ t.bits : Nat) : Int) := Int.ofNat_lt.mpr (two_pow_lt_bits hkb)
  have h0 : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.ofNat_le.mpr (Nat.zero_le _)
  exact ⟨h0, by omega⟩

/-- 2^b, b <= K - 1, lies in [1, 2^(K - 1)], the interval `ishr`'s facts read
for P where the hull of P has none. -/
theorem pow_mem_default {t : IntTy} {k : Nat} (hkb : k + 1 ≤ t.bits) :
    (⟨1, 2 ^ (t.bits - 1)⟩ : Itv).mem ((2 ^ k : Nat) : Int) = true := by
  apply Itv.mem_iff.mpr
  have h1 := one_le_two_pow k
  have h2 : 2 ^ k ≤ 2 ^ (t.bits - 1) := two_pow_le_two_pow (by omega)
  refine ⟨?_, ?_⟩
  · show (1 : Int) ≤ ((2 ^ k : Nat) : Int)
    first | exact Int.ofNat_le.mpr h1 | omega
  · show ((2 ^ k : Nat) : Int) ≤ (2 : Int) ^ (t.bits - 1)
    rw [intPow_cast]
    exact Int.ofNat_le.mpr h2

theorem divDomain_ne {t : IntTy} {a b : Int} (hd : divDomain t a b = true) : b ≠ 0 := by
  intro h
  subst h
  simp [divDomain] at hd

theorem divDomain_unsigned {t : IntTy} {a b : Int} (hs : t.signed = false) (hb : b ≠ 0) :
    divDomain t a b = true := by
  simp [divDomain, hs, hb]

/-- floor(a / d) is the truncating quotient at a >= 0. -/
theorem fdivNat_eq_tquot {a : Int} (d : Nat) (ha : 0 ≤ a) : fdivNat a d = tquot a (d : Int) := by
  have e1 : a.toNat = a.natAbs := by
    have h1 := Int.toNat_of_nonneg ha
    have h2 := natAbs_of_nonneg' ha
    omega
  have e2 : ((d : Int)).natAbs = d := by simp
  rw [fdivNat_of_nonneg d ha, (tquot_of_signs a d).1 ha (by omega), e1, e2]

/-- An operand the state holds as one value has that value's interval. -/
theorem constInt?_itv {c : FactCtx} {i : Nat} {k : Int} (h : c.constInt? i = some k) :
    c.itv i = ⟨k, k⟩ := by
  cases hc : c.itvs[i]? with
  | none => simp [FactCtx.constInt?, hc] at h
  | some o =>
    cases o with
    | none => simp [FactCtx.constInt?, hc] at h
    | some v =>
      obtain ⟨lo, hi⟩ := v
      simp only [FactCtx.constInt?, hc] at h
      simp only [FactCtx.itv, hc]
      by_cases hl : lo = hi
      · subst hl
        simp at h
        rw [h]
      · simp [hl] at h

theorem const_eq {c : FactCtx} {i : Nat} {k z : Int} (h : c.constInt? i = some k)
    (hz : (iv c i).mem z = true) : z = k := by
  have e := constInt?_itv h
  unfold iv at hz
  rw [e] at hz
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hz
  have h1' : k ≤ z := h1
  have h2' : z ≤ k := h2
  omega

/-- abs(b) is at most D, the greater abs of the ends of b's interval. -/
theorem natAbs_le_remD {J : Itv} {y : Int} (hy : J.mem y = true) : ((y.natAbs : Nat) : Int) ≤ remD J := by
  obtain ⟨h1, h2⟩ := Itv.mem_iff.mp hy
  have hl : ((J.lo.natAbs : Nat) : Int) ≤ remD J := by
    unfold remD
    first | exact Int.le_max_left _ _ | exact Int.ofNat_le.mpr (Nat.le_max_left _ _) | omega
  have hh : ((J.hi.natAbs : Nat) : Int) ≤ remD J := by
    unfold remD
    first | exact Int.le_max_right _ _ | exact Int.ofNat_le.mpr (Nat.le_max_right _ _) | omega
  by_cases hy0 : 0 ≤ y
  · rw [natAbs_of_nonneg' hy0]
    rw [natAbs_of_nonneg' (show 0 ≤ J.hi by omega)] at hh
    omega
  · rw [natAbs_of_neg' (by omega)]
    rw [natAbs_of_neg' (show J.lo < 0 by omega)] at hl
    omega

/-! ## A substitution of no names -/

mutual
/-- A term with no name replaced is itself. -/
theorem term_subst_nil : ∀ tm : Term, tm.substMany [] = tm
  | .lit _ _ _ => rfl
  | .name _ => rfl
  | .entry a => congrArg Term.entry (term_subst_nil a)
  | .field a f => congrArg (fun u => Term.field u f) (term_subst_nil a)
  | .payload a v f => congrArg (fun u => Term.payload u v f) (term_subst_nil a)
  | .deref a => congrArg Term.deref (term_subst_nil a)
  | .index a i =>
    (congr (congrArg Term.index (term_subst_nil a)) (term_subst_nil i) :
      Term.index (a.substMany []) (i.substMany []) = Term.index a i)
  | .measure a k => congrArg (fun u => Term.measure u k) (term_subst_nil a)
  | .row r tys args => congrArg (Term.row r tys) (terms_subst_nil args)
  | .add a b =>
    (congr (congrArg Term.add (term_subst_nil a)) (term_subst_nil b) :
      Term.add (a.substMany []) (b.substMany []) = Term.add a b)
  | .sub a b =>
    (congr (congrArg Term.sub (term_subst_nil a)) (term_subst_nil b) :
      Term.sub (a.substMany []) (b.substMany []) = Term.sub a b)
  | .mul a b =>
    (congr (congrArg Term.mul (term_subst_nil a)) (term_subst_nil b) :
      Term.mul (a.substMany []) (b.substMany []) = Term.mul a b)

theorem terms_subst_nil : ∀ ts : Terms, Terms.substMany [] ts = ts
  | .nil => rfl
  | .cons a r =>
    (congr (congrArg Terms.cons (term_subst_nil a)) (terms_subst_nil r) :
      Terms.cons (a.substMany []) (Terms.substMany [] r) = Terms.cons a r)
end

theorem rel_subst_nil : ∀ r : Rel, r.substMany [] = r
  | .truth1 k a => congrArg (Rel.truth1 k) (rel_subst_nil a)
  | .truth2 k a b =>
    (congr (congrArg (Rel.truth2 k) (rel_subst_nil a)) (rel_subst_nil b) :
      Rel.truth2 k (a.substMany []) (b.substMany []) = Rel.truth2 k a b)
  | .cmp op a b =>
    (congr (congrArg (Rel.cmp op) (term_subst_nil a)) (term_subst_nil b) :
      Rel.cmp op (a.substMany []) (b.substMany []) = Rel.cmp op a b)
  | .defined q a b =>
    (congr (congrArg (Rel.defined q) (term_subst_nil a)) (term_subst_nil b) :
      Rel.defined q (a.substMany []) (b.substMany []) = Rel.defined q a b)
  | .isV a neg v => congrArg (fun u => Rel.isV u neg v) (term_subst_nil a)
  | .unchanged a => congrArg Rel.unchanged (term_subst_nil a)
  | .paired a b =>
    (congr (congrArg Rel.paired (term_subst_nil a)) (term_subst_nil b) :
      Rel.paired (a.substMany []) (b.substMany []) = Rel.paired a b)
  | .bare a => congrArg Rel.bare (term_subst_nil a)

theorem fact_subst_nil : ∀ f : ResultFact, f.substMany [] = f
  | .plain r => congrArg ResultFact.plain (rel_subst_nil r)
  | .whenC c f => congrArg (ResultFact.whenC c) (fact_subst_nil f)
  | .whenG g f =>
    (congr (congrArg ResultFact.whenG (rel_subst_nil g)) (fact_subst_nil f) :
      ResultFact.whenG (g.substMany []) (f.substMany []) = ResultFact.whenG g f)
  | .family f => congrArg ResultFact.family (funext fun j => fact_subst_nil (f j))
  | .onOk f => congrArg ResultFact.onOk (fact_subst_nil f)

/-! ## The substitutions the rows' facts make -/

theorem str_a_r : ("a" == "r") = false := by first | decide | rfl | simp
theorem str_b_r : ("b" == "r") = false := by first | decide | rfl | simp
theorem str_a_b : ("a" == "b") = false := by first | decide | rfl | simp
theorem str_b_a : ("b" == "a") = false := by first | decide | rfl | simp
theorem str_a_r' : ("a" != "r") = true := by first | decide | rfl | simp
theorem str_b_r' : ("b" != "r") = true := by first | decide | rfl | simp

theorem subst_rLe (m : List (String × Term)) (a b : Term) :
    Rel.substMany m (rLe a b) = rLe (a.substMany m) (b.substMany m) := rfl

theorem subst_rEq (m : List (String × Term)) (a b : Term) :
    Rel.substMany m (rEq a b) = rEq (a.substMany m) (b.substMany m) := rfl

theorem subst_rAnd (m : List (String × Term)) (p q : Rel) :
    Rel.substMany m (rAnd p q) = rAnd (p.substMany m) (q.substMany m) := rfl

theorem subst_rNonneg (m : List (String × Term)) (a : Term) :
    Rel.substMany m (rNonneg a) = rNonneg (a.substMany m) := rfl

theorem subst_tK (m : List (String × Term)) (z : Int) : Term.substMany m (tK z) = tK z := rfl

theorem subst_row2 (m : List (String × Term)) (r : String) (a b : Term) :
    Term.substMany m (.row r [] (.cons a (.cons b .nil))) =
      .row r [] (.cons (a.substMany m) (.cons (b.substMany m) .nil)) := rfl

theorem subst_r_cons (Q : Term) (m : List (String × Term)) : Term.substMany (("r", Q) :: m) tR = Q := by
  first | rfl | simp [Term.substMany, tR, List.lookup]

theorem subst_a_r (Q : Term) : Term.substMany [("r", Q)] (tOpd 0) = tOpd 0 := by
  first | rfl | simp [Term.substMany, tOpd, opdName, List.lookup, str_a_r]

theorem subst_b_r (Q : Term) : Term.substMany [("r", Q)] (tOpd 1) = tOpd 1 := by
  first | rfl | simp [Term.substMany, tOpd, opdName, List.lookup, str_b_r]

theorem subst_a_rb (Q P : Term) : Term.substMany [("r", Q), ("b", P)] (tOpd 0) = tOpd 0 := by
  first | rfl | simp [Term.substMany, tOpd, opdName, List.lookup, str_a_r, str_a_b]

theorem subst_b_rb (Q P : Term) : Term.substMany [("r", Q), ("b", P)] (tOpd 1) = P := by
  first | rfl | simp [Term.substMany, tOpd, opdName, List.lookup, str_b_r]

/-! ## Applying the rows the facts name -/

theorem int2?_val {t : IntTy} {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    int2? [t.val x, t.val y] = some (t, x, y) := by
  simp [int2?, IntTy.val, IntTy.ofShape?_self, hx, hy]

theorem int1?_val {t : IntTy} {x : Int} (hx : t.mem x = true) : int1? [t.val x] = some (t, x) := by
  simp [int1?, IntTy.val, IntTy.ofShape?_self, hx]

theorem sint1?_val {t : IntTy} {x : Int} (hs : t.signed = true) (hx : t.mem x = true) :
    sint1? [t.val x] = some (t, x) := by
  simp [sint1?, int1?_val hx, hs]

theorem intShift?_val {t : IntTy} {x : Int} {k : Nat} (hx : t.mem x = true)
    (hk : IntTy.u32.mem (k : Int) = true) : intShift? [t.val x, IntTy.u32.val (k : Int)] = some (t, x, k) := by
  have e1 : IntTy.u32.val (k : Int) = Owned.int 32 false (k : Int) := rfl
  have e2 : t.val x = Owned.int t.bits t.signed x := rfl
  rw [e1, e2]
  first
    | (simp [intShift?, IntTy.ofShape?_self, hx, hk]; done)
    | (simp [intShift?, IntTy.ofShape?_self, hx, hk, toNat_cast]; done)
    | (simp only [intShift?, IntTy.ofShape?_self, hx, hk, Bool.and_self, ↓reduceIte, toNat_cast])

theorem eval_of {row : ScalarRow} {nr : NanRule} {o : Op} {targs : List Ty} {vs : List Owned} {d : row.In}
    (hd : row.decode o targs vs = some d) (hdom : row.domain o d = true) :
    row.eval nr o targs vs = some (row.valueAt nr o d) := by
  simp [ScalarRow.eval, hd, hdom]

theorem apply_mul (nr : NanRule) (targs : List Ty) {t : IntTy} {x y : Int} (hx : t.mem x = true)
    (hy : t.mem y = true) (hxy : t.mem (x * y) = true) :
    Op.apply nr .mul targs [t.val x, t.val y] = some (t.val (x * y)) := by
  rw [Op.apply_single rows_mul]
  exact eval_of (row := rowMul) (d := ((t, x, y) : IntTy × Int × Int)) (int2?_val hx hy) hxy

theorem apply_div (nr : NanRule) (targs : List Ty) {t : IntTy} {x y : Int} (hx : t.mem x = true)
    (hy : t.mem y = true) (hd : divDomain t x y = true) :
    Op.apply nr .div targs [t.val x, t.val y] = some (t.val (tquot x y)) := by
  rw [Op.apply_single rows_div]
  exact eval_of (row := rowDiv) (d := ((t, x, y) : IntTy × Int × Int)) (int2?_val hx hy) hd

theorem apply_ishl (nr : NanRule) (targs : List Ty) {t : IntTy} {x : Int} {k : Nat} (hx : t.mem x = true)
    (hk : IntTy.u32.mem (k : Int) = true) (hkb : k + 1 ≤ t.bits) :
    Op.apply nr .ishl targs [t.val x, IntTy.u32.val (k : Int)] = some (t.val (ishlValue t x k)) := by
  rw [Op.apply_single rows_ishl]
  exact eval_of (row := rowIshl) (d := ((t, x, k) : IntTy × Int × Nat)) (intShift?_val hx hk)
    (decide_eq_true hkb)

theorem apply_defined2 {q : Op} (hq : q.rows = [rowDefined2]) (nr : NanRule) (targs : List Ty) {t : IntTy}
    {x y : Int} (hx : t.mem x = true) (hy : t.mem y = true) :
    Op.apply nr q targs [t.val x, t.val y] = some (Owned.bool (exactDomain q.exactOf t x y)) := by
  rw [Op.apply_single hq]
  exact eval_of (row := rowDefined2) (d := ((t, x, y) : IntTy × Int × Int)) (int2?_val hx hy) rfl

theorem apply_defined1 {q : Op} (hq : q.rows = [rowDefined1]) (nr : NanRule) (targs : List Ty) {t : IntTy}
    {x : Int} (hs : t.signed = true) (hx : t.mem x = true) :
    Op.apply nr q targs [t.val x] = some (Owned.bool (unaryDomain t x)) := by
  rw [Op.apply_single hq]
  exact eval_of (row := rowDefined1) (d := ((t, x) : IntTy × Int)) (sint1?_val hs hx) rfl

theorem spell_mul : OpFamily.ofSpelling? "*" = some (.op .mul) := by
  first | decide +kernel | decide | rfl
theorem spell_div : OpFamily.ofSpelling? "/" = some (.op .div) := by
  first | decide +kernel | decide | rfl
theorem spell_ishl : OpFamily.ofSpelling? "ishl" = some (.op .ishl) := by
  first | decide +kernel | decide | rfl
theorem spell_addDefined : OpFamily.ofSpelling? (Op.add.spelling ++ "defined") = some (.op .addDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_subDefined : OpFamily.ofSpelling? (Op.sub.spelling ++ "defined") = some (.op .subDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_mulDefined : OpFamily.ofSpelling? (Op.mul.spelling ++ "defined") = some (.op .mulDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_divDefined : OpFamily.ofSpelling? (Op.div.spelling ++ "defined") = some (.op .divDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_remDefined : OpFamily.ofSpelling? (Op.rem.spelling ++ "defined") = some (.op .remDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_inegDefined : OpFamily.ofSpelling? "ineg.defined" = some (.op .inegDefined) := by
  first | decide +kernel | decide | rfl
theorem spell_iabsDefined : OpFamily.ofSpelling? "iabs.defined" = some (.op .iabsDefined) := by
  first | decide +kernel | decide | rfl

theorem select_div (inv : Inventory) (t : IntTy) :
    Op.select? inv [] .div [] [t.ty, t.ty] = some (rowDiv, t.ty) := by
  unfold Op.select?
  rw [rows_div]
  cases t <;> rfl

theorem select_ishl (inv : Inventory) (t : IntTy) :
    Op.select? inv [] .ishl [] [t.ty, IntTy.u32.ty] = some (rowIshl, t.ty) := by
  unfold Op.select?
  rw [rows_ishl]
  cases t <;> rfl

/-- The Result type a row whose Operand types cell is `admitsInt2 res`
admits two operands with. -/
theorem admitsInt2_res (res : Ty → Ty) (row : ScalarRow) (hrow : row.admits = admitsInt2 res)
    {inv : Inventory} {ctx : List Bound} {o : Op} {targs : List Ty} {u w rt : Ty}
    (h : row.admits inv ctx o targs [u, w] = some rt) : rt = res u := by
  rw [hrow] at h
  simp only [admitsInt2] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem admitsSigned1_res (res : Ty → Ty) (row : ScalarRow) (hrow : row.admits = admitsSigned1 res)
    {inv : Inventory} {ctx : List Bound} {o : Op} {targs : List Ty} {u rt : Ty}
    (h : row.admits inv ctx o targs [u] = some rt) : rt = res u := by
  rw [hrow] at h
  simp only [admitsSigned1] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem admitsShift_res (res : Ty → Ty) (row : ScalarRow) (hrow : row.admits = admitsShift res)
    {inv : Inventory} {ctx : List Bound} {o : Op} {targs : List Ty} {u w rt : Ty}
    (h : row.admits inv ctx o targs [u, w] = some rt) : rt = res u := by
  rw [hrow] at h
  simp only [admitsShift] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-! ## An application's environment -/

theorem lookup_r (tys : List Ty) (vs : List Owned) (rt : Ty) (r : Owned) :
    List.lookup "r" (appEnv tys vs rt r) = some (r, rt) := by
  unfold appEnv
  simp [List.lookup]

theorem lookup_a2 (u w rt : Ty) (x y r : Owned) : List.lookup "a" (appEnv [u, w] [x, y] rt r) = some (x, u) := by
  rw [appEnv_two]
  simp [List.lookup, str_a_r]

theorem lookup_b2 (u w rt : Ty) (x y r : Owned) : List.lookup "b" (appEnv [u, w] [x, y] rt r) = some (y, w) := by
  rw [appEnv_two]
  simp [List.lookup, str_b_r, str_b_a]

theorem lookup_a1 (u rt : Ty) (x r : Owned) : List.lookup "a" (appEnv [u] [x] rt r) = some (x, u) := by
  rw [appEnv_one]
  simp [List.lookup, str_a_r]

/-- On the edge that selects `Ok`, r is the payload, of the `Ok` type. -/
theorem okEnv_appEnv2 (u w T E : Ty) (x y W z : Owned) :
    okEnv (appEnv [u, w] [x, y] (Ty.result T E) W) z = appEnv [u, w] [x, y] T z := by
  rw [appEnv_two, appEnv_two]
  first
    | rfl
    | simp [okEnv, List.lookup, List.filter, Ty.result, Ty.prelude, str_a_r', str_b_r']

theorem okEnv_appEnv1 (u T E : Ty) (x W z : Owned) :
    okEnv (appEnv [u] [x] (Ty.result T E) W) z = appEnv [u] [x] T z := by
  rw [appEnv_one, appEnv_one]
  first
    | rfl
    | simp [okEnv, List.lookup, List.filter, Ty.result, Ty.prelude, str_a_r']

/-- A checked row's value is `Ok(value: a)` only where its condition holds. -/
theorem ok_of_checked {cond : Bool} {a z e : Owned}
    (h : (if cond then okValue a else errValue e) = okValue z) : cond = true ∧ z = a := by
  cases cond
  · simp [okValue, errValue] at h
  · refine ⟨rfl, ?_⟩
    simp [okValue] at h
    exact h.symm

theorem ok_of_checkedDiv {c1 c2 : Bool} {a z e1 e2 : Owned}
    (h : (if c1 then errValue e1 else if !c2 then errValue e2 else okValue a) = okValue z) :
    c2 = true ∧ z = a := by
  cases c1
  · cases c2
    · simp [okValue, errValue] at h
    · refine ⟨rfl, ?_⟩
      simp [okValue] at h
      exact h.symm
  · simp [okValue, errValue] at h

/-! ## A term's value and type in an application's environment -/

/-- A term's integer value in an environment's frame. -/
def EvalInt (inv : Inventory) (n : NanRule) (lay : Layouts) (env : FactEnv) (tm : Term) (z : Int) : Prop :=
  evalVal (factSetting inv [] n lay) (factFrame inv [] n lay env) tm = some (.int z)

/-- A term's type in an environment's frame. -/
def TypeIs (inv : Inventory) (n : NanRule) (lay : Layouts) (env : FactEnv) (tm : Term) (ty : Ty) : Prop :=
  typeOf (factSetting inv [] n lay) (factFrame inv [] n lay env).tyOf tm = some ty

/-- The environment of a shift's application. -/
abbrev shiftEnv (t : IntTy) (x : Int) (k : Nat) (z : Int) : FactEnv :=
  appEnv [t.ty, Ty.u32] [t.val x, IntTy.u32.val (k : Int)] t.ty (t.val z)

/-- ishl(1_T, b), the power of two `ishr`'s facts name. -/
def shrP (t : IntTy) : Term := .row "ishl" [] (.cons (tOne t) (.cons (tOpd 1) .nil))

/-- a / ishl(1_T, b), which `ishr`'s value is at an unsigned T. -/
def shrQ (t : IntTy) : Term := .row "/" [] (.cons (tOpd 0) (.cons (shrP t) .nil))

/-- a / b, the quotient `%`'s facts name. -/
def divTerm : Term := .row "/" [] (.cons (tOpd 0) (.cons (tOpd 1) .nil))

/-! ### Row terms in any setting

Stated over any setting, so that each side of an equation has the setting's
type of types, and the factSetting instances below meet them by
unification. -/

section Setting

variable {σ : RelSetting}

theorem typesOf_two {tyOf : String → Option σ.Ty} {a b : Term} {u w : σ.Ty}
    (ha : typeOf σ tyOf a = some u) (hb : typeOf σ tyOf b = some w) :
    typesOf σ tyOf (.cons a (.cons b .nil)) = some [u, w] := by
  simp only [typesOf, ha, hb]

theorem typesOf_one {tyOf : String → Option σ.Ty} {a : Term} {u : σ.Ty}
    (ha : typeOf σ tyOf a = some u) : typesOf σ tyOf (.cons a .nil) = some [u] := by
  simp only [typesOf, ha]

theorem evalVals_two {f : RelFrame σ} {a b : Term} {v w : Val}
    (ha : evalVal σ f a = some v) (hb : evalVal σ f b = some w) :
    evalVals σ f (.cons a (.cons b .nil)) = some [v, w] := by
  simp only [evalVals, ha, hb]

theorem evalVals_one {f : RelFrame σ} {a : Term} {v : Val} (ha : evalVal σ f a = some v) :
    evalVals σ f (.cons a .nil) = some [v] := by
  simp only [evalVals, ha]

theorem mapM_named_nil : ([] : List String).mapM σ.named = some [] := rfl

/-- A row term with no written type arguments has the row's value at its
operands' types and values. -/
theorem evalVal_row_nil {f : RelFrame σ} {r : String} {args : Terms} {ats : List σ.Ty} {vs : List Val}
    (ht : typesOf σ f.tyOf args = some ats) (hv : evalVals σ f args = some vs) :
    evalVal σ f (.row r [] args) = σ.rowValue r [] ats vs := by
  simp only [evalVal, mapM_named_nil, ht, hv]

/-- A row term with no written type arguments has the row's type at its
operands' types. -/
theorem typeOf_row_nil {tyOf : String → Option σ.Ty} {r : String} {args : Terms} {ats : List σ.Ty}
    (ht : typesOf σ tyOf args = some ats) : typeOf σ tyOf (.row r [] args) = σ.rowType r [] ats := by
  simp only [typeOf, mapM_named_nil, ht]

theorem bool?_true : (Owned.bool true).bool? = some true := by
  first | rfl | decide | simp [Owned.bool?, Owned.bool, eqValue, eqParts]

/-- A domain query whose value is `true` holds. -/
theorem evalQuery_true {f : RelFrame σ} {q : String} {tys : List σ.Ty} {args : Terms} {ats : List σ.Ty}
    {vs : List Val} (ht : typesOf σ f.tyOf args = some ats) (hv : evalVals σ f args = some vs)
    (hq : σ.rowValue q tys ats vs = some (.other (Owned.bool true))) :
    evalQuery σ f q tys args = some true := by
  simp only [evalQuery, ht, hv, hq]
  all_goals exact bool?_true

/-- An infix domain atom is its query at its left operand's type. -/
theorem evalRel_defined {f : RelFrame σ} {q : String} {a b : Term} {u : σ.Ty}
    (ht : typeOf σ f.tyOf a = some u) :
    evalRel σ f (.defined q a b) = evalQuery σ f q [u] (.cons a (.cons b .nil)) := by
  simp only [evalRel, ht]

/-- A domain query row applied to values, with no written type arguments, is
its query. -/
theorem evalRel_bare_row_nil {f : RelFrame σ} {q : String} {args : Terms} (hq : σ.rowQuery q = true) :
    evalRel σ f (.bare (.row q [] args)) = evalQuery σ f q [] args := by
  simp only [evalRel, mapM_named_nil]
  first | exact ite_eq_left hq | simp [hq] | rw [ite_eq_left hq]

end Setting

section Eval

variable {inv : Inventory} {n : NanRule} {lay : Layouts}

theorem factFrame_tyOf (env : FactEnv) (x : String) :
    (factFrame inv [] n lay env).tyOf x = (List.lookup x env).map (·.2) := by
  have hl := factFrame_lookup (inv := inv) (ctx := []) (n := n) (lay := lay) x env
  unfold RelFrame.tyOf
  first | rw [hl] | simp only [hl]
  cases List.lookup x env with
  | none => rfl
  | some p => rfl

theorem evalInt_name {env : FactEnv} {nm : String} {s : IntTy} {z : Int} {ty : Ty}
    (h : List.lookup nm env = some (s.val z, ty)) : EvalInt inv n lay env (.name nm) z := by
  unfold EvalInt
  rw [evalVal_name, h]
  try rfl

theorem typeIs_name {env : FactEnv} {nm : String} {w : Owned} {ty : Ty}
    (h : List.lookup nm env = some (w, ty)) : TypeIs inv n lay env (.name nm) ty := by
  unfold TypeIs
  show (factFrame inv [] n lay env).tyOf nm = some ty
  rw [factFrame_tyOf, h]
  try rfl

theorem evalInt_lit (env : FactEnv) (b : Nat) (s : Bool) (z : Int) : EvalInt inv n lay env (.lit b s z) z := by
  unfold EvalInt
  first | rfl | simp [evalVal]

theorem typeIs_lit (env : FactEnv) (b : Nat) (s : Bool) (z : Int) :
    TypeIs inv n lay env (.lit b s z) (.int b s) := by
  unfold TypeIs
  rfl

theorem evalInt_tK (env : FactEnv) (z : Int) : EvalInt inv n lay env (tK z) z := evalInt_lit env 128 true z

theorem evalInt_add {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) : EvalInt inv n lay env (.add a b) (x + y) := by
  unfold EvalInt at ha hb ⊢
  simp [evalVal, ha, hb, Val.asInt]

theorem evalInt_sub {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) : EvalInt inv n lay env (.sub a b) (x - y) := by
  unfold EvalInt at ha hb ⊢
  simp [evalVal, ha, hb, Val.asInt]

theorem evalInt_mul {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) : EvalInt inv n lay env (.mul a b) (x * y) := by
  unfold EvalInt at ha hb ⊢
  simp [evalVal, ha, hb, Val.asInt]

theorem ev_r {tys : List Ty} {vs : List Owned} {rt : Ty} {s : IntTy} {z : Int} :
    EvalInt inv n lay (appEnv tys vs rt (s.val z)) tR z :=
  evalInt_name (lookup_r tys vs rt (s.val z))

theorem ty_r {tys : List Ty} {vs : List Owned} {rt : Ty} {r : Owned} :
    TypeIs inv n lay (appEnv tys vs rt r) tR rt :=
  typeIs_name (lookup_r tys vs rt r)

theorem ev_a2 {u w rt : Ty} {s : IntTy} {x : Int} {y r : Owned} :
    EvalInt inv n lay (appEnv [u, w] [s.val x, y] rt r) (tOpd 0) x :=
  evalInt_name (lookup_a2 u w rt (s.val x) y r)

theorem ty_a2 {u w rt : Ty} {x y r : Owned} : TypeIs inv n lay (appEnv [u, w] [x, y] rt r) (tOpd 0) u :=
  typeIs_name (lookup_a2 u w rt x y r)

theorem ev_b2 {u w rt : Ty} {s : IntTy} {x : Owned} {y : Int} {r : Owned} :
    EvalInt inv n lay (appEnv [u, w] [x, s.val y] rt r) (tOpd 1) y :=
  evalInt_name (lookup_b2 u w rt x (s.val y) r)

theorem ty_b2 {u w rt : Ty} {x y r : Owned} : TypeIs inv n lay (appEnv [u, w] [x, y] rt r) (tOpd 1) w :=
  typeIs_name (lookup_b2 u w rt x y r)

theorem ev_a1 {u rt : Ty} {s : IntTy} {x : Int} {r : Owned} :
    EvalInt inv n lay (appEnv [u] [s.val x] rt r) (tOpd 0) x :=
  evalInt_name (lookup_a1 u rt (s.val x) r)

theorem ty_a1 {u rt : Ty} {x r : Owned} : TypeIs inv n lay (appEnv [u] [x] rt r) (tOpd 0) u :=
  typeIs_name (lookup_a1 u rt x r)

/-! ### A row applied to values -/

theorem rowValue2 {r : String} {o : Op} {targs : List Ty} {s1 s2 : IntTy} {x y : Int}
    (hr : OpFamily.ofSpelling? r = some (.op o)) :
    (factSetting inv [] n lay).rowValue r targs [s1.ty, s2.ty] [.int x, .int y] =
      (Op.apply n o targs [s1.val x, s2.val y]).map Val.ofOwned := by
  show opRowValue n r targs [s1.ty, s2.ty] [.int x, .int y] = _
  unfold opRowValue
  rw [hr]
  try rfl

theorem rowValue1 {r : String} {o : Op} {targs : List Ty} {s1 : IntTy} {x : Int}
    (hr : OpFamily.ofSpelling? r = some (.op o)) :
    (factSetting inv [] n lay).rowValue r targs [s1.ty] [.int x] =
      (Op.apply n o targs [s1.val x]).map Val.ofOwned := by
  show opRowValue n r targs [s1.ty] [.int x] = _
  unfold opRowValue
  rw [hr]
  try rfl

/-- A row term of two integer operands has the row's value at their values. -/
theorem evalInt_row2 {env : FactEnv} {r : String} {o : Op} {a b : Term} {s1 s2 : IntTy}
    {x y : Int} {w : Owned} {z : Int} (hr : OpFamily.ofSpelling? r = some (.op o))
    (ha : EvalInt inv n lay env a x) (hb : EvalInt inv n lay env b y)
    (hta : TypeIs inv n lay env a s1.ty) (htb : TypeIs inv n lay env b s2.ty)
    (hap : Op.apply n o [] [s1.val x, s2.val y] = some w) (hw : Val.ofOwned w = .int z) :
    EvalInt inv n lay env (.row r [] (.cons a (.cons b .nil))) z := by
  unfold EvalInt at ha hb ⊢
  unfold TypeIs at hta htb
  have e1 := evalVals_two ha hb
  have e2 := typesOf_two hta htb
  have e4 : (factSetting inv [] n lay).rowValue r [] [s1.ty, s2.ty] [.int x, .int y] = some (.int z) :=
    (rowValue2 (targs := []) hr).trans ((congrArg (Option.map Val.ofOwned) hap).trans (congrArg some hw))
  exact (evalVal_row_nil e2 e1).trans e4

/-- A row term of two integer operands has the type of the row they select. -/
theorem typeIs_row2 {env : FactEnv} {r : String} {o : Op} {a b : Term} {s1 s2 : IntTy}
    {row : ScalarRow} {rt : Ty} (hr : OpFamily.ofSpelling? r = some (.op o))
    (hta : TypeIs inv n lay env a s1.ty) (htb : TypeIs inv n lay env b s2.ty)
    (hs : Op.select? inv [] o [] [s1.ty, s2.ty] = some (row, rt)) :
    TypeIs inv n lay env (.row r [] (.cons a (.cons b .nil))) rt := by
  unfold TypeIs at hta htb ⊢
  have e2 := typesOf_two hta htb
  have e4 : opRowType inv [] r [] [s1.ty, s2.ty] = some rt := by
    simp [opRowType, hr, hs]
  exact (typeOf_row_nil e2).trans e4

/-! ### Relations between values -/

theorem holds_cmp {env : FactEnv} {op : Cmp} {a b : Term} {x y : Int}
    (ha : EvalInt inv n lay env a x) (hb : EvalInt inv n lay env b y) :
    relHolds inv [] n lay env (.cmp op a b) ↔ op.eval x y = true := by
  unfold EvalInt at ha hb
  unfold relHolds
  simp [evalRel, ha, hb]

theorem holds_le {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) (h : x ≤ y) : relHolds inv [] n lay env (rLe a b) :=
  (holds_cmp ha hb).mpr (by simp [Cmp.eval, h])

theorem holds_eq {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) (h : x = y) : relHolds inv [] n lay env (rEq a b) :=
  (holds_cmp ha hb).mpr (by simp [Cmp.eval, h])

theorem le_of_holds {env : FactEnv} {a b : Term} {x y : Int} (ha : EvalInt inv n lay env a x)
    (hb : EvalInt inv n lay env b y) (h : relHolds inv [] n lay env (rLe a b)) : x ≤ y := by
  have h' := (holds_cmp ha hb).mp h
  simpa [Cmp.eval] using h'

theorem nonneg_of_holds {env : FactEnv} {a : Term} {x : Int} (ha : EvalInt inv n lay env a x)
    (h : relHolds inv [] n lay env (rNonneg a)) : 0 ≤ x :=
  le_of_holds (evalInt_tK env 0) ha h

/-- An infix domain atom a `op.defined` b holds where the Domain of op holds
at the operands. -/
theorem holds_defined {env : FactEnv} {q : String} {o : Op} {t : IntTy} {x y : Int}
    (hq : OpFamily.ofSpelling? q = some (.op o)) (hrows : o.rows = [rowDefined2])
    (ha : EvalInt inv n lay env (tOpd 0) x) (hb : EvalInt inv n lay env (tOpd 1) y)
    (hta : TypeIs inv n lay env (tOpd 0) t.ty) (htb : TypeIs inv n lay env (tOpd 1) t.ty)
    (hx : t.mem x = true) (hy : t.mem y = true) (hdom : exactDomain o.exactOf t x y = true) :
    relHolds inv [] n lay env (.defined q (tOpd 0) (tOpd 1)) := by
  unfold EvalInt at ha hb
  unfold TypeIs at hta htb
  have e1 := evalVals_two ha hb
  have e2 := typesOf_two hta htb
  have e4 : (factSetting inv [] n lay).rowValue q [t.ty] [t.ty, t.ty] [.int x, .int y] =
      some (.other (Owned.bool true)) :=
    (rowValue2 (targs := [t.ty]) hq).trans
      ((congrArg (Option.map Val.ofOwned) (apply_defined2 hrows n [t.ty] hx hy)).trans
        (by rw [hdom]; all_goals rfl))
  unfold relHolds
  exact (evalRel_defined hta).trans (evalQuery_true e2 e1 e4)

/-- A domain query row applied to one operand holds where the Domain of the
row it names holds there. -/
theorem holds_bare1 {env : FactEnv} {q : String} {o : Op} {t : IntTy} {x : Int}
    (hq : OpFamily.ofSpelling? q = some (.op o)) (hquery : o.isQuery = true) (hrows : o.rows = [rowDefined1])
    (ha : EvalInt inv n lay env (tOpd 0) x) (hta : TypeIs inv n lay env (tOpd 0) t.ty)
    (hs : t.signed = true) (hx : t.mem x = true) (hdom : unaryDomain t x = true) :
    relHolds inv [] n lay env (.bare (.row q [] (.cons (tOpd 0) .nil))) := by
  unfold EvalInt at ha
  unfold TypeIs at hta
  have e1 := evalVals_one ha
  have e2 := typesOf_one hta
  have hrq : (factSetting inv [] n lay).rowQuery q = true := by
    show opRowQuery q = true
    simp [opRowQuery, hq, hquery]
  have e4 : (factSetting inv [] n lay).rowValue q [] [t.ty] [.int x] = some (.other (Owned.bool true)) :=
    (rowValue1 (targs := []) hq).trans
      ((congrArg (Option.map Val.ofOwned) (apply_defined1 hrows n [] hs hx)).trans
        (by rw [hdom]; all_goals rfl))
  unfold relHolds
  exact (evalRel_bare_row_nil hrq).trans (evalQuery_true e2 e1 e4)

/-! ### The facts of a hull, under a substitution -/

theorem hullFacts_subst_holds {env : FactEnv} {m : List (String × Term)} {t : IntTy} {H : Option Itv}
    {z : Int} (hR : EvalInt inv n lay env (Term.substMany m tR) z) (hz : t.mem z = true)
    (hin : ∀ i, H = some i → i.mem z = true) :
    ∀ g ∈ hullFacts t H, (g.substMany m).Holds inv [] n lay env := by
  intro g hg
  cases H with
  | none => simp [hullFacts] at hg
  | some i =>
    obtain ⟨h1, h2⟩ := Itv.mem_iff.mp (hin i rfl)
    obtain ⟨hm1, hm2⟩ := IntTy.mem_iff.mp hz
    simp only [hullFacts, itvFacts] at hg
    split at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp only [ResultFact.substMany, subst_rLe, subst_tK]
        exact ResultFact.holds_plain.mpr (holds_le (evalInt_tK env _) hR (intMax_le h1 hm1))
      · simp only [ResultFact.substMany, subst_rLe, subst_tK]
        exact ResultFact.holds_plain.mpr (holds_le hR (evalInt_tK env _) (le_intMin h2 hm2))
    · simp at hg

theorem hullWhen_subst_holds {env : FactEnv} {m : List (String × Term)} {t : IntTy} {cnd : Bool}
    {H : Option Itv} {z : Int} (hR : EvalInt inv n lay env (Term.substMany m tR) z)
    (hz : t.mem z = true) (hin : cnd = true → ∀ i, H = some i → i.mem z = true) :
    ∀ g ∈ hullWhen t cnd H, (g.substMany m).Holds inv [] n lay env := by
  intro g hg
  unfold hullWhen at hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  simp only [ResultFact.substMany]
  exact ResultFact.holds_whenC.mpr fun hc => hullFacts_subst_holds hR hz (hin hc) g' hg'

/-! ### The facts of `/`, under a substitution -/

/-- The facts of `/` hold with r, a and b replaced by terms whose values are
q = tquot(a, p), a and p, wherever the Domain of `/` holds at (a, p). `/`'s
own facts are the instance of no substitution, `%`'s and `ishr`'s the
instances that replace r by a row term for q, and for `ishr` b by one for p. -/
theorem divFacts_subst_holds (hc : CornerHullExact) {env : FactEnv} {m : List (String × Term)}
    {c' : FactCtx} {t : IntTy} {x p : Int} (hti : c'.intTy? = some t)
    (hR : EvalInt inv n lay env (Term.substMany m tR) (tquot x p))
    (hRt : TypeIs inv n lay env (Term.substMany m tR) t.ty)
    (hA : EvalInt inv n lay env (Term.substMany m (tOpd 0)) x)
    (hB : EvalInt inv n lay env (Term.substMany m (tOpd 1)) p)
    (hBt : TypeIs inv n lay env (Term.substMany m (tOpd 1)) t.ty)
    (hx : t.mem x = true) (hp : t.mem p = true) (hd : divDomain t x p = true)
    (hx0 : (iv c' 0).mem x = true) (hp1 : (iv c' 1).mem p = true) :
    ∀ g ∈ divFacts c', (g.substMany m).Holds inv [] n lay env := by
  have hp0 : p ≠ 0 := divDomain_ne hd
  have hq := tquot_mem hx hp hd
  intro g hg
  unfold divFacts at hg
  rw [atIntTy_of hti] at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · -- r <= a where a >= 0 and b >= 0
    simp only [ResultFact.substMany, subst_rAnd, subst_rNonneg, subst_rLe]
    apply ResultFact.holds_whenG.mpr
    intro hG
    obtain ⟨h1, h2⟩ := relHolds_and.mp hG
    have ha0 := nonneg_of_holds hA h1
    have hb0 := nonneg_of_holds hB h2
    exact ResultFact.holds_plain.mpr (holds_le hR hA (div_spec_pos ha0 (by omega)).2.1)
  rcases List.mem_append.mp hg with hg | hg
  · -- the hull, the divisor split at zero
    obtain ⟨Q, hQ, hpQ⟩ := mem_splitDivisor hp1 hp0
    exact hullFacts_subst_holds hR hq (fun i hi => hull_mem2 hc (g := divValue) (mono_div _ _)
      (singleton_nonempty (Itv.lo_le_hi hx0)) (splitDivisor_nonempty (Itv.lo_le_hi hp1)) hi
      (List.mem_singleton_self _) hQ hx0 hpQ) g hg
  cases hs : t.signed
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hg
    have hx0' : 0 ≤ x := by
      have h := (IntTy.mem_iff.mp hx).1
      rw [lo_of_unsigned hs] at h
      exact h
    have hpp : 0 < p := by
      have h := (IntTy.mem_iff.mp hp).1
      rw [lo_of_unsigned hs] at h
      omega
    obtain ⟨hq0, _, hpq, hxlt⟩ := div_spec_pos hx0' hpp
    have hxh := (IntTy.mem_iff.mp hx).2
    have hmul0 : 0 ≤ p * tquot x p := Int.mul_nonneg (by omega) hq0
    have hpq' : t.mem (p * tquot x p) = true :=
      IntTy.mem_iff.mpr ⟨by rw [lo_of_unsigned hs]; exact hmul0, by omega⟩
    have hqp : t.mem (tquot x p * p) = true := by
      rw [Int.mul_comm]
      exact hpq'
    rcases List.mem_append.mp hg with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · -- r * b <= a
        simp only [ResultFact.substMany, subst_rLe, subst_row2]
        exact ResultFact.holds_plain.mpr (holds_le (evalInt_row2 (s1 := t) (s2 := t) spell_mul hR hB hRt hBt
          (apply_mul n [] hq hp hqp) rfl) hA (by rw [Int.mul_comm]; exact hpq))
      · -- b * r <= a
        simp only [ResultFact.substMany, subst_rLe, subst_row2]
        exact ResultFact.holds_plain.mpr (holds_le (evalInt_row2 (s1 := t) (s2 := t) spell_mul hB hR hBt hRt
          (apply_mul n [] hp hq hpq') rfl) hA hpq)
      · -- r <= j where a - (j + 1) * b <= -1
        simp only [ResultFact.substMany]
        intro j
        apply ResultFact.holds_whenG.mpr
        intro hG
        have hlt := le_of_holds (evalInt_sub hA (evalInt_mul (evalInt_tK env _) hB)) (evalInt_tK env _) hG
        apply ResultFact.holds_plain.mpr
        refine holds_le hR (evalInt_tK env _) ?_
        by_cases hcon : tquot x p ≤ (j : Int)
        · exact hcon
        · have h1 : ((j : Int) + 1) * p ≤ tquot x p * p :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          rw [Int.mul_comm (tquot x p) p] at h1
          generalize ((j : Int) + 1) * p = A at h1 hlt
          generalize p * tquot x p = B at h1 hpq
          omega
    · rcases hk : c'.constInt? 1 with _ | k
      · simp only [hk, List.not_mem_nil] at hg
      · simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hg
        have hpk : p = k := const_eq hk hp1
        rcases hg with rfl | rfl
        · -- k * r <= a
          simp only [ResultFact.substMany, subst_rLe]
          apply ResultFact.holds_whenC.mpr
          intro _
          exact ResultFact.holds_plain.mpr
            (holds_le (evalInt_mul (evalInt_tK env k) hR) hA (by rw [← hpk]; exact hpq))
        · -- a <= k * r + (k - 1)
          simp only [ResultFact.substMany, subst_rLe]
          apply ResultFact.holds_whenC.mpr
          intro _
          exact ResultFact.holds_plain.mpr
            (holds_le hA (evalInt_add (evalInt_mul (evalInt_tK env k) hR) (evalInt_tK env _))
              (by rw [← hpk]; omega))
  · simp [hs] at hg

/-! ### Each exact row's facts at its value -/

theorem add_facts (c : FactCtx) (t : IntTy) (x y : Int) :
    ∀ f ∈ rowAdd.facts .add c,
      f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (x + y))) := by
  intro f hf
  have hf' : f = .plain (rEq tR (.add (tOpd 0) (tOpd 1))) := by simpa [rowAdd] using hf
  subst hf'
  exact ResultFact.holds_plain.mpr (holds_eq ev_r (evalInt_add ev_a2 ev_b2) rfl)

theorem sub_facts (c : FactCtx) (t : IntTy) (x y : Int) :
    ∀ f ∈ rowSub.facts .sub c,
      f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (x - y))) := by
  intro f hf
  have hf' : f = .plain (rEq tR (.sub (tOpd 0) (tOpd 1))) := by simpa [rowSub] using hf
  subst hf'
  exact ResultFact.holds_plain.mpr (holds_eq ev_r (evalInt_sub ev_a2 ev_b2) rfl)

theorem ineg_facts (c : FactCtx) (t : IntTy) (x : Int) :
    ∀ f ∈ rowIneg.facts .ineg c, f.Holds inv [] n lay (appEnv [t.ty] [t.val x] t.ty (t.val (-x))) := by
  intro f hf
  have hf' : f = .plain (rEq tR (.sub (tK 0) (tOpd 0))) := by simpa [rowIneg] using hf
  subst hf'
  exact ResultFact.holds_plain.mpr (holds_eq ev_r (evalInt_sub (evalInt_tK _ 0) ev_a1) (by omega))

theorem mul_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x y : Int} (hti : c.intTy? = some t)
    (hx0 : (iv c 0).mem x = true) (hy1 : (iv c 1).mem y = true) (hxy : t.mem (x * y) = true) :
    ∀ f ∈ rowMul.facts .mul c,
      f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (x * y))) := by
  intro f hf
  have e : rowMul.facts .mul c = mulFacts c := rfl
  rw [e, mulFacts, atIntTy_of hti] at hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hullFacts_holds (envInt_appEnv_r _ _ _ t (x * y)) hxy
      (fun i hi => hull_mem2 hc (g := fun a b => a * b) (mono_mul _ _)
        (singleton_nonempty (Itv.lo_le_hi hx0)) (singleton_nonempty (Itv.lo_le_hi hy1)) hi
        (List.mem_singleton_self _) (List.mem_singleton_self _) hx0 hy1) f hf
  · cases h0 : c.constInt? 0 with
    | some k =>
      simp only [h0, List.mem_singleton] at hf
      subst hf
      have hk : x = k := const_eq h0 hx0
      apply ResultFact.holds_whenC.mpr
      intro _
      exact ResultFact.holds_plain.mpr (holds_eq ev_r (evalInt_mul (evalInt_tK _ k) ev_b2) (by rw [hk]))
    | none =>
      cases h1 : c.constInt? 1 with
      | some k =>
        simp only [h0, h1, List.mem_singleton] at hf
        subst hf
        have hk : y = k := const_eq h1 hy1
        apply ResultFact.holds_whenC.mpr
        intro _
        exact ResultFact.holds_plain.mpr
          (holds_eq ev_r (evalInt_mul (evalInt_tK _ k) ev_a2) (by rw [hk, Int.mul_comm]))
      | none => simp [h0, h1] at hf

theorem div_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x y : Int} (hti : c.intTy? = some t)
    (hx : t.mem x = true) (hy : t.mem y = true) (hd : divDomain t x y = true)
    (hx0 : (iv c 0).mem x = true) (hy1 : (iv c 1).mem y = true) :
    ∀ f ∈ rowDiv.facts .div c,
      f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (tquot x y))) := by
  intro f hf
  rw [← fact_subst_nil f]
  exact divFacts_subst_holds hc hti (by rw [term_subst_nil]; exact ev_r) (by rw [term_subst_nil]; exact ty_r)
    (by rw [term_subst_nil]; exact ev_a2) (by rw [term_subst_nil]; exact ev_b2)
    (by rw [term_subst_nil]; exact ty_b2) hx hy hd hx0 hy1 f hf

theorem rem_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x y : Int} (hti : c.intTy? = some t)
    (hx : t.mem x = true) (hy : t.mem y = true) (hd : divDomain t x y = true)
    (hx0 : (iv c 0).mem x = true) (hy1 : (iv c 1).mem y = true) :
    ∀ f ∈ rowRem.facts .rem c,
      f.Holds inv [] n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (remValue x y))) := by
  have hy0 : y ≠ 0 := divDomain_ne hd
  obtain ⟨rs1, rs2⟩ := rem_spec (a := x) hy0
  have hD := natAbs_le_remD hy1
  obtain ⟨hal, hah⟩ := Itv.mem_iff.mp hx0
  intro f hf
  have e : rowRem.facts .rem c = remFacts c := rfl
  rw [e, remFacts, atIntTy_of hti] at hf
  rcases List.mem_append.mp hf with hf | hf
  · -- r >= 0, r <= a and r <= b - 1 where a >= 0 and b >= 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals
      apply ResultFact.holds_whenG.mpr
      intro hG
      obtain ⟨h1, h2⟩ := relHolds_and.mp hG
      have ha0 := nonneg_of_holds ev_a2 h1
      have hb0 := nonneg_of_holds ev_b2 h2
      obtain ⟨r1, r2, r3⟩ := rs1 ha0
      have hyy : ((y.natAbs : Nat) : Int) = y := natAbs_of_nonneg' hb0
      apply ResultFact.holds_plain.mpr
      first
        | exact holds_le (evalInt_tK _ 0) ev_r r1
        | exact holds_le ev_r ev_a2 r2
        | exact holds_le ev_r (evalInt_sub ev_b2 (evalInt_tK _ 1)) (by omega)
  rcases List.mem_append.mp hf with hf | hf
  · -- the interval
    have hz : t.mem (remValue x y) = true := by
      by_cases ha : 0 ≤ x
      · obtain ⟨r1, r2, _⟩ := rs1 ha
        exact mem_between hx (Or.inl ⟨ha, r1, r2⟩)
      · obtain ⟨r1, r2, _⟩ := rs2 (by omega)
        exact mem_between hx (Or.inr ⟨r1, r2⟩)
    refine itvFacts_holds (envInt_appEnv_r _ _ _ t _) hz ?_ ?_ f hf
    · by_cases ha : 0 ≤ x
      · obtain ⟨r1, _, _⟩ := rs1 ha
        have := Int.min_le_left 0 (max (iv c 0).lo (1 - remD (iv c 1)))
        omega
      · obtain ⟨r1, _, r3⟩ := rs2 (by omega)
        have h1 : max (iv c 0).lo (1 - remD (iv c 1)) ≤ remValue x y := intMax_le (by omega) (by omega)
        have := Int.min_le_right 0 (max (iv c 0).lo (1 - remD (iv c 1)))
        omega
    · by_cases ha : 0 ≤ x
      · obtain ⟨_, r2, r3⟩ := rs1 ha
        have h1 : remValue x y ≤ min (iv c 0).hi (remD (iv c 1) - 1) := le_intMin (by omega) (by omega)
        have := Int.le_max_right 0 (min (iv c 0).hi (remD (iv c 1) - 1))
        omega
      · obtain ⟨_, r2, _⟩ := rs2 (by omega)
        have := Int.le_max_left 0 (min (iv c 0).hi (remD (iv c 1) - 1))
        omega
  · -- an unsigned T and a constant divisor k: r == a - k * q, and `/`'s facts of q
    cases hs : t.signed
    · rcases hk : c.constInt? 1 with _ | k
      · simp only [hs, hk, List.not_mem_nil] at hf
      · simp only [hs, hk] at hf
        have hyk : y = k := const_eq hk hy1
        have hQ : EvalInt inv n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (remValue x y)))
            divTerm (tquot x y) :=
          evalInt_row2 (s1 := t) (s2 := t) spell_div ev_a2 ev_b2 ty_a2 ty_b2 (apply_div n [] hx hy hd) rfl
        have hQt : TypeIs inv n lay (appEnv [t.ty, t.ty] [t.val x, t.val y] t.ty (t.val (remValue x y)))
            divTerm t.ty :=
          typeIs_row2 (s1 := t) (s2 := t) spell_div ty_a2 ty_b2 (select_div inv t)
        rcases List.mem_cons.mp hf with rfl | hf
        · apply ResultFact.holds_whenC.mpr
          intro _
          exact ResultFact.holds_plain.mpr
            (holds_eq ev_r (evalInt_sub ev_a2 (evalInt_mul (evalInt_tK _ k) hQ)) (by rw [← hyk]; try rfl))
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
          exact divFacts_subst_holds hc hti (by rw [subst_r_cons]; exact hQ) (by rw [subst_r_cons]; exact hQt)
            (by rw [subst_a_r]; exact ev_a2) (by rw [subst_b_r]; exact ev_b2) (by rw [subst_b_r]; exact ty_b2)
            hx hy hd hx0 hy1 g hg
    · simp [hs] at hf

theorem iabs_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x : Int} (hti : c.intTy? = some t)
    (hs : t.signed = true) (hx : t.mem x = true) (hne : x ≠ t.lo) (hx0 : (iv c 0).mem x = true) :
    ∀ f ∈ rowIabs.facts .iabs c,
      f.Holds inv [] n lay (appEnv [t.ty] [t.val x] t.ty (t.val ((x.natAbs : Nat) : Int))) := by
  intro f hf
  have e : rowIabs.facts .iabs c =
      atIntTy c (fun t' => hullFacts t' (absHull c)) ++ [.plain (rLe (tOpd 0) tR)] := rfl
  rw [e, atIntTy_of hti] at hf
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨P, hP, hxP⟩ := mem_splitSigned hx0
    exact hullFacts_holds (envInt_appEnv_r _ _ _ t _) (natAbs_mem hs hx hne)
      (fun i hi => hull_mem1 hc (g := fun z => ((z.natAbs : Nat) : Int)) (mono_abs _)
        (splitSigned_nonempty (Itv.lo_le_hi hx0)) hi hP hxP) f hf
  · have hf' : f = .plain (rLe (tOpd 0) tR) := by simpa using hf
    subst hf'
    exact ResultFact.holds_plain.mpr (holds_le ev_a1 ev_r (le_natAbs' x))

theorem ishl_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x : Int} {k : Nat}
    (hti : c.intTy? = some t) (hkb : k + 1 ≤ t.bits) (hx0 : (iv c 0).mem x = true)
    (hk1 : (iv c 1).mem (k : Int) = true) :
    ∀ f ∈ rowIshl.facts .ishl c, f.Holds inv [] n lay (shiftEnv t x k (ishlValue t x k)) := by
  intro f hf
  have e : rowIshl.facts .ishl c = shlFacts c := rfl
  rw [e, shlFacts, atIntTy_of hti] at hf
  refine hullWhen_holds (envInt_appEnv_r _ _ _ t _) (wrap_mem t _) (fun hcnd i hi => ?_) f hf
  have hw : hullWithin t (shlHull t c) = true := by
    simp only [Bool.and_eq_true] at hcnd
    exact hcnd.2
  have hm : i.mem (x * 2 ^ ((k : Int).toNat)) = true :=
    hull_mem2 hc (g := fun a s => a * 2 ^ s.toNat) (mono_shl _ _) (singleton_nonempty (Itv.lo_le_hi hx0))
      (shiftItv_nonempty (Itv.lo_le_hi hk1)) hi (List.mem_singleton_self _) (List.mem_singleton_self _)
      hx0 (mem_shiftItv hk1 hkb)
  rw [intPow_toNat] at hm
  rw [hi] at hw
  obtain ⟨hw1, hw2⟩ := Itv.within_iff.mp (show i.within t.lo t.hi = true from hw)
  obtain ⟨hm1, hm2⟩ := Itv.mem_iff.mp hm
  have hmem : t.mem (x * ((2 ^ k : Nat) : Int)) = true := IntTy.mem_iff.mpr ⟨by omega, by omega⟩
  have hv : ishlValue t x k = x * ((2 ^ k : Nat) : Int) := wrap_of_mem hmem
  first
    | (rw [hv]; exact hm)
    | (rw [wrap_of_mem hmem]; exact hm)
    | exact hv ▸ hm

/-- `ishr`'s facts at an unsigned T: r == a / P, `/`'s facts of a / P and
`ishl`'s of P, P being ishl(1_T, b) = 2^b, given that 2^b lies in I, the
interval `ishr`'s facts read for P. -/
theorem ishr_unsigned (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x : Int} {k : Nat} {I : Itv}
    (hti : c.intTy? = some t) (hs : t.signed = false) (hx : t.mem x = true)
    (hk : IntTy.u32.mem (k : Int) = true) (hkb : k + 1 ≤ t.bits) (hx0 : (iv c 0).mem x = true)
    (hk1 : (iv c 1).mem (k : Int) = true) (hI : I.mem ((2 ^ k : Nat) : Int) = true) :
    ∀ f ∈ ResultFact.plain (rEq tR (shrQ t)) ::
        ((divFacts { c with itvs := [some (iv c 0), some I] }).map
            (·.substMany [("r", shrQ t), ("b", shrP t)]) ++
          (shlFacts { c with itvs := [some ⟨1, 1⟩, some (iv c 1)] }).map
            (·.substMany [("r", shrP t), ("a", tOne t)])),
      f.Holds inv [] n lay (shiftEnv t x k (fdivNat x (2 ^ k))) := by
  have hx0' : 0 ≤ x := by
    have h := (IntTy.mem_iff.mp hx).1
    rw [lo_of_unsigned hs] at h
    exact h
  have hp0 : ((2 ^ k : Nat) : Int) ≠ 0 := by
    have := one_le_two_pow k
    omega
  have hp : t.mem ((2 ^ k : Nat) : Int) = true := pow_mem_unsigned hs hkb
  have hdp : divDomain t x ((2 ^ k : Nat) : Int) = true := divDomain_unsigned hs hp0
  have hP : EvalInt inv n lay (shiftEnv t x k (fdivNat x (2 ^ k))) (shrP t) ((2 ^ k : Nat) : Int) :=
    evalInt_row2 (s1 := t) (s2 := IntTy.u32) spell_ishl (evalInt_lit _ _ _ 1) ev_b2 (typeIs_lit _ _ _ 1)
      ty_b2 (apply_ishl n [] (one_mem t) hk hkb) (by rw [ishlValue_one hs hkb]; try rfl)
  have hPt : TypeIs inv n lay (shiftEnv t x k (fdivNat x (2 ^ k))) (shrP t) t.ty :=
    typeIs_row2 (s1 := t) (s2 := IntTy.u32) spell_ishl (typeIs_lit _ _ _ 1) ty_b2 (select_ishl inv t)
  have hQ : EvalInt inv n lay (shiftEnv t x k (fdivNat x (2 ^ k))) (shrQ t) (tquot x ((2 ^ k : Nat) : Int)) :=
    evalInt_row2 (s1 := t) (s2 := t) spell_div ev_a2 hP ty_a2 hPt (apply_div n [] hx hp hdp) rfl
  have hQt : TypeIs inv n lay (shiftEnv t x k (fdivNat x (2 ^ k))) (shrQ t) t.ty :=
    typeIs_row2 (s1 := t) (s2 := t) spell_div ty_a2 hPt (select_div inv t)
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ResultFact.holds_plain.mpr (holds_eq ev_r hQ (fdivNat_eq_tquot (2 ^ k) hx0'))
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have hqti : ({ c with itvs := [some (iv c 0), some I] } : FactCtx).intTy? = some t := hti
    have hqx : (iv { c with itvs := [some (iv c 0), some I] } 0).mem x = true := hx0
    have hqp : (iv { c with itvs := [some (iv c 0), some I] } 1).mem ((2 ^ k : Nat) : Int) = true := hI
    exact divFacts_subst_holds hc hqti (by rw [subst_r_cons]; exact hQ) (by rw [subst_r_cons]; exact hQt)
      (by rw [subst_a_rb]; exact ev_a2) (by rw [subst_b_rb]; exact hP) (by rw [subst_b_rb]; exact hPt)
      hx hp hdp hqx hqp g hg
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have hpti : ({ c with itvs := [some ⟨1, 1⟩, some (iv c 1)] } : FactCtx).intTy? = some t := hti
    have hpk : (iv { c with itvs := [some ⟨1, 1⟩, some (iv c 1)] } 1).mem (k : Int) = true := hk1
    rw [shlFacts, atIntTy_of hpti] at hg
    exact hullWhen_subst_holds (by rw [subst_r_cons]; exact hP) hp
      (fun _ i hi => shl_one_mem hc (pc_one_mem c (iv c 1)) hpk hkb hi) g hg

theorem ishr_facts (hc : CornerHullExact) {c : FactCtx} {t : IntTy} {x : Int} {k : Nat}
    (hti : c.intTy? = some t) (hx : t.mem x = true) (hk : IntTy.u32.mem (k : Int) = true)
    (hkb : k + 1 ≤ t.bits) (hx0 : (iv c 0).mem x = true) (hk1 : (iv c 1).mem (k : Int) = true) :
    ∀ f ∈ rowIshr.facts .ishr c, f.Holds inv [] n lay (shiftEnv t x k (fdivNat x (2 ^ k))) := by
  have hd0 : 0 < 2 ^ k := one_le_two_pow k
  have hbtw := fdivNat_between x hd0
  have hmem : t.mem (fdivNat x (2 ^ k)) = true := mem_between hx hbtw
  intro f hf
  have e : rowIshr.facts .ishr c = shrFacts c := rfl
  rw [e, shrFacts, atIntTy_of hti] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · -- r <= a where a >= 0
    apply ResultFact.holds_whenG.mpr
    intro hG
    have ha0 := nonneg_of_holds ev_a2 hG
    apply ResultFact.holds_plain.mpr
    refine holds_le ev_r ev_a2 ?_
    rcases hbtw with h | h <;> omega
  rcases List.mem_append.mp hf with hf | hf
  · -- the hull of floor(a / 2^s)
    refine hullFacts_holds (envInt_appEnv_r _ _ _ t _) hmem (fun i hi => ?_) f hf
    have hm : i.mem (fdivNat x (2 ^ ((k : Int).toNat))) = true :=
      hull_mem2 hc (g := fun a s => fdivNat a (2 ^ s.toNat)) (mono_shr _ _)
        (singleton_nonempty (Itv.lo_le_hi hx0)) (shiftItv_nonempty (Itv.lo_le_hi hk1)) hi
        (List.mem_singleton_self _) (List.mem_singleton_self _) hx0 (mem_shiftItv hk1 hkb)
    rw [toNat_cast] at hm
    exact hm
  cases hs : t.signed
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hf
    refine ishr_unsigned hc hti hs hx hk hkb hx0 hk1 ?_ f hf
    split
    · exact shl_one_mem hc (pc_one_mem c (iv c 1)) hk1 hkb (by assumption)
    · exact pow_mem_default hkb
  · simp [hs] at hf

/-! ### The checked rows -/

/-- A fact on the edge that selects `Ok` holds where its fact holds of every
payload the result can hold. -/
theorem onOk_holds {env : FactEnv} {g : ResultFact} {w : Owned} {rt : Ty}
    (hr : List.lookup "r" env = some (w, rt))
    (h : ∀ z, w = okValue z → g.Holds inv [] n lay (okEnv env z)) :
    (ResultFact.onOk g).Holds inv [] n lay env := by
  intro z hz
  rw [hr] at hz
  first
    | exact h z (Option.some.inj hz)
    | exact h z (by simpa using hz)

/-- A checked row's facts: the exact row's domain atom and its facts, each on
the `Ok` edge, hold where the row gives `Ok` only with the exact row's value
e, where its condition holds, and the atom and the exact row's facts hold of
e there. -/
theorem checked_facts {c : FactCtx} {o : Op} {tys : List Ty} {vs : List Owned} {T E : Ty} {W : Owned}
    {cond : Bool} {e : Owned}
    (hok : ∀ z, okEnv (appEnv tys vs (Ty.result T E) W) z = appEnv tys vs T z)
    (hW : ∀ z, W = okValue z → cond = true ∧ z = e)
    (hatom : cond = true → relHolds inv [] n lay (appEnv tys vs T e) (exactAtom o.exactOf))
    (hex : cond = true → ∀ g ∈ exactFacts c o.exactOf, g.Holds inv [] n lay (appEnv tys vs T e)) :
    ∀ f ∈ checkedFacts o c, f.Holds inv [] n lay (appEnv tys vs (Ty.result T E) W) := by
  intro f hf
  unfold checkedFacts at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · apply onOk_holds (lookup_r tys vs _ W)
    intro z hz
    obtain ⟨hcond, rfl⟩ := hW z hz
    rw [hok]
    exact ResultFact.holds_plain.mpr (hatom hcond)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    apply onOk_holds (lookup_r tys vs _ W)
    intro z hz
    obtain ⟨hcond, rfl⟩ := hW z hz
    rw [hok]
    exact hex hcond g hg

end Eval

/-! ## Each row of the group -/

theorem rowSub_sound : RowFactsSound rowSub := by
  intro inv o targs tys rt n lay c vs v hs _ _ _ hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .sub := by simpa [rowSub] using hops
  subst ho
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, _, _⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (x - y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = t.ty := admitsInt2_res id rowSub rfl hrt
  exact sub_facts c t x y f hf

theorem rowMul_sound (hc : CornerHullExact) : RowFactsSound rowMul := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .mul := by simpa [rowMul] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, _, _⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (x * y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = t.ty := admitsInt2_res id rowMul rfl hrt
  exact mul_facts hc (FactCtx.intTy?_of_tys hct) (hadm 0 t.bits t.signed x rfl)
    (hadm 1 t.bits t.signed y rfl) hdom f hf

theorem rowDiv_sound (hc : CornerHullExact) : RowFactsSound rowDiv := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .div := by simpa [rowDiv] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (tquot x y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = t.ty := admitsInt2_res id rowDiv rfl hrt
  exact div_facts hc (FactCtx.intTy?_of_tys hct) hx hy hdom (hadm 0 t.bits t.signed x rfl)
    (hadm 1 t.bits t.signed y rfl) f hf

theorem rowRem_sound (hc : CornerHullExact) : RowFactsSound rowRem := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .rem := by simpa [rowRem] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  have hv' : v = t.val (remValue x y) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = t.ty := admitsInt2_res id rowRem rfl hrt
  exact rem_facts hc (FactCtx.intTy?_of_tys hct) hx hy hdom (hadm 0 t.bits t.signed x rfl)
    (hadm 1 t.bits t.signed y rfl) f hf

theorem rowIneg_sound : RowFactsSound rowIneg := by
  intro inv o targs tys rt n lay c vs v hs _ _ _ hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .ineg := by simpa [rowIneg] using hops
  subst ho
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, _, _⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  have hv' : v = t.val (-x) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl : rt = t.ty := admitsSigned1_res id rowIneg rfl hrt
  exact ineg_facts c t x f hf

theorem rowIabs_sound (hc : CornerHullExact) : RowFactsSound rowIabs := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .iabs := by simpa [rowIabs] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, hsg⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  have hv' : v = t.val ((x.natAbs : Nat) : Int) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl : rt = t.ty := admitsSigned1_res id rowIabs rfl hrt
  have hdom' : unaryDomain t x = true := hdom
  have hne : x ≠ t.lo := by simpa [unaryDomain] using hdom'
  exact iabs_facts hc (FactCtx.intTy?_of_tys hct) hsg hx hne (hadm 0 t.bits t.signed x rfl) f hf

theorem rowIshl_sound (hc : CornerHullExact) : RowFactsSound rowIshl := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .ishl := by simpa [rowIshl] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, _, _⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  have hv' : v = t.val (ishlValue t x k) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.shift hty
  obtain rfl : rt = t.ty := admitsShift_res id rowIshl rfl hrt
  have hkb : k + 1 ≤ t.bits := of_decide_eq_true hdom
  exact ishl_facts hc (FactCtx.intTy?_of_tys hct) hkb (hadm 0 t.bits t.signed x rfl)
    (hadm 1 IntTy.u32.bits IntTy.u32.signed (k : Int) rfl) f hf

theorem rowIshr_sound (hc : CornerHullExact) : RowFactsSound rowIshr := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .ishr := by simpa [rowIshr] using hops
  subst ho
  obtain ⟨d, hd, hdom, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, k⟩ := d
  obtain ⟨rfl, hx, hk⟩ := intShift?_some (show intShift? vs = some (t, x, k) from hd)
  have hv' : v = t.val (fdivNat x (2 ^ k)) := hv.symm
  subst hv'
  obtain rfl := OperandsTyped.shift hty
  obtain rfl : rt = t.ty := admitsShift_res id rowIshr rfl hrt
  have hkb : k + 1 ≤ t.bits := of_decide_eq_true hdom
  exact ishr_facts hc (FactCtx.intTy?_of_tys hct) hx hk hkb (hadm 0 t.bits t.signed x rfl)
    (hadm 1 IntTy.u32.bits IntTy.u32.signed (k : Int) rfl) f hf

/-- The domain queries publish no fact. -/
theorem rowDefined2_sound : RowFactsSound rowDefined2 := by
  intro _ o _ _ _ _ _ c _ _ _ _ _ _ _ _ f hf
  have h : rowDefined2.facts o c = [] := rfl
  rw [h] at hf
  simp at hf

theorem rowDefined1_sound : RowFactsSound rowDefined1 := by
  intro _ o _ _ _ _ _ c _ _ _ _ _ _ _ _ f hf
  have h : rowDefined1.facts o c = [] := rfl
  rw [h] at hf
  simp at hf

theorem rowDefinedShift_sound : RowFactsSound rowDefinedShift := by
  intro _ o _ _ _ _ _ c _ _ _ _ _ _ _ _ f hf
  have h : rowDefinedShift.facts o c = [] := rfl
  rw [h] at hf
  simp at hf

theorem rowChecked3_sound (hc : CornerHullExact) : RowFactsSound rowChecked3 := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .addChecked ∨ o = .subChecked ∨ o = .mulChecked := by simpa [rowChecked3] using hops
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = Ty.result t.ty Ty.overflow :=
    admitsInt2_res (fun u => Ty.result u Ty.overflow) rowChecked3 rfl hrt
  have hti := FactCtx.intTy?_of_tys hct
  have hx0 : (iv c 0).mem x = true := hadm 0 t.bits t.signed x rfl
  have hy1 : (iv c 1).mem y = true := hadm 1 t.bits t.signed y rfl
  have hv' : v = if exactDomain o.exactOf t x y then okValue (t.val (exactValue o.exactOf x y))
      else errValue (tagValue 0) := hv.symm
  subst hv'
  refine checked_facts (T := t.ty) (E := Ty.overflow) (okEnv_appEnv2 _ _ _ _ _ _ _)
    (fun z hz => ok_of_checked hz) ?_ ?_ f hf
  · intro hdom
    rcases ho with rfl | rfl | rfl
    · exact holds_defined spell_addDefined rows_addDefined ev_a2 ev_b2 ty_a2 ty_b2 hx hy hdom
    · exact holds_defined spell_subDefined rows_subDefined ev_a2 ev_b2 ty_a2 ty_b2 hx hy hdom
    · exact holds_defined spell_mulDefined rows_mulDefined ev_a2 ev_b2 ty_a2 ty_b2 hx hy hdom
  · intro hdom
    rcases ho with rfl | rfl | rfl
    · exact add_facts c t x y
    · exact sub_facts c t x y
    · exact mul_facts hc hti hx0 hy1 hdom

theorem rowCheckedDiv_sound (hc : CornerHullExact) : RowFactsSound rowCheckedDiv := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .divChecked ∨ o = .remChecked := by simpa [rowCheckedDiv] using hops
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x, y⟩ := d
  obtain ⟨rfl, hx, hy⟩ := int2?_some (show int2? vs = some (t, x, y) from hd)
  obtain rfl := OperandsTyped.int2 hty
  obtain rfl : rt = Ty.result t.ty Ty.divError :=
    admitsInt2_res (fun u => Ty.result u Ty.divError) rowCheckedDiv rfl hrt
  have hti := FactCtx.intTy?_of_tys hct
  have hx0 : (iv c 0).mem x = true := hadm 0 t.bits t.signed x rfl
  have hy1 : (iv c 1).mem y = true := hadm 1 t.bits t.signed y rfl
  have hv' : v = if y == 0 then errValue (tagValue 0)
      else if !exactDomain o.exactOf t x y then errValue (tagValue 1)
      else okValue (t.val (exactValue o.exactOf x y)) := hv.symm
  subst hv'
  refine checked_facts (T := t.ty) (E := Ty.divError) (okEnv_appEnv2 _ _ _ _ _ _ _)
    (fun z hz => ok_of_checkedDiv hz) ?_ ?_ f hf
  · intro hdom
    rcases ho with rfl | rfl
    · exact holds_defined spell_divDefined rows_divDefined ev_a2 ev_b2 ty_a2 ty_b2 hx hy hdom
    · exact holds_defined spell_remDefined rows_remDefined ev_a2 ev_b2 ty_a2 ty_b2 hx hy hdom
  · intro hdom
    rcases ho with rfl | rfl
    · exact div_facts hc hti hx hy hdom hx0 hy1
    · exact rem_facts hc hti hx hy hdom hx0 hy1

theorem rowChecked1_sound (hc : CornerHullExact) : RowFactsSound rowChecked1 := by
  intro inv o targs tys rt n lay c vs v hs hct _ hadm hty hev f hf
  obtain ⟨_, hops, hrt⟩ := Op.select?_some hs
  have ho : o = .inegChecked ∨ o = .iabsChecked := by simpa [rowChecked1] using hops
  obtain ⟨d, hd, _, hv⟩ := ScalarRow.eval_some hev
  obtain ⟨t, x⟩ := d
  obtain ⟨rfl, hx, hsg⟩ := sint1?_some (show sint1? vs = some (t, x) from hd)
  obtain rfl := OperandsTyped.int1 hty
  obtain rfl : rt = Ty.result t.ty Ty.overflow :=
    admitsSigned1_res (fun u => Ty.result u Ty.overflow) rowChecked1 rfl hrt
  have hti := FactCtx.intTy?_of_tys hct
  have hx0 : (iv c 0).mem x = true := hadm 0 t.bits t.signed x rfl
  have hv' : v = if unaryDomain t x then okValue (t.val (unaryValue o.exactOf x))
      else errValue (tagValue 0) := hv.symm
  subst hv'
  refine checked_facts (T := t.ty) (E := Ty.overflow) (okEnv_appEnv1 _ _ _ _ _)
    (fun z hz => ok_of_checked hz) ?_ ?_ f hf
  · intro hdom
    rcases ho with rfl | rfl
    · exact holds_bare1 spell_inegDefined rfl rows_inegDefined ev_a1 ty_a1 hsg hx hdom
    · exact holds_bare1 spell_iabsDefined rfl rows_iabsDefined ev_a1 ty_a1 hsg hx hdom
  · intro hdom
    have hne : x ≠ t.lo := by simpa [unaryDomain] using hdom
    rcases ho with rfl | rfl
    · exact ineg_facts c t x
    · exact iabs_facts hc hti hsg hx hne hx0

/-! ## The group -/

/-- `ResultFactsSound` at the exact integer rows, their domain queries and
their checked rows, from `CornerHullExact`. -/
theorem resultFactsSoundExact_of_cornerHullExact (hc : CornerHullExact) : ResultFactsSoundExact := by
  intro row hrow
  simp only [exactRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdd_facts_sound
  · exact rowSub_sound
  · exact rowMul_sound hc
  · exact rowDiv_sound hc
  · exact rowRem_sound hc
  · exact rowIneg_sound
  · exact rowIabs_sound hc
  · exact rowIshl_sound hc
  · exact rowIshr_sound hc
  · exact rowDefined2_sound
  · exact rowDefined1_sound
  · exact rowDefinedShift_sound
  · exact rowChecked3_sound hc
  · exact rowCheckedDiv_sound hc
  · exact rowChecked1_sound hc

end FactsExact

end Kernel
