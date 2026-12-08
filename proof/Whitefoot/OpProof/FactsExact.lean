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
  have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ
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
    rw [if_pos (by omega)]
    exact List.mem_singleton_self _
  · refine ⟨⟨max J.lo 1, J.hi⟩, ?_, Itv.mem_iff.mpr ⟨Int.max_le.mpr ⟨h1, by omega⟩, h2⟩⟩
    simp only [splitDivisor, List.mem_append]
    right
    rw [if_pos (by omega)]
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
    rw [if_pos (by omega)]
    exact List.mem_singleton_self _
  · refine ⟨⟨max I.lo 0, I.hi⟩, ?_, Itv.mem_iff.mpr ⟨Int.max_le.mpr ⟨h1, by omega⟩, h2⟩⟩
    simp only [splitSigned, List.mem_append]
    right
    rw [if_pos (by omega)]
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

end FactsExact

end Kernel
