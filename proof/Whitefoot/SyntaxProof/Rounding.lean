module

public import Whitefoot.SyntaxProof.Shared

/-!
# The proof of the rounding interval

Proves `RoundBinaryExact`: `roundBinary` gives nonzero bits exactly on their
rounding interval. It takes no other statement as a premise.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.

The route: every comparison of a positive rational with `a * 2 ^ e` becomes
one of naturals at the scale `roundBinary` divides at (`ofBinary_le` and its
three siblings); `floorLog` from `roundBinary`'s estimate gives the floor of
the binary logarithm (`roundLog_spec`); the quotient rounded to the nearest
natural, ties to even, is the one natural whose half-open or closed interval
holds the scaled rational (`nearestEven_ok`, `nearOk_unique`); and a nonzero
value's rounding interval is that interval at the scale of its exponent
(`holds_plain`), or, at the least significand of a binade above the
subnormals, reaches down a quarter of its spacing (`holds_bottom`). The
lemmas are in `Kernel.RoundingProof`, so that part L5's proof of
`RoundIsRounding`, which reads the same `roundBinary`, can take them.
-/

@[expose] public section


namespace Kernel

namespace RoundingProof

/-- Closes an equation of natural products that differ only in order and
grouping. -/
macro "rb_ac" : tactic =>
  `(tactic| first | ac_rfl | simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm])

/-! ## Natural arithmetic -/

theorem rb_le_of_mul_le {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rcases Nat.lt_or_ge b a with hlt | hge
  · have h2 : (b + 1) * c ≤ a * c := Nat.mul_le_mul (show b + 1 ≤ a by omega) (Nat.le_refl c)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  · exact hge

theorem rb_lt_of_mul_lt {a b c : Nat} (h : a * c < b * c) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have h2 : b * c ≤ a * c := Nat.mul_le_mul hge (Nat.le_refl c)
    omega

theorem rb_mul_lt {a b c : Nat} (hc : 0 < c) (h : a < b) : a * c < b * c := by
  have h2 : (a + 1) * c ≤ b * c := Nat.mul_le_mul (show a + 1 ≤ b by omega) (Nat.le_refl c)
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Two pairs of naturals scaled to equal products by positive factors
compare alike. -/
theorem rb_transfer {a b a' b' k1 k2 : Nat} (h1 : 0 < k1) (h2 : 0 < k2)
    (ea : a * k1 = a' * k2) (eb : b * k1 = b' * k2) : (a ≤ b ↔ a' ≤ b') ∧ (a < b ↔ a' < b') := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply rb_le_of_mul_le h2
    rw [← ea, ← eb]
    exact Nat.mul_le_mul h (Nat.le_refl k1)
  · apply rb_le_of_mul_le h1
    rw [ea, eb]
    exact Nat.mul_le_mul h (Nat.le_refl k2)
  · apply rb_lt_of_mul_lt (c := k2)
    rw [← ea, ← eb]
    exact rb_mul_lt h1 h
  · apply rb_lt_of_mul_lt (c := k1)
    rw [ea, eb]
    exact rb_mul_lt h2 h

theorem rb_nat_of_nonneg {z : Int} (h : 0 ≤ z) : ∃ n : Nat, z = n :=
  ⟨z.toNat, (Int.toNat_of_nonneg h).symm⟩

theorem max_facts (a b : Int) : a ≤ max a b ∧ b ≤ max a b ∧ (max a b = a ∨ max a b = b) := by
  first
    | omega
    | (rw [Int.max_def]; split <;> omega)

theorem max_eq_of {a b c : Int} (h1 : a ≤ c) (h2 : b ≤ c) (h3 : a = c ∨ b = c) : max a b = c := by
  first
    | omega
    | (rw [Int.max_def]; split <;> omega)

/-! ## The formats -/

theorem fmt_prec (f : FloatFmt) : 2 ≤ f.prec := by cases f <;> decide

theorem fmt_pow (f : FloatFmt) : 2 ^ f.prec = 2 * 2 ^ (f.prec - 1) := by cases f <;> decide

theorem fmt_even (f : FloatFmt) : 2 ^ (f.prec - 1) % 2 = 0 := by cases f <;> decide

theorem fmt_half (f : FloatFmt) : 2 ≤ 2 ^ (f.prec - 1) := by cases f <;> decide

/-! ## Binary ratios at a scale -/

/-- `a * 2 ^ e` as a numerator and a denominator that are powers of two
apart from `a`. -/
theorem ofBinary_split (c : Nat) (e : Int) :
    ∃ u v : Nat, e = (u : Int) - (v : Int) ∧ Ratio.ofBinary c e = ⟨c * 2 ^ u, 2 ^ v⟩ := by
  by_cases h : 0 ≤ e
  · refine ⟨e.toNat, 0, ?_, ?_⟩
    · have := Int.toNat_of_nonneg h
      omega
    · simp [Ratio.ofBinary, pow2, h]
  · refine ⟨0, (-e).toNat, ?_, ?_⟩
    · have := Int.toNat_of_nonneg (show 0 ≤ -e by omega)
      omega
    · simp [Ratio.ofBinary, pow2, h]

/-- The numerator of `x * 2 ^ -t` as `roundBinary` forms it. -/
def scaleNum (x : Ratio) (t : Int) : Nat := x.num * (Ratio.ofBinary 1 (-t)).num

/-- The denominator of `x * 2 ^ -t` as `roundBinary` forms it. -/
def scaleDen (x : Ratio) (t : Int) : Nat := x.den * (Ratio.ofBinary 1 (-t)).den

theorem scale_zero (x : Ratio) : scaleNum x 0 = x.num ∧ scaleDen x 0 = x.den := by
  have e0 : Ratio.ofBinary 1 0 = ⟨1, 1⟩ := rfl
  have e1 : Ratio.ofBinary 1 (-0) = ⟨1, 1⟩ := rfl
  simp [scaleNum, scaleDen, e0]

theorem scaleDen_pos {x : Ratio} (h : 0 < x.den) (t : Int) : 0 < scaleDen x t := by
  obtain ⟨u, v, _, hs⟩ := ofBinary_split 1 (-t)
  have h2 : 1 * 1 ≤ x.den * 2 ^ v :=
    Nat.mul_le_mul (show 1 ≤ x.den from h) (show 1 ≤ 2 ^ v from Nat.two_pow_pos v)
  simp only [scaleDen, hs]
  omega

/-- Both sides of a comparison of `c * 2 ^ e` with `x`, and both sides of the
comparison of naturals at the scale `t`, are the same products up to powers
of two, where `e + i = t + j`. -/
theorem scale_shapes (c : Nat) (e t : Int) (i j : Nat) (x : Ratio) (h : e + i = t + j) :
    ∃ k1 k2 : Nat,
      (Ratio.ofBinary c e).num * x.den * 2 ^ k1 = c * 2 ^ j * scaleDen x t * 2 ^ k2 ∧
        x.num * (Ratio.ofBinary c e).den * 2 ^ k1 = 2 ^ i * scaleNum x t * 2 ^ k2 := by
  obtain ⟨u, v, he, hb⟩ := ofBinary_split c e
  obtain ⟨u', v', ht, hs⟩ := ofBinary_split 1 (-t)
  have hT : u + (i + u') = j + v' + v := by omega
  refine ⟨i + u', v, ?_, ?_⟩
  · rw [hb, scaleDen, hs]
    show c * 2 ^ u * x.den * 2 ^ (i + u') = c * 2 ^ j * (x.den * 2 ^ v') * 2 ^ v
    have e1 : c * 2 ^ u * x.den * 2 ^ (i + u') = c * x.den * 2 ^ (u + (i + u')) := by
      rw [Nat.pow_add 2 u (i + u')]
      rb_ac
    have e2 : c * 2 ^ j * (x.den * 2 ^ v') * 2 ^ v = c * x.den * 2 ^ (j + v' + v) := by
      rw [Nat.pow_add 2 (j + v') v, Nat.pow_add 2 j v']
      rb_ac
    rw [e1, e2, hT]
  · rw [hb, scaleNum, hs]
    show x.num * 2 ^ v * 2 ^ (i + u') = 2 ^ i * (x.num * (1 * 2 ^ u')) * 2 ^ v
    have e1 : x.num * 2 ^ v * 2 ^ (i + u') = x.num * 2 ^ (v + (i + u')) := by
      rw [Nat.pow_add 2 v (i + u')]
      rb_ac
    have e2 : 2 ^ i * (x.num * (1 * 2 ^ u')) * 2 ^ v = x.num * 2 ^ (i + u' + v) := by
      rw [Nat.pow_add 2 (i + u') v, Nat.pow_add 2 i u', Nat.one_mul]
      rb_ac
    rw [e1, e2, show v + (i + u') = i + u' + v by omega]

/-- `c * 2 ^ e ≤ x` at the scale `t`, where `e + i = t + j`. -/
theorem ofBinary_le (c : Nat) (e t : Int) (i j : Nat) (x : Ratio) (h : e + i = t + j) :
    Ratio.le (Ratio.ofBinary c e) x = true ↔ c * 2 ^ j * scaleDen x t ≤ 2 ^ i * scaleNum x t := by
  obtain ⟨k1, k2, ea, eb⟩ := scale_shapes c e t i j x h
  simp only [Ratio.le, decide_eq_true_eq]
  exact (rb_transfer (Nat.two_pow_pos k1) (Nat.two_pow_pos k2) ea eb).1

/-- `c * 2 ^ e < x` at the scale `t`, where `e + i = t + j`. -/
theorem ofBinary_lt (c : Nat) (e t : Int) (i j : Nat) (x : Ratio) (h : e + i = t + j) :
    Ratio.lt (Ratio.ofBinary c e) x = true ↔ c * 2 ^ j * scaleDen x t < 2 ^ i * scaleNum x t := by
  obtain ⟨k1, k2, ea, eb⟩ := scale_shapes c e t i j x h
  simp only [Ratio.lt, decide_eq_true_eq]
  exact (rb_transfer (Nat.two_pow_pos k1) (Nat.two_pow_pos k2) ea eb).2

/-- `x ≤ c * 2 ^ e` at the scale `t`, where `e + i = t + j`. -/
theorem le_ofBinary (c : Nat) (e t : Int) (i j : Nat) (x : Ratio) (h : e + i = t + j) :
    Ratio.le x (Ratio.ofBinary c e) = true ↔ 2 ^ i * scaleNum x t ≤ c * 2 ^ j * scaleDen x t := by
  obtain ⟨k1, k2, ea, eb⟩ := scale_shapes c e t i j x h
  simp only [Ratio.le, decide_eq_true_eq]
  exact (rb_transfer (Nat.two_pow_pos k1) (Nat.two_pow_pos k2) eb ea).1

/-- `x < c * 2 ^ e` at the scale `t`, where `e + i = t + j`. -/
theorem lt_ofBinary (c : Nat) (e t : Int) (i j : Nat) (x : Ratio) (h : e + i = t + j) :
    Ratio.lt x (Ratio.ofBinary c e) = true ↔ 2 ^ i * scaleNum x t < c * 2 ^ j * scaleDen x t := by
  obtain ⟨k1, k2, ea, eb⟩ := scale_shapes c e t i j x h
  simp only [Ratio.lt, decide_eq_true_eq]
  exact (rb_transfer (Nat.two_pow_pos k1) (Nat.two_pow_pos k2) eb ea).2

theorem le_false_iff {x y : Ratio} : Ratio.le y x = false ↔ Ratio.lt x y = true := by
  simp only [Ratio.le, Ratio.lt, decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_le]

/-- Of two powers of two, one at most `x` and one above it, the first has the
smaller exponent. -/
theorem exp_lt {x : Ratio} {a b : Int} (ha : Ratio.le (Ratio.ofBinary 1 a) x = true)
    (hb : Ratio.lt x (Ratio.ofBinary 1 b) = true) : a < b := by
  by_cases h : a < b
  · exact h
  · exfalso
    obtain ⟨i, hi⟩ := rb_nat_of_nonneg (show 0 ≤ a - b by omega)
    have h1 := (ofBinary_le 1 a a 0 0 x (by omega)).mp ha
    have h2 := (lt_ofBinary 1 b a i 0 x (by omega)).mp hb
    simp only [Nat.pow_zero, Nat.one_mul] at h1 h2
    have h3 : 1 * scaleNum x a ≤ 2 ^ i * scaleNum x a :=
      Nat.mul_le_mul (show 1 ≤ 2 ^ i from Nat.two_pow_pos i) (Nat.le_refl _)
    omega

/-- Below a power of two, below every greater one. -/
theorem lt_pow_mono {x : Ratio} {a b : Int} (hab : a ≤ b) (h : Ratio.lt x (Ratio.ofBinary 1 a) = true) :
    Ratio.lt x (Ratio.ofBinary 1 b) = true := by
  obtain ⟨j, hj⟩ := rb_nat_of_nonneg (show 0 ≤ b - a by omega)
  have h1 := (lt_ofBinary 1 a a 0 0 x (by omega)).mp h
  apply (lt_ofBinary 1 b a 0 j x (by omega)).mpr
  simp only [Nat.pow_zero, Nat.one_mul] at h1 ⊢
  have h2 : 1 * scaleDen x a ≤ 2 ^ j * scaleDen x a :=
    Nat.mul_le_mul (show 1 ≤ 2 ^ j from Nat.two_pow_pos j) (Nat.le_refl _)
  omega

/-! ## The binary logarithm -/

/-- The exponent `roundBinary` takes for the floor of the binary logarithm. -/
def roundLog (x : Ratio) : Int :=
  floorLog (fun g => Ratio.ofBinary 1 g) x ((Nat.log2 x.num : Int) - (Nat.log2 x.den : Int))

/-- `floorLog` started at the floor of the binary logarithm or one above it
gives the floor. -/
theorem floorLog_at {x : Ratio} {L g : Int} (hL : Ratio.le (Ratio.ofBinary 1 L) x = true)
    (hL1 : Ratio.le (Ratio.ofBinary 1 (L + 1)) x = false) (hg : g = L ∨ g = L + 1) :
    floorLog (fun g => Ratio.ofBinary 1 g) x g = L := by
  rcases hg with rfl | rfl
  · simp [floorLog, hL, hL1]
  · simp [floorLog, hL, hL1]

theorem roundLog_spec {x : Ratio} (hN : 0 < x.num) (hD : 0 < x.den) :
    Ratio.le (Ratio.ofBinary 1 (roundLog x)) x = true ∧
      Ratio.lt x (Ratio.ofBinary 1 (roundLog x + 1)) = true := by
  obtain ⟨sn0, sd0⟩ := scale_zero x
  have key : ∀ a c : Nat, 2 ^ a ≤ x.num → x.num < 2 ^ (a + 1) → 2 ^ c ≤ x.den → x.den < 2 ^ (c + 1) →
      Ratio.le (Ratio.ofBinary 1 (floorLog (fun g => Ratio.ofBinary 1 g) x ((a : Int) - (c : Int)))) x = true ∧
        Ratio.lt x (Ratio.ofBinary 1 (floorLog (fun g => Ratio.ofBinary 1 g) x ((a : Int) - (c : Int)) + 1)) =
          true := by
    intro a c hn1 hn2 hd1 hd2
    have below : Ratio.le (Ratio.ofBinary 1 ((a : Int) - c - 1)) x = true := by
      rw [ofBinary_le 1 ((a : Int) - c - 1) 0 (c + 1) a x (by omega), sn0, sd0]
      have h1 : 2 ^ a * x.den ≤ 2 ^ a * 2 ^ (c + 1) := Nat.mul_le_mul (Nat.le_refl _) (Nat.le_of_lt hd2)
      have h2 : 2 ^ a * 2 ^ (c + 1) ≤ x.num * 2 ^ (c + 1) := Nat.mul_le_mul hn1 (Nat.le_refl _)
      rw [Nat.one_mul, Nat.mul_comm (2 ^ (c + 1)) x.num]
      omega
    have above : Ratio.lt x (Ratio.ofBinary 1 ((a : Int) - c + 1)) = true := by
      rw [lt_ofBinary 1 ((a : Int) - c + 1) 0 c (a + 1) x (by omega), sn0, sd0]
      have h1 : x.num * 2 ^ c < 2 ^ (a + 1) * 2 ^ c := rb_mul_lt (Nat.two_pow_pos c) hn2
      have h2 : 2 ^ (a + 1) * 2 ^ c ≤ 2 ^ (a + 1) * x.den := Nat.mul_le_mul (Nat.le_refl _) hd1
      rw [Nat.one_mul, Nat.mul_comm (2 ^ c) x.num]
      omega
    cases hcase : Ratio.le (Ratio.ofBinary 1 ((a : Int) - c)) x
    · have e : (a : Int) - c - 1 + 1 = (a : Int) - c := by omega
      have hL1 : Ratio.le (Ratio.ofBinary 1 ((a : Int) - c - 1 + 1)) x = false := by
        rw [e]
        exact hcase
      have hfl := floorLog_at (g := (a : Int) - c) below hL1 (Or.inr e.symm)
      rw [hfl, e]
      exact ⟨below, le_false_iff.mp hcase⟩
    · have hfl := floorLog_at (g := (a : Int) - c) hcase (le_false_iff.mpr above) (Or.inl rfl)
      rw [hfl]
      exact ⟨hcase, above⟩
  exact key _ _ (Nat.log2_self_le (by omega)) Nat.lt_log2_self (Nat.log2_self_le (by omega)) Nat.lt_log2_self

/-! ## The nearest natural, ties to even -/

/-- `sn / sd` rounded to the nearest natural, ties to the even one, as
`roundBinary` computes it. -/
def nearestEven (sn sd : Nat) : Nat :=
  if 2 * (sn % sd) > sd then sn / sd + 1 else if 2 * (sn % sd) < sd then sn / sd else sn / sd + sn / sd % 2

/-- `sn / sd` lies within a half of `m`, the ends held where `m` is even. -/
def NearOk (m sn sd : Nat) : Prop :=
  (m % 2 = 0 → 2 * (m * sd) ≤ 2 * sn + sd ∧ 2 * sn ≤ 2 * (m * sd) + sd) ∧
    (m % 2 = 1 → 2 * (m * sd) < 2 * sn + sd ∧ 2 * sn < 2 * (m * sd) + sd)

theorem nearOk_lower {m sn sd : Nat} (h : NearOk m sn sd) :
    2 * (m * sd) ≤ 2 * sn + sd ∧ (m % 2 = 1 → 2 * (m * sd) < 2 * sn + sd) := by
  obtain ⟨h0, h1⟩ := h
  rcases Nat.mod_two_eq_zero_or_one m with p | p
  · exact ⟨(h0 p).1, fun q => absurd q (by omega)⟩
  · exact ⟨Nat.le_of_lt (h1 p).1, fun _ => (h1 p).1⟩

theorem nearOk_upper {m sn sd : Nat} (h : NearOk m sn sd) :
    2 * sn ≤ 2 * (m * sd) + sd ∧ (m % 2 = 1 → 2 * sn < 2 * (m * sd) + sd) := by
  obtain ⟨h0, h1⟩ := h
  rcases Nat.mod_two_eq_zero_or_one m with p | p
  · exact ⟨(h0 p).2, fun q => absurd q (by omega)⟩
  · exact ⟨Nat.le_of_lt (h1 p).2, fun _ => (h1 p).2⟩

theorem nearestEven_ok {sn sd : Nat} (hsd : 0 < sd) : NearOk (nearestEven sn sd) sn sd := by
  have hdm := Nat.div_add_mod sn sd
  have hr := Nat.mod_lt sn hsd
  have hpar := Nat.mod_two_eq_zero_or_one (sn / sd)
  unfold NearOk nearestEven
  generalize sn / sd = d at hdm hpar ⊢
  generalize sn % sd = r at hdm hr ⊢
  have hc : sd * d = d * sd := Nat.mul_comm sd d
  have hs : (d + 1) * sd = d * sd + sd := by rw [Nat.add_mul, Nat.one_mul]
  by_cases c1 : 2 * r > sd
  · rw [ite_eq_left c1, hs]
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> omega
  · rw [ite_eq_right c1]
    by_cases c2 : 2 * r < sd
    · rw [ite_eq_left c2]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> omega
    · rw [ite_eq_right c2]
      rcases hpar with hp | hp
      · rw [hp, Nat.add_zero]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun hq => absurd hq (by omega)⟩ <;> omega
      · rw [hp, hs]
        refine ⟨fun _ => ⟨?_, ?_⟩, fun hq => absurd hq (by omega)⟩ <;> omega

theorem nearOk_not_lt {m m' sn sd : Nat} (hsd : 0 < sd) (h : NearOk m sn sd) (h' : NearOk m' sn sd) :
    ¬ m < m' := by
  intro hlt
  obtain ⟨u, us⟩ := nearOk_upper h
  obtain ⟨l, ls⟩ := nearOk_lower h'
  rcases Nat.lt_or_ge (m + 1) m' with h2 | h2
  · have k : (m + 2) * sd ≤ m' * sd := Nat.mul_le_mul (show m + 2 ≤ m' by omega) (Nat.le_refl sd)
    rw [Nat.add_mul] at k
    omega
  · have hm' : m' = m + 1 := by omega
    have k : m' * sd = m * sd + sd := by rw [hm', Nat.add_mul, Nat.one_mul]
    rcases Nat.mod_two_eq_zero_or_one m with p | p
    · have := ls (by omega)
      omega
    · have := us p
      omega

/-- At most one natural is within a half of `sn / sd` with the ends held only
where it is even. -/
theorem nearOk_unique {m m' sn sd : Nat} (hsd : 0 < sd) (h : NearOk m sn sd) (h' : NearOk m' sn sd) :
    m = m' := by
  have k1 := nearOk_not_lt hsd h h'
  have k2 := nearOk_not_lt hsd h' h
  omega

/-! ## The rounding interval at a scale -/

theorem valid_iff {f : FloatFmt} {b : FloatBits} :
    b.valid f = true ↔ 0 < b.m ∧ b.m < 2 ^ f.prec ∧ f.qmin ≤ b.q ∧
      b.q ≤ f.emax - ((f.prec - 1 : Nat) : Int) ∧ (2 ^ (f.prec - 1) ≤ b.m ∨ b.q = f.qmin) := by
  unfold FloatBits.valid pow2
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Away from the least significand of a binade above the subnormals, nonzero
bits hold `x` exactly where `x * 2 ^ -q` is within a half of `m`, the ends
held where `m` is even. -/
theorem holds_plain {f : FloatFmt} {b : FloatBits} {x : Ratio} (hm : 0 < b.m)
    (hnb : ¬ (b.m = 2 ^ (f.prec - 1) ∧ f.qmin < b.q)) :
    b.holds f x = true ↔ NearOk b.m (scaleNum x b.q) (scaleDen x b.q) := by
  have hlow : b.lower f = Ratio.ofBinary (2 * b.m - 1) (b.q - 1) := by
    unfold FloatBits.lower
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact (hnb ⟨hc.1, hc.2⟩).elim
    · rfl
  have e1 := ofBinary_le (2 * b.m - 1) (b.q - 1) b.q 1 0 x (by omega)
  have e2 := le_ofBinary (2 * b.m + 1) (b.q - 1) b.q 1 0 x (by omega)
  have e3 := ofBinary_lt (2 * b.m - 1) (b.q - 1) b.q 1 0 x (by omega)
  have e4 := lt_ofBinary (2 * b.m + 1) (b.q - 1) b.q 1 0 x (by omega)
  have l1 : (2 * b.m - 1) * 2 ^ 0 * scaleDen x b.q = 2 * (b.m * scaleDen x b.q) - scaleDen x b.q := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.sub_mul, Nat.mul_assoc, Nat.one_mul]
  have l2 : (2 * b.m + 1) * 2 ^ 0 * scaleDen x b.q = 2 * (b.m * scaleDen x b.q) + scaleDen x b.q := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  have l3 : 2 ^ 1 * scaleNum x b.q = 2 * scaleNum x b.q := by rw [Nat.pow_one]
  rw [l1, l3] at e1 e3
  rw [l2, l3] at e2 e4
  have hs : scaleDen x b.q ≤ b.m * scaleDen x b.q := by
    have k := Nat.mul_le_mul (show 1 ≤ b.m from hm) (Nat.le_refl (scaleDen x b.q))
    rw [Nat.one_mul] at k
    exact k
  unfold FloatBits.holds FloatBits.upper NearOk
  rw [hlow]
  rcases Nat.mod_two_eq_zero_or_one b.m with p | p
  · have hc : b.closed = true := by
      unfold FloatBits.closed
      rw [p]
      all_goals decide
    rw [ite_eq_left hc, Bool.and_eq_true, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ => ⟨by omega, h2⟩, fun q => absurd q (by omega)⟩
    · rintro ⟨h1, _⟩
      obtain ⟨k1, k2⟩ := h1 p
      exact ⟨by omega, k2⟩
  · have hc : ¬ (b.closed = true) := by
      unfold FloatBits.closed
      rw [p]
      all_goals decide
    rw [ite_eq_right hc, Bool.and_eq_true, e3, e4]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun q => absurd q (by omega), fun _ => ⟨by omega, h2⟩⟩
    · rintro ⟨_, h1⟩
      obtain ⟨k1, k2⟩ := h1 p
      exact ⟨by omega, k2⟩

/-- At the least significand `P` of a binade above the subnormals, bits hold
`x` exactly where `x` lies between a quarter of the spacing below them and a
half above, both ends held, here at the scale `t = q - 1 + i`. -/
theorem holds_bottom {f : FloatFmt} {b : FloatBits} {x : Ratio} (hm : b.m = 2 ^ (f.prec - 1))
    (hq : f.qmin < b.q) (hPe : 2 ^ (f.prec - 1) % 2 = 0) (t : Int) (i : Nat) (hi : b.q - 1 + i = t) :
    b.holds f x = true ↔
      4 * (2 ^ (f.prec - 1) * scaleDen x t) ≤ 2 * (2 ^ i * scaleNum x t) + scaleDen x t ∧
        2 ^ i * scaleNum x t ≤ 2 * (2 ^ (f.prec - 1) * scaleDen x t) + scaleDen x t := by
  have hlow : b.lower f = Ratio.ofBinary (4 * b.m - 1) (b.q - 2) := by
    unfold FloatBits.lower
    split
    · rfl
    · rename_i hc
      exfalso
      apply hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hm, hq⟩
  have hc : b.closed = true := by
    unfold FloatBits.closed
    rw [hm, hPe]
    all_goals decide
  have e1 := ofBinary_le (4 * b.m - 1) (b.q - 2) t (i + 1) 0 x (by omega)
  have e2 := le_ofBinary (2 * b.m + 1) (b.q - 1) t i 0 x (by omega)
  have l1 : (4 * b.m - 1) * 2 ^ 0 * scaleDen x t = 4 * (b.m * scaleDen x t) - scaleDen x t := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.sub_mul, Nat.mul_assoc, Nat.one_mul]
  have l2 : (2 * b.m + 1) * 2 ^ 0 * scaleDen x t = 2 * (b.m * scaleDen x t) + scaleDen x t := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  have l3 : 2 ^ (i + 1) * scaleNum x t = 2 * (2 ^ i * scaleNum x t) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc]
  rw [l1, l3] at e1
  rw [l2] at e2
  unfold FloatBits.holds
  rw [ite_eq_left hc, Bool.and_eq_true, hlow, e1]
  unfold FloatBits.upper
  rw [e2, hm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

/-! ## `roundBinary` in these terms -/

/-- The exponent of the last significand bit `roundBinary` rounds at. -/
def roundExp (f : FloatFmt) (x : Ratio) : Int :=
  max (roundLog x - ((f.prec - 1 : Nat) : Int)) f.qmin

/-- What `roundBinary` makes of the rounded significand at its exponent. -/
def roundFinish (f : FloatFmt) (neg : Bool) (m0 : Nat) (q0 : Int) : Option FloatBits :=
  let (m, q) := if m0 == pow2 f.prec then (pow2 (f.prec - 1), q0 + 1) else (m0, q0)
  if m == 0 then some ⟨neg, 0, 0⟩
  else if q > f.emax - (f.prec - 1 : Nat) then none
  else some ⟨neg, m, q⟩

theorem roundBinary_eq (f : FloatFmt) (neg : Bool) (x : Ratio) :
    roundBinary f neg x =
      roundFinish f neg (nearestEven (scaleNum x (roundExp f x)) (scaleDen x (roundExp f x))) (roundExp f x) :=
  rfl

theorem roundFinish_top {f : FloatFmt} {neg : Bool} {m0 : Nat} {q0 : Int} (h : m0 = 2 ^ f.prec) :
    roundFinish f neg m0 q0 =
      if q0 + 1 > f.emax - ((f.prec - 1 : Nat) : Int) then none
      else some ⟨neg, 2 ^ (f.prec - 1), q0 + 1⟩ := by
  have hP : 2 ^ (f.prec - 1) ≠ 0 := by
    have := Nat.two_pow_pos (f.prec - 1)
    omega
  subst h
  simp [roundFinish, pow2]

theorem roundFinish_ne {f : FloatFmt} {neg : Bool} {m0 : Nat} {q0 : Int} (h : m0 ≠ 2 ^ f.prec)
    (h0 : m0 ≠ 0) :
    roundFinish f neg m0 q0 =
      if q0 > f.emax - ((f.prec - 1 : Nat) : Int) then none else some ⟨neg, m0, q0⟩ := by
  simp [roundFinish, pow2, h, h0]

theorem roundFinish_zero {f : FloatFmt} {neg : Bool} {q0 : Int} :
    roundFinish f neg 0 q0 = some ⟨neg, 0, 0⟩ := by
  have h0 := Nat.two_pow_pos f.prec
  have h1 : (0 : Nat) ≠ 2 ^ f.prec := by omega
  have h2 : 2 ^ f.prec ≠ 0 := by omega
  first
    | (cases f <;> rfl)
    | simp [roundFinish, pow2, h1, h2]

/-! ## The two directions -/

/-- Nonzero bits `roundBinary` gives are bits of the format, of the sign
asked for, whose rounding interval holds the rational. -/
theorem round_forward {f : FloatFmt} {neg : Bool} {x : Ratio} {b : FloatBits}
    (hN : 0 < x.num) (hD : 0 < x.den) (hb : b.m ≠ 0) (h : roundBinary f neg x = some b) :
    b.valid f = true ∧ b.neg = neg ∧ b.holds f x = true := by
  have hp := fmt_prec f
  have hPP := fmt_pow f
  have hPe := fmt_even f
  have hP2 := fmt_half f
  obtain ⟨hL, hL1⟩ := roundLog_spec hN hD
  obtain ⟨hqa, hqb, hqc⟩ := max_facts (roundLog x - ((f.prec - 1 : Nat) : Int)) f.qmin
  rw [roundBinary_eq] at h
  have hq0def : roundExp f x = max (roundLog x - ((f.prec - 1 : Nat) : Int)) f.qmin := rfl
  rw [← hq0def] at hqa hqb hqc
  generalize roundExp f x = q0 at h hqa hqb hqc
  have hsd := scaleDen_pos hD q0
  have hok := nearestEven_ok (sn := scaleNum x q0) hsd
  generalize nearestEven (scaleNum x q0) (scaleDen x q0) = M at h hok
  -- The rational is below `2 ^ (q0 + p)`.
  have hup : scaleNum x q0 < 2 ^ f.prec * scaleDen x q0 := by
    have k := lt_pow_mono (show roundLog x + 1 ≤ q0 + (f.prec : Int) by omega) hL1
    have k2 := (lt_ofBinary 1 (q0 + (f.prec : Int)) q0 0 f.prec x (by omega)).mp k
    simp only [Nat.pow_zero, Nat.one_mul] at k2
    exact k2
  -- Above the least exponent, it is at least `2 ^ (q0 + p - 1)`.
  have hnorm : f.qmin < q0 → 2 ^ (f.prec - 1) * scaleDen x q0 ≤ scaleNum x q0 := by
    intro hlt
    have k := (ofBinary_le 1 (roundLog x) q0 0 (f.prec - 1) x (by omega)).mp hL
    simp only [Nat.pow_zero, Nat.one_mul] at k
    exact k
  have hMle : M ≤ 2 ^ f.prec := by
    rcases Nat.lt_or_ge (2 ^ f.prec) M with hlt | hge
    · exfalso
      have k : (2 ^ f.prec + 1) * scaleDen x q0 ≤ M * scaleDen x q0 :=
        Nat.mul_le_mul (show 2 ^ f.prec + 1 ≤ M by omega) (Nat.le_refl _)
      rw [Nat.add_mul, Nat.one_mul] at k
      have := (nearOk_lower hok).1
      omega
    · exact hge
  have hMlow : f.qmin < q0 → 2 ^ (f.prec - 1) ≤ M := by
    intro hlt
    have k0 := hnorm hlt
    rcases Nat.lt_or_ge M (2 ^ (f.prec - 1)) with hl | hg
    · exfalso
      have k : (M + 1) * scaleDen x q0 ≤ 2 ^ (f.prec - 1) * scaleDen x q0 :=
        Nat.mul_le_mul (show M + 1 ≤ 2 ^ (f.prec - 1) by omega) (Nat.le_refl _)
      rw [Nat.add_mul, Nat.one_mul] at k
      have := (nearOk_upper hok).1
      omega
    · exact hg
  by_cases hMt : M = 2 ^ f.prec
  · -- The significand rounded up to `2 ^ p`: the bits are `2 ^ (p - 1)` at `q0 + 1`.
    rw [roundFinish_top hMt] at h
    by_cases hc : q0 + 1 > f.emax - ((f.prec - 1 : Nat) : Int)
    · rw [ite_eq_left hc] at h
      simp at h
    · rw [ite_eq_right hc] at h
      have hbe := Option.some.inj h
      have hbm : b.m = 2 ^ (f.prec - 1) := by subst hbe; rfl
      have hbq : b.q = q0 + 1 := by subst hbe; rfl
      have hbn : b.neg = neg := by subst hbe; rfl
      have hMsd : M * scaleDen x q0 = 2 * (2 ^ (f.prec - 1) * scaleDen x q0) := by
        rw [hMt, hPP, Nat.mul_assoc]
      have hup2 : scaleNum x q0 < 2 * (2 ^ (f.prec - 1) * scaleDen x q0) := by
        rw [hPP, Nat.mul_assoc] at hup
        exact hup
      have hlo := (nearOk_lower hok).1
      refine ⟨valid_iff.mpr ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩, hbn,
        (holds_bottom hbm (by omega) hPe q0 0 (by omega)).mpr ⟨?_, ?_⟩⟩
      · rw [Nat.pow_zero, Nat.one_mul]
        omega
      · rw [Nat.pow_zero, Nat.one_mul]
        omega
  · have hM0 : M ≠ 0 := by
      intro hz
      rw [hz, roundFinish_zero] at h
      have hbe := Option.some.inj h
      subst hbe
      exact hb rfl
    rw [roundFinish_ne hMt hM0] at h
    by_cases hc : q0 > f.emax - ((f.prec - 1 : Nat) : Int)
    · rw [ite_eq_left hc] at h
      simp at h
    · rw [ite_eq_right hc] at h
      have hbe := Option.some.inj h
      have hbm : b.m = M := by subst hbe; rfl
      have hbq : b.q = q0 := by subst hbe; rfl
      have hbn : b.neg = neg := by subst hbe; rfl
      have hMlt : M < 2 ^ f.prec := by omega
      refine ⟨valid_iff.mpr ⟨by omega, by omega, by omega, by omega, ?_⟩, hbn, ?_⟩
      · by_cases hlt : f.qmin < q0
        · have := hMlow hlt
          exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · by_cases hbot : b.m = 2 ^ (f.prec - 1) ∧ f.qmin < b.q
        · have hn := hnorm (by omega)
          have hu := (nearOk_upper hok).1
          have hMP : M = 2 ^ (f.prec - 1) := by omega
          rw [hMP] at hu
          apply (holds_bottom hbot.1 hbot.2 hPe q0 1 (by omega)).mpr
          rw [Nat.pow_one]
          constructor <;> omega
        · apply (holds_plain (by omega) hbot).mpr
          rw [hbm, hbq]
          exact hok

/-- Bits of the format whose rounding interval holds the rational are what
`roundBinary` gives it, with the sign asked for. -/
theorem round_converse {f : FloatFmt} {neg : Bool} {x : Ratio} {b : FloatBits}
    (hN : 0 < x.num) (hD : 0 < x.den) (hv : b.valid f = true) (hh : b.holds f x = true) :
    roundBinary f neg x = some ⟨neg, b.m, b.q⟩ := by
  have hp := fmt_prec f
  have hPP := fmt_pow f
  have hPe := fmt_even f
  have hP2 := fmt_half f
  obtain ⟨hm0, hmt, hq1, hq2, hnq⟩ := valid_iff.mp hv
  obtain ⟨hL, hL1⟩ := roundLog_spec hN hD
  have hq0def : roundExp f x = max (roundLog x - ((f.prec - 1 : Nat) : Int)) f.qmin := rfl
  have hsd := scaleDen_pos hD b.q
  -- The upper end at the scale of `q`.
  have hupq : 2 * scaleNum x b.q ≤ 2 * (b.m * scaleDen x b.q) + scaleDen x b.q := by
    by_cases hbot : b.m = 2 ^ (f.prec - 1) ∧ f.qmin < b.q
    · have k := ((holds_bottom hbot.1 hbot.2 hPe b.q 1 (by omega)).mp hh).2
      rw [Nat.pow_one, ← hbot.1] at k
      exact k
    · exact (nearOk_upper ((holds_plain (by omega) hbot).mp hh)).1
  -- The rational is below `2 ^ (q + p)`.
  have hbelow : Ratio.lt x (Ratio.ofBinary 1 (b.q + (f.prec : Int))) = true := by
    apply (lt_ofBinary 1 (b.q + (f.prec : Int)) b.q 0 f.prec x (by omega)).mpr
    simp only [Nat.pow_zero, Nat.one_mul]
    have k : (b.m + 1) * scaleDen x b.q ≤ 2 ^ f.prec * scaleDen x b.q :=
      Nat.mul_le_mul (show b.m + 1 ≤ 2 ^ f.prec by omega) (Nat.le_refl _)
    rw [Nat.add_mul, Nat.one_mul] at k
    omega
  have hLq : roundLog x < b.q + (f.prec : Int) := exp_lt hL hbelow
  by_cases hbot : b.m = 2 ^ (f.prec - 1) ∧ f.qmin < b.q
  · cases hcase : Ratio.le (Ratio.ofBinary 1 (b.q + ((f.prec - 1 : Nat) : Int))) x
    · -- Below `2 ^ (q + p - 1)`: the significand at `q - 1` rounds up to `2 ^ p`.
      have hlt := le_false_iff.mp hcase
      have hLlt : roundLog x < b.q + ((f.prec - 1 : Nat) : Int) := exp_lt hL hlt
      have hsd' := scaleDen_pos hD (b.q - 1)
      have hb' := (holds_bottom hbot.1 hbot.2 hPe (b.q - 1) 0 (by omega)).mp hh
      simp only [Nat.pow_zero, Nat.one_mul] at hb'
      have hge : Ratio.le (Ratio.ofBinary 1 (b.q - 1 + ((f.prec - 1 : Nat) : Int))) x = true := by
        apply (ofBinary_le 1 (b.q - 1 + ((f.prec - 1 : Nat) : Int)) (b.q - 1) 0 (f.prec - 1) x
          (by omega)).mpr
        simp only [Nat.pow_zero, Nat.one_mul]
        have k : 1 * scaleDen x (b.q - 1) ≤ 2 ^ (f.prec - 1) * scaleDen x (b.q - 1) :=
          Nat.mul_le_mul (show 1 ≤ 2 ^ (f.prec - 1) by omega) (Nat.le_refl _)
        omega
      have hLge := exp_lt hge hL1
      have hq0 : roundExp f x = b.q - 1 := by
        rw [hq0def]
        exact max_eq_of (by omega) (by omega) (Or.inl (by omega))
      have hsm : scaleNum x (b.q - 1) < 2 ^ f.prec * scaleDen x (b.q - 1) := by
        have k := (lt_ofBinary 1 (b.q + ((f.prec - 1 : Nat) : Int)) (b.q - 1) 0 f.prec x (by omega)).mp hlt
        simp only [Nat.pow_zero, Nat.one_mul] at k
        exact k
      have hok : NearOk (2 ^ f.prec) (scaleNum x (b.q - 1)) (scaleDen x (b.q - 1)) := by
        have e : 2 ^ f.prec * scaleDen x (b.q - 1) = 2 * (2 ^ (f.prec - 1) * scaleDen x (b.q - 1)) := by
          rw [hPP, Nat.mul_assoc]
        have hev : 2 ^ f.prec % 2 = 0 := by omega
        unfold NearOk
        refine ⟨fun _ => ⟨?_, ?_⟩, fun hq => absurd hq (by omega)⟩ <;> omega
      have hM := nearOk_unique hsd' hok (nearestEven_ok hsd')
      rw [roundBinary_eq, hq0, ← hM, roundFinish_top rfl]
      have hc : ¬ (b.q - 1 + 1 > f.emax - ((f.prec - 1 : Nat) : Int)) := by omega
      rw [ite_eq_right hc, Int.sub_add_cancel, hbot.1]
    · -- At or above `2 ^ (q + p - 1)`: the significand at `q` rounds to `2 ^ (p - 1)`.
      have hLge := exp_lt hcase hL1
      have hq0 : roundExp f x = b.q := by
        rw [hq0def]
        exact max_eq_of (by omega) (by omega) (Or.inl (by omega))
      have hb' := (holds_bottom hbot.1 hbot.2 hPe b.q 1 (by omega)).mp hh
      simp only [Nat.pow_one] at hb'
      have hge : 2 ^ (f.prec - 1) * scaleDen x b.q ≤ scaleNum x b.q := by
        have k := (ofBinary_le 1 (b.q + ((f.prec - 1 : Nat) : Int)) b.q 0 (f.prec - 1) x (by omega)).mp hcase
        simp only [Nat.pow_zero, Nat.one_mul] at k
        exact k
      have hok : NearOk b.m (scaleNum x b.q) (scaleDen x b.q) := by
        rw [hbot.1]
        unfold NearOk
        refine ⟨fun _ => ⟨?_, ?_⟩, fun hq => absurd hq (by omega)⟩ <;> omega
      have hM := nearOk_unique hsd hok (nearestEven_ok hsd)
      rw [roundBinary_eq, hq0, ← hM,
        roundFinish_ne (m0 := b.m) (show b.m ≠ 2 ^ f.prec by omega) (show b.m ≠ 0 by omega)]
      have hc : ¬ (b.q > f.emax - ((f.prec - 1 : Nat) : Int)) := by omega
      rw [ite_eq_right hc]
  · have hok := (holds_plain (by omega) hbot).mp hh
    have hq0 : roundExp f x = b.q := by
      rw [hq0def]
      rcases hnq with hge | hqe
      · by_cases hgt : 2 ^ (f.prec - 1) < b.m
        · have hlo := (nearOk_lower hok).1
          have k : (2 ^ (f.prec - 1) + 1) * scaleDen x b.q ≤ b.m * scaleDen x b.q :=
            Nat.mul_le_mul (show 2 ^ (f.prec - 1) + 1 ≤ b.m by omega) (Nat.le_refl _)
          rw [Nat.add_mul, Nat.one_mul] at k
          have habove : Ratio.le (Ratio.ofBinary 1 (b.q + ((f.prec - 1 : Nat) : Int))) x = true := by
            apply (ofBinary_le 1 (b.q + ((f.prec - 1 : Nat) : Int)) b.q 0 (f.prec - 1) x (by omega)).mpr
            simp only [Nat.pow_zero, Nat.one_mul]
            omega
          have := exp_lt habove hL1
          exact max_eq_of (by omega) (by omega) (Or.inl (by omega))
        · have hqm : b.q = f.qmin := by
            by_cases hne : f.qmin < b.q
            · exact (hbot ⟨by omega, hne⟩).elim
            · omega
          exact max_eq_of (by omega) (by omega) (Or.inr (by omega))
      · exact max_eq_of (by omega) (by omega) (Or.inr (by omega))
    have hM := nearOk_unique hsd hok (nearestEven_ok hsd)
    rw [roundBinary_eq, hq0, ← hM,
      roundFinish_ne (m0 := b.m) (show b.m ≠ 2 ^ f.prec by omega) (show b.m ≠ 0 by omega)]
    have hc : ¬ (b.q > f.emax - ((f.prec - 1 : Nat) : Int)) := by omega
    rw [ite_eq_right hc]

end RoundingProof

/-- `RoundBinaryExact`: `roundBinary` gives nonzero bits exactly where they
are bits of the format of the rational's sign whose rounding interval holds
it. -/
theorem roundBinaryExact : RoundBinaryExact := by
  intro f neg x b hN hD hb
  constructor
  · exact RoundingProof.round_forward hN hD hb
  · rintro ⟨hv, hn, hh⟩
    have e : (⟨neg, b.m, b.q⟩ : FloatBits) = b := by
      subst hn
      rfl
    rw [RoundingProof.round_converse hN hD hv hh, e]

end Kernel
