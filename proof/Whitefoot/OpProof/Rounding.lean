import Whitefoot.OpProof.Common
import Whitefoot.SyntaxProof.Rounding

/-!
# The proofs of part L5: the rounding of a float value and the float conversions' Domains

The finite candidates of OP-17 are read through `decode`. The binary
exponent used to choose their spacing comes from the same `floorLog`
that `roundBinary` uses for float literals.
-/

namespace Kernel
namespace Rounding

open RoundingProof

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
  simp only [decode, hs, hx, hf, beq_iff_eq, ite_eq_right (Nat.ne_of_lt he)]

private theorem encode_fields (s : Bool) {f : FloatFmt} {m : Nat} {q : Int} (h : Fits f m q) :
    let b := finBits f ⟨s, m, q⟩
    b < 2 ^ f.width ∧ decode f b = .fin s m q ∧ b % 2 = m % 2 := by
  obtain ⟨hl, hu, hb, hn⟩ := h
  have ht : ¬ 2 ^ f.prec ≤ m := Nat.not_le_of_lt hb
  by_cases hs : m < 2 ^ f.mbits
  · have hq : q = f.qmin := by omega
    have hz : 0 < 2 ^ f.ebits - 1 := by cases f <;> decide
    have enc : finBits f ⟨s, m, q⟩ = pack f s 0 m := by
      by_cases hm : m = 0
      · subst m
        simp [finBits, pack]
      · simp [finBits, encodeFin, ht, hm, hs, pack, zeroBits]
    obtain ⟨hw, hp, hd⟩ := decode_pack f s 0 m hz hs
    rw [enc]
    exact ⟨hw, by simpa [hq] using hd, hp⟩
  · let e := q + f.mbits + f.bias
    have he : 1 ≤ e := by
      have hmin : f.qmin = 1 - (f.bias : Int) - f.mbits := rfl
      dsimp [e]
      omega
    have hx : e < ((2 ^ f.ebits - 1 : Nat) : Int) := by
      have hmax : f.emax = (f.bias : Int) := rfl
      have := exp_limit f
      dsimp [e]
      omega
    have hr : m - 2 ^ f.mbits < 2 ^ f.mbits := by have := prec_twice f; omega
    have hm : m ≠ 0 := by have := Nat.two_pow_pos f.mbits; omega
    have enc : finBits f ⟨s, m, q⟩ = pack f s e.toNat (m - 2 ^ f.mbits) := by
      have hx' : ¬ ((2 ^ f.ebits - 1 : Nat) : Int) ≤ e := by omega
      dsimp [e] at hx'
      simp [finBits, encodeFin, ht, hm, hs, pack, zeroBits, e, hx']
    obtain ⟨hw, hp, hd⟩ := decode_pack f s e.toNat (m - 2 ^ f.mbits) (by omega) hr
    have hex : e.toNat ≠ 0 := by omega
    have hq : (e.toNat : Int) - f.bias - f.mbits = q := by dsimp [e]; omega
    have hev : 2 ^ f.mbits % 2 = 0 := fmt_even f
    rw [enc]
    refine ⟨hw, ?_, by omega⟩
    simpa only [beq_iff_eq, ite_eq_right hex, hq, Nat.add_sub_of_le (Nat.le_of_not_lt hs)] using hd

/-! ### Distances with a common denominator -/

/-- `z` is the integer coordinate of `v` in units of `1 / D`. -/
private structure AtScale (D : Nat) (z : Int) (v : SignedRatio) : Prop where
  pos : 0 < v.den
  eqn : v.num * D = z * v.den

private theorem cancel_right (a b : Int) {k : Nat} (hk : 0 < k) :
    a * (k : Int) ≤ b * k ↔ a ≤ b :=
  ⟨fun h => Int.le_of_mul_le_mul_right h (by omega),
   fun h => Int.mul_le_mul_of_nonneg_right h (by omega)⟩

private theorem AtScale.le {D : Nat} {a b : Int} {v w : SignedRatio}
    (hv : AtScale D a v) (hw : AtScale D b w) (hD : 0 < D) :
    v.le w ↔ a ≤ b := by
  have hp := Nat.mul_pos hv.pos hw.pos
  rw [SignedRatio.le, ← cancel_right _ _ hD, Int.mul_right_comm v.num, Int.mul_right_comm w.num,
    hv.eqn, hw.eqn, Int.mul_assoc a, Int.mul_assoc b, Int.mul_comm (w.den : Int) (v.den : Int),
    ← Int.natCast_mul, cancel_right _ _ hp]

private theorem AtScale.same {D : Nat} {a b : Int} {v w : SignedRatio}
    (hv : AtScale D a v) (hw : AtScale D b w) (hD : 0 < D) :
    v.same w ↔ a = b := by
  have both : v.same w ↔ v.le w ∧ w.le v := by
    unfold SignedRatio.same SignedRatio.le
    omega
  rw [both, hv.le hw hD, hw.le hv hD]
  omega

private theorem AtScale.dist {D : Nat} {a b : Int} {v w : SignedRatio}
    (hv : AtScale D a v) (hw : AtScale D b w) :
    AtScale D (a - b).natAbs (v.dist w) := by
  refine ⟨Nat.mul_pos hv.pos hw.pos, ?_⟩
  have e : (v.num * w.den - w.num * v.den) * D = (a - b) * (↑(v.den * w.den) : Int) := by
    rw [Int.sub_mul, Int.mul_right_comm v.num, Int.mul_right_comm w.num, hv.eqn, hw.eqn,
      Int.sub_mul, Int.natCast_mul, Int.mul_assoc a, Int.mul_assoc b,
      Int.mul_comm (w.den : Int) (v.den : Int)]
  have ha := congrArg Int.natAbs e
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
  simp only [SignedRatio.dist, ← Int.natCast_mul, ha]

private theorem signed_mul (s : Bool) (n d : Nat) :
    signed s n * (d : Int) = signed s (n * d) := by
  cases s <;> simp [signed, Int.neg_mul]

private def magnitude (n d : Nat) (e : Int) : Ratio :=
  if 0 ≤ e then ⟨n * 2 ^ e.toNat, d⟩ else ⟨n, d * 2 ^ (-e).toNat⟩

private theorem magnitude_pos {n d : Nat} (hn : 0 < n) (hd : 0 < d) (e : Int) :
    0 < (magnitude n d e).num ∧ 0 < (magnitude n d e).den := by
  unfold magnitude
  split
  · exact ⟨Nat.mul_pos hn (Nat.two_pow_pos _), hd⟩
  · exact ⟨hn, Nat.mul_pos hd (Nat.two_pow_pos _)⟩

/-- Take the least spacing as unit, then clear the input denominator `d`.
The input's coordinate is its numerator times `base`, and every finite
significand at exponent `q` measures in multiples of `spacing f d q`. -/
private def base (f : FloatFmt) : Nat := 2 ^ (-f.qmin).toNat

private def spacing (f : FloatFmt) (d : Nat) (q : Int) : Nat :=
  2 ^ (q - f.qmin).toNat * d

private theorem input_scale (f : FloatFmt) (s : Bool) (n d : Nat) (e : Int)
    (hd : 0 < (magnitude n d e).den) :
    let x := magnitude n d e
    AtScale (x.den * base f) (signed s (x.num * base f)) (SignedRatio.ofScaled s n d e) := by
  have he : SignedRatio.ofScaled s n d e =
      ⟨signed s (magnitude n d e).num, (magnitude n d e).den⟩ := by
    unfold SignedRatio.ofScaled magnitude
    split <;> rfl
  rw [he]
  refine ⟨hd, ?_⟩
  simp only [signed_mul, Nat.mul_comm, Nat.mul_left_comm]

private theorem dyadic_scale (s : Bool) (d m : Nat) {f : FloatFmt} {q : Int} (hq : f.qmin ≤ q) :
    AtScale (d * base f) (signed s (m * spacing f d q)) (SignedRatio.ofScaled s m 1 q) := by
  have hmin : f.qmin ≤ 0 := by cases f <;> decide
  unfold SignedRatio.ofScaled
  split
  · have he : (q - f.qmin).toNat = q.toNat + (-f.qmin).toNat := by omega
    refine ⟨Nat.zero_lt_one, ?_⟩
    simp only [signed_mul, spacing, base, he, Nat.pow_add, Nat.mul_one]
    congr 1
    rb_ac
  · have he : (-f.qmin).toNat = (q - f.qmin).toNat + (-q).toNat := by omega
    refine ⟨by simp [Nat.two_pow_pos], ?_⟩
    simp only [signed_mul, spacing, base, he, Nat.pow_add, Nat.one_mul]
    congr 1
    rb_ac

private def lastExp (f : FloatFmt) : Int := f.emax - f.mbits

private theorem exp_range (f : FloatFmt) : f.qmin ≤ lastExp f := by cases f <;> decide

private theorem spacing_shift (d : Nat) {f : FloatFmt} {q t : Int} (hq : f.qmin ≤ q)
    (j : Nat) (ht : t = q + j) :
    spacing f d t = 2 ^ j * spacing f d q := by
  have he : (t - f.qmin).toNat = j + (q - f.qmin).toNat := by omega
  unfold spacing
  rw [he, Nat.pow_add, Nat.mul_assoc]

private theorem spacing_mono (d : Nat) {f : FloatFmt} {q t : Int} (h : q ≤ t) :
    spacing f d q ≤ spacing f d t :=
  Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) (by omega))

/-- The magnitude of the extra candidate, in the same units. It is the
carry out of the last binade. -/
private def limit (f : FloatFmt) (d : Nat) : Nat := 2 ^ f.prec * spacing f d (lastExp f)

private theorem big_scale (f : FloatFmt) (s : Bool) (d : Nat) :
    AtScale (d * base f) (signed s (limit f d)) ((Candidate.big s).value f) := by
  have ht : (f.bias : Int) + 1 = lastExp f + f.prec := by
    unfold lastExp FloatFmt.emax FloatFmt.prec
    omega
  have hr := exp_range f
  have h := dyadic_scale s d 1 (f := f) (q := (f.bias : Int) + 1) (by omega)
  rw [spacing_shift d hr f.prec ht, Nat.one_mul] at h
  exact h

private def OnGrid (f : FloatFmt) (d k : Nat) : Prop :=
  ∃ m q, f.qmin ≤ q ∧ q ≤ lastExp f ∧ m ≤ 2 ^ f.prec ∧ k = m * spacing f d q

private theorem candidate_scale {f : FloatFmt} {c : Candidate} (hc : c.Valid f) (d : Nat) :
    ∃ t k, OnGrid f d k ∧ AtScale (d * base f) (signed t k) (c.value f) := by
  cases c with
  | big t =>
    exact ⟨t, limit f d, ⟨2 ^ f.prec, lastExp f, exp_range f, by omega, by omega, rfl⟩,
      big_scale f t d⟩
  | enc b =>
    obtain ⟨t, m, q, he, h⟩ := finite_fields f b hc.2
    refine ⟨t, m * spacing f d q, ⟨m, q, h.lower, h.upper, Nat.le_of_lt h.bound, rfl⟩, ?_⟩
    simp only [Candidate.value, he]
    exact dyadic_scale t d m h.lower

private theorem grid_limit {f : FloatFmt} {d k : Nat} (h : OnGrid f d k) :
    k ≤ limit f d := by
  obtain ⟨m, q, _, hq, hm, rfl⟩ := h
  exact Nat.mul_le_mul hm (spacing_mono d hq)

/-! ### Choosing an encoding -/

/-- The candidate at coordinate `k` produces `b`. A tie satisfying `p`
certifies that the encoding is even. -/
private def Chosen (f : FloatFmt) (s : Bool) (d k b : Nat) (p : Prop) : Prop :=
  ∃ c : Candidate, c.Valid f ∧ c.result f s = b ∧
    AtScale (d * base f) (signed s k) (c.value f) ∧ (p → c.even = true)

private theorem choose_finite (s : Bool) (d : Nat) {f : FloatFmt} {m : Nat} {q : Int}
    (h : Fits f m q) :
    Chosen f s d (m * spacing f d q) (finBits f ⟨s, m, q⟩) (m % 2 = 0) := by
  obtain ⟨hw, hd, hp⟩ := encode_fields s h
  refine ⟨.enc (finBits f ⟨s, m, q⟩), ⟨hw, ?_⟩, ?_, ?_, ?_⟩
  · simp [isNonFinite, hd]
  · simp only [Candidate.result, hd]
    by_cases hz : m = 0
    · simp [hz, finBits]
    · simp [hz]
  · simp only [Candidate.value, hd]
    exact dyadic_scale s d m h.lower
  · intro he
    simp [Candidate.even, hp, he]

private theorem choose_big (f : FloatFmt) (s : Bool) (d : Nat) (p : Prop) :
    Chosen f s d (limit f d) (infBits f s) p :=
  ⟨.big s, trivial, rfl, big_scale f s d, fun _ => rfl⟩

private def finish (f : FloatFmt) (s : Bool) (m : Nat) (q : Int) : Nat :=
  match roundFinish f s m q with
  | some b => finBits f b
  | none => infBits f s

private theorem finish_over (s : Bool) {f : FloatFmt} {q : Int} {m : Nat}
    (hq : lastExp f < q) (hm : 0 < m) : finish f s m q = infBits f s := by
  have hu : f.emax - ((f.prec - 1 : Nat) : Int) < q := hq
  unfold finish
  by_cases he : m = 2 ^ f.prec
  · have hv : q + 1 > f.emax - ((f.prec - 1 : Nat) : Int) := by omega
    rw [roundFinish_top he, ite_eq_left hv]
  · rw [roundFinish_ne he (Nat.ne_of_gt hm), ite_eq_left hu]

/-- Both endpoints of a spacing in range can be encoded. At a carry the
next exponent has twice the spacing and half the significand. -/
private theorem choose_in_range (s : Bool) (d : Nat) {f : FloatFmt} {q : Int} {m : Nat}
    (hl : f.qmin ≤ q) (hu : q ≤ lastExp f) (hb : m ≤ 2 ^ f.prec)
    (hn : q = f.qmin ∨ 2 ^ f.mbits ≤ m) :
    Chosen f s d (m * spacing f d q) (finish f s m q) (m % 2 = 0) := by
  have hu' : q ≤ f.emax - ((f.prec - 1 : Nat) : Int) := hu
  unfold finish
  by_cases hc : m = 2 ^ f.prec
  · rw [roundFinish_top hc]
    subst m
    by_cases hot : q + 1 > f.emax - ((f.prec - 1 : Nat) : Int)
    · rw [ite_eq_left hot]
      have eq : q = lastExp f := by
        change q = f.emax - ((f.prec - 1 : Nat) : Int)
        omega
      rw [eq]
      exact choose_big f s d _
    · rw [ite_eq_right hot]
      have hcarry : 2 ^ f.prec * spacing f d q =
          2 ^ f.mbits * spacing f d (q + 1) := by
        rw [spacing_shift d hl 1 (t := q + 1) (by omega), FloatFmt.prec, Nat.pow_add, Nat.mul_assoc]
      have h : Fits f (2 ^ f.mbits) (q + 1) := by
        have hp := prec_twice f
        have hp0 := Nat.two_pow_pos f.mbits
        have ht : f.prec - 1 = f.mbits := rfl
        constructor <;> omega
      obtain ⟨c, hv, hr, hv', he⟩ := choose_finite s d h
      rw [hcarry]
      exact ⟨c, hv, hr, hv', fun _ => he (fmt_even f)⟩
  · have h : Fits f m q := ⟨hl, hu, by omega, hn⟩
    by_cases hz : m = 0
    · subst m
      rw [roundFinish_zero]
      exact choose_finite s d h
    · have hnq : ¬ q > f.emax - ((f.prec - 1 : Nat) : Int) := by omega
      rw [roundFinish_ne hc hz, ite_eq_right hnq]
      exact choose_finite s d h

/-! ### The spacing selected by the logarithm -/

private theorem near_scale {m n d k : Nat} (hk : 0 < k) :
    NearOk m (n * k) (d * k) ↔ NearOk m n d := by
  have lt (a b : Nat) : a * k < b * k ↔ a < b :=
    ⟨rb_lt_of_mul_lt, rb_mul_lt hk⟩
  simp only [NearOk, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_le_mul_right_iff hk, lt]

private theorem scale_eq (x : Ratio) {f : FloatFmt} {q : Int} (hq : f.qmin ≤ q) :
    scaleNum x q * spacing f x.den q = x.num * base f * scaleDen x q := by
  obtain ⟨u, v, he, hs⟩ := ofBinary_split 1 (-q)
  have hmin : f.qmin ≤ 0 := by cases f <;> decide
  have hp : 2 ^ u * 2 ^ (q - f.qmin).toNat = 2 ^ (-f.qmin).toNat * 2 ^ v := by
    rw [← Nat.pow_add, ← Nat.pow_add, show u + (q - f.qmin).toNat =
      (-f.qmin).toNat + v by omega]
  simp only [scaleNum, scaleDen, hs, Nat.one_mul, spacing, base]
  calc
    _ = x.num * x.den * (2 ^ u * 2 ^ (q - f.qmin).toNat) := by rb_ac
    _ = _ := by rw [hp]; rb_ac

private def mantissa (f : FloatFmt) (x : Ratio) : Nat :=
  nearestEven (scaleNum x (roundExp f x)) (scaleDen x (roundExp f x))

/-- At and below the first normal binade the spacing stays fixed.
Above it the leading bit of the lower neighbor is set. -/
private structure Cell (f : FloatFmt) (d a : Nat) (q : Int) (m : Nat) : Prop where
  least : f.qmin ≤ q
  pos : 0 < spacing f d q
  near : NearOk m a (spacing f d q)
  upper : a < 2 ^ f.prec * spacing f d q
  lower : f.qmin < q → 2 ^ f.mbits * spacing f d q ≤ a

private theorem rounding_cell (f : FloatFmt) {x : Ratio} (hn : 0 < x.num) (hd : 0 < x.den) :
    Cell f x.den (x.num * base f) (roundExp f x) (mantissa f x) := by
  let q := roundExp f x
  have hq : q = max (roundLog x - (f.mbits : Int)) f.qmin := rfl
  obtain ⟨hl, hmin, he⟩ := max_facts (roundLog x - (f.mbits : Int)) f.qmin
  rw [← hq] at hl hmin he
  have hs := scaleDen_pos hd q
  have hu : 0 < spacing f x.den q := Nat.mul_pos (Nat.two_pow_pos _) hd
  have eq := scale_eq x hmin
  have transfer (k : Nat) :=
    rb_transfer hu hs (show k * scaleDen x q * spacing f x.den q =
      k * spacing f x.den q * scaleDen x q by rb_ac) eq
  obtain ⟨hlo, hhi⟩ := roundLog_spec hn hd
  refine ⟨hmin, hu, ?_, ?_, ?_⟩
  · have h := (near_scale hu).mpr (nearestEven_ok (sn := scaleNum x q) hs)
    rw [eq, Nat.mul_comm (scaleDen x q)] at h
    exact (near_scale hs).mp h
  · have hp : f.prec = f.mbits + 1 := rfl
    have hx := lt_pow_mono (show roundLog x + 1 ≤ q + (f.prec : Int) by omega) hhi
    have h := (lt_ofBinary 1 (q + (f.prec : Int)) q 0 f.prec x (by omega)).mp hx
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact (rb_transfer hu hs eq (show 2 ^ f.prec * scaleDen x q * spacing f x.den q =
      2 ^ f.prec * spacing f x.den q * scaleDen x q by rb_ac)).2.mp h
  · intro hgt
    change f.qmin < q at hgt
    have h := (ofBinary_le 1 (roundLog x) q 0 f.mbits x (by omega)).mp hlo
    simp only [Nat.pow_zero, Nat.one_mul] at h
    exact (transfer _).1.mp h

private theorem bracket (a : Nat) {u : Nat} (hu : 0 < u) :
    a / u * u ≤ a ∧ a < (a / u + 1) * u := by
  have h := Nat.div_add_mod a u
  rw [Nat.mul_comm u] at h
  have := Nat.mod_lt a hu
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem neighbors {a m u : Nat} (hu : 0 < u) (h : NearOk m a u) :
    m = a / u ∨ m = a / u + 1 := by
  obtain ⟨hl, hr⟩ := bracket a hu
  have lo := (nearOk_lower h).1
  have hi := (nearOk_upper h).1
  by_cases h₁ : m < a / u
  · have h₂ := Nat.mul_le_mul_right u (Nat.succ_le_of_lt h₁)
    rw [Nat.succ_mul] at h₂
    omega
  by_cases h₃ : a / u + 1 < m
  · have h₄ := Nat.mul_le_mul_right u (Nat.succ_le_of_lt h₃)
    rw [Nat.succ_mul] at h₄
    omega
  omega

private theorem Cell.bounds {f : FloatFmt} {d a m : Nat} {q : Int} (h : Cell f d a q m) :
    m ≤ 2 ^ f.prec ∧ (q = f.qmin ∨ 2 ^ f.mbits ≤ m) := by
  have hpair := neighbors h.pos h.near
  have ht := rb_lt_of_mul_lt (Nat.lt_of_le_of_lt (bracket a h.pos).1 h.upper)
  refine ⟨by omega, ?_⟩
  by_cases he : q = f.qmin
  · exact Or.inl he
  have hl := h.least
  have hb := (Nat.le_div_iff_mul_le h.pos).mpr (h.lower (by omega))
  omega

private theorem finer {f : FloatFmt} (d : Nat) {t q : Int} (ht : f.qmin ≤ t) (hlt : t < q) :
    2 ^ f.prec * spacing f d t ≤ 2 ^ f.mbits * spacing f d q := by
  have hs := spacing_mono (f := f) d (show t + 1 ≤ q by omega)
  rw [spacing_shift d ht 1 (t := t + 1) (by omega)] at hs
  rw [FloatFmt.prec, Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hs

private theorem Cell.over {f : FloatFmt} {d a m : Nat} {q : Int} (h : Cell f d a q m)
    (ht : lastExp f < q) : limit f d ≤ a := by
  have hmin := exp_range f
  exact Nat.le_trans (finer d hmin ht) (h.lower (by omega))

/-- A coarser candidate is an integer multiple of the selected spacing.
All finer candidates end at or below the start of this binade. -/
private theorem grid_gap {f : FloatFmt} {d a m k : Nat} {q : Int}
    (h : Cell f d a q m) (hg : OnGrid f d k) :
    let u := spacing f d q
    k ≤ a / u * u ∨ (a / u + 1) * u ≤ k := by
  obtain ⟨j, t, ht, _, hj, rfl⟩ := hg
  by_cases hq : q ≤ t
  · rw [spacing_shift d h.least (t - q).toNat (t := t) (by omega), ← Nat.mul_assoc]
    rcases Nat.lt_or_ge (a / spacing f d q) (j * 2 ^ (t - q).toNat) with hl | hr
    · exact Or.inr (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hl))
    · exact Or.inl (Nat.mul_le_mul_right _ hr)
  · have hlow := h.lower (by omega)
    exact Or.inl (Nat.le_trans (Nat.mul_le_mul_right _ hj)
      (Nat.le_trans (finer d ht (by omega : t < q))
        (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le h.pos).mpr hlow))))

/-! ### Comparing the two neighbors with every candidate -/

private def Best (a y z : Int) (p : Prop) : Prop :=
  (a - y).natAbs ≤ (a - z).natAbs ∧
    ((a - z).natAbs = (a - y).natAbs → z ≠ y → p)

private theorem Best.reflect {a y z : Int} {p : Prop} (h : Best a y z p) :
    Best (-a) (-y) (-z) p := by
  rw [Best, show -a - -y = -(a - y) by omega, show -a - -z = -(a - z) by omega,
    Int.natAbs_neg, Int.natAbs_neg]
  exact ⟨h.1, fun he hn => h.2 he (fun eq => hn (congrArg Neg.neg eq))⟩

private theorem with_signs {a y k : Nat} {p : Prop} (s t : Bool)
    (h : ∀ r, Best a y (signed r k) p) :
    Best (signed s a) (signed s y) (signed t k) p := by
  cases s with
  | false => exact h t
  | true =>
    cases t
    · simpa [signed] using (h true).reflect
    · exact (h false).reflect

private theorem closest_neighbor {a m u : Nat} {z : Int} (hu : 0 < u) (h : NearOk m a u)
    (gap : z ≤ (↑(a / u * u) : Int) ∨ (↑((a / u + 1) * u) : Int) ≤ z) :
    Best a (m * u : Nat) z (m % 2 = 0) := by
  have hb := bracket a hu
  have hy : m * u = a / u * u ∨ m * u = (a / u + 1) * u := by
    rcases neighbors hu h with he | he <;> rw [he] <;> simp
  rw [Nat.add_mul, Nat.one_mul] at hb hy gap
  obtain ⟨hl, hls⟩ := nearOk_lower h
  obtain ⟨hr, hrs⟩ := nearOk_upper h
  constructor
  · omega
  · intro he hn
    by_cases even : m % 2 = 0
    · exact even
    have h₁ := hls (by omega)
    have h₂ := hrs (by omega)
    omega

/-- The sign opposite the input's puts a candidate below the lower
neighbor when measured along the input's direction. -/
private theorem select_best (f : FloatFmt) (s : Bool) {x : Ratio} (hn : 0 < x.num) (hd : 0 < x.den) :
    ∃ y p, Chosen f s x.den y (finish f s (mantissa f x) (roundExp f x)) p ∧
      ∀ t k, OnGrid f x.den k →
        Best (signed s (x.num * base f)) (signed s y) (signed t k) p := by
  have h := rounding_cell f hn hd
  obtain ⟨hb, hl⟩ := h.bounds
  by_cases hq : roundExp f x ≤ lastExp f
  · refine ⟨_, _, choose_in_range s x.den h.least hq hb hl, ?_⟩
    intro t k hg
    apply with_signs s t
    intro r
    apply closest_neighbor h.pos h.near
    have := grid_gap h hg
    cases r <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have ht : lastExp f < roundExp f x := by omega
    have hmin := exp_range f
    have hm : 0 < mantissa f x := by have := Nat.two_pow_pos f.mbits; omega
    have hab := h.over ht
    rw [finish_over s ht hm]
    refine ⟨_, True, choose_big f s x.den True, ?_⟩
    intro t k hg
    apply with_signs s t
    intro r
    have := grid_limit hg
    refine ⟨?_, fun _ _ => trivial⟩
    cases r <;> simp [signed] <;> omega

end Rounding

open Rounding in
theorem roundIsRounding : RoundIsRounding := by
  intro f s n d e hn hd
  let x := magnitude n d e
  obtain ⟨hx, hy⟩ := magnitude_pos hn hd e
  have hD : 0 < x.den * base f := Nat.mul_pos hy (Nat.two_pow_pos _)
  have hv := input_scale f s n d e hy
  obtain ⟨y, p, ⟨c, hc, hr, hw, he⟩, best⟩ := select_best f s hx hy
  refine ⟨c, hc, hr, ?_, ?_⟩
  · intro c' hc'
    obtain ⟨t, k, hg, hz⟩ := candidate_scale hc' x.den
    exact ((hv.dist hw).le (hv.dist hz) hD).mpr (Int.ofNat_le.mpr (best t k hg).1)
  · intro c' hc' hd' hne
    obtain ⟨t, k, hg, hz⟩ := candidate_scale hc' x.den
    have heq := ((hv.dist hz).same (hv.dist hw) hD).mp hd'
    exact he ((best t k hg).2 (by exact_mod_cast heq) (fun eq => hne ((hz.same hw hD).mpr eq)))

/-! ### Conversion into a float format -/

namespace Rounding
open RoundingProof

/-- When the input itself lies on the grid, its distance to the selected
neighbor must be zero. Below the overflow candidate the neighbor then
encodes directly, with no carry. -/
private theorem Cell.decode_exact {f : FloatFmt} {d a m : Nat} {q : Int} (h : Cell f d a q m)
    (s : Bool) (ha : 0 < a) (hg : OnGrid f d a) (hlt : a < limit f d) :
    decode f (finish f s m q) = .fin s m q ∧ a = m * spacing f d q := by
  have gap := grid_gap h hg
  have best := (closest_neighbor (z := (a : Int)) h.pos h.near (by omega)).1
  have he : a = m * spacing f d q := by omega
  have hm : m ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at he
    omega
  have upper := h.upper
  rw [he] at upper
  have hb := rb_lt_of_mul_lt upper
  have hu : q ≤ lastExp f := by
    by_cases ht : lastExp f < q
    · exact absurd (h.over ht) (Nat.not_le_of_lt hlt)
    · omega
  have hf : Fits f m q := ⟨h.least, hu, hb, h.bounds.2⟩
  have hq : ¬ q > f.emax - ((f.prec - 1 : Nat) : Int) := show ¬ lastExp f < q by omega
  unfold finish
  rw [roundFinish_ne (Nat.ne_of_lt hb) hm, ite_eq_right hq]
  exact ⟨(encode_fields s hf).2.1, he⟩

/-- `numCmp` uses the lesser of the two exponents as unit. Change both
coordinates to that unit by cancelling its positive spacing. -/
private theorem numCmp_of_equal {f : FloatFmt} {n m : Nat} {t q : Int}
    (ht : f.qmin ≤ t) (hq : f.qmin ≤ q) (he : n * spacing f 1 t = m * spacing f 1 q) :
    numCmp (.fin false n t) (.fin false m q) = .eq := by
  have hl : f.qmin ≤ min t q := by omega
  have hp : 0 < spacing f 1 (min t q) := Nat.mul_pos (Nat.two_pow_pos _) Nat.zero_lt_one
  have eq : n * 2 ^ (t - min t q).toNat = m * 2 ^ (q - min t q).toNat := by
    rw [spacing_shift 1 hl (t - min t q).toNat (t := t) (by omega),
        spacing_shift 1 hl (q - min t q).toNat (t := q) (by omega),
        ← Nat.mul_assoc, ← Nat.mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_right hp he
  simp only [numCmp, eq]
  simp

/-- Exponent zero puts every integer magnitude through 2^p on the grid.
The endpoint is also on it, at the start of the next binade. -/
private theorem roundBits_exact (f : FloatFmt) (s : Bool) {n : Nat} (hn : 0 < n)
    (hb : n ≤ 2 ^ f.prec) :
    ∃ m q, decode f (roundBits f s n 1 0) = .fin s m q ∧
      numCmp (.fin false n 0) (.fin false m q) = .eq := by
  have h0 : f.qmin ≤ 0 := by cases f <;> decide
  have ht : 0 < lastExp f := by cases f <;> decide
  have hs : spacing f 1 0 = base f := by simp [spacing, base]
  have hg : OnGrid f 1 (n * base f) := ⟨n, 0, h0, by omega, hb, by rw [hs]⟩
  have hlt : n * base f < limit f 1 := by
    rw [← hs]
    have hp : 2 ^ f.mbits < 2 ^ f.prec := by
      have := prec_twice f
      have := Nat.two_pow_pos f.mbits
      omega
    have hu : 0 < spacing f 1 (lastExp f) := Nat.mul_pos (Nat.two_pow_pos _) Nat.zero_lt_one
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ hb) (finer 1 h0 ht))
      (rb_mul_lt hu hp)
  let x : Ratio := ⟨n, 1⟩
  have h : Cell f 1 (n * base f) (roundExp f x) (mantissa f x) :=
    rounding_cell f (x := x) hn Nat.zero_lt_one
  obtain ⟨hd, he⟩ := h.decode_exact s (Nat.mul_pos hn (Nat.two_pow_pos _)) hg hlt
  have hx : magnitude n 1 0 = x := by simp [magnitude, x]
  refine ⟨mantissa f x, roundExp f x, ?_, numCmp_of_equal h0 h.least (by rw [hs, he])⟩
  change decode f (finish f s (mantissa f (magnitude n 1 0)) (roundExp f (magnitude n 1 0))) = _
  rw [hx]
  exact hd

end Rounding

open Rounding in
theorem intToFloatDerivedDomainSound : IntToFloatDerivedDomainSound := by
  intro t f x _ hlo hhi
  have hc : convClass (.int t) (.float f) = .intFloat := rfl
  simp only [IntTy.val, cvtDomain, hc]
  by_cases hz : x.natAbs = 0
  · simp [exactBits?, hz]
  obtain ⟨m, q, hd, he⟩ := roundBits_exact f (decide (x < 0)) (n := x.natAbs) (by omega) (by omega)
  simp [exactBits?, hz, hd, he]

theorem floatConversionOutsideDomainFinite : FloatConversionOutsideDomainFinite := by
  intro s f a ha hd
  cases s with
  | int _ => exact Or.inl rfl
  | float g =>
    right
    cases g <;> cases f <;> simp [cvtDomain, convClass] at hd
    cases a with
    | float w b =>
      simp only [isValueOf, Bool.and_eq_true, beq_iff_eq] at ha
      change (isNonFinite .f64 b || floatRepresentable .f64 .f32 b) = false at hd
      exact ⟨b, rfl, rfl, congrArg (fun k => Owned.float k b) ha.1, (Bool.or_eq_false_iff.mp hd).1⟩
    | _ => simp [isValueOf] at ha

end Kernel
