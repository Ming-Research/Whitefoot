module

public import Whitefoot.DerivationProof.Theory

/-! # Bounds when a closed pair supplies a disequality

A comparison E ≤ 0 already excludes E = 1. If that exclusion advances
a tightened row past its old end, the row at that end is proportional
to E - 1. Use E's own last unexcluded bound to limit the advance, including
any further steps due to other exclusions. -/

@[expose] public section


namespace Kernel.Der.Parts

open TheoryProof

theorem scaled_eval (p : Affine) (x : Atom → Int) (d : Int) :
    p.evalScaled x d = p.eval x + (d - 1) * p.eval (fun _ => 0) := by
  rw [Affine.evalScaled_eq, Affine.eval_eq, Affine.eval_eq, Affine.terms_zero,
    Int.add_zero, Int.sub_mul, Int.one_mul, Int.mul_comm d]
  omega

private theorem bound_multiple {E r : Affine} (he : E.Normal) {m : Int}
    (hm : ∀ t, E.eval t = 1 + m * r.eval t) :
    m ∣ E.const - 1 ∧ ∀ u ∈ E.coeffs, m ∣ u.2 := by
  have h0 := hm (fun _ => 0)
  rw [Affine.eval_eq, Affine.terms_zero, Int.add_zero] at h0
  refine ⟨⟨r.eval (fun _ => 0), by omega⟩, fun u hu => ?_⟩
  let t := fun a => if a = u.1 then (1 : Int) else 0
  have h1 := hm t
  rw [Affine.eval_eq, show Affine.terms t E.coeffs = u.2 from cf_of_mem he hu] at h1
  exact ⟨r.eval t - r.eval (fun _ => 0), by rw [Int.mul_sub]; omega⟩

private theorem bound_scaled {E r : Affine} {m : Int}
    (hm : ∀ t, E.eval t = 1 + m * r.eval t) (x : Atom → Int) (d : Int) :
    E.evalScaled x d = d + m * r.evalScaled x d := by
  rw [scaled_eval, scaled_eval, hm, hm, Int.mul_add (d - 1), Int.mul_one,
    Int.mul_left_comm (d - 1) m, Int.mul_add m]
  omega

/-- The old exclusions are still enough at the end forced by E ≤ 0. -/
private theorem bound_stop {E r : Affine} (he : E.Normal) {m : Int}
    (hev : ∀ t, E.eval t = 1 + m * r.eval t)
    {ns : List Affine} (hn : ∀ q ∈ ns, q.Normal) (hne : ∀ q ∈ ns, ¬ ∀ t, q.eval t = 0)
    {x : Atom → Int} {d : Int} (hd : 0 < d) (hr : r.evalScaled x d ≤ 0)
    (hb : (strictEnd ns (tighten E)).evalScaled x d ≤ 0) :
    ∃ z : Int, 0 < z ∧ r.evalScaled x d + z * d ≤ 0 ∧
      ∀ q ∈ ns, ∀ a : Int, a ≠ 0 → ¬ ∀ t, q.eval t = a * (r.eval t + z) := by
  have hsc := bound_scaled hev x d
  have hp : 0 < m := by
    obtain ⟨V, hv, _, hx, _⟩ := row_end he hn hne (g := 1) (by omega)
      (fun u _ => Int.one_dvd u.2) hd hb
    have hvd := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt hd)
    rw [Int.zero_mul] at hvd
    apply Classical.byContradiction
    intro h
    have h1 := Int.mul_nonneg (show 0 ≤ -m by omega) (show 0 ≤ -r.evalScaled x d by omega)
    rw [Int.neg_mul, Int.mul_neg] at h1
    omega
  obtain ⟨hc, hu⟩ := bound_multiple he hev
  obtain ⟨V, hv, hdiv, hx, hstop⟩ := row_end he hn hne hp hu hd hb
  obtain ⟨w, hw⟩ := Int.dvd_add hdiv hc
  have hw0 : w < 0 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ w by omega)
    omega
  refine ⟨-w, by omega, ?_, ?_⟩
  · have hvw : V = 1 + m * w := by omega
    rw [hvw, Int.add_mul, Int.one_mul, Int.mul_assoc] at hx
    rw [Int.neg_mul]
    apply Classical.byContradiction
    intro h
    have := Int.mul_pos hp (show 0 < r.evalScaled x d - w * d by omega)
    rw [Int.mul_sub] at this
    omega
  · intro q hq a ha h
    apply hstop q hq a ha
    intro t
    rw [h, Int.mul_left_comm, Int.mul_add, Int.mul_neg, hev]
    congr 1
    omega

/-- Each new exclusion either repeats an old one up to sign, is constant,
or excludes the value 1 of an existing nonpositive expression. -/
def Covered (ns : List Affine) (x : Atom → Int) (d : Int) (q : Affine) : Prop :=
  (∀ t u, q.eval t = q.eval u) ∨
  (∃ p ∈ ns, (∀ t, p.eval t = q.eval t) ∨ (∀ t, p.eval t = -q.eval t)) ∨
  ∃ E : Affine, E.Normal ∧ (strictEnd ns (tighten E)).evalScaled x d ≤ 0 ∧
    ((∀ t, E.eval t = 1 + q.eval t) ∨ (∀ t, E.eval t = 1 - q.eval t))

theorem strict_covered {ns ns' : List Affine} (hn : ∀ q ∈ ns, q.Normal)
    (hn' : ∀ q ∈ ns', q.Normal) (hne : ∀ q ∈ ns, ¬ ∀ t, q.eval t = 0)
    {x : Atom → Int} {d : Int} (hd : 0 < d)
    (hcov : ∀ q ∈ ns', Covered ns x d q)
    (hone : ∀ p ∈ ns', p ∉ ns → ∀ q ∈ ns', q ∉ ns → p = q) {r : Affine} (hr : r.Normal)
    (hold : (strictEnd ns r).evalScaled x d ≤ 0) :
    (strictEnd ns' r).evalScaled x d ≤ 0 := by
  obtain ⟨j, hj, _, hstop⟩ := strictEnd_spec ns r hr hn
  obtain ⟨k, hk, hlow, _⟩ := strictEnd_spec ns' r hr hn'
  rw [hj] at hold
  rw [hk, evalScaled_up]
  suffices h : k ≤ j ∨ ∃ z : Int, (k : Int) ≤ j + z ∧ (r.up j).evalScaled x d + z * d ≤ 0 by
    rcases h with h | ⟨z, h, hz⟩
    · rw [evalScaled_up] at hold
      have := Int.mul_le_mul_of_nonneg_right (show (k : Int) ≤ j by omega) (Int.le_of_lt hd)
      omega
    · rw [evalScaled_up] at hz
      have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hd)
      rw [Int.add_mul] at this
      omega
  by_cases hkj : k ≤ j
  · exact Or.inl hkj
  right
  obtain ⟨q, hq, hmul⟩ := hlow j (by omega)
  obtain ⟨hc, m, hm, hev⟩ := (multipleOf_iff (up_normal hr j) (hn' q hq)).mp hmul
  rcases hcov q hq with h | ⟨p, hp, h⟩ | ⟨E, he, hb, h⟩
  · obtain ⟨t, u, htu⟩ := two_values (up_normal hr j) hc
    exact absurd (Int.eq_of_mul_eq_mul_left hm ((hev t).symm.trans ((h t u).trans (hev u)))) htu
  · have hmp : (r.up j).multipleOf p = true := by
      apply (multipleOf_iff (up_normal hr j) (hn p hp)).mpr
      rcases h with h | h
      · exact ⟨hc, m, hm, fun t => (h t).trans (hev t)⟩
      · exact ⟨hc, -m, by omega, fun t => by rw [h, hev, Int.neg_mul]⟩
    rw [hstop p hp] at hmp
    cases hmp
  · have em : ∃ a : Int, a ≠ 0 ∧ ∀ t, E.eval t = 1 + a * (r.up j).eval t := by
      rcases h with h | h
      · exact ⟨m, hm, fun t => by rw [h, hev]⟩
      · exact ⟨-m, by omega, fun t => by rw [h, hev, Int.neg_mul]; omega⟩
    obtain ⟨_, _, heq⟩ := em
    obtain ⟨z, hz, hx, hs⟩ := bound_stop he heq hn hne hd hold hb
    refine ⟨z, ?_, hx⟩
    apply Classical.byContradiction
    intro hlt
    obtain ⟨p, hp, hmp⟩ := hlow (j + z.toNat) (by omega)
    obtain ⟨_, b, hb0, hpv⟩ := (multipleOf_iff (up_normal hr _) (hn' p hp)).mp hmp
    have hv : ∀ t, p.eval t = b * ((r.up j).eval t + z) := by
      intro t
      rw [hpv, eval_up, eval_up]
      congr 1
      omega
    by_cases hu : p ∈ ns
    · exact hs p hu b hb0 hv
    have hq0 : q ∉ ns := by
      intro hmem
      rw [hstop q hmem] at hmul
      cases hmul
    have hnxt := multiple_once (up_normal hr j) (hn' q hq) (k := z.toNat) (by omega) hmul
    rw [up_up, ← Int.natCast_add, ← hone p hp hu q hq hq0, hmp] at hnxt
    cases hnxt

end Kernel.Der.Parts
