module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationProof.Solve
public import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1's theory step

The theory step is sound, its verdict is the same under every choice, and a
contradictory set stays contradictory as literals and reads are added
(`DerTheorySound`, `DerTheoryChoiceFree`, `DerContradictionMonotone`),
each proved from `DerSolveExact` and `DerFMDecidesRational`.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

Soundness: where every literal holds, `DerSolveExact` gives a solution and a
parameter vector at which the solution takes the literals' values, so each of
the seven contradiction tests names a literal that fails; for the last, the
parameter vector is an integer point of every tightened inequality, and of
each made strict, as it is not zero where an excluded value ends the bound
(`strictEnd_sound`), and `DerFMDecidesRational` says elimination then finds
none contradictory.

Monotonicity and freedom of choice rest on one lemma, `theory_lift`: where
solving more equalities and reads, in any order, gives only valuations solving
fewer gives (`DerSolveExact`, its last part), each test that holds of the
fewer holds of the more. Its core, `tests_lift`, asks only that every
valuation of the one solution be one of the other's and that every literal of
the one list be one of the other's, so it serves lists that hold the same
literals in another order too. The first six tests ask only whether an expression
written over the parameters is zero, or constant, at every parameter vector,
and every vector of the larger solution is one of the smaller's. For the
inequalities, a rational point `x / d` of the larger rows gives the rational
point `((d - 1)·t0 + t1) / d` of the smaller rows, `t0` and `t1` the smaller
solution's vectors at the larger's vectors `0` and `x`. Both rows of one
inequality bound its expression: the larger by a value `V` that is no
excluded value of the larger list (`row_end`), the smaller by the greatest
integer value at most zero its expression can take, less one step for each
excluded value it meets. `V` is a value of that kind, and where the two agree
an excluded value of the smaller list is one of the larger, so each step keeps
the smaller's bound at least `V` (`strict_transfer`).
-/

@[expose] public section


namespace Kernel.Der.TheoryProof

/-! ## Values of expressions -/

theorem terms_congr {v w : Atom → Int} :
    ∀ (l : List (Atom × Int)), (∀ u ∈ l, v u.1 = w u.1) → Affine.terms v l = Affine.terms w l
  | [], _ => rfl
  | u :: rest, h => by
    rw [Affine.terms_cons, Affine.terms_cons, h u List.mem_cons_self,
      terms_congr rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- An expression's value depends only on the values of its atoms. -/
theorem eval_congr {v w : Atom → Int} (p : Affine) (h : ∀ a ∈ p.atoms, v a = w a) :
    p.eval v = p.eval w := by
  rw [Affine.eval_eq, Affine.eval_eq,
    terms_congr p.coeffs (fun u hu => h u.1 (List.mem_map_of_mem hu))]

theorem terms_lin (t0 t1 : Atom → Int) (k : Int) (l : List (Atom × Int)) :
    Affine.terms (fun a => k * t0 a + t1 a) l = k * Affine.terms t0 l + Affine.terms t1 l := by
  induction l with
  | nil => simp
  | cons u rest ih =>
    simp only [Affine.terms_cons, ih]
    have h1 : u.2 * (k * t0 u.1 + t1 u.1) = k * (u.2 * t0 u.1) + u.2 * t1 u.1 := by
      rw [Int.mul_add, Int.mul_left_comm u.2 k (t0 u.1)]
    have h2 : k * (u.2 * t0 u.1 + Affine.terms t0 rest) =
        k * (u.2 * t0 u.1) + k * Affine.terms t0 rest := Int.mul_add _ _ _
    omega

theorem eval_mk (v : Atom → Int) (c : Int) (l : List (Atom × Int)) :
    (Affine.mk c l).eval v = c + Affine.terms v l :=
  Affine.eval_eq v ⟨c, l⟩

theorem evalScaled_mk (x : Atom → Int) (d c : Int) (l : List (Atom × Int)) :
    (Affine.mk c l).evalScaled x d = c * d + Affine.terms x l :=
  Affine.evalScaled_eq x d ⟨c, l⟩

/-- An expression written with no atom has its constant as its value. -/
theorem eval_of_isConst {p : Affine} (h : p.isConst = true) (v : Atom → Int) :
    p.eval v = p.const := by
  cases hc : p.coeffs with
  | nil => rw [Affine.eval_eq, hc, Affine.terms_nil, Int.add_zero]
  | cons t rest => simp [Affine.isConst, hc] at h

/-- The value at the rational point `((d - 1)·t0 + t1) / d` of an expression
that takes, at `t0` and `t1`, the values another takes at `0` and `x` is the
other's value at `x / d`. -/
theorem evalScaled_comb (E E' : Affine) (t0 t1 x : Atom → Int) (d : Int)
    (h0 : E.eval t0 = E'.eval (fun _ => 0)) (h1 : E.eval t1 = E'.eval x) :
    E.evalScaled (fun a => (d - 1) * t0 a + t1 a) d = E'.evalScaled x d := by
  rw [Affine.eval_eq, Affine.eval_eq, Affine.terms_zero] at h0
  rw [Affine.eval_eq, Affine.eval_eq] at h1
  rw [Affine.evalScaled_eq, Affine.evalScaled_eq, terms_lin t0 t1 (d - 1) E.coeffs]
  have e1 : Affine.terms t0 E.coeffs = E'.const - E.const := by omega
  rw [e1]
  have hs : (d - 1) * (E'.const - E.const) = d * E'.const - d * E.const - (E'.const - E.const) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
  have hc : E.const * d = d * E.const := Int.mul_comm _ _
  have hc' : E'.const * d = d * E'.const := Int.mul_comm _ _
  omega

/-! ## Coefficients and their greatest common divisor -/

/-- In normal terms, an atom's coefficient is the number of its term. -/
theorem cf_of_mem {l : List (Atom × Int)} (hl : Affine.NormalTerms l) {u : Atom × Int}
    (hu : u ∈ l) : Affine.cf l u.1 = u.2 := by
  induction l with
  | nil => cases hu
  | cons w rest ih =>
    obtain ⟨b, d⟩ := w
    obtain ⟨hp, hz⟩ := hl
    rw [List.pairwise_cons] at hp
    rw [Affine.cf_cons]
    rcases List.mem_cons.mp hu with h | h
    · subst h
      rw [Affine.cf_of_not_key rest _ (fun w hw => (Nat.ne_of_lt (hp.1 w hw)).symm)]
      simp
    · have hb : b ≠ u.1 := Nat.ne_of_lt (hp.1 u h)
      rw [ih ⟨hp.2, fun t ht => hz t (List.mem_cons_of_mem _ ht)⟩ h]
      simp [hb]

theorem foldl_gcd_dvd_of {n : Nat} (l : List (Atom × Int)) (g0 : Nat) (h0 : n ∣ g0)
    (h : ∀ u ∈ l, n ∣ u.2.natAbs) : n ∣ l.foldl (fun g t => Nat.gcd g t.2.natAbs) g0 := by
  induction l generalizing g0 with
  | nil => exact h0
  | cons u rest ih =>
    rw [List.foldl_cons]
    exact ih _ (Nat.dvd_gcd h0 (h u List.mem_cons_self))
      (fun w hw => h w (List.mem_cons_of_mem _ hw))

/-- A divisor of every coefficient divides their greatest common divisor. -/
theorem gcd_dvd_of_all {n : Nat} {F : Affine} (h : ∀ u ∈ F.coeffs, n ∣ u.2.natAbs) :
    n ∣ F.gcdCoeffs :=
  foldl_gcd_dvd_of F.coeffs 0 (Nat.dvd_zero n) h

/-- A normal expression with a term has a positive greatest common divisor
of its coefficients. -/
theorem gcd_pos {F : Affine} (hF : F.Normal) (h : F.coeffs ≠ []) : 0 < (F.gcdCoeffs : Int) := by
  obtain ⟨_, hz⟩ := hF
  cases hc : F.coeffs with
  | nil => exact absurd hc h
  | cons u rest =>
    have hu : u ∈ F.coeffs := by rw [hc]; exact List.mem_cons_self
    have hd : (F.gcdCoeffs : Int) ∣ u.2 := Affine.gcdCoeffs_dvd hu
    have hne : u.2 ≠ 0 := hz u hu
    have h0 : (F.gcdCoeffs : Int) ≠ 0 := by
      intro h0
      rw [h0] at hd
      obtain ⟨k, hk⟩ := hd
      rw [Int.zero_mul] at hk
      exact hne hk
    omega

/-! ## Tightening -/

theorem tighten_eq {F : Affine} (h : F.coeffs ≠ []) :
    tighten F = ⟨-Int.ediv (-F.const) (F.gcdCoeffs : Int),
      F.coeffs.map (fun t => (t.1, Int.ediv t.2 (F.gcdCoeffs : Int)))⟩ := by
  unfold tighten
  split
  · next hc => exact absurd (List.isEmpty_iff.mp hc) h
  · rfl

theorem tighten_nil {F : Affine} (h : F.coeffs = []) : tighten F = F := by
  unfold tighten
  split
  · rfl
  · next hc => exact absurd (List.isEmpty_iff.mpr h) hc

theorem tight_int {c T S g : Int} (hg : 0 < g) (hS : S * g = T) (h : c + T ≤ 0) :
    -Int.ediv (-c) g + S ≤ 0 := by
  have : S ≤ Int.ediv (-c) g := Int.le_ediv_of_mul_le hg (by omega)
  omega

/-- Tightening keeps every integer point of an inequality. -/
theorem tighten_eval_nonpos {F : Affine} (hF : F.Normal) {t : Atom → Int} (h : F.eval t ≤ 0) :
    (tighten F).eval t ≤ 0 := by
  by_cases hc : F.coeffs = []
  · rw [tighten_nil hc]
    exact h
  · rw [tighten_eq hc, eval_mk]
    rw [Affine.eval_eq] at h
    exact tight_int (gcd_pos hF hc)
      (Affine.terms_map_div t _ F.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu)) h

/-- Where the values of `E'` are among those of `E`, the greatest common
divisor of the coefficients of `E` divides the difference of their constants
and every coefficient of `E'`. -/
theorem dvd_of_values {E E' : Affine} (hE' : E'.Normal)
    (hval : ∀ t', ∃ t, E'.eval t' = E.eval t) :
    (E.gcdCoeffs : Int) ∣ E'.const - E.const ∧ ∀ u ∈ E'.coeffs, (E.gcdCoeffs : Int) ∣ u.2 := by
  have hmod : ∀ t', (E.gcdCoeffs : Int) ∣ E'.eval t' - E.const := by
    intro t'
    obtain ⟨t, ht⟩ := hval t'
    refine ⟨Affine.terms t (E.coeffs.map (fun u => (u.1, Int.ediv u.2 (E.gcdCoeffs : Int)))), ?_⟩
    rw [ht, Affine.eval_eq, Int.mul_comm,
      Affine.terms_map_div t _ E.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu)]
    omega
  have hc0 : (E.gcdCoeffs : Int) ∣ E'.const - E.const := by
    have h := hmod (fun _ => 0)
    rwa [Affine.eval_eq, Affine.terms_zero, Int.add_zero] at h
  refine ⟨hc0, fun u hu => ?_⟩
  have h1 := hmod (fun a => if a = u.1 then 1 else 0)
  rw [Affine.eval_eq] at h1
  have h2 : Affine.terms (fun a => if a = u.1 then 1 else 0) E'.coeffs = u.2 := cf_of_mem hE' hu
  rw [h2] at h1
  have h3 := Int.dvd_sub h1 hc0
  have h4 : E'.const + u.2 - E.const - (E'.const - E.const) = u.2 := by omega
  rwa [h4] at h3

/-- A tightened inequality with an atom bounds its expression by `U`, the
greatest integer at most zero that differs from the expression's constant by
a multiple of its coefficients' greatest common divisor `g`: `g` times the
tightened expression is the expression less `U`, at every point. -/
theorem tighten_end {E : Affine} (hE : E.Normal) (hc : E.coeffs ≠ []) :
    ∃ U : Int, U ≤ 0 ∧ (E.gcdCoeffs : Int) ∣ U - E.const ∧
      (∀ W : Int, W ≤ 0 → (E.gcdCoeffs : Int) ∣ W - E.const → W ≤ U) ∧
      ∀ (y : Atom → Int) (d : Int),
        (E.gcdCoeffs : Int) * (tighten E).evalScaled y d = E.evalScaled y d - U * d := by
  have hg : 0 < (E.gcdCoeffs : Int) := gcd_pos hE hc
  have hS : ∀ y, Affine.terms y
      (E.coeffs.map (fun t => (t.1, Int.ediv t.2 (E.gcdCoeffs : Int)))) * (E.gcdCoeffs : Int) =
        Affine.terms y E.coeffs :=
    fun y => Affine.terms_map_div y _ E.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu)
  have ht := tighten_eq hc
  generalize (E.gcdCoeffs : Int) = g at hg hS ht ⊢
  have hfl : Int.ediv (-E.const) g * g ≤ -E.const := Int.ediv_mul_le _ (by omega)
  have hmax : ∀ w : Int, w * g ≤ -E.const → w ≤ Int.ediv (-E.const) g :=
    fun w hw => Int.le_ediv_of_mul_le hg hw
  generalize Int.ediv (-E.const) g = fl at hfl hmax ht
  refine ⟨E.const + g * fl, ?_, ⟨fl, by omega⟩, ?_, ?_⟩
  · rw [Int.mul_comm g fl]
    omega
  · rintro W hW ⟨w, hw⟩
    have h1 : w ≤ fl := hmax w (by rw [Int.mul_comm w g]; omega)
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hg)
    omega
  · intro y d
    rw [ht, evalScaled_mk, Affine.evalScaled_eq, ← hS y]
    generalize Affine.terms y _ = S
    rw [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_assoc g fl d, Int.mul_comm g S]
    omega

/-! ## Making a tightened inequality strict -/

theorem up_zero (r : Affine) : r.up ((0 : Nat) : Int) = r := by
  obtain ⟨c, l⟩ := r
  show Affine.mk (c + ((0 : Nat) : Int)) l = Affine.mk c l
  have h : c + ((0 : Nat) : Int) = c := by omega
  rw [h]

theorem up_up (r : Affine) (a b : Int) : (r.up a).up b = r.up (a + b) := by
  show Affine.mk (r.const + a + b) r.coeffs = Affine.mk (r.const + (a + b)) r.coeffs
  have h : r.const + a + b = r.const + (a + b) := by omega
  rw [h]

theorem up_normal {r : Affine} (h : r.Normal) (k : Int) : (r.up k).Normal := h

theorem eval_up (r : Affine) (k : Int) (t : Atom → Int) : (r.up k).eval t = r.eval t + k := by
  rw [Affine.eval_eq, Affine.eval_eq]
  show r.const + k + Affine.terms t r.coeffs = r.const + Affine.terms t r.coeffs + k
  omega

theorem evalScaled_up (r : Affine) (k : Int) (x : Atom → Int) (d : Int) :
    (r.up k).evalScaled x d = r.evalScaled x d + k * d := by
  rw [Affine.evalScaled_eq, Affine.evalScaled_eq]
  show (r.const + k) * d + Affine.terms x r.coeffs = r.const * d + Affine.terms x r.coeffs + k * d
  rw [Int.add_mul]
  omega

/-- An expression that names an atom takes two values. -/
theorem two_values {r : Affine} (hr : r.Normal) (hc : r.coeffs ≠ []) :
    ∃ t0 t1, r.eval t0 ≠ r.eval t1 := by
  apply Classical.byContradiction
  intro h
  apply hc
  have h1 : r.isConst = true := (Affine.isConst_iff hr).mpr (fun v w =>
    Classical.byContradiction (fun hne => h ⟨v, w, hne⟩))
  exact List.isEmpty_iff.mp h1

/-- Being a nonzero multiple, by values. -/
theorem multipleOf_iff {r q : Affine} (hr : r.Normal) (hq : q.Normal) :
    r.multipleOf q = true ↔ r.coeffs ≠ [] ∧ ∃ m : Int, m ≠ 0 ∧ ∀ t, q.eval t = m * r.eval t := by
  obtain ⟨_, hz⟩ := id hr
  unfold Affine.multipleOf
  cases hc : r.coeffs with
  | nil => simp
  | cons u rest =>
    obtain ⟨x, c⟩ := u
    have hc0 : c ≠ 0 := hz (x, c) (by rw [hc]; exact List.mem_cons_self)
    show (Int.ediv (q.coeff x) c != 0 && q == Affine.scale (Int.ediv (q.coeff x) c) r) = true ↔ _
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    constructor
    · rintro ⟨hm, he⟩
      refine ⟨by simp, Int.ediv (q.coeff x) c, hm, fun t => ?_⟩
      have h := congrArg (Affine.eval t) he
      rwa [Affine.eval_scale] at h
    · rintro ⟨_, m, hm, hev⟩
      have he : q = Affine.scale m r := Affine.eval_ext hq (Affine.scale_normal m hr) (fun t => by
        rw [hev t, Affine.eval_scale])
      have hco : q.coeff x = m * c := by
        rw [he]
        simp [Affine.coeff, Affine.scale, hm, hc]
      have hmc : Int.ediv (q.coeff x) c = m := by
        rw [hco]
        exact Int.mul_ediv_cancel m hc0
      rw [hmc]
      exact ⟨hm, he⟩

/-- An expression is a multiple of an inequality at no more than one end. -/
theorem multiple_once {r q : Affine} (hr : r.Normal) (hq : q.Normal) {k : Int} (hk : k ≠ 0)
    (h : r.multipleOf q = true) : (r.up k).multipleOf q = false := by
  cases h' : (r.up k).multipleOf q
  · rfl
  · exfalso
    obtain ⟨hc, m, hm, hev⟩ := (multipleOf_iff hr hq).mp h
    obtain ⟨_, m', _, hev'⟩ := (multipleOf_iff (up_normal hr k) hq).mp h'
    obtain ⟨t0, t1, hne⟩ := two_values hr hc
    have h0 := (hev t0).symm.trans (hev' t0)
    have h1 := (hev t1).symm.trans (hev' t1)
    rw [eval_up, Int.mul_add] at h0 h1
    generalize r.eval t0 = A at hne h0
    generalize r.eval t1 = B at hne h1
    have h2 : (m - m') * (A - B) = 0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp h2 with h3 | h3
    · have h4 : m = m' := by omega
      subst h4
      have h5 : m * k = 0 := by omega
      rcases Int.mul_eq_zero.mp h5 with h6 | h6
      · exact hm h6
      · exact hk h6
    · exact hne (by omega)

/-- An inequality that names no atom is made strict by nothing. -/
theorem strictEnd_nil {r : Affine} (hc : r.coeffs = []) (ns : List Affine) : strictEnd ns r = r := by
  have hf : ∀ q, r.multipleOf q = false := by
    intro q
    unfold Affine.multipleOf
    rw [hc]
  rw [strictEnd]
  cases ht : takeNthWhere (Affine.multipleOf r) 0 ns with
  | none => rfl
  | some w =>
    obtain ⟨x, ⟨rest, hlt⟩⟩ := w
    have h1 := (SolveProof.takeNthWhere_mem _ 0 ns x rest hlt ht).1
    rw [hf x] at h1
    cases h1

/-- Making an inequality strict adds to its constant until no expression of
the list is a multiple of it, one being so at each step before. -/
theorem strictEnd_spec (ns : List Affine) (r : Affine) (hr : r.Normal) (hns : ∀ q ∈ ns, q.Normal) :
    ∃ k : Nat, strictEnd ns r = r.up k ∧
      (∀ j : Nat, j < k → ∃ q ∈ ns, (r.up j).multipleOf q = true) ∧
      ∀ q ∈ ns, (r.up k).multipleOf q = false := by
  cases ht : takeNthWhere (Affine.multipleOf r) 0 ns with
  | none =>
    refine ⟨0, ?_, fun j hj => absurd hj (Nat.not_lt_zero j), fun q hq => ?_⟩
    · rw [strictEnd, ht, up_zero]
    · rw [up_zero]
      cases hm : r.multipleOf q
      · rfl
      · exfalso
        have h1 : 0 < (ns.filter (Affine.multipleOf r)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, hm⟩)
        obtain ⟨x, rest, hlt, he⟩ := SolveProof.takeNthWhere_isSome _ 0 ns h1
        rw [ht] at he
        cases he
  | some w =>
    obtain ⟨x, ⟨rest, hlt⟩⟩ := w
    obtain ⟨hx, hmem⟩ := SolveProof.takeNthWhere_mem _ 0 ns x rest hlt ht
    obtain ⟨k, hk, hlow, hstop⟩ := strictEnd_spec rest (r.up 1) (up_normal hr 1)
      (fun q hq => hns q ((hmem q).mpr (Or.inr hq)))
    have hcast : ∀ j : Nat, (1 : Int) + (j : Int) = ((j + 1 : Nat) : Int) := fun j => by omega
    refine ⟨k + 1, ?_, ?_, ?_⟩
    · rw [strictEnd, ht]
      show strictEnd rest (r.up 1) = _
      rw [hk, up_up, hcast]
    · intro j hj
      cases j with
      | zero => exact ⟨x, (hmem x).mpr (Or.inl rfl), by rw [up_zero]; exact hx⟩
      | succ j =>
        obtain ⟨q, hq, hm⟩ := hlow j (by omega)
        rw [up_up, hcast] at hm
        exact ⟨q, (hmem q).mpr (Or.inr hq), hm⟩
    · intro q hq
      rcases (hmem q).mp hq with hqx | hq'
      · rw [hqx]
        exact multiple_once hr (hns x ((hmem x).mpr (Or.inl rfl))) (by omega) hx
      · have h1 := hstop q hq'
        rwa [up_up, hcast] at h1
termination_by ns.length
decreasing_by exact hlt

theorem strictEnd_normal {ns : List Affine} {r : Affine} (hr : r.Normal) (hns : ∀ q ∈ ns, q.Normal) :
    (strictEnd ns r).Normal := by
  obtain ⟨k, hk, _, _⟩ := strictEnd_spec ns r hr hns
  rw [hk]
  exact up_normal hr k

/-- Making an inequality strict keeps every integer point at which no
expression of the list is zero. -/
theorem strictEnd_sound {ns : List Affine} {r : Affine} (hr : r.Normal) (hns : ∀ q ∈ ns, q.Normal)
    {t : Atom → Int} (hne : ∀ q ∈ ns, q.eval t ≠ 0) (h : r.eval t ≤ 0) :
    (strictEnd ns r).eval t ≤ 0 := by
  obtain ⟨k, hk, hlow, _⟩ := strictEnd_spec ns r hr hns
  rw [hk]
  have hall : ∀ j : Nat, j ≤ k → (r.up j).eval t ≤ 0 := by
    intro j
    induction j with
    | zero => intro _; rw [up_zero]; exact h
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      obtain ⟨q, hq, hm⟩ := hlow j (by omega)
      obtain ⟨_, m, _, hev⟩ := (multipleOf_iff (up_normal hr j) (hns q hq)).mp hm
      have h2 : (r.up j).eval t ≠ 0 := by
        intro h0
        exact hne q hq (by rw [hev t, h0, Int.mul_zero])
      rw [eval_up] at h1 h2 ⊢
      omega
  exact hall k (Nat.le_refl k)

/-- What a row of the theory step, true at `x / d`, says of its expression
`E`: a bound `V` of it at `x / d`, at most zero and a multiple of `g` away
from its constant for each `g` that divides its coefficients, which is no
excluded value: no expression of the list is, times `g`, a nonzero multiple
of `E - V`. -/
theorem row_end {E : Affine} (hE : E.Normal) {ns : List Affine} (hns : ∀ q ∈ ns, q.Normal)
    (hne : ∀ q ∈ ns, ¬ ∀ t, q.eval t = 0) {g : Int} (hg : 0 < g) (hgc : ∀ u ∈ E.coeffs, g ∣ u.2)
    {x : Atom → Int} {d : Int} (hd : 0 < d) (hrow : (strictEnd ns (tighten E)).evalScaled x d ≤ 0) :
    ∃ V : Int, V ≤ 0 ∧ g ∣ V - E.const ∧ E.evalScaled x d ≤ V * d ∧
      ∀ q ∈ ns, ∀ m : Int, m ≠ 0 → ¬ ∀ t, g * q.eval t = m * (E.eval t - V) := by
  by_cases hc : E.coeffs = []
  · rw [tighten_nil hc, strictEnd_nil hc] at hrow
    have hs : E.evalScaled x d = E.const * d := by
      rw [Affine.evalScaled_eq, hc, Affine.terms_nil, Int.add_zero]
    have hev : ∀ t, E.eval t = E.const := by
      intro t
      rw [Affine.eval_eq, hc, Affine.terms_nil, Int.add_zero]
    refine ⟨E.const, ?_, ⟨0, by omega⟩, by rw [hs]; exact Int.le_refl _, ?_⟩
    · rw [hs] at hrow
      by_cases h0 : E.const ≤ 0
      · exact h0
      · have := Int.mul_pos (show 0 < E.const by omega) hd
        omega
    · intro q hq m _ hall
      apply hne q hq
      intro t
      have h1 := hall t
      rw [hev t, Int.sub_self, Int.mul_zero] at h1
      rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · omega
      · exact h2
  · have hg' : 0 < (E.gcdCoeffs : Int) := gcd_pos hE hc
    obtain ⟨h, hh⟩ : g ∣ (E.gcdCoeffs : Int) := by
      have h1 : (g.natAbs : Int) = g := Int.natAbs_of_nonneg (Int.le_of_lt hg)
      rw [← h1]
      refine Int.natCast_dvd_natCast.mpr (gcd_dvd_of_all (fun u hu => ?_))
      apply Int.natCast_dvd_natCast.mp
      rw [h1]
      exact Int.dvd_natAbs.mpr (hgc u hu)
    obtain ⟨U, hU0, hUd, _, hUs⟩ := tighten_end hE hc
    obtain ⟨k, hk, _, hstop⟩ := strictEnd_spec ns (tighten E) (tighten_normal hE) hns
    rw [hk, evalScaled_up] at hrow
    have hUt : ∀ t, (E.gcdCoeffs : Int) * (tighten E).eval t = E.eval t - U := by
      intro t
      have h1 := hUs t 1
      rwa [Affine.evalScaled_one, Affine.evalScaled_one, Int.mul_one] at h1
    have hUx := hUs x d
    have hTc : (tighten E).coeffs ≠ [] := by
      rw [tighten_eq hc]
      intro h0
      exact hc (List.map_eq_nil_iff.mp h0)
    generalize (E.gcdCoeffs : Int) = g' at hg' hh hUd hUt hUx
    refine ⟨U - g' * k, ?_, ?_, ?_, ?_⟩
    · have := Int.mul_nonneg (Int.le_of_lt hg') (Int.natCast_nonneg k)
      omega
    · obtain ⟨w, hw⟩ := hUd
      refine ⟨h * w - h * k, ?_⟩
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← hh]
      omega
    · have h1 := Int.mul_le_mul_of_nonneg_left hrow (Int.le_of_lt hg')
      rw [Int.mul_add, hUx, Int.mul_zero, ← Int.mul_assoc] at h1
      rw [Int.sub_mul]
      omega
    · intro q hq m hm hall
      have h1 := hstop q hq
      have h2 : ((tighten E).up k).multipleOf q = true := by
        refine (multipleOf_iff (up_normal (tighten_normal hE) k) (hns q hq)).mpr
          ⟨hTc, m * h, ?_, fun t => ?_⟩
        · intro h0
          rcases Int.mul_eq_zero.mp h0 with h3 | h3
          · exact hm h3
          · rw [h3, Int.mul_zero] at hh
            omega
        · have h3 := hall t
          have h4 := hUt t
          rw [eval_up]
          have h5 : E.eval t - (U - g' * k) = g * (h * ((tighten E).eval t + k)) := by
            rw [← Int.mul_assoc, ← hh, Int.mul_add]
            omega
          rw [h5, Int.mul_left_comm] at h3
          have h6 := Int.eq_of_mul_eq_mul_left (by omega : g ≠ 0) h3
          rw [h6, Int.mul_assoc]
      rw [h1] at h2
      cases h2

/-- A row whose values, with those of the expressions that make it strict,
are among another's: where the first row holds at `x / d`, the other holds at
a point `y / d` at which the other's expression has the first's value at
`x / d`. -/
theorem strict_transfer {E E' : Affine} (hE : E.Normal) (hE' : E'.Normal) {ns ns' : List Affine}
    (hns : ∀ q ∈ ns, q.Normal) (hns' : ∀ q ∈ ns', q.Normal) (hne : ∀ q ∈ ns', ¬ ∀ t, q.eval t = 0)
    (hval : ∀ t', ∃ t, E'.eval t' = E.eval t)
    (hpair : ∀ q ∈ ns, ∃ q' ∈ ns', ∀ t', ∃ t, E'.eval t' = E.eval t ∧ q'.eval t' = q.eval t)
    {x y : Atom → Int} {d : Int} (hd : 0 < d) (hsc : E.evalScaled y d = E'.evalScaled x d)
    (hrow : (strictEnd ns' (tighten E')).evalScaled x d ≤ 0) :
    (strictEnd ns (tighten E)).evalScaled y d ≤ 0 := by
  by_cases hc : E.coeffs = []
  · rw [tighten_nil hc, strictEnd_nil hc, hsc]
    obtain ⟨V, hV0, _, hVx, _⟩ := row_end hE' hns' hne (g := 1) (by omega)
      (fun u _ => Int.one_dvd u.2) hd hrow
    have h1 := Int.mul_le_mul_of_nonneg_right hV0 (Int.le_of_lt hd)
    rw [Int.zero_mul] at h1
    omega
  · have hg : 0 < (E.gcdCoeffs : Int) := gcd_pos hE hc
    obtain ⟨hdc, hdu⟩ := dvd_of_values hE' hval
    obtain ⟨V, hV0, hVd, hVx, hVn⟩ := row_end hE' hns' hne hg hdu hd hrow
    obtain ⟨U, _, hUd, hUmax, hUs⟩ := tighten_end hE hc
    obtain ⟨k, hk, hlow, _⟩ := strictEnd_spec ns (tighten E) (tighten_normal hE) hns
    have hUt : ∀ t, (E.gcdCoeffs : Int) * (tighten E).eval t = E.eval t - U := by
      intro t
      have h1 := hUs t 1
      rwa [Affine.evalScaled_one, Affine.evalScaled_one, Int.mul_one] at h1
    have hUy := hUs y d
    have hVE : (E.gcdCoeffs : Int) ∣ V - E.const := by
      have h1 := Int.dvd_add hVd hdc
      have h2 : V - E'.const + (E'.const - E.const) = V - E.const := by omega
      rwa [h2] at h1
    have hVU := hUmax V hV0 hVE
    generalize (E.gcdCoeffs : Int) = g at hg hVn hUd hUt hUy hVE
    have hall : ∀ j : Nat, j ≤ k → V ≤ U - g * j := by
      intro j
      induction j with
      | zero =>
        intro _
        have h1 : g * ((0 : Nat) : Int) = 0 := Int.mul_zero g
        omega
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        obtain ⟨q, hq, hm⟩ := hlow j (by omega)
        obtain ⟨_, m, hm0, hev⟩ := (multipleOf_iff (up_normal (tighten_normal hE) j) (hns q hq)).mp hm
        obtain ⟨q', hq', hqq⟩ := hpair q hq
        have h2 : V ≠ U - g * j := by
          intro h2
          apply hVn q' hq' m hm0
          intro t'
          obtain ⟨t, ht, htq⟩ := hqq t'
          rw [htq, hev t, Int.mul_left_comm, eval_up, Int.mul_add, hUt t, ht]
          congr 1
          omega
        obtain ⟨a, ha⟩ := hVE
        obtain ⟨b, hb⟩ := hUd
        have h3 : g * (b - j - a) = U - g * j - V := by
          rw [Int.mul_sub, Int.mul_sub]
          omega
        have h4 : 0 < b - j - a := by
          apply Classical.byContradiction
          intro h5
          have h6 := Int.mul_le_mul_of_nonneg_left (show b - j - a ≤ 0 by omega) (Int.le_of_lt hg)
          rw [Int.mul_zero] at h6
          omega
        have h5 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b - j - a by omega) (Int.le_of_lt hg)
        rw [Int.mul_one, h3] at h5
        have h6 : g * ((j + 1 : Nat) : Int) = g * j + g := by
          have h7 : ((j + 1 : Nat) : Int) = j + 1 := by omega
          rw [h7, Int.mul_add, Int.mul_one]
        omega
    have hend := hall k (Nat.le_refl k)
    rw [hk, evalScaled_up]
    have h1 := Int.mul_le_mul_of_nonneg_right hend (Int.le_of_lt hd)
    rw [Int.sub_mul, Int.mul_assoc] at h1
    have h2 : g * ((tighten E).evalScaled y d + k * d) ≤ 0 := by
      rw [Int.mul_add, hUy, hsc]
      omega
    apply Classical.byContradiction
    intro h3
    have h4 := Int.mul_pos hg (show 0 < (tighten E).evalScaled y d + k * d by omega)
    omega

/-! ## Valuations a solution gives -/

/-- The valuation the parameter vector `t` gives the atoms. -/
def solVal (s : Sol) (t : Atom → Int) : Atom → Int := fun a => (s.apply (Affine.var a)).eval t

theorem eval_apply_solVal (s : Sol) (e : Affine) (t : Atom → Int) :
    (s.apply e).eval t = e.eval (solVal s t) := by
  have hv : solVal s t = fun a => (s.lookup a).eval t := by
    funext a
    show (s.apply (Affine.var a)).eval t = (s.lookup a).eval t
    rw [Sol.eval_apply, Affine.eval_var]
  rw [hv, Sol.eval_apply]

theorem gives_solVal (s : Sol) (A : List Atom) (t : Atom → Int) : s.gives A (solVal s t) :=
  ⟨t, fun _ _ => rfl⟩

/-- A valuation the solution gives is, on each expression over its atoms, the
expression's value at one parameter vector. -/
theorem gives_eval {s : Sol} {A : List Atom} {v : Atom → Int} (h : s.gives A v) :
    ∃ t, ∀ e : Affine, (∀ a ∈ e.atoms, a ∈ A) → e.eval v = (s.apply e).eval t := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun e he => ?_⟩
  rw [eval_apply_solVal]
  exact eval_congr e (fun a ha => ht a (he a ha))

/-- Two expressions whose difference is zero at every solution agree at a
valuation the solution gives. -/
theorem agree_of_gives {s : Sol} {A : List Atom} {v : Atom → Int} (h : s.gives A v) {a b : Affine}
    (ha : ∀ x ∈ a.atoms, x ∈ A) (hb : ∀ x ∈ b.atoms, x ∈ A)
    (hab : (s.apply (a - b) == 0) = true) : a.eval v = b.eval v := by
  obtain ⟨t, ht⟩ := gives_eval h
  have h0 := (Sol.apply_beq_zero s (a - b)).mp hab t
  rw [eval_apply_solVal, Affine.sub_def, Affine.eval_sub] at h0
  rw [ht a ha, ht b hb, eval_apply_solVal s a t, eval_apply_solVal s b t]
  omega

theorem beq_zero_of_agree {s : Sol} {a b : Affine}
    (h : ∀ t, a.eval (solVal s t) = b.eval (solVal s t)) : (s.apply (a - b) == 0) = true := by
  rw [Sol.apply_beq_zero]
  intro t
  rw [eval_apply_solVal, Affine.sub_def, Affine.eval_sub, h t, Int.sub_self]

/-! ### Each test of a smaller solution holds of a larger one -/

theorem zero_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {e : Affine} (he : ∀ a ∈ e.atoms, a ∈ A) (h : (sol.apply e == 0) = true) :
    (sol'.apply e == 0) = true := by
  rw [Sol.apply_beq_zero] at h ⊢
  intro t'
  obtain ⟨t, ht⟩ := gives_eval (R _ (gives_solVal sol' A' t'))
  rw [eval_apply_solVal sol' e t', ht e he]
  exact h t

theorem pair_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {a b : Affine} (ha : ∀ x ∈ a.atoms, x ∈ A) (hb : ∀ x ∈ b.atoms, x ∈ A)
    (h : (sol.apply (a - b) == 0) = true) : (sol'.apply (a - b) == 0) = true :=
  beq_zero_of_agree (fun t' => agree_of_gives (R _ (gives_solVal sol' A' t')) ha hb h)

theorem const_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {e : Affine} (he : ∀ a ∈ e.atoms, a ∈ A) (hk : (sol.apply e).isConst = true) :
    (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const := by
  have hv : ∀ t', (sol'.apply e).eval t' = (sol.apply e).const := by
    intro t'
    obtain ⟨t, ht⟩ := gives_eval (R _ (gives_solVal sol' A' t'))
    rw [eval_apply_solVal sol' e t', ht e he, eval_of_isConst hk]
  have hk' : (sol'.apply e).isConst = true :=
    (Sol.apply_isConst sol' e).mpr (fun t t' => by rw [hv t, hv t'])
  exact ⟨hk', by rw [← eval_of_isConst hk' (fun _ => 0), hv]⟩

/-! ## Atoms -/

theorem mem_A_of_lit {ls : List Lit} (reads : List Read) {l : Lit} (hl : l ∈ ls) {a : Atom}
    (ha : a ∈ l.atoms) : a ∈ litAtoms ls ++ readAtoms reads :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, ha⟩)

theorem atoms_dom {p : Nat} {c : List Affine} {b : Bool} {e : Affine} (he : e ∈ c) {x : Atom}
    (hx : x ∈ e.atoms) : x ∈ (Lit.dom p c b).atoms :=
  List.mem_flatMap.mpr ⟨e, he, hx⟩

theorem atoms_same_left {v v' : Nat} {p p' : List Step} {b : Bool} {x : Atom}
    (hx : x ∈ pathAtoms p) : x ∈ (Lit.same v p v' p' b).atoms :=
  List.mem_append_left _ hx

theorem atoms_same_right {v v' : Nat} {p p' : List Step} {b : Bool} {x : Atom}
    (hx : x ∈ pathAtoms p') : x ∈ (Lit.same v p v' p' b).atoms :=
  List.mem_append_right _ hx

theorem mem_foldl_keep {β : Type} (f : List Atom → β → List Atom)
    (hf : ∀ acc x, ∀ a ∈ acc, a ∈ f acc x) (l : List β) (acc : List Atom) (a : Atom)
    (ha : a ∈ acc) : a ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => exact ha
  | cons x rest ih => exact ih (f acc x) (hf acc x a ha)

theorem mem_foldl_at {β : Type} (f : List Atom → β → List Atom)
    (hf : ∀ acc x, ∀ a ∈ acc, a ∈ f acc x) (l : List β) (acc : List Atom) (a : Atom) (x : β)
    (hx : x ∈ l) (hax : ∀ acc, a ∈ f acc x) : a ∈ l.foldl f acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with h | h
    · subst h
      exact mem_foldl_keep f hf rest _ a (hax acc)
    · exact ih _ h

/-- An atom of a subscript of a path is an atom of the path. -/
theorem mem_pathAtoms {p : List Step} {e : Affine} (he : Step.sub e ∈ p) {a : Atom}
    (ha : a ∈ e.atoms) : a ∈ pathAtoms p := by
  unfold pathAtoms
  refine mem_foldl_at _ ?_ p [] a (Step.sub e) he ?_
  · intro acc s b hb
    cases s with
    | sel l => exact hb
    | sub e' => exact List.mem_append_left _ hb
  · intro acc
    exact List.mem_append_right acc ha

/-! ## Reads of one version along one path -/

theorem mem_stepDiffs {p q : List Step} {d : Affine} (h : d ∈ stepDiffs p q) :
    ∃ a b, (Step.sub a, Step.sub b) ∈ p.zip q ∧ d = a - b := by
  unfold stepDiffs at h
  obtain ⟨⟨x, y⟩, hxy, hf⟩ := List.mem_filterMap.mp h
  cases x with
  | sel l => cases y <;> simp at hf
  | sub a =>
    cases y with
    | sel l => simp at hf
    | sub b => exact ⟨a, b, hxy, (Option.some.inj hf).symm⟩

theorem sameRead_iff {sol : Sol} {v w : Nat} {p q : List Step} :
    sameRead sol v p w q = true ↔
      v = w ∧ p.length = q.length ∧ (∀ z ∈ p.zip q, Step.shapeEq z.1 z.2 = true) ∧
        ∀ a b, (Step.sub a, Step.sub b) ∈ p.zip q → (sol.apply (a - b) == 0) = true := by
  unfold sameRead stepsShape
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨hv, hl, hs⟩, hd⟩
    exact ⟨hv, hl, hs, fun a b hab => hd (a - b) (List.mem_filterMap.mpr ⟨_, hab, rfl⟩)⟩
  · rintro ⟨hv, hl, hs, hd⟩
    refine ⟨⟨hv, hl, hs⟩, fun d hd' => ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := mem_stepDiffs hd'
    exact hd a b hab

theorem map_val_eq {V : Atom → Int} : ∀ (p q : List Step), p.length = q.length →
    (∀ z ∈ p.zip q, Step.shapeEq z.1 z.2 = true) →
    (∀ a b, (Step.sub a, Step.sub b) ∈ p.zip q → a.eval V = b.eval V) →
    p.map (Step.val V) = q.map (Step.val V)
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by rw [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _, _ => by rw [List.length_nil, List.length_cons] at hl; omega
  | x :: p, y :: q, hl, hs, hd => by
    have hxy : Step.shapeEq x y = true := hs (x, y) List.mem_cons_self
    have hx : Step.val V x = Step.val V y := by
      cases x with
      | sel l =>
        cases y with
        | sel l' =>
          have h : (l == l') = true := hxy
          rw [beq_iff_eq.mp h]
        | sub b => simp [Step.shapeEq] at hxy
      | sub a =>
        cases y with
        | sel l' => simp [Step.shapeEq] at hxy
        | sub b =>
          show PathVal.sub (a.eval V) = PathVal.sub (b.eval V)
          rw [hd a b List.mem_cons_self]
    rw [List.map_cons, List.map_cons, hx,
      map_val_eq p q (by rw [List.length_cons, List.length_cons] at hl; omega)
        (fun z hz => hs z (List.mem_cons_of_mem _ hz))
        (fun a b hab => hd a b (List.mem_cons_of_mem _ hab))]

theorem map_eq_of_zip {f : Affine → Int} : ∀ (c c' : List Affine), c.length = c'.length →
    (∀ ab ∈ c.zip c', f ab.1 = f ab.2) → c.map f = c'.map f
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by rw [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _ => by rw [List.length_nil, List.length_cons] at hl; omega
  | a :: c, b :: c', hl, hz => by
    have hab : f a = f b := hz (a, b) List.mem_cons_self
    rw [List.map_cons, List.map_cons, hab,
      map_eq_of_zip c c' (by rw [List.length_cons, List.length_cons] at hl; omega)
        (fun ab h => hz ab (List.mem_cons_of_mem _ h))]

/-- Two reads that are one read at every solution are one read at a valuation
the solution gives. -/
theorem sameRead_eval {sol : Sol} {A : List Atom} {V : Atom → Int} (hg : sol.gives A V)
    {v w : Nat} {p q : List Step} (hp : ∀ x ∈ pathAtoms p, x ∈ A) (hq : ∀ x ∈ pathAtoms q, x ∈ A)
    (h : sameRead sol v p w q = true) : v = w ∧ p.map (Step.val V) = q.map (Step.val V) := by
  obtain ⟨hv, hl, hs, hd⟩ := sameRead_iff.mp h
  refine ⟨hv, map_val_eq p q hl hs (fun a b hab => ?_)⟩
  have hm := List.of_mem_zip hab
  exact agree_of_gives hg (fun x hx => hp x (mem_pathAtoms hm.1 hx))
    (fun x hx => hq x (mem_pathAtoms hm.2 hx)) (hd a b hab)

theorem sameRead_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ u, sol'.gives A' u → sol.gives A u)
    {v w : Nat} {p q : List Step} (hp : ∀ x ∈ pathAtoms p, x ∈ A) (hq : ∀ x ∈ pathAtoms q, x ∈ A)
    (h : sameRead sol v p w q = true) : sameRead sol' v p w q = true := by
  obtain ⟨hv, hl, hs, hd⟩ := sameRead_iff.mp h
  refine sameRead_iff.mpr ⟨hv, hl, hs, fun a b hab => ?_⟩
  have hm := List.of_mem_zip hab
  exact pair_lift R (fun x hx => hp x (mem_pathAtoms hm.1 hx))
    (fun x hx => hq x (mem_pathAtoms hm.2 hx)) (hd a b hab)

/-! ## The expressions that are not zero, and the rows -/

theorem mem_apartFrom {sol : Sol} {ls : List Lit} {q : Affine} :
    q ∈ apartFrom sol ls ↔ (∃ e, Lit.ne e ∈ ls ∧ q = sol.apply e) ∨
      ∃ e s m, Lit.excl e s ∈ ls ∧ m ∈ s ∧ q = sol.apply e - Affine.ofConst m := by
  unfold apartFrom
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hq⟩
    cases l with
    | ne e => exact Or.inl ⟨e, hl, List.mem_singleton.mp hq⟩
    | excl e s =>
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
      exact Or.inr ⟨e, s, m, hl, hm, rfl⟩
    | _ => simp at hq
  · rintro (⟨e, he, rfl⟩ | ⟨e, s, m, he, hm, rfl⟩)
    · exact ⟨_, he, List.mem_singleton.mpr rfl⟩
    · exact ⟨_, he, List.mem_map.mpr ⟨m, hm, rfl⟩⟩

theorem apartFrom_normal {sol : Sol} {ls : List Lit} : ∀ q ∈ apartFrom sol ls, q.Normal := by
  intro q hq
  rcases mem_apartFrom.mp hq with ⟨e, _, rfl⟩ | ⟨e, s, m, _, _, rfl⟩
  · exact Sol.apply_normal sol e
  · exact Affine.sub_normal _ (Sol.apply_normal sol e)

theorem eval_sub_const (e : Affine) (m : Int) (t : Atom → Int) :
    (e - Affine.ofConst m).eval t = e.eval t - m := by
  rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst]

/-- One of the expressions that are not zero is zero at every solution where
a disequality's sides agree there or an excluded expression is fixed to a
member of its set. -/
theorem apartFrom_zero {sol : Sol} {ls : List Lit} {q : Affine} (hq : q ∈ apartFrom sol ls)
    (h0 : ∀ t, q.eval t = 0) :
    (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
      ∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
        s.contains (sol.apply e).const = true := by
  rcases mem_apartFrom.mp hq with ⟨e, he, rfl⟩ | ⟨e, s, m, he, hm, rfl⟩
  · exact Or.inl ⟨e, he, (Sol.apply_beq_zero sol e).mpr h0⟩
  · have hv : ∀ t, (sol.apply e).eval t = m := by
      intro t
      have h1 := h0 t
      rw [eval_sub_const] at h1
      omega
    have hk : (sol.apply e).isConst = true :=
      (Sol.apply_isConst sol e).mpr (fun t t' => by rw [hv t, hv t'])
    refine Or.inr ⟨e, s, he, hk, List.contains_iff_mem.mpr ?_⟩
    rw [← eval_of_isConst hk (fun _ => 0), hv]
    exact hm

theorem strictRow_nil {sol : Sol} {e : Affine} (hc : (sol.apply e).coeffs = []) (ls : List Lit) :
    strictRow sol ls e = sol.apply e := by
  unfold strictRow
  rw [tighten_nil hc, strictEnd_nil hc]

theorem strictRow_normal (sol : Sol) (ls : List Lit) (e : Affine) : (strictRow sol ls e).Normal :=
  strictEnd_normal (tighten_apply_normal sol e) apartFrom_normal

/-! ## The tests of the theory step -/

theorem domClash_iff {sol : Sol} {ls : List Lit} :
    domClash sol ls = true ↔
      ∃ p c c', Lit.dom p c true ∈ ls ∧ Lit.dom p c' false ∈ ls ∧ c.length = c'.length ∧
        ∀ ab ∈ c.zip c', (sol.apply (ab.1 - ab.2) == 0) = true := by
  unfold domClash
  constructor
  · intro h
    obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h
    cases l with
    | dom p c b =>
      cases b with
      | false => simp at hm
      | true =>
        obtain ⟨l', hl', hm'⟩ := List.any_eq_true.mp hm
        cases l' with
        | dom p' c' b' =>
          cases b' with
          | true => simp at hm'
          | false =>
            obtain ⟨hpl, hz⟩ := Bool.and_eq_true_iff.mp hm'
            obtain ⟨hp, hlen⟩ := Bool.and_eq_true_iff.mp hpl
            rw [← beq_iff_eq.mp hp] at hl'
            exact ⟨p, c, c', hl, hl', beq_iff_eq.mp hlen, List.all_eq_true.mp hz⟩
        | _ => simp at hm'
    | _ => simp at hm
  · rintro ⟨p, c, c', h1, h2, hlen, hz⟩
    refine List.any_eq_true.mpr ⟨Lit.dom p c true, h1,
      List.any_eq_true.mpr ⟨Lit.dom p c' false, h2, ?_⟩⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl, beq_iff_eq.mpr hlen⟩, List.all_eq_true.mpr hz⟩

theorem exclClash_iff {sol : Sol} {ls : List Lit} :
    exclClash sol ls = true ↔
      ∃ e s e' s', Lit.excl e s ∈ ls ∧ Lit.inSet e' s' ∈ ls ∧ sameSet s s' = true ∧
        (sol.apply (e - e') == 0) = true := by
  unfold exclClash
  constructor
  · intro h
    obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h
    cases l with
    | excl e s =>
      obtain ⟨l', hl', hm'⟩ := List.any_eq_true.mp hm
      cases l' with
      | inSet e' s' =>
        obtain ⟨hs, hz⟩ := Bool.and_eq_true_iff.mp hm'
        exact ⟨e, s, e', s', hl, hl', hs, hz⟩
      | _ => simp at hm'
    | _ => simp at hm
  · rintro ⟨e, s, e', s', h1, h2, hs, hz⟩
    exact List.any_eq_true.mpr ⟨Lit.excl e s, h1,
      List.any_eq_true.mpr ⟨Lit.inSet e' s', h2, Bool.and_eq_true_iff.mpr ⟨hs, hz⟩⟩⟩

theorem sameClash_iff {sol : Sol} {ls : List Lit} :
    sameClash sol ls = true ↔
      ∃ v p v' p', Lit.same v p v' p' false ∈ ls ∧
        (sameRead sol v p v' p' = true ∨
          ∃ w q w' q', Lit.same w q w' q' true ∈ ls ∧
            ((sameRead sol v p w q = true ∧ sameRead sol v' p' w' q' = true) ∨
              (sameRead sol v p w' q' = true ∧ sameRead sol v' p' w q = true))) := by
  unfold sameClash
  constructor
  · intro h
    obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h
    cases l with
    | same v p v' p' b =>
      cases b with
      | true => simp at hm
      | false =>
        refine ⟨v, p, v', p', hl, ?_⟩
        rcases Bool.or_eq_true_iff.mp hm with hr | hr
        · exact Or.inl hr
        · right
          obtain ⟨l', hl', hm'⟩ := List.any_eq_true.mp hr
          cases l' with
          | same w q w' q' b' =>
            cases b' with
            | false => simp at hm'
            | true =>
              refine ⟨w, q, w', q', hl', ?_⟩
              rcases Bool.or_eq_true_iff.mp hm' with hr' | hr'
              · exact Or.inl (Bool.and_eq_true_iff.mp hr')
              · exact Or.inr (Bool.and_eq_true_iff.mp hr')
          | _ => simp at hm'
    | _ => simp at hm
  · rintro ⟨v, p, v', p', h1, hr | ⟨w, q, w', q', h2, hr⟩⟩
    · exact List.any_eq_true.mpr ⟨Lit.same v p v' p' false, h1, Bool.or_eq_true_iff.mpr (Or.inl hr)⟩
    · refine List.any_eq_true.mpr ⟨Lit.same v p v' p' false, h1, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      refine List.any_eq_true.mpr ⟨Lit.same w q w' q' true, h2, ?_⟩
      rcases hr with hr | hr
      · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr hr))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr hr))

theorem mem_filterMap_le {ls : List Lit} {f : Lit → Option Affine} {g : Affine → Affine}
    (hle : ∀ e, f (Lit.le e) = some (g e)) (hother : ∀ l, (∀ e, l ≠ Lit.le e) → f l = none)
    (r : Affine) : r ∈ ls.filterMap f ↔ ∃ e, Lit.le e ∈ ls ∧ r = g e := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hfl⟩
    by_cases h : ∃ e, l = Lit.le e
    · obtain ⟨e, rfl⟩ := h
      rw [hle] at hfl
      exact ⟨e, hl, (Option.some.inj hfl).symm⟩
    · rw [hother l (fun e he => h ⟨e, he⟩)] at hfl
      cases hfl
  · rintro ⟨e, he, rfl⟩
    exact ⟨Lit.le e, he, hle e⟩

/-- Elimination finds the rows of the literals' inequalities contradictory
exactly when they have no rational point. -/
theorem fm_rows_iff (hfm : DerFMDecidesRational) (ch : TheoryChoice) (ls : List Lit) (sol : Sol)
    (f : Lit → Option Affine) (hle : ∀ e, f (Lit.le e) = some (strictRow sol ls e))
    (hother : ∀ l, (∀ e, l ≠ Lit.le e) → f l = none) :
    fm ch (ls.filterMap f) = true ↔
      ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
        ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0 := by
  have hmem := fun r => mem_filterMap_le (ls := ls) hle hother r
  rw [hfm ch (ls.filterMap f) (fun r hr => by
    obtain ⟨e, _, rfl⟩ := (hmem r).mp hr
    exact strictRow_normal sol ls e)]
  constructor
  · intro h ⟨x, d, hd, hall⟩
    exact h ⟨x, d, hd, fun r hr => by
      obtain ⟨e, he, rfl⟩ := (hmem r).mp hr
      exact hall e he⟩
  · intro h ⟨x, d, hd, hall⟩
    exact h ⟨x, d, hd, fun e he => hall _ ((hmem _).mpr ⟨e, he, rfl⟩)⟩

theorem theory_none {ch : TheoryChoice} {reads : List Read} {ls : List Lit}
    (hs : solve ch reads ls = none) : theory ch reads ls = true := by
  unfold theory
  split
  · rfl
  · simp_all

/-- Whether one of the theory step's tests finds the literals contradictory at
the solutions of their equalities, as `theory` makes them after solving. -/
def fails (ch : TheoryChoice) (sol : Sol) (ls : List Lit) : Bool :=
  let apart := apartFrom sol ls
  exclClash sol ls || domClash sol ls || sameClash sol ls ||
    ls.any (fun l => match l with
      | .ne e => sol.apply e == 0
      | .excl e s => (sol.apply e).isConst && s.contains (sol.apply e).const
      | .inSet e s => (sol.apply e).isConst && !s.contains (sol.apply e).const
      | _ => false) ||
    fm ch (ls.filterMap (fun l => match l with
      | .le e => some (strictEnd apart (tighten (sol.apply e)))
      | _ => none))

/-- The seven tests of a solution, each by what it finds. -/
theorem fails_iff (hfm : DerFMDecidesRational) {ch : TheoryChoice} {ls : List Lit} {sol : Sol} :
    fails ch sol ls = true ↔
      (exclClash sol ls = true ∨ domClash sol ls = true ∨ sameClash sol ls = true ∨
        (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
        (∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
          s.contains (sol.apply e).const = true) ∨
        (∃ e s, Lit.inSet e s ∈ ls ∧ (sol.apply e).isConst = true ∧
          s.contains (sol.apply e).const = false) ∨
        ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
          ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0) := by
  unfold fails
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl h
    all_goals refine Or.inr ?_
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h
      cases l with
      | ne e => exact Or.inr (Or.inr (Or.inl ⟨e, hl, hm⟩))
      | excl e s =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hl, h1, h2⟩)))
      | inSet e s =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hl, h1, by simpa using h2⟩))))
      | _ => simp at hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((fm_rows_iff hfm ch ls sol _ (by intro e; rfl)
        (by intro l hl; cases l <;> first | rfl | exact (hl _ rfl).elim)).mp h)))))
  · rintro (h | h | h | ⟨e, he, h⟩ | ⟨e, s, he, h1, h2⟩ | ⟨e, s, he, h1, h2⟩ | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨Lit.ne e, he, h⟩))
    · exact Or.inl (Or.inr (List.any_eq_true.mpr
        ⟨Lit.excl e s, he, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩))
    · exact Or.inl (Or.inr (List.any_eq_true.mpr
        ⟨Lit.inSet e s, he, Bool.and_eq_true_iff.mpr ⟨h1, by rw [h2]; rfl⟩⟩))
    · exact Or.inr ((fm_rows_iff hfm ch ls sol _ (by intro e; rfl)
        (by intro l hl; cases l <;> first | rfl | exact (hl _ rfl).elim)).mpr h)

/-- The theory step's verdict, where solving gives a solution, as the seven
tests it makes. -/
theorem theory_eq_true (hfm : DerFMDecidesRational) {ch : TheoryChoice} {reads : List Read}
    {ls : List Lit} {sol : Sol} (hs : solve ch reads ls = some sol) :
    theory ch reads ls = true ↔
      (exclClash sol ls = true ∨ domClash sol ls = true ∨ sameClash sol ls = true ∨
        (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
        (∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
          s.contains (sol.apply e).const = true) ∨
        (∃ e s, Lit.inSet e s ∈ ls ∧ (sol.apply e).isConst = true ∧
          s.contains (sol.apply e).const = false) ∨
        ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
          ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0) := by
  unfold theory
  simp only [hs]
  exact fails_iff hfm

/-! ## Each test holds of more literals and reads -/

theorem domClash_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : domClash sol ls = true) : domClash sol' ls' = true := by
  obtain ⟨p, c, c', h1, h2, hlen, hz⟩ := domClash_iff.mp h
  refine domClash_iff.mpr ⟨p, c, c', hsub _ h1, hsub _ h2, hlen, ?_⟩
  rintro ⟨a, b⟩ hab
  exact pair_lift R (fun x hx => hA _ h1 x (atoms_dom (List.of_mem_zip hab).1 hx))
    (fun x hx => hA _ h2 x (atoms_dom (List.of_mem_zip hab).2 hx)) (hz (a, b) hab)

theorem exclClash_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : exclClash sol ls = true) : exclClash sol' ls' = true := by
  obtain ⟨e, s, e', s', h1, h2, hs, hz⟩ := exclClash_iff.mp h
  exact exclClash_iff.mpr ⟨e, s, e', s', hsub _ h1, hsub _ h2, hs,
    pair_lift R (fun x hx => hA _ h1 x hx) (fun x hx => hA _ h2 x hx) hz⟩

theorem sameClash_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : sameClash sol ls = true) : sameClash sol' ls' = true := by
  obtain ⟨v, p, v', p', h1, hcase⟩ := sameClash_iff.mp h
  have hP : ∀ x ∈ pathAtoms p, x ∈ A := fun x hx => hA _ h1 x (atoms_same_left hx)
  have hP' : ∀ x ∈ pathAtoms p', x ∈ A := fun x hx => hA _ h1 x (atoms_same_right hx)
  refine sameClash_iff.mpr ⟨v, p, v', p', hsub _ h1, ?_⟩
  rcases hcase with hr | ⟨w, q, w', q', h2, hr⟩
  · exact Or.inl (sameRead_lift R hP hP' hr)
  · have hQ : ∀ x ∈ pathAtoms q, x ∈ A := fun x hx => hA _ h2 x (atoms_same_left hx)
    have hQ' : ∀ x ∈ pathAtoms q', x ∈ A := fun x hx => hA _ h2 x (atoms_same_right hx)
    refine Or.inr ⟨w, q, w', q', hsub _ h2, ?_⟩
    rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨sameRead_lift R hP hQ ha, sameRead_lift R hP' hQ' hb⟩
    · exact Or.inr ⟨sameRead_lift R hP hQ' ha, sameRead_lift R hP' hQ hb⟩

/-- A rational point of the larger problem's rows gives one of the smaller's,
where the larger's solutions make none of its disequalities and exclusions
fail. -/
theorem fm_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (hne : ∀ q ∈ apartFrom sol' ls', ¬ ∀ t, q.eval t = 0)
    (h : ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0) :
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls' → (strictRow sol' ls' e).evalScaled x d ≤ 0 := by
  rintro ⟨x, d, hd, hall⟩
  apply h
  obtain ⟨t0, ht0⟩ := gives_eval (R _ (gives_solVal sol' A' (fun _ => 0)))
  obtain ⟨t1, ht1⟩ := gives_eval (R _ (gives_solVal sol' A' x))
  refine ⟨fun a => (d - 1) * t0 a + t1 a, d, hd, fun e he => ?_⟩
  have hea : ∀ a ∈ e.atoms, a ∈ A := fun a ha => hA _ he a ha
  have hval : ∀ t', ∃ t, (sol'.apply e).eval t' = (sol.apply e).eval t ∧
      ∀ g : Affine, (∀ a ∈ g.atoms, a ∈ A) → (sol'.apply g).eval t' = (sol.apply g).eval t := by
    intro t'
    obtain ⟨t, ht⟩ := gives_eval (R _ (gives_solVal sol' A' t'))
    have h1 : ∀ g : Affine, (∀ a ∈ g.atoms, a ∈ A) →
        (sol'.apply g).eval t' = (sol.apply g).eval t := fun g hg => by
      rw [eval_apply_solVal sol' g t']
      exact ht g hg
    exact ⟨t, h1 e hea, h1⟩
  have hpair : ∀ q ∈ apartFrom sol ls, ∃ q' ∈ apartFrom sol' ls', ∀ t', ∃ t,
      (sol'.apply e).eval t' = (sol.apply e).eval t ∧ q'.eval t' = q.eval t := by
    intro q hq
    rcases mem_apartFrom.mp hq with ⟨g, hg, rfl⟩ | ⟨g, s, m, hg, hm, rfl⟩
    · refine ⟨sol'.apply g, mem_apartFrom.mpr (Or.inl ⟨g, hsub _ hg, rfl⟩), fun t' => ?_⟩
      obtain ⟨t, h1, h2⟩ := hval t'
      exact ⟨t, h1, h2 g (fun a ha => hA _ hg a ha)⟩
    · refine ⟨sol'.apply g - Affine.ofConst m,
        mem_apartFrom.mpr (Or.inr ⟨g, s, m, hsub _ hg, hm, rfl⟩), fun t' => ?_⟩
      obtain ⟨t, h1, h2⟩ := hval t'
      refine ⟨t, h1, ?_⟩
      rw [eval_sub_const, eval_sub_const, h2 g (fun a ha => hA _ hg a ha)]
  have h0 : (sol.apply e).eval t0 = (sol'.apply e).eval (fun _ => 0) := by
    rw [eval_apply_solVal sol' e, ← ht0 e hea]
  have h1 : (sol.apply e).eval t1 = (sol'.apply e).eval x := by
    rw [eval_apply_solVal sol' e x, ← ht1 e hea]
  exact strict_transfer (Sol.apply_normal sol e) (Sol.apply_normal sol' e) apartFrom_normal
    apartFrom_normal hne (fun t' => (hval t').imp (fun _ h => h.1)) hpair hd
    (evalScaled_comb _ _ t0 t1 x d h0 h1) (hall e (hsub _ he))

/-- The seven tests of the theory step, of a solution and a list of literals,
as `theory_eq_true` states them; the inequalities' test reads no choice of
the theory step. -/
def Tests (sol : Sol) (ls : List Lit) : Prop :=
  exclClash sol ls = true ∨ domClash sol ls = true ∨ sameClash sol ls = true ∨
    (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
    (∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
      s.contains (sol.apply e).const = true) ∨
    (∃ e s, Lit.inSet e s ∈ ls ∧ (sol.apply e).isConst = true ∧
      s.contains (sol.apply e).const = false) ∨
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0

/-- A test that holds of a solution and a list of literals holds of another
solution, every valuation of which the first gives, and of any list that
holds every literal of the first. -/
theorem tests_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : Tests sol ls) : Tests sol' ls' := by
  unfold Tests at h ⊢
  rcases h with hx | h
  · exact Or.inl (exclClash_lift R hA hsub hx)
  refine Or.inr ?_
  rcases h with hd | hc | ⟨e, he, h0⟩ | ⟨e, s, he, hk, hm⟩ | ⟨e, s, he, hk, hm⟩ | hf
  · exact Or.inl (domClash_lift R hA hsub hd)
  · exact Or.inr (Or.inl (sameClash_lift R hA hsub hc))
  · exact Or.inr (Or.inr (Or.inl ⟨e, hsub _ he, zero_lift R (fun a ha => hA _ he a ha) h0⟩))
  · obtain ⟨hk', hc'⟩ := const_lift R (fun a ha => hA _ he a ha) hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hsub _ he, hk', by rw [hc']; exact hm⟩)))
  · obtain ⟨hk', hc'⟩ := const_lift R (fun a ha => hA _ he a ha) hk
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hsub _ he, hk', by rw [hc']; exact hm⟩))))
  · by_cases hz : ∃ q ∈ apartFrom sol' ls', ∀ t, q.eval t = 0
    · obtain ⟨q, hq, h0⟩ := hz
      rcases apartFrom_zero hq h0 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (fm_lift R hA hsub (fun q hq h0 => hz ⟨q, hq, h0⟩) hf)))))

/-! ## Soundness -/

/-- A set the theory step finds contradictory has no valuation that makes its
literals true with its reads the contents of their versions. -/
theorem theory_sound (hS : DerSolveExact) (hfm : DerFMDecidesRational) (ch : TheoryChoice)
    (reads : List Read) (ls : List Lit) (I : Interp) (h : theory ch reads ls = true)
    (hc : ReadsCoherent I reads) (hall : ∀ l ∈ ls, Lit.holds I l) : False := by
  obtain ⟨hS1, _, _, _⟩ := hS
  obtain ⟨sol, hs, hg⟩ := hS1 ch reads ls I hc (fun e he => hall (Lit.eq e) he)
    (fun v p v' p' he => hall (Lit.same v p v' p' true) he)
  have hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ litAtoms ls ++ readAtoms reads :=
    fun l hl a ha => mem_A_of_lit reads hl ha
  obtain ⟨t, ht⟩ := gives_eval hg
  rcases (theory_eq_true hfm hs).mp h with
    hx | hd | hsc | ⟨e, he, h0⟩ | ⟨e, s, he, hk, hm⟩ | ⟨e, s, he, hk, hm⟩ | hf
  · obtain ⟨e, s, e', s', h1, h2, hs, hz⟩ := exclClash_iff.mp hx
    have hnot : e.eval I.val ∉ s := hall (Lit.excl e s) h1
    have hin : e'.eval I.val ∈ s' := hall (Lit.inSet e' s') h2
    rw [← agree_of_gives hg (fun x hx => hA _ h1 x hx) (fun x hx => hA _ h2 x hx) hz] at hin
    exact hnot (List.contains_iff_mem.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 _ hin))
  · obtain ⟨p, c, c', h1, h2, hlen, hz⟩ := domClash_iff.mp hd
    have hm : c.map (Affine.eval I.val) = c'.map (Affine.eval I.val) :=
      map_eq_of_zip c c' hlen (fun ⟨a, b⟩ hab => agree_of_gives hg
        (fun x hx => hA _ h1 x (atoms_dom (List.of_mem_zip hab).1 hx))
        (fun x hx => hA _ h2 x (atoms_dom (List.of_mem_zip hab).2 hx)) (hz (a, b) hab))
    have t1 : I.dom p (c.map (Affine.eval I.val)) = true := hall _ h1
    have t2 : I.dom p (c'.map (Affine.eval I.val)) = false := hall _ h2
    rw [hm, t2] at t1
    exact absurd t1 (by decide)
  · obtain ⟨v, p, v', p', h1, hcase⟩ := sameClash_iff.mp hsc
    have hP : ∀ x ∈ pathAtoms p, x ∈ litAtoms ls ++ readAtoms reads :=
      fun x hx => hA _ h1 x (atoms_same_left hx)
    have hP' : ∀ x ∈ pathAtoms p', x ∈ litAtoms ls ++ readAtoms reads :=
      fun x hx => hA _ h1 x (atoms_same_right hx)
    have hl1 : (∀ r, I.mem v (p.map (Step.val I.val) ++ r) = I.mem v' (p'.map (Step.val I.val) ++ r)) ↔
        false = true := hall _ h1
    have key : ∀ r, I.mem v (p.map (Step.val I.val) ++ r) = I.mem v' (p'.map (Step.val I.val) ++ r) := by
      rcases hcase with hr | ⟨w, q, w', q', h2, hr⟩
      · obtain ⟨hv, hm⟩ := sameRead_eval hg hP hP' hr
        intro r
        rw [hv, hm]
      · have hQ : ∀ x ∈ pathAtoms q, x ∈ litAtoms ls ++ readAtoms reads :=
          fun x hx => hA _ h2 x (atoms_same_left hx)
        have hQ' : ∀ x ∈ pathAtoms q', x ∈ litAtoms ls ++ readAtoms reads :=
          fun x hx => hA _ h2 x (atoms_same_right hx)
        have hl2 : (∀ r, I.mem w (q.map (Step.val I.val) ++ r) = I.mem w' (q'.map (Step.val I.val) ++ r)) ↔
            true = true := hall _ h2
        have k2 := hl2.mpr rfl
        rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨hv, hm⟩ := sameRead_eval hg hP hQ ha
          obtain ⟨hv', hm'⟩ := sameRead_eval hg hP' hQ' hb
          intro r
          rw [hv, hm, hv', hm']
          exact k2 r
        · obtain ⟨hv, hm⟩ := sameRead_eval hg hP hQ' ha
          obtain ⟨hv', hm'⟩ := sameRead_eval hg hP' hQ hb
          intro r
          rw [hv, hm, hv', hm']
          exact (k2 r).symm
    exact absurd (hl1.mp key) (by decide)
  · have hne : e.eval I.val ≠ 0 := hall (Lit.ne e) he
    apply hne
    rw [ht e (fun a ha => hA _ he a ha)]
    exact (Sol.apply_beq_zero sol e).mp h0 t
  · have hnot : e.eval I.val ∉ s := hall (Lit.excl e s) he
    apply hnot
    rw [ht e (fun a ha => hA _ he a ha), eval_of_isConst hk]
    exact List.contains_iff_mem.mp hm
  · have hin : e.eval I.val ∈ s := hall (Lit.inSet e s) he
    rw [ht e (fun a ha => hA _ he a ha), eval_of_isConst hk] at hin
    rw [List.contains_iff_mem.mpr hin] at hm
    exact absurd hm (by decide)
  · apply hf
    refine ⟨t, 1, by omega, fun e he => ?_⟩
    rw [Affine.evalScaled_one]
    refine strictEnd_sound (tighten_apply_normal sol e) apartFrom_normal (fun q hq => ?_) ?_
    · rcases mem_apartFrom.mp hq with ⟨g, hg, rfl⟩ | ⟨g, s, m, hg, hm, rfl⟩
      · rw [← ht g (fun a ha => hA _ hg a ha)]
        exact hall (Lit.ne g) hg
      · rw [eval_sub_const, ← ht g (fun a ha => hA _ hg a ha)]
        intro h0
        have hnot : g.eval I.val ∉ s := hall (Lit.excl g s) hg
        apply hnot
        have h1 : g.eval I.val = m := by omega
        rw [h1]
        exact hm
    · apply tighten_eval_nonpos (Sol.apply_normal sol e)
      rw [← ht e (fun a ha => hA _ he a ha)]
      exact hall (Lit.le e) he

/-! ## Monotonicity -/

/-- A set the theory step finds contradictory stays contradictory as
literals and reads are added, whatever choices either verdict takes. -/
theorem theory_lift (hS : DerSolveExact) (hfm : DerFMDecidesRational) (ch ch' : TheoryChoice)
    (reads rs : List Read) (ls ms : List Lit) (h : theory ch reads ls = true) :
    theory ch' (reads ++ rs) (ls ++ ms) = true := by
  obtain ⟨_, _, hS3, hS4⟩ := hS
  cases hs : solve ch reads ls with
  | none => exact theory_none (hS3 ch ch' reads rs ls ms hs)
  | some sol =>
    cases hs' : solve ch' (reads ++ rs) (ls ++ ms) with
    | none => exact theory_none hs'
    | some sol' =>
      have R := hS4 ch ch' reads rs ls ms sol sol' hs hs'
      have hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ litAtoms ls ++ readAtoms reads :=
        fun l hl a ha => mem_A_of_lit reads hl ha
      exact (theory_eq_true hfm hs').mpr
        (tests_lift (ls' := ls ++ ms) R hA (fun l hl => List.mem_append_left _ hl)
          ((theory_eq_true hfm hs).mp h))

end Kernel.Der.TheoryProof

namespace Kernel

open Der

/-- DER-1 step 3 is sound, given that its solving is exact and its
elimination decides rational satisfiability. -/
theorem derTheorySound_of (hS : DerSolveExact) (hfm : DerFMDecidesRational) :
    DerTheorySound := by
  intro ch reads ls I h hc hall
  exact Der.TheoryProof.theory_sound hS hfm ch reads ls I h hc hall

/-- No choice of DER-1 step 3 changes its verdict, given that its solving is
exact and its elimination decides rational satisfiability. -/
theorem derTheoryChoiceFree_of (hS : DerSolveExact) (hfm : DerFMDecidesRational) :
    DerTheoryChoiceFree := by
  intro ch ch' reads ls
  have h1 := Der.TheoryProof.theory_lift hS hfm ch ch' reads [] ls []
  have h2 := Der.TheoryProof.theory_lift hS hfm ch' ch reads [] ls []
  simp only [List.append_nil] at h1 h2
  cases ht : theory ch reads ls <;> cases ht' : theory ch' reads ls
  · rfl
  · exact absurd (h2 ht') (by simp [ht])
  · exact absurd (h1 ht) (by simp [ht'])
  · rfl

/-- A set DER-1 step 3 finds contradictory stays contradictory as literals
and reads are added, given that its solving is exact and its elimination
decides rational satisfiability. -/
theorem derContradictionMonotone_of (hS : DerSolveExact) (hfm : DerFMDecidesRational) :
    DerContradictionMonotone := by
  intro ch reads rs ls ms h
  exact Der.TheoryProof.theory_lift hS hfm ch ch reads rs ls ms h

end Kernel
