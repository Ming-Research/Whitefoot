import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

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
the five contradiction tests names a literal that fails; for the last, the
parameter vector is an integer point of every tightened inequality, and
`DerFMDecidesRational` says elimination then finds none contradictory.

Monotonicity and freedom of choice rest on one lemma, `theory_lift`: where
solving more equalities and reads, in any order, gives only valuations solving
fewer gives (`DerSolveExact`, its last part), each test that holds of the
fewer holds of the more. Its core, `tests_lift`, asks only that every
valuation of the one solution be one of the other's and that every literal of
the one list be one of the other's, so it serves lists that hold the same
literals in another order too. The first four tests ask only whether an expression
written over the parameters is zero, or constant, at every parameter vector,
and every vector of the larger solution is one of the smaller's. For the
inequalities, a rational point `x / d` of the larger rows gives the rational
point `((d - 1)·t0 + t1) / d` of the smaller rows, `t0` and `t1` the smaller
solution's vectors at the larger's vectors `0` and `x`; the greatest common
divisor `g` of a smaller row's coefficients divides every coefficient of the
larger row, and the difference of their constants, so the smaller row's
rounding, to a multiple of `g`, is at most the larger row's.
-/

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

/-- A tightened row `T/g <= ⌊-c/g⌋` at `x / d` bounds the untightened terms
by the multiple `g·⌊-c/g⌋` of `d`. -/
theorem tight_bound {c T S g d : Int} (hg : 0 < g) (hS : S * g = T)
    (h : -Int.ediv (-c) g * d + S ≤ 0) : T ≤ Int.ediv (-c) g * g * d := by
  rw [Int.neg_mul] at h
  have h1 : S ≤ Int.ediv (-c) g * d := by omega
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hg)
  rw [Int.mul_right_comm (Int.ediv (-c) g) d g] at h2
  omega

theorem tight_row {c T S g d : Int} (hg : 0 < g) (hS : S * g = T)
    (h : T ≤ Int.ediv (-c) g * g * d) : -Int.ediv (-c) g * d + S ≤ 0 := by
  rw [Int.mul_right_comm] at h
  have h1 : S * g ≤ Int.ediv (-c) g * d * g := by omega
  have h2 := Int.le_of_mul_le_mul_right h1 hg
  rw [Int.neg_mul]
  omega

/-- A multiple `M` of `g` at most `B'`, moved by `B - B'`, a multiple of `g`,
is at most the greatest multiple of `g` at most `B`. -/
theorem floor_shift {g B B' M : Int} (hg : 0 < g) (hM : g ∣ M) (hMB : M ≤ B')
    (hBB : g ∣ B - B') : M + (B - B') ≤ Int.ediv B g * g := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨k, hk⟩ := hBB
  have h1 : (m + k) * g ≤ B := by
    rw [Int.add_mul, Int.mul_comm m g, Int.mul_comm k g]
    omega
  have h2 : m + k ≤ Int.ediv B g := Int.le_ediv_of_mul_le hg h1
  have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hg)
  rw [Int.add_mul, Int.mul_comm m g, Int.mul_comm k g] at h3
  omega

/-- A row whose values are among another's: where the first, tightened,
holds at `x / d`, the other, tightened, holds at a point `y / d` at which the
other's untightened value is the first's at `x / d`. -/
theorem row_transfer {E E' : Affine} (hE : E.Normal) (hE' : E'.Normal)
    (hval : ∀ t', ∃ t, E'.eval t' = E.eval t)
    {x y : Atom → Int} {d : Int} (hd : 0 < d)
    (hsc : E.evalScaled y d = E'.evalScaled x d)
    (hrow : (tighten E').evalScaled x d ≤ 0) :
    (tighten E).evalScaled y d ≤ 0 := by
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
  have hcf : ∀ u ∈ E'.coeffs, (E.gcdCoeffs : Int) ∣ u.2 := by
    intro u hu
    have h1 := hmod (fun a => if a = u.1 then 1 else 0)
    rw [Affine.eval_eq] at h1
    have h2 : Affine.terms (fun a => if a = u.1 then 1 else 0) E'.coeffs = u.2 := cf_of_mem hE' hu
    rw [h2] at h1
    have h3 := Int.dvd_sub h1 hc0
    have h4 : E'.const + u.2 - E.const - (E'.const - E.const) = u.2 := by omega
    rwa [h4] at h3
  have hgg : (E.gcdCoeffs : Int) ∣ (E'.gcdCoeffs : Int) :=
    Int.natCast_dvd_natCast.mpr (gcd_dvd_of_all (fun u hu =>
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hcf u hu))))
  rw [Affine.evalScaled_eq, Affine.evalScaled_eq] at hsc
  by_cases hE0 : E.coeffs = []
  · have hE'0 : E'.coeffs = [] := by
      cases hc' : E'.coeffs with
      | nil => rfl
      | cons u rest =>
        exfalso
        have hu : u ∈ E'.coeffs := by rw [hc']; exact List.mem_cons_self
        have h0 : (E.gcdCoeffs : Int) = 0 := by simp [Affine.gcdCoeffs, hE0]
        have hdu := hcf u hu
        rw [h0] at hdu
        obtain ⟨k, hk⟩ := hdu
        obtain ⟨_, hz⟩ := hE'
        exact hz u hu (by rw [hk, Int.zero_mul])
    rw [tighten_nil hE0, Affine.evalScaled_eq]
    rw [tighten_nil hE'0, Affine.evalScaled_eq] at hrow
    omega
  · have hg : 0 < (E.gcdCoeffs : Int) := gcd_pos hE hE0
    obtain ⟨M, hMg, hMB, hMT⟩ : ∃ M : Int, (E.gcdCoeffs : Int) ∣ M ∧ M ≤ -E'.const ∧
        Affine.terms x E'.coeffs ≤ M * d := by
      by_cases hE'0 : E'.coeffs = []
      · rw [tighten_nil hE'0, Affine.evalScaled_eq, hE'0, Affine.terms_nil] at hrow
        rw [hE'0, Affine.terms_nil]
        have hc : E'.const ≤ 0 := by
          by_cases hc : E'.const ≤ 0
          · exact hc
          · have := Int.mul_pos (show 0 < E'.const by omega) hd
            omega
        exact ⟨0, Int.dvd_zero _, by omega, by omega⟩
      · have hg' := gcd_pos hE' hE'0
        rw [tighten_eq hE'0, evalScaled_mk] at hrow
        exact ⟨Int.ediv (-E'.const) (E'.gcdCoeffs : Int) * (E'.gcdCoeffs : Int),
          Int.dvd_trans hgg (Int.dvd_mul_left _ _), Int.ediv_mul_le _ (by omega),
          tight_bound hg' (Affine.terms_map_div x _ E'.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu))
            hrow⟩
    have hBB : (E.gcdCoeffs : Int) ∣ -E.const - -E'.const := by
      have e : -E.const - -E'.const = E'.const - E.const := by omega
      rw [e]
      exact hc0
    have hfl := floor_shift hg hMg hMB hBB
    have hfd := Int.mul_le_mul_of_nonneg_right hfl (Int.le_of_lt hd)
    rw [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.neg_mul] at hfd
    rw [tighten_eq hE0, evalScaled_mk]
    apply tight_row hg (Affine.terms_map_div y _ E.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu))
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

/-- Elimination finds the tightened inequalities of the literals contradictory
exactly when they have no rational point. -/
theorem fm_rows_iff (hfm : DerFMDecidesRational) (ch : TheoryChoice) (ls : List Lit) (sol : Sol)
    (f : Lit → Option Affine) (hle : ∀ e, f (Lit.le e) = some (tighten (sol.apply e)))
    (hother : ∀ l, (∀ e, l ≠ Lit.le e) → f l = none) :
    fm ch (ls.filterMap f) = true ↔
      ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
        ∀ e, Lit.le e ∈ ls → (tighten (sol.apply e)).evalScaled x d ≤ 0 := by
  have hmem := fun r => mem_filterMap_le (ls := ls) hle hother r
  rw [hfm ch (ls.filterMap f) (fun r hr => by
    obtain ⟨e, _, rfl⟩ := (hmem r).mp hr
    exact tighten_apply_normal sol e)]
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

/-- The theory step's verdict, where solving gives a solution, as the five
tests it makes. -/
theorem theory_eq_true (hfm : DerFMDecidesRational) {ch : TheoryChoice} {reads : List Read}
    {ls : List Lit} {sol : Sol} (hs : solve ch reads ls = some sol) :
    theory ch reads ls = true ↔
      (domClash sol ls = true ∨ sameClash sol ls = true ∨
        (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
        (∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
          s.contains (sol.apply e).const = true) ∨
        ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
          ∀ e, Lit.le e ∈ ls → (tighten (sol.apply e)).evalScaled x d ≤ 0) := by
  unfold theory
  simp only [hs]
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨l, hl, hm⟩ := List.any_eq_true.mp h
      cases l with
      | ne e => exact Or.inr (Or.inr (Or.inl ⟨e, hl, hm⟩))
      | excl e s =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hm
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hl, h1, h2⟩)))
      | _ => simp at hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((fm_rows_iff hfm ch ls sol _ (by intro e; rfl)
        (by intro l hl; cases l <;> first | rfl | exact (hl _ rfl).elim)).mp h))))
  · rintro (h | h | ⟨e, he, h⟩ | ⟨e, s, he, h1, h2⟩ | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨Lit.ne e, he, h⟩))
    · exact Or.inl (Or.inr (List.any_eq_true.mpr
        ⟨Lit.excl e s, he, Bool.and_eq_true_iff.mpr ⟨h1, h2⟩⟩))
    · exact Or.inr ((fm_rows_iff hfm ch ls sol _ (by intro e; rfl)
        (by intro l hl; cases l <;> first | rfl | exact (hl _ rfl).elim)).mpr h)

/-! ## Each test holds of more literals and reads -/

theorem domClash_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : domClash sol ls = true) : domClash sol' ls' = true := by
  obtain ⟨p, c, c', h1, h2, hlen, hz⟩ := domClash_iff.mp h
  refine domClash_iff.mpr ⟨p, c, c', hsub _ h1, hsub _ h2, hlen, ?_⟩
  rintro ⟨a, b⟩ hab
  exact pair_lift R (fun x hx => hA _ h1 x (atoms_dom (List.of_mem_zip hab).1 hx))
    (fun x hx => hA _ h2 x (atoms_dom (List.of_mem_zip hab).2 hx)) (hz (a, b) hab)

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

/-- A rational point of the larger problem's tightened inequalities gives one
of the smaller's. -/
theorem fm_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls → (tighten (sol.apply e)).evalScaled x d ≤ 0) :
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls' → (tighten (sol'.apply e)).evalScaled x d ≤ 0 := by
  rintro ⟨x, d, hd, hall⟩
  apply h
  obtain ⟨t0, ht0⟩ := gives_eval (R _ (gives_solVal sol' A' (fun _ => 0)))
  obtain ⟨t1, ht1⟩ := gives_eval (R _ (gives_solVal sol' A' x))
  refine ⟨fun a => (d - 1) * t0 a + t1 a, d, hd, fun e he => ?_⟩
  have hea : ∀ a ∈ e.atoms, a ∈ A := fun a ha => hA _ he a ha
  have hval : ∀ t', ∃ t, (sol'.apply e).eval t' = (sol.apply e).eval t := by
    intro t'
    obtain ⟨t, ht⟩ := gives_eval (R _ (gives_solVal sol' A' t'))
    exact ⟨t, by rw [eval_apply_solVal sol' e t']; exact ht e hea⟩
  have h0 : (sol.apply e).eval t0 = (sol'.apply e).eval (fun _ => 0) := by
    rw [eval_apply_solVal sol' e, ← ht0 e hea]
  have h1 : (sol.apply e).eval t1 = (sol'.apply e).eval x := by
    rw [eval_apply_solVal sol' e x, ← ht1 e hea]
  exact row_transfer (Sol.apply_normal sol e) (Sol.apply_normal sol' e) hval hd
    (evalScaled_comb _ _ t0 t1 x d h0 h1) (hall e (hsub _ he))

/-- The five tests of the theory step, of a solution and a list of literals,
as `theory_eq_true` states them; the inequalities' test reads no choice of
the theory step. -/
def Tests (sol : Sol) (ls : List Lit) : Prop :=
  domClash sol ls = true ∨ sameClash sol ls = true ∨
    (∃ e, Lit.ne e ∈ ls ∧ (sol.apply e == 0) = true) ∨
    (∃ e s, Lit.excl e s ∈ ls ∧ (sol.apply e).isConst = true ∧
      s.contains (sol.apply e).const = true) ∨
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls → (tighten (sol.apply e)).evalScaled x d ≤ 0

/-- A test that holds of a solution and a list of literals holds of another
solution, every valuation of which the first gives, and of any list that
holds every literal of the first. -/
theorem tests_lift {sol sol' : Sol} {A A' : List Atom} (R : ∀ v, sol'.gives A' v → sol.gives A v)
    {ls ls' : List Lit} (hA : ∀ l ∈ ls, ∀ a ∈ l.atoms, a ∈ A) (hsub : ∀ l ∈ ls, l ∈ ls')
    (h : Tests sol ls) : Tests sol' ls' := by
  unfold Tests at h ⊢
  rcases h with hd | hc | ⟨e, he, h0⟩ | ⟨e, s, he, hk, hm⟩ | hf
  · exact Or.inl (domClash_lift R hA hsub hd)
  · exact Or.inr (Or.inl (sameClash_lift R hA hsub hc))
  · exact Or.inr (Or.inr (Or.inl ⟨e, hsub _ he, zero_lift R (fun a ha => hA _ he a ha) h0⟩))
  · obtain ⟨hk', hc'⟩ := const_lift R (fun a ha => hA _ he a ha) hk
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, hsub _ he, hk', by rw [hc']; exact hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (fm_lift R hA hsub hf))))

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
  rcases (theory_eq_true hfm hs).mp h with hd | hsc | ⟨e, he, h0⟩ | ⟨e, s, he, hk, hm⟩ | hf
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
  · apply hf
    refine ⟨t, 1, by omega, fun e he => ?_⟩
    rw [Affine.evalScaled_one]
    apply tighten_eval_nonpos (Sol.apply_normal sol e)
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
