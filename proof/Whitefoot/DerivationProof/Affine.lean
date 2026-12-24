import Whitefoot.Derivation

/-!
# The algebra of part L9's expressions and literals

Lemmas the proofs of the one derivation's statements share: the value of each
operation on affine expressions; which operations give the normal form
(`Affine.Normal`: terms sorted strictly by atom, none with a zero
coefficient): `ofConst`, `var`, `bind`, `substAtom` and `Sol.apply` always
do, a sum or difference does when its left operand is normal, and `scale`,
`tighten`, and `divExact` by a divisor of every coefficient, keep it, so that
every expression the theory step writes over the parameters, and its
tightening, is normal; that a normal expression is determined by its values,
so that comparing it with `0`, or asking whether it is constant, decides a
fact about every valuation; and what a literal's negation, its ways and a
substitution in it mean.
`research/investigations/spec-redesign/LEAN-L9.md` says which statements read
them.
-/

namespace Kernel.Der

namespace Affine

/-! ## Values -/

/-- The sum `Σ c·v(a)` of a list of terms. -/
def terms (v : Atom → Int) : List (Atom × Int) → Int
  | [] => 0
  | t :: rest => t.2 * v t.1 + terms v rest

@[simp] theorem terms_nil (v : Atom → Int) : terms v [] = 0 := rfl

@[simp] theorem terms_cons (v : Atom → Int) (t : Atom × Int) (rest : List (Atom × Int)) :
    terms v (t :: rest) = t.2 * v t.1 + terms v rest := rfl

theorem foldl_terms (v : Atom → Int) (l : List (Atom × Int)) (s : Int) :
    l.foldl (fun s t => s + t.2 * v t.1) s = s + terms v l := by
  induction l generalizing s with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, ih, terms_cons]
    omega

theorem eval_eq (v : Atom → Int) (p : Affine) : p.eval v = p.const + terms v p.coeffs := by
  rw [Affine.eval, foldl_terms]

theorem evalScaled_eq (x : Atom → Int) (d : Int) (p : Affine) :
    p.evalScaled x d = p.const * d + terms x p.coeffs := by
  rw [Affine.evalScaled, foldl_terms]

/-- A rational point with denominator one is an integer point. -/
theorem evalScaled_one (x : Atom → Int) (p : Affine) : p.evalScaled x 1 = p.eval x := by
  rw [evalScaled_eq, eval_eq, Int.mul_one]

theorem terms_addTerm (v : Atom → Int) (l : List (Atom × Int)) (a : Atom) (c : Int) :
    terms v (addTerm l a c) = terms v l + c * v a := by
  induction l with
  | nil =>
    by_cases hc : c = 0
    · subst hc; simp [addTerm]
    · simp [addTerm, hc]
  | cons u rest ih =>
    obtain ⟨b, d⟩ := u
    by_cases hab : a < b
    · by_cases hc : c = 0
      · subst hc; simp [addTerm, hab]
      · simp [addTerm, hab, hc] <;> omega
    · by_cases he : a = b
      · subst b
        have hsum : (d + c) * v a = d * v a + c * v a := Int.add_mul d c (v a)
        by_cases hdc : d + c = 0
        · have h0 : (d + c) * v a = 0 := by rw [hdc, Int.zero_mul]
          simp [addTerm, hdc, Nat.lt_irrefl] <;> omega
        · simp [addTerm, hdc, Nat.lt_irrefl] <;> omega
      · simp [addTerm, hab, he, ih] <;> omega

theorem terms_foldl_addTerm (v : Atom → Int) (q l : List (Atom × Int)) :
    terms v (q.foldl (fun acc t => addTerm acc t.1 t.2) l) = terms v l + terms v q := by
  induction q generalizing l with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, ih, terms_addTerm, terms_cons]
    omega

theorem terms_map_mul (v : Atom → Int) (k : Int) (l : List (Atom × Int)) :
    terms v (l.map (fun t => (t.1, k * t.2))) = k * terms v l := by
  induction l with
  | nil => simp
  | cons t rest ih => simp only [List.map_cons, terms_cons, ih, Int.mul_add, Int.mul_assoc]

/-- Dividing each coefficient by a divisor of all of them divides the sum. -/
theorem terms_map_div (v : Atom → Int) (g : Int) (l : List (Atom × Int)) (h : ∀ t ∈ l, g ∣ t.2) :
    terms v (l.map (fun t => (t.1, Int.ediv t.2 g))) * g = terms v l := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    have h1 : Int.ediv t.2 g * g = t.2 := Int.ediv_mul_cancel (h t List.mem_cons_self)
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, terms_cons]
    rw [Int.add_mul, h2, Int.mul_right_comm (Int.ediv t.2 g) (v t.1) g, h1]

theorem terms_zero (l : List (Atom × Int)) : terms (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons t rest ih => simp [ih]

theorem add_def (p q : Affine) : p + q = add p q := rfl

theorem sub_def (p q : Affine) : p - q = sub p q := rfl

theorem zero_def : (0 : Affine) = ofConst 0 := rfl

theorem one_def : (1 : Affine) = ofConst 1 := rfl

@[simp] theorem eval_ofConst (v : Atom → Int) (c : Int) : (ofConst c).eval v = c := by
  simp [eval_eq, ofConst]

theorem eval_ofNat (v : Atom → Int) (n : Nat) : (OfNat.ofNat n : Affine).eval v = (n : Int) :=
  eval_ofConst v n

@[simp] theorem eval_var (v : Atom → Int) (a : Atom) : (var a).eval v = v a := by
  simp [eval_eq, var]

@[simp] theorem eval_term (v : Atom → Int) (a : Atom) (c : Int) : (term a c).eval v = c * v a := by
  simp [eval_eq, term, terms_addTerm]

@[simp] theorem eval_add (v : Atom → Int) (p q : Affine) :
    (add p q).eval v = p.eval v + q.eval v := by
  simp only [eval_eq, add, terms_foldl_addTerm]
  omega

@[simp] theorem eval_scale (v : Atom → Int) (k : Int) (p : Affine) :
    (scale k p).eval v = k * p.eval v := by
  by_cases hk : k = 0
  · subst hk; simp [scale]
  · simp [scale, hk, eval_eq, terms_map_mul, Int.mul_add]

@[simp] theorem eval_sub (v : Atom → Int) (p q : Affine) :
    (sub p q).eval v = p.eval v - q.eval v := by
  simp only [sub, eval_add, eval_scale]
  omega

theorem eval_foldl_bind (v : Atom → Int) (f : Atom → Affine) (l : List (Atom × Int)) (acc : Affine) :
    (l.foldl (fun acc t => add acc (scale t.2 (f t.1))) acc).eval v =
      acc.eval v + terms (fun a => (f a).eval v) l := by
  induction l generalizing acc with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, ih, eval_add, eval_scale, terms_cons]
    omega

/-- The value of an expression with each atom `a` replaced by `f a` is its
value where each atom has the value of `f a`. -/
theorem eval_bind (v : Atom → Int) (f : Atom → Affine) (p : Affine) :
    (bind f p).eval v = p.eval (fun a => (f a).eval v) := by
  rw [bind, eval_foldl_bind, eval_ofConst, eval_eq (fun a => (f a).eval v) p]

theorem eval_substAtom (v : Atom → Int) (p : Affine) (x : Atom) (r : Affine) :
    (p.substAtom x r).eval v = p.eval (fun a => if a = x then r.eval v else v a) := by
  rw [substAtom, eval_bind]
  congr 1
  funext a
  by_cases h : a = x
  · subst h; simp
  · simp [h]

/-- Division of an expression by a divisor of each of its numbers. -/
theorem eval_divExact (v : Atom → Int) (p : Affine) (g : Int) (hc : g ∣ p.const)
    (ht : ∀ t ∈ p.coeffs, g ∣ t.2) : (p.divExact g).eval v * g = p.eval v := by
  have h1 : Int.ediv p.const g * g = p.const := Int.ediv_mul_cancel hc
  rw [eval_eq, eval_eq]
  show (Int.ediv p.const g + terms v (p.coeffs.map (fun t => (t.1, Int.ediv t.2 g)))) * g = _
  rw [Int.add_mul, h1, terms_map_div v g p.coeffs ht]

/-! ## The normal form -/

/-- Terms sorted strictly by atom, none with a zero coefficient: the terms of
a normal expression. -/
def NormalTerms (l : List (Atom × Int)) : Prop :=
  l.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ l, t.2 ≠ 0

theorem normal_iff (p : Affine) : p.Normal ↔ NormalTerms p.coeffs := Iff.rfl

/-- Each atom of `addTerm l a c` is `a` or an atom of `l`. -/
theorem addTerm_keys (P : Atom → Prop) (l : List (Atom × Int)) (a : Atom) (c : Int)
    (ha : P a) (hl : ∀ u ∈ l, P u.1) : ∀ t ∈ addTerm l a c, P t.1 := by
  induction l with
  | nil =>
    intro t ht
    by_cases hc : c = 0
    · simp [addTerm, hc] at ht
    · have e : addTerm [] a c = [(a, c)] := by simp [addTerm, hc]
      rw [e, List.mem_singleton] at ht
      subst ht
      exact ha
  | cons u rest ih =>
    obtain ⟨b, d⟩ := u
    have hb : P b := hl (b, d) List.mem_cons_self
    have hrest : ∀ u ∈ rest, P u.1 := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    intro t ht
    by_cases hab : a < b
    · by_cases hc : c = 0
      · have e : addTerm ((b, d) :: rest) a c = (b, d) :: rest := by simp [addTerm, hab, hc]
        rw [e] at ht
        exact hl t ht
      · have e : addTerm ((b, d) :: rest) a c = (a, c) :: (b, d) :: rest := by
          simp [addTerm, hab, hc]
        rw [e] at ht
        rcases List.mem_cons.mp ht with h | h
        · subst h; exact ha
        · exact hl t h
    · by_cases he : a = b
      · subst b
        by_cases hdc : d + c = 0
        · have e : addTerm ((a, d) :: rest) a c = rest := by simp [addTerm, hdc, Nat.lt_irrefl]
          rw [e] at ht
          exact hrest t ht
        · have e : addTerm ((a, d) :: rest) a c = (a, d + c) :: rest := by
            simp [addTerm, hdc, Nat.lt_irrefl]
          rw [e] at ht
          rcases List.mem_cons.mp ht with h | h
          · subst h; exact ha
          · exact hrest t h
      · have e : addTerm ((b, d) :: rest) a c = (b, d) :: addTerm rest a c := by
          simp [addTerm, hab, he]
        rw [e] at ht
        rcases List.mem_cons.mp ht with h | h
        · subst h; exact hb
        · exact ih hrest t h

/-- `addTerm` keeps terms normal. -/
theorem addTerm_normal (l : List (Atom × Int)) (a : Atom) (c : Int) (h : NormalTerms l) :
    NormalTerms (addTerm l a c) := by
  induction l with
  | nil =>
    by_cases hc : c = 0
    · simp [addTerm, hc, NormalTerms]
    · simp [addTerm, hc, NormalTerms]
  | cons u rest ih =>
    obtain ⟨b, d⟩ := u
    obtain ⟨hp, hz⟩ := h
    rw [List.pairwise_cons] at hp
    obtain ⟨hbrest, hprest⟩ := hp
    have hd : d ≠ 0 := hz (b, d) List.mem_cons_self
    have hzrest : ∀ t ∈ rest, t.2 ≠ 0 := fun t ht => hz t (List.mem_cons_of_mem _ ht)
    by_cases hab : a < b
    · by_cases hc : c = 0
      · have e : addTerm ((b, d) :: rest) a c = (b, d) :: rest := by simp [addTerm, hab, hc]
        rw [e]
        exact ⟨List.pairwise_cons.mpr ⟨hbrest, hprest⟩, hz⟩
      · have e : addTerm ((b, d) :: rest) a c = (a, c) :: (b, d) :: rest := by
          simp [addTerm, hab, hc]
        rw [e]
        refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hbrest, hprest⟩⟩, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · subst h; exact hab
          · exact Nat.lt_trans hab (hbrest t h)
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · subst h; exact hc
          · exact hz t h
    · by_cases he : a = b
      · subst b
        by_cases hdc : d + c = 0
        · have e : addTerm ((a, d) :: rest) a c = rest := by simp [addTerm, hdc, Nat.lt_irrefl]
          rw [e]
          exact ⟨hprest, hzrest⟩
        · have e : addTerm ((a, d) :: rest) a c = (a, d + c) :: rest := by
            simp [addTerm, hdc, Nat.lt_irrefl]
          rw [e]
          refine ⟨List.pairwise_cons.mpr ⟨hbrest, hprest⟩, ?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with h | h
          · subst h; exact hdc
          · exact hzrest t h
      · have hba : b < a := (Nat.lt_or_gt_of_ne he).resolve_left hab
        have e : addTerm ((b, d) :: rest) a c = (b, d) :: addTerm rest a c := by
          simp [addTerm, hab, he]
        rw [e]
        obtain ⟨ihp, ihz⟩ := ih ⟨hprest, hzrest⟩
        refine ⟨List.pairwise_cons.mpr ⟨?_, ihp⟩, ?_⟩
        · exact addTerm_keys (fun x => b < x) rest a c hba hbrest
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · subst h; exact hd
          · exact ihz t h

theorem foldl_addTerm_normal (q l : List (Atom × Int)) (h : NormalTerms l) :
    NormalTerms (q.foldl (fun acc t => addTerm acc t.1 t.2) l) := by
  induction q generalizing l with
  | nil => exact h
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (addTerm_normal l t.1 t.2 h)

theorem ofConst_normal (c : Int) : (ofConst c).Normal := by
  simp [ofConst, Normal]

theorem var_normal (a : Atom) : (var a).Normal := by
  simp [var, Normal]

theorem zero_normal : (0 : Affine).Normal := ofConst_normal 0

/-- A sum is normal when its first summand is: the second's terms are added
one by one through `addTerm`. -/
theorem add_normal {p : Affine} (q : Affine) (h : p.Normal) : (add p q).Normal :=
  foldl_addTerm_normal q.coeffs p.coeffs h

theorem sub_normal {p : Affine} (q : Affine) (h : p.Normal) : (sub p q).Normal :=
  add_normal _ h

theorem scale_normal (k : Int) {p : Affine} (h : p.Normal) : (scale k p).Normal := by
  by_cases hk : k = 0
  · subst hk
    simp [scale, ofConst, Normal]
  · have e : scale k p = ⟨k * p.const, p.coeffs.map (fun t => (t.1, k * t.2))⟩ := by
      simp [scale, hk]
    rw [e]
    obtain ⟨hp, hz⟩ := h
    refine ⟨List.pairwise_map.mpr hp, ?_⟩
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h1
    · exact hk h1
    · exact hz u hu h1

theorem foldl_bind_normal (f : Atom → Affine) (l : List (Atom × Int)) (acc : Affine)
    (h : acc.Normal) : (l.foldl (fun acc t => add acc (scale t.2 (f t.1))) acc).Normal := by
  induction l generalizing acc with
  | nil => exact h
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (add_normal _ h)

/-- A substitution gives a normal expression, whatever expression it is made
in. -/
theorem bind_normal (f : Atom → Affine) (p : Affine) : (bind f p).Normal :=
  foldl_bind_normal f p.coeffs _ (ofConst_normal p.const)

theorem substAtom_normal (p : Affine) (x : Atom) (r : Affine) : (p.substAtom x r).Normal :=
  bind_normal _ _

/-- The terms of a normal expression with each coefficient divided by `g`,
which divides each, are normal. -/
theorem mapDiv_normal {l : List (Atom × Int)} (c g : Int) (h : NormalTerms l)
    (hg : ∀ t ∈ l, g ∣ t.2) : (⟨c, l.map (fun t => (t.1, Int.ediv t.2 g))⟩ : Affine).Normal := by
  obtain ⟨hp, hz⟩ := h
  refine ⟨List.pairwise_map.mpr hp, ?_⟩
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro h0
  have h1 : Int.ediv u.2 g * g = u.2 := Int.ediv_mul_cancel (hg u hu)
  change Int.ediv u.2 g = 0 at h0
  rw [h0, Int.zero_mul] at h1
  exact hz u hu h1.symm

theorem divExact_normal {p : Affine} {g : Int} (h : p.Normal) (hg : ∀ t ∈ p.coeffs, g ∣ t.2) :
    (p.divExact g).Normal :=
  mapDiv_normal _ _ h hg

theorem foldl_gcd_dvd (l : List (Atom × Int)) (g0 : Nat) :
    l.foldl (fun g t => Nat.gcd g t.2.natAbs) g0 ∣ g0 ∧
      ∀ t ∈ l, l.foldl (fun g t => Nat.gcd g t.2.natAbs) g0 ∣ t.2.natAbs := by
  induction l generalizing g0 with
  | nil => exact ⟨Nat.dvd_refl _, fun t ht => by simp at ht⟩
  | cons u rest ih =>
    obtain ⟨h1, h2⟩ := ih (Nat.gcd g0 u.2.natAbs)
    refine ⟨Nat.dvd_trans h1 (Nat.gcd_dvd_left _ _), ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · subst h
      exact Nat.dvd_trans h1 (Nat.gcd_dvd_right _ _)
    · exact h2 t h

/-- The greatest common divisor of the coefficients divides each. -/
theorem gcdCoeffs_dvd {p : Affine} {t : Atom × Int} (ht : t ∈ p.coeffs) :
    (p.gcdCoeffs : Int) ∣ t.2 := by
  have h : p.gcdCoeffs ∣ t.2.natAbs := (foldl_gcd_dvd p.coeffs 0).2 t ht
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)

/-! ## A normal expression is determined by its values -/

/-- The sum of the coefficients of the terms of `a`: its coefficient, in
normal terms. -/
def cf (l : List (Atom × Int)) (a : Atom) : Int := terms (fun x => if x = a then 1 else 0) l

theorem cf_nil (a : Atom) : cf [] a = 0 := rfl

theorem cf_cons (b : Atom) (d : Int) (rest : List (Atom × Int)) (a : Atom) :
    cf ((b, d) :: rest) a = (if b = a then d else 0) + cf rest a := by
  unfold cf
  rw [terms_cons]
  by_cases h : b = a <;> simp [h]

theorem cf_of_not_key (l : List (Atom × Int)) (a : Atom) (h : ∀ u ∈ l, u.1 ≠ a) : cf l a = 0 := by
  induction l with
  | nil => rfl
  | cons u rest ih =>
    obtain ⟨b, d⟩ := u
    have hb : b ≠ a := h (b, d) List.mem_cons_self
    rw [cf_cons, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    simp [hb]

/-- Normal terms with the same coefficient of every atom are the same. -/
theorem normal_ext (l m : List (Atom × Int)) (hl : NormalTerms l) (hm : NormalTerms m)
    (h : ∀ a, cf l a = cf m a) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons w s =>
      exfalso
      obtain ⟨b, d⟩ := w
      obtain ⟨hmp, hmz⟩ := hm
      rw [List.pairwise_cons] at hmp
      have hd : d ≠ 0 := hmz (b, d) List.mem_cons_self
      have hsb : cf s b = 0 := cf_of_not_key s b (fun u hu => (Nat.ne_of_lt (hmp.1 u hu)).symm)
      have := h b
      rw [cf_nil, cf_cons, hsb] at this
      simp at this
      omega
  | cons u r ih =>
    obtain ⟨a, c⟩ := u
    obtain ⟨hlp, hlz⟩ := hl
    rw [List.pairwise_cons] at hlp
    have hc : c ≠ 0 := hlz (a, c) List.mem_cons_self
    have hr : NormalTerms r := ⟨hlp.2, fun t ht => hlz t (List.mem_cons_of_mem _ ht)⟩
    have hra : ∀ x, x ≤ a → cf r x = 0 := fun x hx =>
      cf_of_not_key r x (fun u hu => (Nat.ne_of_lt (Nat.lt_of_le_of_lt hx (hlp.1 u hu))).symm)
    cases m with
    | nil =>
      exfalso
      have := h a
      rw [cf_nil, cf_cons, hra a (Nat.le_refl a)] at this
      simp at this
      omega
    | cons w s =>
      obtain ⟨b, d⟩ := w
      obtain ⟨hmp, hmz⟩ := hm
      rw [List.pairwise_cons] at hmp
      have hd : d ≠ 0 := hmz (b, d) List.mem_cons_self
      have hs : NormalTerms s := ⟨hmp.2, fun t ht => hmz t (List.mem_cons_of_mem _ ht)⟩
      have hsb : ∀ x, x ≤ b → cf s x = 0 := fun x hx =>
        cf_of_not_key s x (fun u hu => (Nat.ne_of_lt (Nat.lt_of_le_of_lt hx (hmp.1 u hu))).symm)
      have hab : a = b := by
        by_cases hlt : a < b
        · exfalso
          have := h a
          rw [cf_cons, cf_cons, hra a (Nat.le_refl a), hsb a (Nat.le_of_lt hlt)] at this
          have hne : ¬ b = a := (Nat.ne_of_lt hlt).symm
          simp [hne] at this
          omega
        · by_cases hgt : b < a
          · exfalso
            have := h b
            rw [cf_cons, cf_cons, hra b (Nat.le_of_lt hgt), hsb b (Nat.le_refl b)] at this
            have hne : ¬ a = b := (Nat.ne_of_lt hgt).symm
            simp [hne] at this
            omega
          · exact Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
      subst b
      have hcd : c = d := by
        have := h a
        rw [cf_cons, cf_cons, hra a (Nat.le_refl a), hsb a (Nat.le_refl a)] at this
        simp at this
        omega
      subst d
      have hrs : r = s := ih s hr hs (fun x => by
        have := h x
        rw [cf_cons, cf_cons] at this
        omega)
      rw [hrs]

/-- Two normal expressions with the same value at every valuation are the
same expression. -/
theorem eval_ext {p q : Affine} (hp : p.Normal) (hq : q.Normal)
    (h : ∀ v, p.eval v = q.eval v) : p = q := by
  rcases p with ⟨c, l⟩
  rcases q with ⟨c', l'⟩
  have h0 := h (fun _ => 0)
  simp only [eval_eq, terms_zero] at h0
  have hcc : c = c' := by omega
  have hcf : ∀ a, cf l a = cf l' a := fun a => by
    have := h (fun x => if x = a then 1 else 0)
    simp only [eval_eq] at this
    show terms (fun x => if x = a then 1 else 0) l = terms (fun x => if x = a then 1 else 0) l'
    omega
  have hll := normal_ext l l' hp hq hcf
  rw [hcc, hll]

/-- A normal expression is zero at every valuation exactly when it is
written as `0`. -/
theorem eval_eq_zero_iff {p : Affine} (hp : p.Normal) : (∀ v, p.eval v = 0) ↔ p = 0 := by
  constructor
  · intro h
    exact eval_ext hp zero_normal (fun v => by rw [h v]; exact (eval_ofConst v 0).symm)
  · rintro rfl v
    exact eval_ofConst v 0

/-- Two normal expressions agree at every valuation exactly when they are
written alike. -/
theorem eval_eq_iff {p q : Affine} (hp : p.Normal) (hq : q.Normal) :
    (∀ v, p.eval v = q.eval v) ↔ p = q :=
  ⟨eval_ext hp hq, fun h v => by rw [h]⟩

/-- A normal expression is written with no atom exactly when its value does
not depend on the valuation. -/
theorem isConst_iff {p : Affine} (hp : p.Normal) :
    p.isConst = true ↔ ∀ v w, p.eval v = p.eval w := by
  constructor
  · intro h v w
    cases hc : p.coeffs with
    | nil => simp [eval_eq, hc]
    | cons t rest => simp [isConst, hc] at h
  · intro h
    have he : p = ofConst p.const := eval_ext hp (ofConst_normal p.const) (fun v => by
      rw [h v (fun _ => 0), eval_eq (fun _ => 0) p, terms_zero, eval_ofConst, Int.add_zero])
    have hc : p.coeffs = [] := congrArg Affine.coeffs he
    simp [isConst, hc]

end Affine

/-! ## Expressions written over the parameters -/

theorem Sol.eval_apply (s : Sol) (e : Affine) (t : Atom → Int) :
    (s.apply e).eval t = e.eval (fun a => (s.lookup a).eval t) :=
  Affine.eval_bind t s.lookup e

/-- Every expression written over the parameters is normal. -/
theorem Sol.apply_normal (s : Sol) (e : Affine) : (s.apply e).Normal :=
  Affine.bind_normal s.lookup e

/-- Tightening keeps an expression normal. -/
theorem tighten_normal {e : Affine} (h : e.Normal) : (tighten e).Normal := by
  unfold tighten
  split
  · exact h
  · exact Affine.mapDiv_normal (-Int.ediv (-e.const) (e.gcdCoeffs : Int)) (e.gcdCoeffs : Int) h
      (fun t ht => Affine.gcdCoeffs_dvd ht)

/-- Every row the theory step hands Fourier-Motzkin elimination is normal. -/
theorem tighten_apply_normal (s : Sol) (e : Affine) : (tighten (s.apply e)).Normal :=
  tighten_normal (Sol.apply_normal s e)

/-- An expression written over the parameters is `0` exactly when it is zero
at every vector of the parameters. -/
theorem Sol.apply_beq_zero (s : Sol) (e : Affine) :
    (s.apply e == 0) = true ↔ ∀ t, (s.apply e).eval t = 0 := by
  rw [beq_iff_eq]
  exact (Affine.eval_eq_zero_iff (Sol.apply_normal s e)).symm

/-- An expression written over the parameters names no parameter exactly
when every vector of the parameters gives it one value. -/
theorem Sol.apply_isConst (s : Sol) (e : Affine) :
    (s.apply e).isConst = true ↔ ∀ t t', (s.apply e).eval t = (s.apply e).eval t' :=
  Affine.isConst_iff (Sol.apply_normal s e)

/-! ## Literals -/

theorem Step.val_mapSub {f : Affine → Affine} {v w : Atom → Int}
    (hf : ∀ e, (f e).eval v = e.eval w) (s : Step) : Step.val v (s.mapSub f) = Step.val w s := by
  cases s with
  | sel l => rfl
  | sub e => simp only [Step.mapSub, Step.val, hf]

namespace Lit

/-- A literal's negation holds exactly where the literal does not. -/
theorem holds_neg (I : Interp) (l : Lit) : l.neg.holds I ↔ ¬ l.holds I := by
  induction l with
  | le e =>
    simp only [neg, Lit.holds, Affine.sub_def, Affine.one_def, Affine.eval_sub, Affine.eval_ofConst]
    constructor <;> intro h <;> omega
  | eq e => simp [neg, Lit.holds]
  | ne e => simp [neg, Lit.holds]
  | excl e s => simp [neg, Lit.holds]
  | inSet e s => simp [neg, Lit.holds]
  | dom p c b => cases b <;> simp [neg, Lit.holds]
  | same v p v' p' b => cases b <;> simp [neg, Lit.holds]
  | band a b iha ihb =>
    simp only [neg, Lit.holds, iha, ihb]
    by_cases ha : a.holds I <;> by_cases hb : b.holds I <;> simp [ha, hb]
  | bor a b iha ihb =>
    simp only [neg, Lit.holds, iha, ihb]
    by_cases ha : a.holds I <;> by_cases hb : b.holds I <;> simp [ha, hb]
  | bxor a b iha _ =>
    simp only [neg, Lit.holds, iha]
    by_cases ha : a.holds I <;> by_cases hb : b.holds I <;> simp [ha, hb]
  | bnot a _ =>
    simp only [neg, Lit.holds]
    by_cases ha : a.holds I <;> simp [ha]

/-- A literal that is no combination holds in the one way of itself. -/
theorem holds_iff_single (I : Interp) (l : Lit) :
    l.holds I ↔ ∃ w ∈ [[l]], ∀ m ∈ w, m.holds I := by
  simp

/-- A literal holds exactly when all the literals of one of its ways do. -/
theorem holds_iff_ways (I : Interp) (l : Lit) :
    l.holds I ↔ ∃ w ∈ l.ways, ∀ m ∈ w, m.holds I := by
  cases l with
  | band a b => simp [ways, Lit.holds]
  | bor a b => simp [ways, Lit.holds]
  | bxor a b =>
    by_cases ha : a.holds I <;> by_cases hb : b.holds I <;>
      simp [ways, Lit.holds, holds_neg, ha, hb]
  | bnot a => simp [ways, Lit.holds, holds_neg]
  | inSet e s =>
    show e.eval I.val ∈ s ↔
      ∃ w ∈ s.map (fun c => [Lit.eq (e - Affine.ofConst c)]), ∀ m ∈ w, m.holds I
    constructor
    · intro h
      refine ⟨[Lit.eq (e - Affine.ofConst (e.eval I.val))], List.mem_map_of_mem h, ?_⟩
      intro m hm
      rw [List.mem_singleton] at hm
      subst hm
      show (e - Affine.ofConst (e.eval I.val)).eval I.val = 0
      rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst]
      omega
    · rintro ⟨w, hw, hall⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
      have h := hall _ (List.mem_singleton_self _)
      change (e - Affine.ofConst c).eval I.val = 0 at h
      rw [Affine.sub_def, Affine.eval_sub, Affine.eval_ofConst] at h
      have hce : e.eval I.val = c := by omega
      rw [hce]
      exact hc
  | le e => exact holds_iff_single I _
  | eq e => exact holds_iff_single I _
  | ne e => exact holds_iff_single I _
  | excl e s => exact holds_iff_single I _
  | dom p c b => exact holds_iff_single I _
  | same v p v' p' b => exact holds_iff_single I _

/-- A literal with each expression mapped by `f` holds at `I` exactly when the
literal holds where the atoms have the values `w`, `f` turning each
expression's value at `w` into its image's value at `I`. -/
theorem holds_map {f : Affine → Affine} {I : Interp} {w : Atom → Int}
    (hf : ∀ e, (f e).eval I.val = e.eval w) (l : Lit) :
    (l.map f).holds I ↔ l.holds { I with val := w } := by
  induction l with
  | le e => simp only [map, Lit.holds, hf, iff_self]
  | eq e => simp only [map, Lit.holds, hf, iff_self]
  | ne e => simp only [map, Lit.holds, hf, iff_self]
  | excl e s => simp only [map, Lit.holds, hf, iff_self]
  | inSet e s => simp only [map, Lit.holds, hf, iff_self]
  | dom p c b =>
    have hc : (c.map f).map (Affine.eval I.val) = c.map (Affine.eval w) := by
      rw [List.map_map]
      exact List.map_congr_left (fun e _ => hf e)
    simp only [map, Lit.holds, hc, iff_self]
  | same v p v' p' b =>
    have hp : ∀ ps : List Step,
        (ps.map (Step.mapSub f)).map (Step.val I.val) = ps.map (Step.val w) := by
      intro ps
      rw [List.map_map]
      exact List.map_congr_left (fun s _ => Step.val_mapSub hf s)
    simp only [map, Lit.holds, hp, iff_self]
  | band a b iha ihb => simp only [map, Lit.holds, iha, ihb, iff_self]
  | bor a b iha ihb => simp only [map, Lit.holds, iha, ihb, iff_self]
  | bxor a b iha ihb => simp only [map, Lit.holds, iha, ihb, iff_self]
  | bnot a iha => simp only [map, Lit.holds, iha, iff_self]

/-- A literal with a substitution made in it holds at `I` exactly when the
literal holds where each atom has its replacement's value at `I`. -/
theorem holds_subst (σ : List (Atom × Affine)) (I : Interp) (l : Lit) :
    (l.subst σ).holds I ↔ l.holds { I with val := fun a => (substGet σ a).eval I.val } := by
  show (l.map (Affine.bind (substGet σ))).holds I ↔ _
  exact holds_map (fun e => Affine.eval_bind I.val (substGet σ) e) l

end Lit

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β)
    (hf : ∀ acc x, P acc → P (f acc x)) :
    ∀ (l : List α) (acc : β), P acc → P (l.foldl f acc)
  | [], _, h => h
  | x :: l, acc, h => foldl_inv P f hf l (f acc x) (hf acc x h)

theorem foldl_keep {F : List Atom → Step → List Atom}
    (hF : ∀ (acc : List Atom) (s : Step) (x : Atom), x ∈ acc → x ∈ F acc s) :
    ∀ (path : List Step) (acc : List Atom) (x : Atom), x ∈ acc → x ∈ path.foldl F acc
  | [], _, _, h => h
  | s :: rest, acc, x, h => foldl_keep hF rest (F acc s) x (hF acc s x h)

theorem foldl_sub {F : List Atom → Step → List Atom}
    (hF : ∀ (acc : List Atom) (s : Step) (x : Atom), x ∈ acc → x ∈ F acc s)
    (hS : ∀ (acc : List Atom) (e : Affine) (x : Atom), x ∈ e.atoms → x ∈ F acc (.sub e)) :
    ∀ (path : List Step) (acc : List Atom) (e : Affine) (x : Atom), Step.sub e ∈ path →
      x ∈ e.atoms → x ∈ path.foldl F acc
  | [], _, _, _, h, _ => by simp at h
  | s :: rest, acc, e, x, h, hx => by
    rcases List.mem_cons.mp h with h | h
    · rw [← h]
      exact foldl_keep hF rest _ x (hS acc e x hx)
    · exact foldl_sub hF hS rest (F acc s) e x h hx

/-- An atom of a subscript of a path is an atom of the path. -/
theorem sub_mem_pathAtoms {path : List Step} {e : Affine} {x : Atom} (h : Step.sub e ∈ path)
    (hx : x ∈ e.atoms) : x ∈ pathAtoms path := by
  unfold pathAtoms
  exact foldl_sub (fun acc s x hx => by cases s <;> simp [hx]) (fun acc e x hx => by simp [hx])
    path [] e x h hx

theorem scale_keys (P : Atom → Prop) (k : Int) (p : Affine) (hp : ∀ u ∈ p.coeffs, P u.1) :
    ∀ u ∈ (Affine.scale k p).coeffs, P u.1 := by
  intro u hu
  unfold Affine.scale at hu
  split at hu
  · simp [Affine.ofConst] at hu
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact hp w hw

theorem mem_dedup_aux {α : Type} [DecidableEq α] (l0 : List α) :
    ∀ (l acc : List α), (∀ y ∈ acc, y ∈ l0) → (∀ y ∈ l, y ∈ l0) →
      ∀ y ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc, y ∈ l0
  | [], _, hacc, _ => hacc
  | x :: l, acc, hacc, hl => by
    refine mem_dedup_aux l0 l (if acc.contains x then acc else acc ++ [x]) ?_
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    intro y hy
    by_cases hc : acc.contains x = true
    · rw [ite_eq_left hc] at hy
      exact hacc y hy
    · rw [ite_eq_right hc] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hacc y hy
      · rw [List.mem_singleton] at hy
        subst hy
        exact hl _ List.mem_cons_self

theorem mem_dedup {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ dedup l) : x ∈ l :=
  mem_dedup_aux l l [] (fun _ hy => by simp at hy) (fun _ hy => hy) x h

theorem terms_congr (v w : Atom → Int) :
    ∀ (l : List (Atom × Int)), (∀ u ∈ l, v u.1 = w u.1) → Affine.terms v l = Affine.terms w l
  | [], _ => rfl
  | u :: rest, h => by
    simp only [Affine.terms_cons]
    rw [h u List.mem_cons_self, terms_congr v w rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem foldl_addTerm_keys (P : Atom → Prop) (q : List (Atom × Int)) :
    ∀ l : List (Atom × Int), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1 := by
  induction q with
  | nil => intro l hl _; exact hl
  | cons s rest ih =>
    intro l hl hq
    exact ih (Affine.addTerm l s.1 s.2) (Affine.addTerm_keys P l s.1 s.2 (hq s List.mem_cons_self) hl)
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))

theorem add_keys (P : Atom → Prop) (p q : Affine) (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ u ∈ (Affine.add p q).coeffs, P u.1 :=
  foldl_addTerm_keys P q.coeffs p.coeffs hp hq

/-- An expression's value depends only on the values of its atoms. -/
theorem eval_congr {v w : Atom → Int} (p : Affine) (h : ∀ a ∈ p.atoms, v a = w a) :
    p.eval v = p.eval w := by
  rw [Affine.eval_eq, Affine.eval_eq,
    terms_congr _ _ p.coeffs (fun u hu => h u.1 (List.mem_map_of_mem hu))]

theorem below_val {α : Type} {f : α → Nat} {a b : α} {x : {x : α // f x < f b}}
    (h : below f a b = some x) : x.1 = a := by
  unfold below at h
  by_cases hf : f a < f b
  · rw [dite_eq_left hf] at h
    cases h
    rfl
  · rw [dite_eq_right hf] at h
    cases h

end Kernel.Der
