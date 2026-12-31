module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationStatements

/-!
# The proof of DER-1's Fourier-Motzkin elimination

The proof of `DerFMDecidesRational`: elimination, in any order, finds
normal rows contradictory exactly when they have no rational solution.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises; it takes none.

Eliminating one atom keeps whether the rows have a rational point
(`elimRows_exact`). A point of the rows is a point of each combination, a
positive multiple of a row with a positive coefficient of the atom added to
one of a row with a negative coefficient. A point of the rows that elimination
gives extends to the atom: at the greatest of the lower bounds that the rows
with a negative coefficient give it, the common denominator multiplied by that
row's coefficient; or, where no row bounds it from below, at a value below
every upper bound. One induction over the atoms left (`fmElim_iff`) then gives
the statement, whichever atom each step eliminates. Normality makes a step
exact: elimination reads a row's coefficient of the atom as its only term for
that atom, so every row it derives is free of the atom and normal again.
-/

@[expose] public section


namespace Kernel.Der.FM

/-- The rows `e <= 0` have a rational point: integers over a positive common
denominator. -/
def Feasible (rows : List Affine) : Prop :=
  ∃ (y : Atom → Int) (d : Int), 0 < d ∧ ∀ r ∈ rows, r.evalScaled y d ≤ 0

/-! ## Lists -/

theorem mem_foldl_dedup {α : Type} [DecidableEq α] (a : α) (l : List α) :
    ∀ acc : List α,
      a ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc ↔
        a ∈ acc ∨ a ∈ l := by
  induction l with
  | nil => intro acc; simp
  | cons x rest ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases hx : x ∈ acc
    · have hc : acc.contains x = true := List.contains_iff_mem.mpr hx
      rw [ite_eq_left hc, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl hx
        · exact Or.inr h
    · have hc : ¬ acc.contains x = true := fun h => hx (List.contains_iff_mem.mp h)
      rw [ite_eq_right hc, List.mem_append, List.mem_singleton, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- `dedup` keeps exactly the elements of the list. -/
theorem mem_dedup {α : Type} [DecidableEq α] (a : α) (l : List α) : a ∈ dedup l ↔ a ∈ l :=
  (mem_foldl_dedup a l []).trans (by simp)

/-- The element `takeAt` takes is in the list, and every other element is in
what it leaves. -/
theorem takeAt_spec {α : Type} (l : List α) (i : Nat) (h : i < l.length) :
    ∃ (x : α) (r : {r : List α // r.length < l.length}),
      takeAt l i = some (x, r) ∧ x ∈ l ∧ ∀ a ∈ l, a = x ∨ a ∈ r.1 := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      refine ⟨a, ⟨rest, by show rest.length < rest.length + 1; omega⟩, rfl,
        List.mem_cons_self, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    | succ i =>
      have hi : i < rest.length := by simp only [List.length_cons] at h; omega
      obtain ⟨x, ⟨r, hr⟩, he, hx, hall⟩ := ih i hi
      refine ⟨x, ⟨a :: r, by simp only [List.length_cons]; omega⟩, ?_,
        List.mem_cons_of_mem _ hx, fun b hb => ?_⟩
      · simp only [takeAt, he]
      · rcases List.mem_cons.mp hb with h1 | h1
        · subst h1; exact Or.inr List.mem_cons_self
        · rcases hall b h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (List.mem_cons_of_mem _ h2)

/-! ## What elimination derives -/

theorem mem_combos (x : Atom) (negs : List Affine) (c : Affine) (pos : List Affine) :
    ∀ acc : List Affine,
      c ∈ pos.foldl (fun acc p => acc ++ negs.map
          (fun n => Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n)) acc ↔
        c ∈ acc ∨ ∃ p ∈ pos, ∃ n ∈ negs,
          c = Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n := by
  induction pos with
  | nil => intro acc; simp
  | cons p rest ih =>
    intro acc
    rw [List.foldl_cons, ih, List.mem_append, List.mem_map]
    constructor
    · rintro ((h | ⟨n, hn, h⟩) | ⟨q, hq, n, hn, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_self, n, hn, h.symm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, n, hn, h⟩
    · rintro (h | ⟨q, hq, n, hn, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hq with h1 | h1
        · subst h1; exact Or.inl (Or.inr ⟨n, hn, h.symm⟩)
        · exact Or.inr ⟨q, h1, n, hn, h⟩

theorem elimRows_eq (x : Atom) (rows : List Affine) :
    elimRows x rows = dedup (rows.filter (fun r => r.coeff x == 0) ++
      (rows.filter (fun r => decide (r.coeff x > 0))).foldl (fun acc p => acc ++
        (rows.filter (fun r => decide (r.coeff x < 0))).map
          (fun n => Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n)) []) := rfl

/-- A row of `elimRows x rows` is a row without `x`, or the combination of a
row with a positive and a row with a negative coefficient of `x`. -/
theorem mem_elimRows (x : Atom) (rows : List Affine) (c : Affine) :
    c ∈ elimRows x rows ↔
      (c ∈ rows ∧ c.coeff x = 0) ∨
      ∃ p ∈ rows, 0 < p.coeff x ∧ ∃ n ∈ rows, n.coeff x < 0 ∧
        c = Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n := by
  rw [elimRows_eq, mem_dedup, List.mem_append, mem_combos]
  constructor
  · rintro (h | h | ⟨p, hp, n, hn, rfl⟩)
    · obtain ⟨hr, h0⟩ := List.mem_filter.mp h
      exact Or.inl ⟨hr, by simpa using h0⟩
    · simp at h
    · obtain ⟨hp, ha⟩ := List.mem_filter.mp hp
      obtain ⟨hn, hb⟩ := List.mem_filter.mp hn
      exact Or.inr ⟨p, hp, by simpa using ha, n, hn, by simpa using hb, rfl⟩
  · rintro (⟨hr, h0⟩ | ⟨p, hp, ha, n, hn, hb, rfl⟩)
    · exact Or.inl (List.mem_filter.mpr ⟨hr, by simpa using h0⟩)
    · exact Or.inr (Or.inr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using ha⟩, n,
        List.mem_filter.mpr ⟨hn, by simpa using hb⟩, rfl⟩)

/-! ## Values and coefficients -/

theorem evalScaled_add (p q : Affine) (y : Atom → Int) (d : Int) :
    (Affine.add p q).evalScaled y d = p.evalScaled y d + q.evalScaled y d := by
  simp only [Affine.evalScaled_eq, Affine.add, Affine.terms_foldl_addTerm, Int.add_mul]
  omega

theorem evalScaled_scale (k : Int) (p : Affine) (y : Atom → Int) (d : Int) :
    (Affine.scale k p).evalScaled y d = k * p.evalScaled y d := by
  by_cases hk : k = 0
  · subst hk
    simp [Affine.scale, Affine.ofConst, Affine.evalScaled_eq]
  · have e : Affine.scale k p = ⟨k * p.const, p.coeffs.map (fun t => (t.1, k * t.2))⟩ := by
      simp [Affine.scale, hk]
    have h1 : k * p.const * d = k * (p.const * d) := Int.mul_assoc k p.const d
    rw [e]
    simp only [Affine.evalScaled_eq, Affine.terms_map_mul]
    rw [Int.mul_add]
    omega

/-- The value of a combination is the combination of the values. -/
theorem evalScaled_combo (a b : Int) (p q : Affine) (y : Atom → Int) (d : Int) :
    (Affine.scale a p + Affine.scale b q).evalScaled y d =
      a * p.evalScaled y d + b * q.evalScaled y d := by
  rw [Affine.add_def, evalScaled_add, evalScaled_scale, evalScaled_scale]

theorem cf_add (p q : Affine) (a : Atom) :
    Affine.cf (Affine.add p q).coeffs a = Affine.cf p.coeffs a + Affine.cf q.coeffs a :=
  Affine.terms_foldl_addTerm _ q.coeffs p.coeffs

theorem cf_scale (k : Int) (p : Affine) (a : Atom) :
    Affine.cf (Affine.scale k p).coeffs a = k * Affine.cf p.coeffs a := by
  by_cases hk : k = 0
  · subst hk
    simp [Affine.scale, Affine.ofConst, Affine.cf]
  · have e : Affine.scale k p = ⟨k * p.const, p.coeffs.map (fun t => (t.1, k * t.2))⟩ := by
      simp [Affine.scale, hk]
    rw [e]
    exact Affine.terms_map_mul _ k p.coeffs

/-- In terms sorted strictly by atom, a term's atom has that term's
coefficient. -/
theorem cf_of_mem {l : List (Atom × Int)} (h : l.Pairwise (fun s t => s.1 < t.1))
    {t : Atom × Int} (ht : t ∈ l) : Affine.cf l t.1 = t.2 := by
  induction l with
  | nil => simp at ht
  | cons u rest ih =>
    obtain ⟨b, e⟩ := u
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ht with h1 | h1
    · subst h1
      show Affine.cf ((b, e) :: rest) b = e
      rw [Affine.cf_cons, Affine.cf_of_not_key rest b (fun u hu => (Nat.ne_of_lt (h.1 u hu)).symm)]
      simp
    · have hne : ¬ b = t.1 := Nat.ne_of_lt (h.1 t h1)
      rw [Affine.cf_cons, ite_eq_right hne, ih h.2 h1, Int.zero_add]

/-- The coefficient elimination reads of a normal row is the row's whole
coefficient of the atom. -/
theorem coeff_eq_cf {p : Affine} (hp : p.Normal) (a : Atom) : p.coeff a = Affine.cf p.coeffs a := by
  obtain ⟨hps, _⟩ := hp
  unfold Affine.coeff
  cases hf : p.coeffs.find? (fun t => t.1 == a) with
  | none =>
    have hn := List.find?_eq_none.mp hf
    exact (Affine.cf_of_not_key p.coeffs a (fun u hu h => hn u hu (by simp [h]))).symm
  | some t =>
    have ht := List.mem_of_find?_eq_some hf
    have hta : t.1 = a := by simpa using List.find?_some hf
    rw [← hta]
    exact (cf_of_mem hps ht).symm

/-- A normal row whose coefficient of `x` is zero has no term of `x`. -/
theorem keys_ne_of_cf_zero {p : Affine} (hp : p.Normal) {x : Atom}
    (h : Affine.cf p.coeffs x = 0) : ∀ u ∈ p.coeffs, u.1 ≠ x := by
  obtain ⟨hps, hpz⟩ := hp
  intro u hu hux
  have h1 := cf_of_mem hps hu
  rw [hux, h] at h1
  exact hpz u hu h1.symm

theorem foldl_addTerm_keys (P : Atom → Prop) (q : List (Atom × Int)) :
    ∀ l : List (Atom × Int), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1 := by
  induction q with
  | nil => intro l hl _; exact hl
  | cons s rest ih =>
    intro l hl hq
    exact ih (Affine.addTerm l s.1 s.2) (Affine.addTerm_keys P l s.1 s.2 (hq s List.mem_cons_self) hl)
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))

/-- Each atom of a sum is an atom of one of its summands. -/
theorem add_keys (P : Atom → Prop) {p q : Affine} (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ t ∈ (Affine.add p q).coeffs, P t.1 :=
  foldl_addTerm_keys P q.coeffs p.coeffs hp hq

/-- Each atom of a multiple is an atom of the expression. -/
theorem scale_keys (P : Atom → Prop) (k : Int) {p : Affine} (hp : ∀ u ∈ p.coeffs, P u.1) :
    ∀ t ∈ (Affine.scale k p).coeffs, P t.1 := by
  by_cases hk : k = 0
  · subst hk
    intro t ht
    simp [Affine.scale, Affine.ofConst] at ht
  · have e : Affine.scale k p = ⟨k * p.const, p.coeffs.map (fun t => (t.1, k * t.2))⟩ := by
      simp [Affine.scale, hk]
    rw [e]
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hp u hu

/-- Eliminating `x` from normal rows gives normal rows without `x`, each of
whose atoms is an atom of the rows. -/
theorem elimRows_inv (x : Atom) (rows : List Affine) (P : Atom → Prop)
    (hn : ∀ r ∈ rows, r.Normal) (hk : ∀ r ∈ rows, ∀ t ∈ r.coeffs, P t.1) :
    ∀ c ∈ elimRows x rows, c.Normal ∧ ∀ t ∈ c.coeffs, P t.1 ∧ t.1 ≠ x := by
  intro c hc
  rcases (mem_elimRows x rows c).mp hc with ⟨hr, h0⟩ | ⟨p, hp, _, n, hn', _, rfl⟩
  · refine ⟨hn c hr, fun t ht => ⟨hk c hr t ht, ?_⟩⟩
    rw [coeff_eq_cf (hn c hr)] at h0
    exact keys_ne_of_cf_zero (hn c hr) h0 t ht
  · have hpn := hn p hp
    have hnn := hn n hn'
    have hnorm : (Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n).Normal :=
      Affine.add_normal _ (Affine.scale_normal _ hpn)
    have hcf : Affine.cf (Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n).coeffs x = 0 := by
      rw [Affine.add_def, cf_add, cf_scale, cf_scale, ← coeff_eq_cf hpn, ← coeff_eq_cf hnn]
      have q1 := Int.neg_mul (n.coeff x) (p.coeff x)
      have q2 := Int.mul_comm (n.coeff x) (p.coeff x)
      omega
    refine ⟨hnorm, fun t ht => ⟨?_, keys_ne_of_cf_zero hnorm hcf t ht⟩⟩
    exact add_keys P (scale_keys P _ (hk p hp)) (scale_keys P _ (hk n hn')) t ht

/-! ## Moving one atom of a point -/

/-- The point `y` with the atom `x` set to zero. -/
def zeroAt (x : Atom) (y : Atom → Int) : Atom → Int := fun a => if a = x then 0 else y a

theorem zeroAt_ne {x a : Atom} (y : Atom → Int) (h : a ≠ x) : zeroAt x y a = y a := by
  simp [zeroAt, h]

/-- The point `k·y` with the atom `x` set to `v`. -/
def extendAt (x : Atom) (v k : Int) (y : Atom → Int) : Atom → Int :=
  fun a => if a = x then v else k * y a

theorem terms_congr {f g : Atom → Int} (l : List (Atom × Int)) (h : ∀ t ∈ l, f t.1 = g t.1) :
    Affine.terms f l = Affine.terms g l := by
  induction l with
  | nil => rfl
  | cons t rest ih =>
    rw [Affine.terms_cons, Affine.terms_cons, h t List.mem_cons_self,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

/-- A row's value depends only on the values of its atoms. -/
theorem evalScaled_congr {f g : Atom → Int} (d : Int) (r : Affine) (h : ∀ t ∈ r.coeffs, f t.1 = g t.1) :
    r.evalScaled f d = r.evalScaled g d := by
  rw [Affine.evalScaled_eq, Affine.evalScaled_eq, terms_congr r.coeffs h]

theorem terms_extendAt (x : Atom) (v k : Int) (y : Atom → Int) (l : List (Atom × Int)) :
    Affine.terms (extendAt x v k y) l = Affine.cf l x * v + k * Affine.terms (zeroAt x y) l := by
  induction l with
  | nil => simp [Affine.cf_nil]
  | cons t rest ih =>
    obtain ⟨b, c⟩ := t
    show c * (if b = x then v else k * y b) + Affine.terms (extendAt x v k y) rest =
      Affine.cf ((b, c) :: rest) x * v +
        k * (c * (if b = x then 0 else y b) + Affine.terms (zeroAt x y) rest)
    rw [Affine.cf_cons, ih, Int.add_mul, Int.mul_add]
    have key : c * (if b = x then v else k * y b) =
        (if b = x then c else 0) * v + k * (c * (if b = x then 0 else y b)) := by
      by_cases hb : b = x
      · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb]
        omega
      · have h1 : c * (k * y b) = k * (c * y b) := Int.mul_left_comm c k (y b)
        rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]
        omega
    omega

/-- A row's value at `x = v`, the other atoms and the denominator scaled by
`k`, is its coefficient of `x` times `v` plus `k` times its value with `x`
set to zero. -/
theorem evalScaled_extendAt (x : Atom) (v k : Int) (y : Atom → Int) (e : Int) (r : Affine) :
    r.evalScaled (extendAt x v k y) (k * e) =
      Affine.cf r.coeffs x * v + k * r.evalScaled (zeroAt x y) e := by
  have h1 : k * (r.const * e) = r.const * (k * e) := Int.mul_left_comm k r.const e
  rw [Affine.evalScaled_eq, Affine.evalScaled_eq, terms_extendAt, Int.mul_add]
  omega

/-! ## Products of integers -/

theorem mul_mono {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h1
  omega

theorem le_of_mul_le {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  rcases Int.le_total a b with h1 | h1
  · exact h1
  · have h2 := mul_mono (Int.le_of_lt hc) h1
    have h3 : (a - b) * c = 0 := by
      rw [Int.sub_mul]
      omega
    rcases Int.mul_eq_zero.mp h3 with h4 | h4 <;> omega

/-- Among the rows that `P` holds of, each with a positive weight `w`, one
whose ratio `s / w` is the greatest. -/
theorem exists_max_ratio (w s : Affine → Int) (P : Affine → Prop) (l : List Affine)
    (hex : ∃ r ∈ l, P r) (hw : ∀ r ∈ l, P r → 0 < w r) :
    ∃ m ∈ l, P m ∧ ∀ r ∈ l, P r → s r * w m ≤ s m * w r := by
  induction l with
  | nil =>
    obtain ⟨r, hr, _⟩ := hex
    simp at hr
  | cons a rest ih =>
    have hw' : ∀ r ∈ rest, P r → 0 < w r := fun r h => hw r (List.mem_cons_of_mem _ h)
    by_cases hrest : ∃ r ∈ rest, P r
    · obtain ⟨m, hm, hPm, hmax⟩ := ih hrest hw'
      by_cases hPa : P a
      · by_cases hc : s a * w m ≤ s m * w a
        · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, fun r h hPr => ?_⟩
          rcases List.mem_cons.mp h with h1 | h1
          · subst h1; exact hc
          · exact hmax r h1 hPr
        · refine ⟨a, List.mem_cons_self, hPa, fun r h hPr => ?_⟩
          rcases List.mem_cons.mp h with h1 | h1
          · subst h1; exact Int.le_refl _
          · have hwa := hw a List.mem_cons_self hPa
            have hwm := hw' m hm hPm
            have hwr := hw' r h1 hPr
            have e3 := mul_mono (Int.le_of_lt hwa) (hmax r h1 hPr)
            have e4 := mul_mono (Int.le_of_lt hwr) (show s m * w a ≤ s a * w m by omega)
            have q1 : s r * w a * w m = s r * w m * w a := Int.mul_right_comm _ _ _
            have q2 : s m * w r * w a = s m * w a * w r := Int.mul_right_comm _ _ _
            have q3 : s a * w m * w r = s a * w r * w m := Int.mul_right_comm _ _ _
            exact le_of_mul_le hwm (by omega)
      · refine ⟨m, List.mem_cons_of_mem _ hm, hPm, fun r h hPr => ?_⟩
        rcases List.mem_cons.mp h with h1 | h1
        · subst h1; exact (hPa hPr).elim
        · exact hmax r h1 hPr
    · obtain ⟨r0, hr0, hP0⟩ := hex
      have hPa : P a := by
        rcases List.mem_cons.mp hr0 with h1 | h1
        · subst h1; exact hP0
        · exact (hrest ⟨r0, h1, hP0⟩).elim
      refine ⟨a, List.mem_cons_self, hPa, fun r h hPr => ?_⟩
      rcases List.mem_cons.mp h with h1 | h1
      · subst h1; exact Int.le_refl _
      · exact (hrest ⟨r, h1, hPr⟩).elim

/-- A bound above every value `f` takes on the list, at least zero. -/
theorem exists_upper (f : Affine → Int) (l : List Affine) : ∃ B : Int, 0 ≤ B ∧ ∀ r ∈ l, f r ≤ B := by
  induction l with
  | nil => exact ⟨0, Int.le_refl 0, fun r hr => by simp at hr⟩
  | cons a rest ih =>
    obtain ⟨B, hB, hall⟩ := ih
    by_cases h : f a ≤ B
    · refine ⟨B, hB, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with h1 | h1
      · subst h1; exact h
      · exact hall r h1
    · refine ⟨f a, by omega, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with h1 | h1
      · subst h1; exact Int.le_refl _
      · have := hall r h1
        omega

/-! ## One elimination step -/

/-- Eliminating one atom from normal rows keeps whether they have a rational
point. -/
theorem elimRows_exact (x : Atom) {rows : List Affine} (hn : ∀ r ∈ rows, r.Normal) :
    Feasible (elimRows x rows) ↔ Feasible rows := by
  constructor
  · rintro ⟨y, e, he, hall⟩
    have hkeys := elimRows_inv x rows (fun _ => True) hn (fun _ _ _ _ => trivial)
    -- The rows elimination gives have no term of `x`, so `x` may be set to zero.
    have hall0 : ∀ c ∈ elimRows x rows, c.evalScaled (zeroAt x y) e ≤ 0 := by
      intro c hc
      have h1 := evalScaled_congr (f := zeroAt x y) (g := y) e c
        (fun t ht => zeroAt_ne y ((hkeys c hc).2 t ht).2)
      have h2 := hall c hc
      omega
    have hrest : ∀ r ∈ rows, r.coeff x = 0 → r.evalScaled (zeroAt x y) e ≤ 0 :=
      fun r hr h0 => hall0 r ((mem_elimRows x rows r).mpr (Or.inl ⟨hr, h0⟩))
    have hcomb : ∀ p ∈ rows, ∀ n ∈ rows, 0 < p.coeff x → n.coeff x < 0 →
        -(n.coeff x) * p.evalScaled (zeroAt x y) e +
          p.coeff x * n.evalScaled (zeroAt x y) e ≤ 0 := by
      intro p hp n hn' ha hb
      have h := hall0 (Affine.scale (-(n.coeff x)) p + Affine.scale (p.coeff x) n)
        ((mem_elimRows x rows _).mpr (Or.inr ⟨p, hp, ha, n, hn', hb, rfl⟩))
      rw [evalScaled_combo] at h
      exact h
    by_cases hneg : ∃ n ∈ rows, n.coeff x < 0
    · -- `x` at the greatest lower bound, the row `m`'s.
      obtain ⟨m, hm, hmx, hmax⟩ := exists_max_ratio (fun r => -(r.coeff x))
        (fun r => r.evalScaled (zeroAt x y) e) (fun r => r.coeff x < 0) rows hneg
        (fun r _ h => show 0 < -(r.coeff x) by have h' : r.coeff x < 0 := h; omega)
      have hmx' : m.coeff x < 0 := hmx
      refine ⟨extendAt x (m.evalScaled (zeroAt x y) e) (-(m.coeff x)) y, -(m.coeff x) * e,
        Int.mul_pos (by omega) he, fun r hr => ?_⟩
      rw [evalScaled_extendAt, ← coeff_eq_cf (hn r hr)]
      rcases (show r.coeff x < 0 ∨ r.coeff x = 0 ∨ 0 < r.coeff x by omega) with h | h | h
      · have h1 : r.evalScaled (zeroAt x y) e * -(m.coeff x) ≤
            m.evalScaled (zeroAt x y) e * -(r.coeff x) := hmax r hr h
        have q1 := Int.mul_comm (r.evalScaled (zeroAt x y) e) (-(m.coeff x))
        have q2 := Int.mul_neg (m.evalScaled (zeroAt x y) e) (r.coeff x)
        have q3 := Int.mul_comm (m.evalScaled (zeroAt x y) e) (r.coeff x)
        omega
      · have h1 := hrest r hr h
        have h2 : 0 ≤ -(m.coeff x) * -(r.evalScaled (zeroAt x y) e) :=
          Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at h2
        rw [h]
        omega
      · have h1 := hcomb r hr m hm h hmx'
        omega
    · -- No row bounds `x` from below: `x` below every upper bound.
      obtain ⟨B, hB, hBall⟩ := exists_upper (fun r => r.evalScaled (zeroAt x y) e) rows
      refine ⟨extendAt x (-B) 1 y, 1 * e, by omega, fun r hr => ?_⟩
      rw [evalScaled_extendAt, ← coeff_eq_cf (hn r hr)]
      have hB' : r.evalScaled (zeroAt x y) e ≤ B := hBall r hr
      rcases (show r.coeff x < 0 ∨ r.coeff x = 0 ∨ 0 < r.coeff x by omega) with h | h | h
      · exact (hneg ⟨r, hr, h⟩).elim
      · have h1 := hrest r hr h
        rw [h]
        omega
      · have h1 : 0 ≤ (r.coeff x - 1) * B := Int.mul_nonneg (by omega) hB
        rw [Int.sub_mul] at h1
        rw [Int.mul_neg]
        omega
  · rintro ⟨y, e, he, hall⟩
    refine ⟨y, e, he, fun c hc => ?_⟩
    rcases (mem_elimRows x rows c).mp hc with ⟨hr, _⟩ | ⟨p, hp, ha, n, hn', hb, rfl⟩
    · exact hall c hr
    · rw [evalScaled_combo]
      have h1 := hall p hp
      have h2 := hall n hn'
      have h3 : 0 ≤ -(n.coeff x) * -(p.evalScaled y e) := Int.mul_nonneg (by omega) (by omega)
      have h4 : 0 ≤ p.coeff x * -(n.evalScaled y e) := Int.mul_nonneg (by omega) (by omega)
      rw [Int.mul_neg] at h3 h4
      omega

/-! ## The elimination -/

/-- A row `c <= 0` with `c > 0` has no point. -/
theorem bad_infeasible {rows : List Affine}
    (h : rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) = true) :
    ¬ Feasible rows := by
  rintro ⟨y, d, hd, hall⟩
  obtain ⟨r, hr, hb⟩ := List.any_eq_true.mp h
  have hle := hall r hr
  rw [Affine.evalScaled_eq] at hle
  cases hc : r.coeffs with
  | nil =>
    simp [hc] at hb
    rw [hc, Affine.terms_nil] at hle
    have := Int.mul_pos hb hd
    omega
  | cons t rest => simp [hc] at hb

/-- Rows with no atom and no row `c <= 0` with `c > 0` have a point. -/
theorem good_feasible {rows : List Affine}
    (h : ¬ rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) = true)
    (hk : ∀ r ∈ rows, ∀ t ∈ r.coeffs, t.1 ∈ ([] : List Atom)) : Feasible rows := by
  refine ⟨fun _ => 0, 1, by omega, fun r hr => ?_⟩
  have hc : r.coeffs = [] := by
    cases hc : r.coeffs with
    | nil => rfl
    | cons t rest =>
      have := hk r hr t (by rw [hc]; exact List.mem_cons_self)
      simp at this
  have hb : ¬ (r.coeffs.isEmpty && decide (r.const > 0)) = true := fun hb =>
    h (List.any_eq_true.mpr ⟨r, hr, hb⟩)
  rw [hc] at hb
  simp at hb
  rw [Affine.evalScaled_eq, hc, Affine.terms_nil]
  omega

/-- One unfolding of `fmElim`: the claim holds of `vars` where it holds of
every shorter list of atoms. -/
theorem fmElim_unfold (ch : TheoryChoice) (vars : List Atom) (rows : List Affine)
    (hn : ∀ r ∈ rows, r.Normal) (hk : ∀ r ∈ rows, ∀ t ∈ r.coeffs, t.1 ∈ vars)
    (ih : ∀ (rest : List Atom) (rows' : List Affine), rest.length < vars.length →
      (∀ r ∈ rows', r.Normal) → (∀ r ∈ rows', ∀ t ∈ r.coeffs, t.1 ∈ rest) →
      (fmElim ch rest rows' = true ↔ ¬ Feasible rows')) :
    fmElim ch vars rows = true ↔ ¬ Feasible rows := by
  rw [fmElim]
  by_cases hb : rows.any (fun r => r.coeffs.isEmpty && decide (r.const > 0)) = true
  · rw [ite_eq_left hb]
    exact ⟨fun _ => bad_infeasible hb, fun _ => rfl⟩
  · rw [ite_eq_right hb]
    by_cases hv : vars.length = 0
    · rw [ite_eq_left hv]
      cases vars with
      | cons a l => simp at hv
      | nil =>
        constructor
        · intro h
          simp at h
        · intro h
          exact (h (good_feasible hb hk)).elim
    · rw [ite_eq_right hv]
      have hi : ch.elim vars % vars.length < vars.length := Nat.mod_lt _ (by omega)
      obtain ⟨x, ⟨rest, hr⟩, he, _, hall⟩ := takeAt_spec vars _ hi
      rw [he]
      show fmElim ch rest (elimRows x rows) = true ↔ ¬ Feasible rows
      have hinv := elimRows_inv x rows (fun a => a ∈ vars) hn hk
      have hn' : ∀ c ∈ elimRows x rows, c.Normal := fun c hc => (hinv c hc).1
      have hk' : ∀ c ∈ elimRows x rows, ∀ t ∈ c.coeffs, t.1 ∈ rest := by
        intro c hc t ht
        obtain ⟨h1, h2⟩ := (hinv c hc).2 t ht
        rcases hall t.1 h1 with h3 | h3
        · exact (h2 h3).elim
        · exact h3
      rw [ih rest (elimRows x rows) hr hn' hk', elimRows_exact x hn]

/-- Elimination of the atoms `vars`, which hold every atom of the normal rows,
finds them contradictory exactly when they have no rational point. -/
theorem fmElim_iff (ch : TheoryChoice) (n : Nat) : ∀ (vars : List Atom) (rows : List Affine),
    vars.length ≤ n → (∀ r ∈ rows, r.Normal) → (∀ r ∈ rows, ∀ t ∈ r.coeffs, t.1 ∈ vars) →
    (fmElim ch vars rows = true ↔ ¬ Feasible rows) := by
  induction n with
  | zero =>
    intro vars rows hlen hn hk
    exact fmElim_unfold ch vars rows hn hk (fun _ _ h => absurd h (by omega))
  | succ n ih =>
    intro vars rows hlen hn hk
    exact fmElim_unfold ch vars rows hn hk (fun rest rows' h => ih rest rows' (by omega))

end Kernel.Der.FM

namespace Kernel

open Der

/-- DER-1 step 3: Fourier-Motzkin elimination, in any order, finds normal rows
contradictory exactly when they have no rational point. -/
theorem derFMDecidesRational : DerFMDecidesRational := by
  intro ch rows hn
  show fmElim ch (dedup (atomsOfAll rows)) rows = true ↔ ¬ FM.Feasible rows
  exact FM.fmElim_iff ch (dedup (atomsOfAll rows)).length (dedup (atomsOfAll rows)) rows
    (Nat.le_refl _) hn (fun r hr t ht => (FM.mem_dedup _ _).mpr
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨t, ht, rfl⟩⟩))

end Kernel
