module

public import Whitefoot.DerivationProof.Affine
public import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1's integer solving

The proofs of `DerSolveEqsExact` and `DerSolveExact`: the theory step's
integer solving is exact, alone and with the reads it makes one value.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises; it takes none.

The route: one step of `reduceEq` writes an atom `x` of the equality over the
atoms left and, unless its coefficient is `1` or `-1`, a new parameter. The
values the new solution gives every atom at a parameter vector are those the
old one gives at a vector that makes the equality true, every root of the
equality is reached so, each parameter of the new solution is determined by
the values it gives the problem's atoms, and the sum of the absolute values
of the coefficients falls, so the step never gives up on an equality
(`reduceEq_ok`). Along a run of `solveWork`, every equality and every link
fired is zero at the end (`run_some`), and a set of valuations that makes the
equalities true and each link whose differences vanish on the whole set one
value stays inside what the run gives (`run_complete`): a larger problem's
solutions are such a set for a smaller one, a larger problem being any that
holds every literal of the smaller in any order (`solve_mono_sub`), which
gives the two monotonicity parts of `DerSolveExact`.
-/

@[expose] public section


namespace Kernel.Der.SolveProof

/-! ## Lists -/

theorem takeAt_mem {α : Type} : ∀ (l : List α) (i : Nat) (x : α) (r : List α)
    (hr : r.length < l.length), takeAt l i = some (x, ⟨r, hr⟩) → ∀ y, y ∈ l ↔ y = x ∨ y ∈ r
  | [], _, _, _, _, h => by simp [takeAt] at h
  | a :: rest, 0, x, r, _, h => by
    simp only [takeAt, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro y
    exact List.mem_cons
  | a :: rest, i + 1, x, r, _, h => by
    cases hq : takeAt rest i with
    | none => simp [takeAt, hq] at h
    | some q =>
      obtain ⟨x', ⟨r', hr'⟩⟩ := q
      simp only [takeAt, hq, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := takeAt_mem rest i x' r' hr' hq
      intro y
      simp only [List.mem_cons, ih y]
      exact or_left_comm

theorem takeAt_isSome {α : Type} : ∀ (l : List α) (i : Nat), i < l.length →
    ∃ x r hr, takeAt l i = some (x, ⟨r, hr⟩)
  | [], _, h => by simp at h
  | a :: rest, 0, _ => ⟨a, rest, by simp, rfl⟩
  | a :: rest, i + 1, h => by
    obtain ⟨x, r, hr, he⟩ := takeAt_isSome rest i (by simp only [List.length_cons] at h; omega)
    refine ⟨x, a :: r, by simp only [List.length_cons]; omega, ?_⟩
    simp only [takeAt, he]

theorem takeNthWhere_mem {α : Type} (p : α → Bool) : ∀ (k : Nat) (l : List α) (x : α)
    (r : List α) (hr : r.length < l.length), takeNthWhere p k l = some (x, ⟨r, hr⟩) →
    p x = true ∧ ∀ y, y ∈ l ↔ y = x ∨ y ∈ r
  | _, [], _, _, _, h => by simp [takeNthWhere] at h
  | k, a :: rest, x, r, _, h => by
    by_cases hc : (p a && k == 0) = true
    · rw [takeNthWhere, ite_eq_left hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1, fun y => List.mem_cons⟩
    · rw [takeNthWhere, ite_eq_right hc] at h
      cases hq : takeNthWhere p (if p a then k - 1 else k) rest with
      | none => rw [hq] at h; simp at h
      | some q =>
        obtain ⟨x', ⟨r', hr'⟩⟩ := q
        rw [hq] at h
        simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hp, ih⟩ := takeNthWhere_mem p _ rest x' r' hr' hq
        refine ⟨hp, fun y => ?_⟩
        simp only [List.mem_cons, ih y]
        exact or_left_comm

theorem takeNthWhere_isSome {α : Type} (p : α → Bool) : ∀ (k : Nat) (l : List α),
    k < (l.filter p).length → ∃ x r hr, takeNthWhere p k l = some (x, ⟨r, hr⟩)
  | _, [], h => by simp at h
  | k, a :: rest, h => by
    by_cases hc : (p a && k == 0) = true
    · exact ⟨a, rest, by simp, by rw [takeNthWhere, ite_eq_left hc]⟩
    · have hk : (if p a then k - 1 else k) < (rest.filter p).length := by
        by_cases hpa : p a = true
        · have hk0 : k ≠ 0 := by
            intro h0
            apply hc
            simp [hpa, h0]
          rw [List.filter_cons_of_pos hpa, List.length_cons] at h
          rw [ite_eq_left hpa]
          omega
        · rw [List.filter_cons_of_neg hpa] at h
          rw [ite_eq_right hpa]
          exact h
      obtain ⟨x, r, hr, he⟩ := takeNthWhere_isSome p _ rest hk
      refine ⟨x, a :: r, by simp only [List.length_cons]; omega, ?_⟩
      rw [takeNthWhere, ite_eq_right hc, he]
      try rfl

theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos l i h, Option.getD_some]
  exact List.getElem_mem h

theorem mem_of_mem_take' {α : Type} : ∀ (n : Nat) (l : List α) (a : α), a ∈ l.take n → a ∈ l
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | n + 1, b :: l, a, h => by
    rw [List.take_succ_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_take' n l a h)

theorem mem_of_mem_drop' {α : Type} : ∀ (n : Nat) (l : List α) (a : α), a ∈ l.drop n → a ∈ l
  | 0, _, _, h => by simpa using h
  | _ + 1, [], _, h => by simp at h
  | n + 1, b :: l, a, h => by
    rw [List.drop_succ_cons] at h
    exact List.mem_cons_of_mem _ (mem_of_mem_drop' n l a h)

/-- An element of a fold that appends a list for each element came from the
start or from one of those lists. -/
theorem mem_foldl_append {α β : Type} (F : α → List β) :
    ∀ (l : List α) (acc : List β) (x : β), x ∈ l.foldl (fun acc a => acc ++ F a) acc →
      x ∈ acc ∨ ∃ a ∈ l, x ∈ F a
  | [], _, _, h => Or.inl h
  | a :: rest, acc, x, h => by
    rcases mem_foldl_append F rest (acc ++ F a) x h with h | ⟨b, hb, hx⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_self, h⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hx⟩

theorem mem_dedup_foldl {α : Type} [DecidableEq α] :
    ∀ (l acc : List α) (x : α),
      x ∈ l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc → x ∈ acc ∨ x ∈ l
  | [], _, _, h => Or.inl h
  | a :: rest, acc, x, h => by
    have h' := mem_dedup_foldl rest (if acc.contains a then acc else acc ++ [a]) x h
    rcases h' with h | h
    · split at h
      · exact Or.inl h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl h
        · rw [List.mem_singleton] at h
          rw [h]
          exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_dedup {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ dedup l) :
    x ∈ l := by
  rcases mem_dedup_foldl l [] x h with h | h
  · simp at h
  · exact h

theorem nmin_cases (a b : Nat) : (Nat.min a b = a ∧ a ≤ b) ∨ (Nat.min a b = b ∧ b < a) := by
  show (min a b = a ∧ a ≤ b) ∨ (min a b = b ∧ b < a)
  omega

theorem foldl_max_ge : ∀ (l : List Atom) (m : Nat),
    m ≤ l.foldl (fun m a => Nat.max m (a + 1)) m ∧
      ∀ a ∈ l, a < l.foldl (fun m a => Nat.max m (a + 1)) m
  | [], m => ⟨Nat.le_refl m, fun a h => by simp at h⟩
  | b :: rest, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge rest (Nat.max m (b + 1))
    have hm : m ≤ Nat.max m (b + 1) ∧ b + 1 ≤ Nat.max m (b + 1) :=
      ⟨Nat.le_max_left m (b + 1), Nat.le_max_right m (b + 1)⟩
    refine ⟨Nat.le_trans hm.1 h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with h | h
    · rw [h]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hm.2) h1
    · exact h2 a h

/-- `freshAbove` is above every atom of its list. -/
theorem lt_freshAbove {as : List Atom} {a : Atom} (h : a ∈ as) : a < freshAbove as :=
  (foldl_max_ge as 0).2 a h

/-! ## Expressions -/

/-- `v` with the atom `x` given the value `z`. -/
def upd (v : Atom → Int) (x : Atom) (z : Int) : Atom → Int := fun a => if a = x then z else v a

theorem upd_same (v : Atom → Int) (x : Atom) (z : Int) : upd v x z x = z := by simp [upd]

theorem upd_ne (v : Atom → Int) (x : Atom) (z : Int) {a : Atom} (h : a ≠ x) : upd v x z a = v a := by
  simp [upd, h]

theorem eval_substAtom' (v : Atom → Int) (p : Affine) (x : Atom) (r : Affine) :
    (p.substAtom x r).eval v = p.eval (upd v x (r.eval v)) :=
  Affine.eval_substAtom v p x r

theorem eval_sub' (v : Atom → Int) (p q : Affine) : (p - q).eval v = p.eval v - q.eval v :=
  Affine.eval_sub v p q

theorem eval_zero (t : Atom → Int) : (0 : Affine).eval t = 0 := by
  rw [Affine.zero_def, Affine.eval_ofConst]

/-! ### Which atoms an expression names -/

theorem foldl_addTerm_keys (P : Atom → Prop) :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ u ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P u.1
  | [], _, hl, _ => hl
  | t :: rest, l, hl, hq => by
    simp only [List.foldl_cons]
    exact foldl_addTerm_keys P rest _
      (Affine.addTerm_keys P l t.1 t.2 (hq t List.mem_cons_self) hl)
      (fun u hu => hq u (List.mem_cons_of_mem _ hu))

theorem add_keys (P : Atom → Prop) (p q : Affine) (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ u ∈ (Affine.add p q).coeffs, P u.1 :=
  foldl_addTerm_keys P q.coeffs p.coeffs hp hq

theorem scale_keys (P : Atom → Prop) (k : Int) (p : Affine) (hp : ∀ u ∈ p.coeffs, P u.1) :
    ∀ u ∈ (Affine.scale k p).coeffs, P u.1 := by
  intro u hu
  unfold Affine.scale at hu
  split at hu
  · simp [Affine.ofConst] at hu
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact hp w hw

theorem sub_keys (P : Atom → Prop) (p q : Affine) (hp : ∀ u ∈ p.coeffs, P u.1)
    (hq : ∀ u ∈ q.coeffs, P u.1) : ∀ u ∈ (p - q).coeffs, P u.1 :=
  add_keys P p _ hp (scale_keys P (-1) q hq)

theorem term_keys (P : Atom → Prop) (a : Atom) (c : Int) (ha : P a) :
    ∀ u ∈ (Affine.term a c).coeffs, P u.1 :=
  Affine.addTerm_keys P [] a c ha (fun u hu => by simp at hu)

theorem var_keys (P : Atom → Prop) (a : Atom) (ha : P a) : ∀ u ∈ (Affine.var a).coeffs, P u.1 := by
  intro u hu
  simp only [Affine.var, List.mem_singleton] at hu
  rw [hu]
  exact ha

theorem bind_keys (P : Atom → Prop) (f : Atom → Affine) (p : Affine)
    (h : ∀ u ∈ p.coeffs, ∀ w ∈ (f u.1).coeffs, P w.1) : ∀ w ∈ (Affine.bind f p).coeffs, P w.1 := by
  unfold Affine.bind
  suffices H : ∀ (l : List (Atom × Int)) (acc : Affine), (∀ u ∈ l, ∀ w ∈ (f u.1).coeffs, P w.1) →
      (∀ w ∈ acc.coeffs, P w.1) →
      ∀ w ∈ (l.foldl (fun acc t => Affine.add acc (Affine.scale t.2 (f t.1))) acc).coeffs, P w.1 from
    H p.coeffs _ h (by simp [Affine.ofConst])
  intro l
  induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons t rest ih =>
    intro acc hl hacc
    simp only [List.foldl_cons]
    exact ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (add_keys P _ _ hacc (scale_keys P _ _ (hl t List.mem_cons_self)))

theorem mem_atoms_of {e : Affine} {u : Atom × Int} (hu : u ∈ e.coeffs) : u.1 ∈ e.atoms :=
  List.mem_map_of_mem (f := (·.1)) hu

/-! ### Values -/

theorem terms_congr (v w : Atom → Int) :
    ∀ (l : List (Atom × Int)), (∀ u ∈ l, v u.1 = w u.1) → Affine.terms v l = Affine.terms w l
  | [], _ => rfl
  | u :: rest, h => by
    simp only [Affine.terms_cons]
    rw [h u List.mem_cons_self, terms_congr v w rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- An expression's value depends only on the atoms it names. -/
theorem eval_congr {v w : Atom → Int} (p : Affine) (h : ∀ u ∈ p.coeffs, v u.1 = w u.1) :
    p.eval v = p.eval w := by
  rw [Affine.eval_eq, Affine.eval_eq, terms_congr v w p.coeffs h]

theorem terms_append (v : Atom → Int) : ∀ (l m : List (Atom × Int)),
    Affine.terms v (l ++ m) = Affine.terms v l + Affine.terms v m
  | [], m => by simp
  | u :: rest, m => by
    simp only [List.cons_append, Affine.terms_cons, terms_append v rest m]
    omega

/-- The terms with a zero coefficient left out. -/
def dropZero : List (Atom × Int) → List (Atom × Int)
  | [] => []
  | u :: rest => if u.2 = 0 then dropZero rest else u :: dropZero rest

theorem terms_dropZero (v : Atom → Int) : ∀ l : List (Atom × Int),
    Affine.terms v (dropZero l) = Affine.terms v l
  | [] => rfl
  | u :: rest => by
    by_cases h : u.2 = 0
    · rw [dropZero, ite_eq_left h, terms_dropZero v rest, Affine.terms_cons, h, Int.zero_mul,
        Int.zero_add]
    · rw [dropZero, ite_eq_right h, Affine.terms_cons, Affine.terms_cons, terms_dropZero v rest]

/-- The sum of the terms with atom `x` left out, and `x`'s term, in sorted
terms that hold `(x, c)`. -/
theorem terms_split (v : Atom → Int) (x : Atom) : ∀ (l : List (Atom × Int)),
    l.Pairwise (fun a b => a.1 < b.1) → ∀ c : Int, (x, c) ∈ l →
    Affine.terms v l = c * v x + Affine.terms v (l.filter (fun u => u.1 != x))
  | [], _, _, h => by simp at h
  | u :: rest, hp, c, hm => by
    rw [List.pairwise_cons] at hp
    rw [List.filter_cons, Affine.terms_cons]
    split
    · next hc =>
      have hb : u.1 ≠ x := by simpa using hc
      have hm' : (x, c) ∈ rest := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (congrArg Prod.fst h).symm hb
        · exact h
      rw [Affine.terms_cons, terms_split v x rest hp.2 c hm']
      omega
    · next hc =>
      have hb : u.1 = x := by simpa using hc
      have hcu : c = u.2 := by
        rcases List.mem_cons.mp hm with h | h
        · exact congrArg Prod.snd h
        · exact absurd (hp.1 _ h) (by rw [hb]; exact Nat.lt_irrefl x)
      have hrest : rest.filter (fun w => w.1 != x) = rest :=
        List.filter_eq_self.mpr (fun w hw => by
          have := hp.1 w hw
          rw [hb] at this
          simpa using (Nat.ne_of_lt this).symm)
      rw [hrest, hcu, hb]

/-- The terms keep their sum where the valuation is changed only off their
atoms. -/
theorem terms_upd (v : Atom → Int) (x : Atom) (z : Int) (l : List (Atom × Int))
    (h : ∀ u ∈ l, u.1 ≠ x) : Affine.terms (upd v x z) l = Affine.terms v l :=
  terms_congr _ _ l (fun u hu => upd_ne v x z (h u hu))

theorem ediv_emod_id (a c : Int) : c * Int.ediv a c + Int.emod a c = a := Int.mul_ediv_add_emod a c

/-- Each coefficient is `c` times its quotient by `c` plus its remainder. -/
theorem terms_divmod (v : Atom → Int) (c : Int) : ∀ l : List (Atom × Int),
    Affine.terms v l = c * Affine.terms v (l.map (fun u => (u.1, Int.ediv u.2 c))) +
      Affine.terms v (l.map (fun u => (u.1, Int.emod u.2 c)))
  | [] => by simp
  | u :: rest => by
    simp only [List.map_cons, Affine.terms_cons]
    rw [terms_divmod v c rest]
    have h := ediv_emod_id u.2 c
    generalize Int.ediv u.2 c = q at h ⊢
    generalize Int.emod u.2 c = m at h ⊢
    generalize u.2 = k at h ⊢
    subst h
    rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc]
    omega

theorem terms_dvd (v : Atom → Int) (g : Int) : ∀ l : List (Atom × Int), (∀ u ∈ l, g ∣ u.2) →
    g ∣ Affine.terms v l
  | [], _ => Int.dvd_zero g
  | u :: rest, h => by
    rw [Affine.terms_cons]
    exact Int.dvd_add (Int.dvd_trans (h u List.mem_cons_self) (Int.dvd_mul_right u.2 (v u.1)))
      (terms_dvd v g rest (fun w hw => h w (List.mem_cons_of_mem _ hw)))

/-! ### Coefficients -/

/-- In sorted terms, the first term of an atom is its only one. -/
theorem find_key : ∀ {l : List (Atom × Int)}, l.Pairwise (fun a b => a.1 < b.1) →
    ∀ {u : Atom × Int}, u ∈ l → l.find? (fun t => t.1 == u.1) = some u
  | [], _, _, h => by simp at h
  | w :: rest, hp, u, hu => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hu with h | h
    · subst h
      simp [List.find?]
    · have hne : (w.1 == u.1) = false := by simpa using Nat.ne_of_lt (hp.1 u h)
      simp [List.find?, hne, find_key hp.2 h]

/-- The coefficient `coeff` reads of a normal expression is its term's. -/
theorem coeff_of_mem {p : Affine} (hp : p.Normal) {u : Atom × Int} (hu : u ∈ p.coeffs) :
    p.coeff u.1 = u.2 := by
  unfold Affine.coeff
  rw [find_key hp.1 hu]

theorem filter_ne {l : List (Atom × Int)} {x : Atom} {u : Atom × Int}
    (hu : u ∈ l.filter (fun u => u.1 != x)) : u.1 ≠ x ∧ u ∈ l := by
  rw [List.mem_filter] at hu
  exact ⟨by simpa using hu.2, hu.1⟩

/-- In a normal expression holding `(x, c)`, the value is the constant, `x`'s
term and the other terms. -/
theorem eval_split {e : Affine} (hn : e.Normal) {x : Atom} {c : Int} (hx : (x, c) ∈ e.coeffs)
    (w : Atom → Int) :
    e.eval w = e.const + c * w x + Affine.terms w (e.coeffs.filter (fun u => u.1 != x)) := by
  rw [Affine.eval_eq, terms_split w x e.coeffs hn.1 c hx]
  omega

/-- A normal expression whose value does not depend on `x` does not name
`x`. -/
theorem not_atom_of_indep {p : Affine} (hn : p.Normal) {x : Atom}
    (h : ∀ w z, p.eval (upd w x z) = p.eval w) : ∀ u ∈ p.coeffs, u.1 ≠ x := by
  intro u hu hux
  have hx : (x, u.2) ∈ p.coeffs := by rw [← hux]; exact hu
  have hF : ∀ v ∈ p.coeffs.filter (fun u => u.1 != x), v.1 ≠ x := fun v hv => (filter_ne hv).1
  have e1 := eval_split hn hx (upd (fun _ => 0) x 1)
  have e0 := eval_split hn hx (upd (fun _ => 0) x 0)
  rw [terms_upd _ x 1 _ hF, upd_same] at e1
  rw [terms_upd _ x 0 _ hF, upd_same] at e0
  have h1 := h (fun _ => 0) 1
  have h0 := h (fun _ => 0) 0
  have hz := hn.2 u hu
  omega

/-! ### Sums of absolute values -/

/-- The sum of the absolute values of the coefficients of a list of terms. -/
def absSum : List (Atom × Int) → Nat
  | [] => 0
  | u :: rest => u.2.natAbs + absSum rest

theorem foldl_abs (l : List (Atom × Int)) (s : Nat) :
    l.foldl (fun s t => s + t.2.natAbs) s = s + absSum l := by
  induction l generalizing s with
  | nil => simp [absSum]
  | cons u rest ih =>
    simp only [List.foldl_cons, ih, absSum]
    omega

theorem sumAbs_eq (p : Affine) : p.sumAbs = absSum p.coeffs := by
  unfold Affine.sumAbs
  rw [foldl_abs]
  omega

theorem absSum_append : ∀ (l m : List (Atom × Int)), absSum (l ++ m) = absSum l + absSum m
  | [], m => by simp [absSum]
  | u :: rest, m => by
    simp only [List.cons_append, absSum, absSum_append rest m]
    omega

theorem absSum_dropZero : ∀ l : List (Atom × Int), absSum (dropZero l) = absSum l
  | [] => rfl
  | u :: rest => by
    by_cases h : u.2 = 0
    · rw [dropZero, ite_eq_left h, absSum_dropZero rest]
      simp [absSum, h]
    · rw [dropZero, ite_eq_right h]
      simp only [absSum, absSum_dropZero rest]

theorem mem_dropZero : ∀ {l : List (Atom × Int)} {u : Atom × Int}, u ∈ dropZero l →
    u ∈ l ∧ u.2 ≠ 0
  | [], _, h => by simp [dropZero] at h
  | w :: rest, u, h => by
    by_cases hw : w.2 = 0
    · rw [dropZero, ite_eq_left hw] at h
      exact ⟨List.mem_cons_of_mem _ (mem_dropZero h).1, (mem_dropZero h).2⟩
    · rw [dropZero, ite_eq_right hw] at h
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact ⟨List.mem_cons_self, hw⟩
      · exact ⟨List.mem_cons_of_mem _ (mem_dropZero h).1, (mem_dropZero h).2⟩

theorem dropZero_pairwise : ∀ {l : List (Atom × Int)}, l.Pairwise (fun a b => a.1 < b.1) →
    (dropZero l).Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | w :: rest, h => by
    rw [List.pairwise_cons] at h
    by_cases hw : w.2 = 0
    · rw [dropZero, ite_eq_left hw]
      exact dropZero_pairwise h.2
    · rw [dropZero, ite_eq_right hw]
      exact List.pairwise_cons.mpr ⟨fun u hu => h.1 u (mem_dropZero hu).1, dropZero_pairwise h.2⟩

theorem pairwise_filter' {R : Atom × Int → Atom × Int → Prop} (f : Atom × Int → Bool) :
    ∀ {l : List (Atom × Int)}, l.Pairwise R → (l.filter f).Pairwise R
  | [], _ => List.Pairwise.nil
  | w :: rest, h => by
    rw [List.pairwise_cons] at h
    rw [List.filter_cons]
    split
    · exact List.pairwise_cons.mpr
        ⟨fun u hu => h.1 u (List.mem_filter.mp hu).1, pairwise_filter' f h.2⟩
    · exact pairwise_filter' f h.2

theorem absSum_map_le (g : Atom × Int → Int) : ∀ l : List (Atom × Int),
    (∀ u ∈ l, (g u).natAbs ≤ u.2.natAbs) → absSum (l.map (fun u => (u.1, g u))) ≤ absSum l
  | [], _ => Nat.le_refl _
  | u :: rest, h => by
    have h1 := h u List.mem_cons_self
    have h2 := absSum_map_le g rest (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, absSum]
    omega

theorem absSum_map_lt (g : Atom × Int → Int) : ∀ l : List (Atom × Int), l ≠ [] →
    (∀ u ∈ l, (g u).natAbs < u.2.natAbs) → absSum (l.map (fun u => (u.1, g u))) < absSum l
  | [], h, _ => absurd rfl h
  | u :: rest, _, h => by
    have h1 := h u List.mem_cons_self
    have h2 := absSum_map_le g rest (fun w hw => Nat.le_of_lt (h w (List.mem_cons_of_mem _ hw)))
    simp only [List.map_cons, absSum]
    omega

/-- The sum of the absolute values with atom `x`'s term left out, in sorted
terms that hold `(x, c)`. -/
theorem absSum_split (x : Atom) : ∀ (l : List (Atom × Int)),
    l.Pairwise (fun a b => a.1 < b.1) → ∀ c : Int, (x, c) ∈ l →
    absSum l = c.natAbs + absSum (l.filter (fun u => u.1 != x))
  | [], _, _, h => by simp at h
  | u :: rest, hp, c, hm => by
    rw [List.pairwise_cons] at hp
    rw [List.filter_cons]
    split
    · next hc =>
      have hb : u.1 ≠ x := by simpa using hc
      have hm' : (x, c) ∈ rest := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (congrArg Prod.fst h).symm hb
        · exact h
      simp only [absSum]
      rw [absSum_split x rest hp.2 c hm']
      omega
    · next hc =>
      have hb : u.1 = x := by simpa using hc
      have hcu : c = u.2 := by
        rcases List.mem_cons.mp hm with h | h
        · exact congrArg Prod.snd h
        · exact absurd (hp.1 _ h) (by rw [hb]; exact Nat.lt_irrefl x)
      have hrest : rest.filter (fun w => w.1 != x) = rest :=
        List.filter_eq_self.mpr (fun w hw => by
          have := hp.1 w hw
          rw [hb] at this
          simpa using (Nat.ne_of_lt this).symm)
      simp only [hrest, hcu, absSum]

/-! ## Solutions -/

/-- The atoms a solution has solved. -/
def keysOf (s : Sol) : List Atom := s.sub.map (·.1)

theorem find_sub_cases (a : Atom) : ∀ l : List (Atom × Affine),
    (l.find? (fun t => t.1 == a) = none ∧ a ∉ l.map (·.1)) ∨
      ∃ r, (a, r) ∈ l ∧ l.find? (fun t => t.1 == a) = some (a, r)
  | [] => Or.inl ⟨rfl, by simp⟩
  | (b, d) :: rest => by
    by_cases h : b = a
    · subst h
      exact Or.inr ⟨d, List.mem_cons_self, by simp [List.find?]⟩
    · have hb : (b == a) = false := by simpa using h
      rcases find_sub_cases a rest with ⟨h1, h2⟩ | ⟨r, h1, h2⟩
      · refine Or.inl ⟨by simp [List.find?, hb, h1], ?_⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨fun e => h e.symm, h2⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ h1, by simp [List.find?, hb, h2]⟩

/-- An atom not solved is written as itself; a solved one as an expression
the solution holds for it. -/
theorem lookup_cases (s : Sol) (a : Atom) :
    (s.lookup a = Affine.var a ∧ a ∉ keysOf s) ∨ ∃ r, (a, r) ∈ s.sub ∧ s.lookup a = r := by
  unfold Sol.lookup keysOf
  rcases find_sub_cases a s.sub with ⟨h1, h2⟩ | ⟨r, h1, h2⟩
  · exact Or.inl ⟨by rw [h1], h2⟩
  · exact Or.inr ⟨r, h1, by rw [h2]⟩

theorem find_map_subst (x : Atom) (r : Affine) (a : Atom) : ∀ l : List (Atom × Affine),
    (l.map (fun t => (t.1, t.2.substAtom x r))).find? (fun t => t.1 == a) =
      (l.find? (fun t => t.1 == a)).map (fun t => (t.1, t.2.substAtom x r))
  | [] => rfl
  | (b, d) :: rest => by
    by_cases h : b = a
    · subst h
      simp [List.find?]
    · have hb : (b == a) = false := by simpa using h
      simp [List.find?, hb, find_map_subst x r a rest]

theorem keys_assign (s : Sol) (x : Atom) (r : Affine) :
    keysOf (s.assign x r) = x :: keysOf s := by
  show (x, r).1 :: (s.sub.map (fun t => (t.1, t.2.substAtom x r))).map (·.1) = x :: s.sub.map (·.1)
  rw [List.map_map]
  rfl

/-- Writing a solved atom `x` as `r` gives each atom the value the old
solution gives it where `x` has `r`'s value. -/
theorem eval_lookup_assign (s : Sol) (x : Atom) (r : Affine) (hx : x ∉ keysOf s)
    (t : Atom → Int) (a : Atom) :
    ((s.assign x r).lookup a).eval t = (s.lookup a).eval (upd t x (r.eval t)) := by
  by_cases hax : a = x
  · subst hax
    have h1 : (s.assign a r).lookup a = r := by
      simp [Sol.lookup, Sol.assign]
    have h2 : s.lookup a = Affine.var a := by
      rcases lookup_cases s a with ⟨h, _⟩ | ⟨R, hR, _⟩
      · exact h
      · exact absurd (List.mem_map_of_mem (f := (·.1)) hR) hx
    rw [h1, h2, Affine.eval_var, upd_same]
  · have hxa : (x == a) = false := by simpa using fun e : x = a => hax e.symm
    have hmap := find_map_subst x r a s.sub
    unfold Sol.lookup Sol.assign
    simp only [List.find?, hxa]
    rw [hmap]
    cases s.sub.find? (fun t => t.1 == a) with
    | none => simp [upd, hax]
    | some u => simp [eval_substAtom']

theorem lookup_assign_self (s : Sol) (x : Atom) (r : Affine) : (s.assign x r).lookup x = r := by
  simp [Sol.lookup, Sol.assign]

/-- An atom other than `x` is written, once `x` is solved, as itself where it
was not solved, and otherwise as what it was written as, with `x` replaced. -/
theorem lookup_assign_cases (s : Sol) (x : Atom) (r : Affine) {a : Atom} (hax : a ≠ x) :
    ((s.assign x r).lookup a = Affine.var a ∧ s.lookup a = Affine.var a) ∨
      (s.assign x r).lookup a = (s.lookup a).substAtom x r := by
  have hxa : (x == a) = false := by simpa using fun e : x = a => hax e.symm
  have hmap := find_map_subst x r a s.sub
  unfold Sol.lookup Sol.assign
  simp only [List.find?, hxa]
  rw [hmap]
  cases s.sub.find? (fun t => t.1 == a) with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some u => exact Or.inr rfl

/-- What every solution `reduceEq` and `solveWork` build keeps: each solved
atom and each atom of an expression it is written as lies below the next
parameter, and no solved atom occurs in such an expression. -/
def WF (s : Sol) : Prop :=
  ∀ t ∈ s.sub, t.1 < s.next ∧ ∀ u ∈ t.2.coeffs, u.1 < s.next ∧ u.1 ∉ keysOf s

theorem lookup_atoms (s : Sol) (hs : WF s) (a : Atom) :
    ∀ u ∈ (s.lookup a).coeffs, u.1 ∉ keysOf s ∧ (a < s.next → u.1 < s.next) := by
  rcases lookup_cases s a with ⟨h, hk⟩ | ⟨R, hR, h⟩
  · rw [h]
    intro u hu
    simp only [Affine.var, List.mem_singleton] at hu
    subst hu
    exact ⟨hk, fun h => h⟩
  · rw [h]
    intro u hu
    obtain ⟨_, hall⟩ := hs (a, R) hR
    exact ⟨(hall u hu).2, fun _ => (hall u hu).1⟩

theorem keys_lt (s : Sol) (hs : WF s) {k : Atom} (hk : k ∈ keysOf s) : k < s.next := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  exact (hs t ht).1

/-- An expression over atoms below the next parameter, written over the
parameters, names no solved atom and only atoms below the next parameter. -/
theorem apply_atoms (s : Sol) (hs : WF s) (e : Affine) (he : ∀ u ∈ e.coeffs, u.1 < s.next) :
    ∀ w ∈ (s.apply e).coeffs, w.1 ∉ keysOf s ∧ w.1 < s.next :=
  bind_keys (fun w => w ∉ keysOf s ∧ w < s.next) s.lookup e (fun u hu w hw =>
    ⟨(lookup_atoms s hs u.1 w hw).1, (lookup_atoms s hs u.1 w hw).2 (he u hu)⟩)

theorem substAtom_atoms (P : Atom → Prop) (p : Affine) (x : Atom) (r : Affine)
    (hp : ∀ u ∈ p.coeffs, u.1 ≠ x → P u.1) (hr : ∀ u ∈ r.coeffs, P u.1) :
    ∀ w ∈ (p.substAtom x r).coeffs, P w.1 := by
  unfold Affine.substAtom
  apply bind_keys
  intro u hu w hw
  split at hw
  · exact hr w hw
  · next h =>
    simp only [Affine.var, List.mem_singleton] at hw
    rw [hw]
    exact hp u hu (by simpa using h)

theorem wf_assign (s : Sol) (x : Atom) (r : Affine) (n : Atom) (hs : WF s)
    (hxn : x < n) (hn : s.next ≤ n)
    (hr : ∀ u ∈ r.coeffs, u.1 < n ∧ u.1 ∉ keysOf s ∧ u.1 ≠ x) :
    WF { s.assign x r with next := n } := by
  intro t ht
  have hk : keysOf { s.assign x r with next := n } = x :: keysOf s := keys_assign s x r
  rw [hk]
  change t ∈ (x, r) :: s.sub.map (fun t => (t.1, t.2.substAtom x r)) at ht
  rcases List.mem_cons.mp ht with h | h
  · subst h
    refine ⟨hxn, fun u hu => ⟨(hr u hu).1, ?_⟩⟩
    simp only [List.mem_cons, not_or]
    exact ⟨(hr u hu).2.2, (hr u hu).2.1⟩
  · obtain ⟨⟨k, R⟩, hkR, rfl⟩ := List.mem_map.mp h
    obtain ⟨hk1, hR⟩ := hs (k, R) hkR
    refine ⟨Nat.lt_of_lt_of_le hk1 hn, ?_⟩
    have hsub := substAtom_atoms (fun w => w < n ∧ w ∉ keysOf s ∧ w ≠ x) R x r
      (fun u hu hne => ⟨Nat.lt_of_lt_of_le (hR u hu).1 hn, (hR u hu).2, hne⟩) hr
    intro u hu
    refine ⟨(hsub u hu).1, ?_⟩
    simp only [List.mem_cons, not_or]
    exact ⟨(hsub u hu).2.2, (hsub u hu).2.1⟩

/-- The solution with `x` written as `r` and the next parameter `n`. -/
def assignN (s : Sol) (x : Atom) (r : Affine) (n : Atom) : Sol := { s.assign x r with next := n }

theorem lookup_assignN (s : Sol) (x : Atom) (r : Affine) (n : Atom) (a : Atom) :
    (assignN s x r n).lookup a = (s.assign x r).lookup a := rfl

theorem keys_assignN (s : Sol) (x : Atom) (r : Affine) (n : Atom) :
    keysOf (assignN s x r n) = x :: keysOf s := keys_assign s x r

/-- The value a solution gives each atom at a parameter vector. -/
def vals (s : Sol) (t : Atom → Int) : Atom → Int := fun a => (s.lookup a).eval t

theorem apply_eval (s : Sol) (e : Affine) (t : Atom → Int) :
    (s.apply e).eval t = e.eval (vals s t) := Sol.eval_apply s e t

theorem apply_var_eval (s : Sol) (a : Atom) (t : Atom → Int) :
    (s.apply (Affine.var a)).eval t = vals s t a :=
  (Sol.eval_apply s _ t).trans (Affine.eval_var _ a)

theorem eval_apply_var (s : Sol) (e : Affine) (t : Atom → Int) :
    e.eval (fun a => (s.apply (Affine.var a)).eval t) = (s.apply e).eval t :=
  (congrArg (fun f => e.eval f) (funext fun a => apply_var_eval s a t)).trans (apply_eval s e t).symm

theorem vals_assignN (s : Sol) (x : Atom) (r : Affine) (n : Atom) (hx : x ∉ keysOf s)
    (t : Atom → Int) : vals (assignN s x r n) t = vals s (upd t x (r.eval t)) := by
  funext a
  show ((assignN s x r n).lookup a).eval t = (s.lookup a).eval (upd t x (r.eval t))
  rw [lookup_assignN]
  exact eval_lookup_assign s x r hx t a

theorem vals_init (n : Atom) (t : Atom → Int) : vals ⟨[], n⟩ t = t :=
  funext fun a => Affine.eval_var t a

/-! ## Determined parameters -/

/-- The parameter `q` is determined by the values the solution gives the
atoms `A`. -/
def Det (A : List Atom) (s : Sol) (q : Atom) : Prop :=
  ∀ t t' : Atom → Int, (∀ a ∈ A, vals s t a = vals s t' a) → t q = t' q

/-- Every parameter the solution writes an atom of `A` over is determined. -/
def AllDet (A : List Atom) (s : Sol) : Prop :=
  ∀ a ∈ A, ∀ u ∈ (s.lookup a).coeffs, Det A s u.1

theorem det_transfer {A : List Atom} {s s' : Sol} {q : Atom} (σ : (Atom → Int) → Atom → Int)
    (hv : ∀ t, vals s' t = vals s (σ t)) (hq : ∀ t, σ t q = t q) (h : Det A s q) : Det A s' q := by
  intro t t' ht
  have h1 := h (σ t) (σ t') (fun a ha => by rw [← hv t, ← hv t']; exact ht a ha)
  rw [hq t, hq t'] at h1
  exact h1

theorem allDet_assign {A : List Atom} (s : Sol) (x : Atom) (r : Affine) (n : Atom)
    (hx : x ∉ keysOf s) (hall : AllDet A s) (hr : ∀ u ∈ r.coeffs, Det A (assignN s x r n) u.1) :
    AllDet A (assignN s x r n) := by
  have hv := vals_assignN s x r n hx
  have tr : ∀ q, q ≠ x → Det A s q → Det A (assignN s x r n) q := fun q hq h =>
    det_transfer (fun t => upd t x (r.eval t)) hv (fun t => upd_ne t x _ hq) h
  intro a ha u hu
  rw [lookup_assignN] at hu
  by_cases hax : a = x
  · subst hax
    rw [lookup_assign_self] at hu
    exact hr u hu
  · rcases lookup_assign_cases s x r hax with ⟨h1, h2⟩ | h1
    · rw [h1] at hu
      have hu' : u = (a, 1) := by simpa [Affine.var] using hu
      have hd : Det A s a := hall a ha (a, 1) (by rw [h2]; simp [Affine.var])
      rw [hu']
      exact tr a hax hd
    · rw [h1] at hu
      exact substAtom_atoms (Det A (assignN s x r n)) (s.lookup a) x r
        (fun w hw hne => tr w.1 hne (hall a ha w hw)) hr u hu

/-! ## One step of `reduceEq` -/

/-- The equality divided by the greatest common divisor of its coefficients. -/
def red (e : Affine) : Affine := e.divExact (e.gcdCoeffs : Int)

/-- The atoms whose coefficient is least in absolute value. -/
def cands (e1 : Affine) : List Atom :=
  (e1.coeffs.filter (fun t => t.2.natAbs == e1.minAbs)).map (·.1)

/-- The atom the choice solves for. -/
def pivotOf (ch : TheoryChoice) (e1 : Affine) : Atom :=
  (cands e1).getD (ch.pivot (cands e1) % (cands e1).length) 0

/-- The new parameter `T` less the quotients of the other atoms. -/
def rhsOf (e1 : Affine) (x : Atom) (c : Int) (T : Atom) : Affine :=
  (e1.coeffs.filter (fun u => u.1 != x)).foldl
    (fun acc u => acc - Affine.term u.1 (Int.ediv u.2 c)) (Affine.var T)

/-- What an atom of a pivot coefficient `±1` is written as. -/
def unitRhs (e1 : Affine) (x : Atom) (c : Int) : Affine :=
  Affine.scale (-c) (e1 - Affine.term x c)

/-- The pivot of `p` divided, its coefficient, what it is written as over a new
parameter, the equality left and the solution with it written so. -/
def pv (ch : TheoryChoice) (p : Affine) : Atom := pivotOf ch (red p)

def pcf (ch : TheoryChoice) (p : Affine) : Int := (red p).coeff (pv ch p)

def rhsN (ch : TheoryChoice) (sol : Sol) (p : Affine) : Affine :=
  rhsOf (red p) (pv ch p) (pcf ch p) sol.next

def eqN (ch : TheoryChoice) (sol : Sol) (p : Affine) : Affine :=
  (red p).substAtom (pv ch p) (rhsN ch sol p)

def solN (ch : TheoryChoice) (sol : Sol) (p : Affine) : Sol :=
  assignN sol (pv ch p) (rhsN ch sol p) (sol.next + 1)

theorem reduceEq_eq (ch : TheoryChoice) (sol : Sol) (e : Affine) :
    reduceEq ch sol e =
      if e.coeffs.isEmpty then (if e.const == 0 then some sol else none)
      else if Int.emod e.const (e.gcdCoeffs : Int) != 0 then none
      else if (red e).minAbs == 1 then
        some (sol.assign (pivotOf ch (red e))
          (unitRhs (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e)))))
      else
        match below Affine.sumAbs ((red e).substAtom (pivotOf ch (red e))
            (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next)) e with
        | some ⟨e', _⟩ => reduceEq ch { sol.assign (pivotOf ch (red e))
            (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next) with
            next := sol.next + 1 } e'
        | none => none := by
  rw [reduceEq]
  try rfl

theorem reduceEq_nil (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs = []) :
    reduceEq ch sol e = if e.const == 0 then some sol else none := by
  have h' : e.coeffs.isEmpty = true := by simp [h]
  rw [reduceEq_eq, ite_eq_left h']

theorem reduceEq_ndvd (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) ≠ 0) : reduceEq ch sol e = none := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simpa using hg
  rw [reduceEq_eq, ite_eq_right h1, ite_eq_left h2]

theorem reduceEq_unit (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (hm : (red e).minAbs = 1) :
    reduceEq ch sol e = some (sol.assign (pivotOf ch (red e))
      (unitRhs (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))))) := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : ¬ (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simp [hg]
  have h3 : ((red e).minAbs == 1) = true := by simp [hm]
  rw [reduceEq_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]

theorem reduceEq_more (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (hm : (red e).minAbs ≠ 1)
    (hlt : ((red e).substAtom (pivotOf ch (red e))
      (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next)).sumAbs <
        e.sumAbs) :
    reduceEq ch sol e = reduceEq ch { sol.assign (pivotOf ch (red e))
      (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next) with
      next := sol.next + 1 }
      ((red e).substAtom (pivotOf ch (red e))
        (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next)) := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : ¬ (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simp [hg]
  have h3 : ¬ ((red e).minAbs == 1) = true := by simp [hm]
  rw [reduceEq_eq, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, below, dite_eq_left hlt]

theorem reduceEq_unit' (ch : TheoryChoice) (sol : Sol) {p : Affine} (h : p.coeffs ≠ [])
    (hg : Int.emod p.const (p.gcdCoeffs : Int) = 0) (hm : (red p).minAbs = 1) :
    reduceEq ch sol p = some (sol.assign (pv ch p) (unitRhs (red p) (pv ch p) (pcf ch p))) :=
  reduceEq_unit ch sol h hg hm

theorem reduceEq_more' (ch : TheoryChoice) (sol : Sol) {p : Affine} (h : p.coeffs ≠ [])
    (hg : Int.emod p.const (p.gcdCoeffs : Int) = 0) (hm : (red p).minAbs ≠ 1)
    (hlt : (eqN ch sol p).sumAbs < p.sumAbs) :
    reduceEq ch sol p = reduceEq ch (solN ch sol p) (eqN ch sol p) :=
  reduceEq_more ch sol h hg hm hlt

/-! ### The divided equality -/

theorem gcd_pos {e : Affine} (hn : e.Normal) (h : e.coeffs ≠ []) : 0 < e.gcdCoeffs := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil e.coeffs h
  have hd : e.gcdCoeffs ∣ u.2.natAbs := (Affine.foldl_gcd_dvd e.coeffs 0).2 u hu
  have hne : u.2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hn.2 u hu)
  rcases Nat.eq_zero_or_pos e.gcdCoeffs with h0 | h0
  · rw [h0] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) hne
  · exact h0

theorem red_coeffs (e : Affine) :
    (red e).coeffs = e.coeffs.map (fun t => (t.1, Int.ediv t.2 (e.gcdCoeffs : Int))) := rfl

theorem red_normal {e : Affine} (hn : e.Normal) : (red e).Normal :=
  Affine.divExact_normal hn (fun _ ht => Affine.gcdCoeffs_dvd ht)

/-- The equality is its divided form times the divisor. -/
theorem eval_red {e : Affine} (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (v : Atom → Int) :
    e.eval v = (red e).eval v * (e.gcdCoeffs : Int) :=
  (Affine.eval_divExact v e _ (Int.dvd_of_emod_eq_zero hg)
    (fun _ ht => Affine.gcdCoeffs_dvd ht)).symm

theorem red_atoms (p : Affine) : ∀ w ∈ (red p).coeffs, ∃ w' ∈ p.coeffs, w'.1 = w.1 := by
  intro w hw
  rw [red_coeffs] at hw
  obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
  exact ⟨w', hw', rfl⟩

theorem red_ne_nil {p : Affine} (h : p.coeffs ≠ []) : (red p).coeffs ≠ [] := by
  rw [red_coeffs]
  intro h'
  apply h
  simpa using h'

/-- The divided equality has the roots of the equality. -/
theorem red_iff {p : Affine} (hn : p.Normal) (h0 : p.coeffs ≠ [])
    (hg : Int.emod p.const (p.gcdCoeffs : Int) = 0) (v : Atom → Int) :
    p.eval v = 0 ↔ (red p).eval v = 0 := by
  rw [eval_red hg v]
  have hpos := gcd_pos hn h0
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h
    · exact h
    · omega
  · intro h
    rw [h, Int.zero_mul]

/-- Each coefficient of the divided equality is at most the original's in
absolute value. -/
theorem natAbs_ediv_le (a : Int) {g : Int} (hg : 0 < g) (hd : g ∣ a) :
    (Int.ediv a g).natAbs ≤ a.natAbs := by
  obtain ⟨k, rfl⟩ := hd
  have hk : Int.ediv (g * k) g = k := Int.mul_ediv_cancel_left k (Int.ne_of_gt hg)
  rw [hk, Int.natAbs_mul]
  have : 1 ≤ g.natAbs := by omega
  exact Nat.le_mul_of_pos_left _ this

theorem natAbs_div_self {a : Int} (h : a ≠ 0) : (Int.ediv a (a.natAbs : Int)).natAbs = 1 := by
  have hd : (a.natAbs : Int) ∣ a := Int.natAbs_dvd.mpr (Int.dvd_refl a)
  have h1 : Int.ediv a (a.natAbs : Int) * (a.natAbs : Int) = a := Int.ediv_mul_cancel hd
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_mul] at h2
  have h3 : ((a.natAbs : Int)).natAbs = a.natAbs := rfl
  rw [h3] at h2
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr h
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [h2, Nat.one_mul])

/-- A remainder by `c` lies below `c`'s absolute value. -/
theorem emod_lt_natAbs (a : Int) {c : Int} (hc : c ≠ 0) : Int.emod a c < (c.natAbs : Int) := by
  rcases (show c < 0 ∨ 0 < c by omega) with h | h
  · have h1 : a % (-c) < -c := Int.emod_lt_of_pos a (by omega)
    rw [Int.emod_neg] at h1
    show a % c < (c.natAbs : Int)
    omega
  · have h1 : a % c < c := Int.emod_lt_of_pos a h
    show a % c < (c.natAbs : Int)
    omega

/-! ### The least coefficient and the pivot -/

theorem foldl_min_le : ∀ (l : List (Atom × Int)) (m : Nat),
    l.foldl (fun m u => Nat.min m u.2.natAbs) m ≤ m ∧
      ∀ u ∈ l, l.foldl (fun m u => Nat.min m u.2.natAbs) m ≤ u.2.natAbs
  | [], m => ⟨Nat.le_refl m, fun u h => by simp at h⟩
  | w :: rest, m => by
    obtain ⟨h1, h2⟩ := foldl_min_le rest (Nat.min m w.2.natAbs)
    simp only [List.foldl_cons]
    have hm := nmin_cases m w.2.natAbs
    refine ⟨by omega, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with h | h
    · rw [h]; omega
    · exact h2 u h

theorem foldl_min_mem : ∀ (l : List (Atom × Int)) (m : Nat),
    l.foldl (fun m u => Nat.min m u.2.natAbs) m = m ∨
      ∃ u ∈ l, l.foldl (fun m u => Nat.min m u.2.natAbs) m = u.2.natAbs
  | [], m => Or.inl rfl
  | w :: rest, m => by
    simp only [List.foldl_cons]
    rcases foldl_min_mem rest (Nat.min m w.2.natAbs) with h | ⟨u, hu, h⟩
    · rcases nmin_cases m w.2.natAbs with ⟨hm, _⟩ | ⟨hm, _⟩
      · left; rw [h, hm]
      · right; exact ⟨w, List.mem_cons_self, by rw [h, hm]⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- The least absolute value of a coefficient is one of them, and at most
each. -/
theorem minAbs_spec {p : Affine} (h : p.coeffs ≠ []) :
    (∃ u ∈ p.coeffs, u.2.natAbs = p.minAbs) ∧ ∀ u ∈ p.coeffs, p.minAbs ≤ u.2.natAbs := by
  unfold Affine.minAbs
  cases hc : p.coeffs with
  | nil => exact absurd hc h
  | cons w rest =>
    simp only
    refine ⟨?_, ?_⟩
    · rcases foldl_min_mem rest w.2.natAbs with h1 | ⟨u, hu, h1⟩
      · exact ⟨w, List.mem_cons_self, h1.symm⟩
      · exact ⟨u, List.mem_cons_of_mem _ hu, h1.symm⟩
    · intro u hu
      rcases List.mem_cons.mp hu with h1 | h1
      · rw [h1]; exact (foldl_min_le rest w.2.natAbs).1
      · exact (foldl_min_le rest w.2.natAbs).2 u h1

/-- The pivot is an atom of the equality whose coefficient is least in
absolute value. -/
theorem pivot_mem (ch : TheoryChoice) {e1 : Affine} (h : e1.coeffs ≠ []) :
    ∃ u ∈ e1.coeffs, u.1 = pivotOf ch e1 ∧ u.2.natAbs = e1.minAbs := by
  obtain ⟨⟨w, hw, hwm⟩, _⟩ := minAbs_spec h
  have hne : 0 < (cands e1).length := by
    have : w.1 ∈ cands e1 := by
      unfold cands
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hw, by simpa using hwm⟩)
    exact List.length_pos_of_mem this
  have hp : pivotOf ch e1 ∈ cands e1 :=
    getD_mem _ _ _ (Nat.mod_lt _ hne)
  unfold cands at hp
  obtain ⟨u, hu, hux⟩ := List.mem_map.mp hp
  obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
  exact ⟨u, hu1, hux, by simpa using hu2⟩

/-- The pivot and its coefficient are a term of the divided equality, the
coefficient least in absolute value. -/
theorem pivot_facts (ch : TheoryChoice) {p : Affine} (hn : p.Normal) (h0 : p.coeffs ≠ []) :
    (pv ch p, pcf ch p) ∈ (red p).coeffs ∧ (pcf ch p).natAbs = (red p).minAbs := by
  obtain ⟨u, hu, hux, hum⟩ := pivot_mem ch (red_ne_nil h0)
  have hc : pcf ch p = u.2 := by
    show (red p).coeff (pivotOf ch (red p)) = u.2
    rw [← hux]
    exact coeff_of_mem (red_normal hn) hu
  have hx : pv ch p = u.1 := hux.symm
  rw [hc, hx]
  exact ⟨hu, hum⟩

/-- An equality with one atom, divided by its coefficient's absolute value,
has coefficient `±1`. -/
theorem minAbs_single {e : Affine} (hn : e.Normal) (w : Atom × Int) (h : e.coeffs = [w]) :
    (red e).minAbs = 1 := by
  have hg : e.gcdCoeffs = w.2.natAbs := by
    unfold Affine.gcdCoeffs
    rw [h]
    simp
  have hr : (red e).coeffs = [(w.1, Int.ediv w.2 (w.2.natAbs : Int))] := by
    rw [red_coeffs]
    simp only [hg, h, List.map_cons, List.map_nil]
  unfold Affine.minAbs
  rw [hr]
  exact natAbs_div_self (hn.2 w (by rw [h]; exact List.mem_singleton_self _))

/-- Sorted terms with no atom but `x` are the one term of `x`. -/
theorem single_of_filter {l : List (Atom × Int)} (hp : l.Pairwise (fun a b => a.1 < b.1))
    {x : Atom} {c : Int} (hx : (x, c) ∈ l) (hF : l.filter (fun u => u.1 != x) = []) :
    l = [(x, c)] := by
  have hall : ∀ u ∈ l, u.1 = x := fun u hu => by
    have h : u ∉ l.filter (fun u => u.1 != x) := by rw [hF]; simp
    rw [List.mem_filter] at h
    simpa [hu] using h
  cases l with
  | nil => simp at hx
  | cons u rest =>
    cases rest with
    | nil =>
      rw [List.mem_singleton] at hx
      rw [hx]
    | cons w rest2 =>
      rw [List.pairwise_cons] at hp
      have h1 := hp.1 w List.mem_cons_self
      have h2 := hall u List.mem_cons_self
      have h3 := hall w (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [h2, h3] at h1
      exact absurd h1 (Nat.lt_irrefl x)

/-! ### The step that solves an atom of coefficient `±1` -/

theorem eval_unitRhs {e1 : Affine} (hn : e1.Normal) {x : Atom} {c : Int} (hx : (x, c) ∈ e1.coeffs)
    (w : Atom → Int) :
    (unitRhs e1 x c).eval w =
      -c * (e1.const + Affine.terms w (e1.coeffs.filter (fun u => u.1 != x))) := by
  unfold unitRhs
  rw [Affine.eval_scale, eval_sub', Affine.eval_term, eval_split hn hx w]
  congr 1
  omega

theorem unit_zero {e1 : Affine} (hn : e1.Normal) {x : Atom} {c : Int} (hx : (x, c) ∈ e1.coeffs)
    (hc : c = 1 ∨ c = -1) (t : Atom → Int) :
    e1.eval (upd t x ((unitRhs e1 x c).eval t)) = 0 := by
  have hF : ∀ v ∈ e1.coeffs.filter (fun u => u.1 != x), v.1 ≠ x := fun v hv => (filter_ne hv).1
  rw [eval_split hn hx, terms_upd _ _ _ _ hF, upd_same, eval_unitRhs hn hx]
  rcases hc with rfl | rfl <;> omega

theorem unit_fix {e1 : Affine} (hn : e1.Normal) {x : Atom} {c : Int} (hx : (x, c) ∈ e1.coeffs)
    (hc : c = 1 ∨ c = -1) (t : Atom → Int) (h0 : e1.eval t = 0) :
    (unitRhs e1 x c).eval t = t x := by
  rw [eval_split hn hx] at h0
  rw [eval_unitRhs hn hx]
  rcases hc with rfl | rfl <;> omega

/-- What an atom of coefficient `±1` is written as names only the other
atoms of the equality. -/
theorem unitRhs_atoms {e1 : Affine} (hn : e1.Normal) {x : Atom} {c : Int}
    (hx : (x, c) ∈ e1.coeffs) :
    ∀ u ∈ (unitRhs e1 x c).coeffs, u.1 ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = u.1 := by
  have hF : ∀ v ∈ e1.coeffs.filter (fun u => u.1 != x), v.1 ≠ x := fun v hv => (filter_ne hv).1
  have hind : ∀ w z, (unitRhs e1 x c).eval (upd w x z) = (unitRhs e1 x c).eval w := fun w z => by
    rw [eval_unitRhs hn hx, eval_unitRhs hn hx, terms_upd _ _ _ _ hF]
  have hnr : (unitRhs e1 x c).Normal := Affine.scale_normal _ (Affine.sub_normal _ hn)
  intro u hu
  have hne : u.1 ≠ x := not_atom_of_indep hnr hind u hu
  have hk := scale_keys (fun a => a = x ∨ ∃ w ∈ e1.coeffs, w.1 = a) (-c) (e1 - Affine.term x c)
    (sub_keys (fun a => a = x ∨ ∃ w ∈ e1.coeffs, w.1 = a) e1 (Affine.term x c)
      (fun w hw => Or.inr ⟨w, hw, rfl⟩)
      (term_keys (fun a => a = x ∨ ∃ w ∈ e1.coeffs, w.1 = a) x c (Or.inl rfl))) u hu
  rcases hk with h | h
  · exact absurd h hne
  · exact ⟨hne, h⟩

/-! ### The step that introduces a parameter -/

theorem eval_rhs_fold (w : Atom → Int) (c : Int) : ∀ (l : List (Atom × Int)) (acc : Affine),
    (l.foldl (fun acc u => acc - Affine.term u.1 (Int.ediv u.2 c)) acc).eval w =
      acc.eval w - Affine.terms w (l.map (fun u => (u.1, Int.ediv u.2 c)))
  | [], acc => by simp
  | u :: rest, acc => by
    simp only [List.foldl_cons, List.map_cons, Affine.terms_cons]
    rw [eval_rhs_fold w c rest, eval_sub', Affine.eval_term]
    omega

theorem eval_rhsOf (e1 : Affine) (x : Atom) (c : Int) (T : Atom) (w : Atom → Int) :
    (rhsOf e1 x c T).eval w = w T -
      Affine.terms w ((e1.coeffs.filter (fun u => u.1 != x)).map (fun u => (u.1, Int.ediv u.2 c))) := by
  unfold rhsOf
  rw [eval_rhs_fold, Affine.eval_var]

theorem rhs_fold_keys (P : Atom → Prop) (c : Int) : ∀ (l : List (Atom × Int)) (acc : Affine),
    (∀ u ∈ acc.coeffs, P u.1) → (∀ u ∈ l, P u.1) →
    ∀ u ∈ (l.foldl (fun acc u => acc - Affine.term u.1 (Int.ediv u.2 c)) acc).coeffs, P u.1
  | [], _, hacc, _ => hacc
  | u :: rest, acc, hacc, hl => by
    simp only [List.foldl_cons]
    exact rhs_fold_keys P c rest _
      (sub_keys P acc _ hacc (term_keys P u.1 (Int.ediv u.2 c) (hl u List.mem_cons_self)))
      (fun w hw => hl w (List.mem_cons_of_mem _ hw))

/-- What the pivot is written as names the new parameter and the other atoms
of the equality. -/
theorem rhsOf_atoms (e1 : Affine) (x : Atom) (c : Int) (T : Atom) :
    ∀ u ∈ (rhsOf e1 x c T).coeffs, u.1 = T ∨ (u.1 ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = u.1) :=
  rhs_fold_keys (fun a => a = T ∨ (a ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = a)) c _ _
    (var_keys (fun a => a = T ∨ (a ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = a)) T (Or.inl rfl))
    (fun u hu => Or.inr ⟨(filter_ne hu).1, u, (filter_ne hu).2, rfl⟩)

theorem quots_mem {e1 : Affine} {x : Atom} {c : Int} :
    ∀ v ∈ (e1.coeffs.filter (fun u => u.1 != x)).map (fun u => (u.1, Int.ediv u.2 c)),
      v.1 ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = v.1 := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact ⟨(filter_ne hw).1, w, (filter_ne hw).2, rfl⟩

/-- The equality left once the pivot is written over the new parameter:
`c·T + Σ (c_j emod c)·x_j + const`. -/
theorem eval_next {e1 : Affine} (hn : e1.Normal) {x : Atom} {c : Int} (hx : (x, c) ∈ e1.coeffs)
    (T : Atom) (w : Atom → Int) :
    (e1.substAtom x (rhsOf e1 x c T)).eval w = e1.const + c * w T +
      Affine.terms w ((e1.coeffs.filter (fun u => u.1 != x)).map (fun u => (u.1, Int.emod u.2 c))) := by
  have hF : ∀ v ∈ e1.coeffs.filter (fun u => u.1 != x), v.1 ≠ x := fun v hv => (filter_ne hv).1
  rw [eval_substAtom', eval_split hn hx, terms_upd _ _ _ _ hF, upd_same, eval_rhsOf,
    terms_divmod w c (e1.coeffs.filter (fun u => u.1 != x)), Int.mul_sub]
  omega

/-- That equality written in normal form: the remainders, those that are not
zero, then the new parameter, above every atom of the equality. -/
def Enext (e1 : Affine) (x : Atom) (c : Int) (T : Atom) : Affine :=
  ⟨e1.const, dropZero ((e1.coeffs.filter (fun u => u.1 != x)).map
    (fun u => (u.1, Int.emod u.2 c))) ++ [(T, c)]⟩

theorem Enext_coeffs (e1 : Affine) (x : Atom) (c : Int) (T : Atom) :
    (Enext e1 x c T).coeffs = dropZero ((e1.coeffs.filter (fun u => u.1 != x)).map
      (fun u => (u.1, Int.emod u.2 c))) ++ [(T, c)] := rfl

theorem Enext_normal {e1 : Affine} (hn : e1.Normal) (x : Atom) {c : Int} (hc : c ≠ 0) (T : Atom)
    (hT : ∀ u ∈ e1.coeffs, u.1 < T) : (Enext e1 x c T).Normal := by
  refine ⟨?_, ?_⟩
  · rw [Enext_coeffs, List.pairwise_append]
    refine ⟨dropZero_pairwise (List.pairwise_map.mpr (pairwise_filter' _ hn.1)),
      List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (mem_dropZero ha).1
    exact hT w (filter_ne hw).2
  · rw [Enext_coeffs]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact (mem_dropZero h).2
    · rw [List.mem_singleton] at h
      rw [h]
      exact hc

theorem eval_Enext (e1 : Affine) (x : Atom) (c : Int) (T : Atom) (w : Atom → Int) :
    (Enext e1 x c T).eval w = e1.const + c * w T +
      Affine.terms w ((e1.coeffs.filter (fun u => u.1 != x)).map (fun u => (u.1, Int.emod u.2 c))) := by
  rw [Affine.eval_eq, Enext_coeffs, terms_append, terms_dropZero]
  simp only [Affine.terms_cons, Affine.terms_nil]
  show e1.const + _ = _
  omega

/-- The equality left has a smaller sum of absolute values of coefficients:
each remainder lies below the pivot's coefficient, which is least, and there
is at least one other atom, since a lone atom divided by its own coefficient
has coefficient `±1`. -/
theorem next_lt (p : Affine) (hn : p.Normal) (h0 : p.coeffs ≠ []) (hm : (red p).minAbs ≠ 1)
    (x : Atom) (c : Int) (hx : (x, c) ∈ (red p).coeffs) (hmin : c.natAbs = (red p).minAbs)
    (T : Atom) (hT : ∀ u ∈ p.coeffs, u.1 < T) :
    ((red p).substAtom x (rhsOf (red p) x c T)).sumAbs < p.sumAbs := by
  have hn1 : (red p).Normal := red_normal hn
  have hc0 : c ≠ 0 := hn1.2 _ hx
  have hT1 : ∀ u ∈ (red p).coeffs, u.1 < T := fun u hu => by
    obtain ⟨w, hw, h⟩ := red_atoms p u hu
    rw [← h]
    exact hT w hw
  have hE : (red p).substAtom x (rhsOf (red p) x c T) = Enext (red p) x c T :=
    Affine.eval_ext (Affine.substAtom_normal _ _ _) (Enext_normal hn1 x hc0 T hT1)
      (fun w => by rw [eval_next hn1 hx, eval_Enext])
  have hFne : (red p).coeffs.filter (fun u => u.1 != x) ≠ [] := by
    intro hF
    apply hm
    have hs := single_of_filter hn1.1 hx hF
    rw [red_coeffs] at hs
    cases hp : p.coeffs with
    | nil => exact absurd hp h0
    | cons w rest =>
      cases rest with
      | nil => exact minAbs_single hn w hp
      | cons w2 rest2 => rw [hp] at hs; simp at hs
  have hg0 : (0 : Int) < (p.gcdCoeffs : Int) := by have := gcd_pos hn h0; omega
  have hle : absSum (red p).coeffs ≤ absSum p.coeffs := by
    rw [red_coeffs]
    exact absSum_map_le _ p.coeffs
      (fun u hu => natAbs_ediv_le u.2 hg0 (Affine.gcdCoeffs_dvd hu))
  have hsplit := absSum_split x (red p).coeffs hn1.1 c hx
  have hlt : absSum (((red p).coeffs.filter (fun u => u.1 != x)).map
      (fun u => (u.1, Int.emod u.2 c))) < absSum ((red p).coeffs.filter (fun u => u.1 != x)) :=
    absSum_map_lt (fun u => Int.emod u.2 c) _ hFne (fun u hu => by
      have hu1 := (filter_ne hu).2
      have hle' := (minAbs_spec (red_ne_nil h0)).2 u hu1
      have h1 : 0 ≤ Int.emod u.2 c := Int.emod_nonneg u.2 hc0
      have h2 : Int.emod u.2 c < (c.natAbs : Int) := emod_lt_natAbs u.2 hc0
      show (Int.emod u.2 c).natAbs < u.2.natAbs
      omega)
  have h1 : absSum [(T, c)] = c.natAbs := by simp [absSum]
  rw [hE, sumAbs_eq, sumAbs_eq, Enext_coeffs, absSum_append, absSum_dropZero, h1]
  omega

theorem next_lt' (ch : TheoryChoice) (sol : Sol) (p : Affine) (hn : p.Normal)
    (hT : ∀ u ∈ p.coeffs, u.1 < sol.next) (h0 : p.coeffs ≠ []) (hm : (red p).minAbs ≠ 1) :
    (eqN ch sol p).sumAbs < p.sumAbs := by
  obtain ⟨hx, hmin⟩ := pivot_facts ch hn h0
  exact next_lt p hn h0 hm (pv ch p) (pcf ch p) hx hmin sol.next hT

/-- A root of the equality is reached from a vector of the parameters with
the new parameter at `x + Σ q_j·x_j`. -/
theorem lift_root (e1 r : Affine) (x T : Atom) (Q : List (Atom × Int))
    (hT : ∀ w ∈ e1.coeffs, w.1 < T) (hQ : ∀ v ∈ Q, v.1 < T)
    (hr : ∀ w, r.eval w = w T - Affine.terms w Q) (t : Atom → Int) :
    ∃ u : Atom → Int, r.eval u = t x ∧ (∀ a, a < T → u a = t a) ∧
      (e1.substAtom x r).eval u = e1.eval t := by
  have hQ' : ∀ v ∈ Q, v.1 ≠ T := fun v hv => Nat.ne_of_lt (hQ v hv)
  have hru : r.eval (upd t T (t x + Affine.terms t Q)) = t x := by
    rw [hr, upd_same, terms_upd _ _ _ _ hQ']
    omega
  refine ⟨upd t T (t x + Affine.terms t Q), hru, fun a ha => upd_ne _ _ _ (Nat.ne_of_lt ha), ?_⟩
  rw [eval_substAtom', hru]
  apply eval_congr
  intro w hw
  by_cases hwx : w.1 = x
  · rw [hwx, upd_same]
  · rw [upd_ne _ _ _ hwx, upd_ne _ _ _ (Nat.ne_of_lt (hT w hw))]

/-! ### What one solving gives -/

/-- The solution `sol'` refines `sol` by the equality `p`: the values it gives
are those `sol` gives at vectors that make `p` zero, and every root of `p` is
reached so below `sol`'s next parameter. -/
abbrev Refines (sol sol' : Sol) (p : Affine) : Prop :=
  ∃ σ : (Atom → Int) → Atom → Int, (∀ t, vals sol' t = vals sol (σ t)) ∧
    (∀ t, p.eval (σ t) = 0) ∧ ∀ t, p.eval t = 0 → ∃ t', ∀ a, a < sol.next → σ t' a = t a

/-- What `reduceEq` gives: none only for an equality without integer roots,
and otherwise a well-formed refinement whose parameters stay determined. -/
def RedOK (A : List Atom) (sol : Sol) (p : Affine) : Option Sol → Prop
  | none => ∀ t, p.eval t ≠ 0
  | some sol' => WF sol' ∧ sol.next ≤ sol'.next ∧ Refines sol sol' p ∧
      (AllDet A sol → (∀ u ∈ p.coeffs, Det A sol u.1) → AllDet A sol')

theorem redOK_none {A : List Atom} {sol : Sol} {p : Affine} (h : ∀ t, p.eval t ≠ 0) :
    RedOK A sol p none := h

theorem redOK_some {A : List Atom} {sol : Sol} {p : Affine} {sol' : Sol}
    (h : WF sol' ∧ sol.next ≤ sol'.next ∧ Refines sol sol' p ∧
      (AllDet A sol → (∀ u ∈ p.coeffs, Det A sol u.1) → AllDet A sol')) :
    RedOK A sol p (some sol') := h

theorem redOK_none_inv {A : List Atom} {sol : Sol} {p : Affine} (h : RedOK A sol p none) :
    ∀ t, p.eval t ≠ 0 := h

theorem redOK_some_inv {A : List Atom} {sol : Sol} {p : Affine} {sol' : Sol}
    (h : RedOK A sol p (some sol')) :
    WF sol' ∧ sol.next ≤ sol'.next ∧ Refines sol sol' p ∧
      (AllDet A sol → (∀ u ∈ p.coeffs, Det A sol u.1) → AllDet A sol') := h

/-- What `reduceEq` is handed: a normal equality over unsolved atoms below the
next parameter, and a well-formed solution. -/
abbrev Pre (sol : Sol) (p : Affine) : Prop :=
  WF sol ∧ p.Normal ∧ ∀ u ∈ p.coeffs, u.1 ∉ keysOf sol ∧ u.1 < sol.next

theorem redOK_nil (A : List Atom) (ch : TheoryChoice) (sol : Sol) (p : Affine) (hpre : Pre sol p)
    (h0 : p.coeffs = []) : RedOK A sol p (reduceEq ch sol p) := by
  rw [reduceEq_nil ch sol h0]
  have hev : ∀ t, p.eval t = p.const := fun t => by
    rw [Affine.eval_eq, h0, Affine.terms_nil, Int.add_zero]
  by_cases hc : p.const = 0
  · rw [ite_eq_left (by simp [hc] : (p.const == 0) = true)]
    apply redOK_some
    exact ⟨hpre.1, Nat.le_refl _, ⟨fun t => t, fun _ => rfl, fun t => by rw [hev, hc],
      fun t _ => ⟨t, fun _ _ => rfl⟩⟩, fun h _ => h⟩
  · rw [ite_eq_right (by simp [hc] : ¬ (p.const == 0) = true)]
    exact redOK_none (fun t => by rw [hev]; exact hc)

theorem redOK_ndvd (A : List Atom) (ch : TheoryChoice) (sol : Sol) (p : Affine)
    (h0 : p.coeffs ≠ []) (hg : ¬ Int.emod p.const (p.gcdCoeffs : Int) = 0) :
    RedOK A sol p (reduceEq ch sol p) := by
  rw [reduceEq_ndvd ch sol h0 hg]
  apply redOK_none
  intro t ht
  apply hg
  have hd : (p.gcdCoeffs : Int) ∣ Affine.terms t p.coeffs :=
    terms_dvd t _ p.coeffs (fun u hu => Affine.gcdCoeffs_dvd hu)
  rw [Affine.eval_eq] at ht
  have hc : p.const = -Affine.terms t p.coeffs := by omega
  rw [hc]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr hd)

theorem unit_core (A : List Atom) (sol : Sol) (p e1 : Affine) (x : Atom) (c : Int)
    (hpre : Pre sol p) (hpe : ∀ v, p.eval v = 0 ↔ e1.eval v = 0) (hn1 : e1.Normal)
    (hat1 : ∀ w ∈ e1.coeffs, ∃ w' ∈ p.coeffs, w'.1 = w.1) (hx : (x, c) ∈ e1.coeffs)
    (hc : c = 1 ∨ c = -1) :
    RedOK A sol p (some (sol.assign x (unitRhs e1 x c))) := by
  obtain ⟨hwf, _, hat⟩ := hpre
  have he1 : ∀ w ∈ e1.coeffs, w.1 ∉ keysOf sol ∧ w.1 < sol.next := fun w hw => by
    obtain ⟨w2, hw2, h⟩ := hat1 w hw
    rw [← h]
    exact hat w2 hw2
  have hxk : x ∉ keysOf sol := (he1 _ hx).1
  have hxn : x < sol.next := (he1 _ hx).2
  have hra := unitRhs_atoms hn1 hx
  have hv : ∀ t, vals (assignN sol x (unitRhs e1 x c) sol.next) t =
      vals sol (upd t x ((unitRhs e1 x c).eval t)) :=
    vals_assignN sol x (unitRhs e1 x c) sol.next hxk
  show RedOK A sol p (some (assignN sol x (unitRhs e1 x c) sol.next))
  apply redOK_some
  refine ⟨?_, Nat.le_refl _, ⟨fun t => upd t x ((unitRhs e1 x c).eval t), hv, ?_, ?_⟩, ?_⟩
  · refine wf_assign sol x (unitRhs e1 x c) sol.next hwf hxn (Nat.le_refl _) (fun u hu => ?_)
    obtain ⟨hne, w, hw, h⟩ := hra u hu
    rw [← h]
    exact ⟨(he1 w hw).2, (he1 w hw).1, by rw [h]; exact hne⟩
  · intro t
    exact (hpe _).mpr (unit_zero hn1 hx hc t)
  · intro t ht
    refine ⟨t, fun a _ => ?_⟩
    show upd t x ((unitRhs e1 x c).eval t) a = t a
    rw [unit_fix hn1 hx hc t ((hpe t).mp ht)]
    by_cases hax : a = x
    · rw [hax, upd_same]
    · exact upd_ne t x _ hax
  · intro hall hdet
    refine allDet_assign sol x (unitRhs e1 x c) sol.next hxk hall (fun u hu => ?_)
    obtain ⟨hne, w, hw, h⟩ := hra u hu
    obtain ⟨w2, hw2, h2⟩ := hat1 w hw
    have hd := hdet w2 hw2
    rw [h2, h] at hd
    exact det_transfer (fun t => upd t x ((unitRhs e1 x c).eval t)) hv
      (fun t => upd_ne t x _ hne) hd

theorem redOK_unit (A : List Atom) (ch : TheoryChoice) (sol : Sol) (p : Affine) (hpre : Pre sol p)
    (h0 : p.coeffs ≠ []) (hg : Int.emod p.const (p.gcdCoeffs : Int) = 0)
    (hm : (red p).minAbs = 1) : RedOK A sol p (reduceEq ch sol p) := by
  rw [reduceEq_unit' ch sol h0 hg hm]
  obtain ⟨hx, hmin⟩ := pivot_facts ch hpre.2.1 h0
  exact unit_core A sol p (red p) (pv ch p) (pcf ch p) hpre (red_iff hpre.2.1 h0 hg)
    (red_normal hpre.2.1) (red_atoms p) hx (by rw [hm] at hmin; omega)

theorem more_core (A : List Atom) (sol : Sol) (p e1 : Affine) (x : Atom) (c : Int) (r : Affine)
    (Q : List (Atom × Int)) (hpre : Pre sol p) (hpe : ∀ v, p.eval v = 0 ↔ e1.eval v = 0)
    (_hn1 : e1.Normal) (hat1 : ∀ w ∈ e1.coeffs, ∃ w' ∈ p.coeffs, w'.1 = w.1)
    (hx : (x, c) ∈ e1.coeffs) (hQ : ∀ v ∈ Q, v.1 ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = v.1)
    (hr : ∀ w, r.eval w = w sol.next - Affine.terms w Q)
    (hra : ∀ u ∈ r.coeffs, u.1 = sol.next ∨ (u.1 ≠ x ∧ ∃ w ∈ e1.coeffs, w.1 = u.1))
    (res : Option Sol)
    (ih : Pre (assignN sol x r (sol.next + 1)) (e1.substAtom x r) →
      RedOK A (assignN sol x r (sol.next + 1)) (e1.substAtom x r) res) :
    RedOK A sol p res := by
  obtain ⟨hwf, _, hat⟩ := hpre
  have he1 : ∀ w ∈ e1.coeffs, w.1 ∉ keysOf sol ∧ w.1 < sol.next := fun w hw => by
    obtain ⟨w2, hw2, h⟩ := hat1 w hw
    rw [← h]
    exact hat w2 hw2
  have he1lt : ∀ w ∈ e1.coeffs, w.1 < sol.next := fun w hw => (he1 w hw).2
  have hxk : x ∉ keysOf sol := (he1 _ hx).1
  have hxn : x < sol.next := (he1 _ hx).2
  have hTk : sol.next ∉ keysOf sol := fun h => Nat.lt_irrefl _ (keys_lt sol hwf h)
  have hTx : sol.next ≠ x := Nat.ne_of_gt hxn
  have hv : ∀ t, vals (assignN sol x r (sol.next + 1)) t = vals sol (upd t x (r.eval t)) :=
    vals_assignN sol x r (sol.next + 1) hxk
  have hrlt : ∀ u ∈ r.coeffs, u.1 < sol.next + 1 := fun u hu => by
    rcases hra u hu with h | ⟨_, w, hw, h⟩
    · rw [h]
      exact Nat.lt_add_one _
    · rw [← h]
      exact Nat.lt_add_one_of_lt (he1 w hw).2
  have hQlt : ∀ v ∈ Q, v.1 < sol.next := fun v hv => by
    obtain ⟨_, w, hw, h⟩ := hQ v hv
    rw [← h]
    exact (he1 w hw).2
  have hpre1 : Pre (assignN sol x r (sol.next + 1)) (e1.substAtom x r) := by
    refine ⟨wf_assign sol x r (sol.next + 1) hwf (Nat.lt_add_one_of_lt hxn)
      (Nat.le_add_right _ 1) ?_, Affine.substAtom_normal _ _ _, ?_⟩
    · intro u hu
      rcases hra u hu with h | ⟨hne, w, hw, h⟩
      · rw [h]
        exact ⟨Nat.lt_add_one _, hTk, hTx⟩
      · refine ⟨hrlt u hu, ?_, hne⟩
        rw [← h]
        exact (he1 w hw).1
    · rw [keys_assignN]
      intro u hu
      refine substAtom_atoms (fun a => a ∉ x :: keysOf sol ∧ a < sol.next + 1) e1 x r ?_ ?_ u hu
      · intro w hw hne
        refine ⟨?_, Nat.lt_add_one_of_lt (he1 w hw).2⟩
        rw [List.mem_cons, not_or]
        exact ⟨hne, (he1 w hw).1⟩
      · intro w hw
        refine ⟨?_, hrlt w hw⟩
        rw [List.mem_cons, not_or]
        rcases hra w hw with h | ⟨hne, w2, hw2, h⟩
        · rw [h]
          exact ⟨hTx, hTk⟩
        · refine ⟨hne, ?_⟩
          rw [← h]
          exact (he1 w2 hw2).1
  have hrec := ih hpre1
  have hlift : ∀ t, p.eval t = 0 → ∃ u : Atom → Int, r.eval u = t x ∧
      (∀ a, a < sol.next → u a = t a) ∧ (e1.substAtom x r).eval u = 0 := by
    intro t ht
    obtain ⟨u, h1, h2, h3⟩ := lift_root e1 r x sol.next Q he1lt hQlt hr t
    exact ⟨u, h1, h2, by rw [h3]; exact (hpe t).mp ht⟩
  cases res with
  | none =>
    apply redOK_none
    intro t ht
    obtain ⟨u, _, _, hu⟩ := hlift t ht
    exact redOK_none_inv hrec u hu
  | some sol2 =>
    obtain ⟨hwf2, hnext2, ⟨σr, hvr, hzr, hcr⟩, hdet2⟩ := redOK_some_inv hrec
    have hnext2' : sol.next + 1 ≤ sol2.next := hnext2
    have hcr' : ∀ t, (e1.substAtom x r).eval t = 0 →
        ∃ t', ∀ a, a < sol.next + 1 → σr t' a = t a := hcr
    apply redOK_some
    refine ⟨hwf2, Nat.le_trans (Nat.le_add_right _ 1) hnext2',
      ⟨fun t => upd (σr t) x (r.eval (σr t)), ?_, ?_, ?_⟩, ?_⟩
    · intro t
      show vals sol2 t = vals sol (upd (σr t) x (r.eval (σr t)))
      rw [hvr t, hv (σr t)]
    · intro t
      exact (hpe _).mpr ((eval_substAtom' (σr t) e1 x r).symm.trans (hzr t))
    · intro t ht
      obtain ⟨u, hu1, hu2, hu3⟩ := hlift t ht
      obtain ⟨t', ht'⟩ := hcr' u hu3
      refine ⟨t', fun a ha => ?_⟩
      have hre : r.eval (σr t') = r.eval u := eval_congr r (fun w hw => ht' w.1 (hrlt w hw))
      show upd (σr t') x (r.eval (σr t')) a = t a
      by_cases hax : a = x
      · rw [hax, upd_same, hre, hu1]
      · rw [upd_ne _ _ _ hax, ht' a (Nat.lt_add_one_of_lt ha), hu2 a ha]
    · intro hall hdet
      have tr : ∀ q, q ≠ x → Det A sol q → Det A (assignN sol x r (sol.next + 1)) q :=
        fun q hq h => det_transfer (fun t => upd t x (r.eval t)) hv (fun t => upd_ne t x _ hq) h
      have hdp : ∀ w ∈ e1.coeffs, Det A sol w.1 := fun w hw => by
        obtain ⟨w2, hw2, h⟩ := hat1 w hw
        rw [← h]
        exact hdet w2 hw2
      have hdx : Det A sol x := hdp _ hx
      have hdT : Det A (assignN sol x r (sol.next + 1)) sol.next := by
        intro t t' htt
        have h1 := hdx (upd t x (r.eval t)) (upd t' x (r.eval t')) (fun a ha => by
          rw [← hv t, ← hv t']
          exact htt a ha)
        rw [upd_same, upd_same, hr, hr] at h1
        have h2 : Affine.terms t Q = Affine.terms t' Q := terms_congr t t' Q (fun v hv => by
          obtain ⟨hne, w, hw, h⟩ := hQ v hv
          have := tr w.1 (by rw [h]; exact hne) (hdp w hw) t t' htt
          rw [h] at this
          exact this)
        omega
      have hdr : ∀ u ∈ r.coeffs, Det A (assignN sol x r (sol.next + 1)) u.1 := fun u hu => by
        rcases hra u hu with h | ⟨hne, w, hw, h⟩
        · rw [h]
          exact hdT
        · have := tr w.1 (by rw [h]; exact hne) (hdp w hw)
          rw [h] at this
          exact this
      refine hdet2 (allDet_assign sol x r (sol.next + 1) hxk hall hdr) ?_
      intro u hu
      exact substAtom_atoms (Det A (assignN sol x r (sol.next + 1))) e1 x r
        (fun w hw hne => tr w.1 hne (hdp w hw)) hdr u hu

/-- `more_core` with the pivot written over the new parameter as `rhsOf`
writes it. -/
theorem more_rhs (A : List Atom) (sol : Sol) (p e1 : Affine) (x : Atom) (c : Int)
    (hpre : Pre sol p) (hpe : ∀ v, p.eval v = 0 ↔ e1.eval v = 0) (hn1 : e1.Normal)
    (hat1 : ∀ w ∈ e1.coeffs, ∃ w' ∈ p.coeffs, w'.1 = w.1) (hx : (x, c) ∈ e1.coeffs)
    (res : Option Sol)
    (ih : Pre (assignN sol x (rhsOf e1 x c sol.next) (sol.next + 1))
        (e1.substAtom x (rhsOf e1 x c sol.next)) →
      RedOK A (assignN sol x (rhsOf e1 x c sol.next) (sol.next + 1))
        (e1.substAtom x (rhsOf e1 x c sol.next)) res) :
    RedOK A sol p res := by
  have hQ := quots_mem (e1 := e1) (x := x) (c := c)
  have hr := eval_rhsOf e1 x c sol.next
  have hra := rhsOf_atoms e1 x c sol.next
  exact more_core A sol p e1 x c (rhsOf e1 x c sol.next) _ hpre hpe hn1 hat1 hx hQ hr hra res ih

theorem more_inst (A : List Atom) (ch : TheoryChoice) (sol : Sol) (p : Affine) (hpre : Pre sol p)
    (h0 : p.coeffs ≠ []) (hg : Int.emod p.const (p.gcdCoeffs : Int) = 0) (res : Option Sol)
    (ih : Pre (solN ch sol p) (eqN ch sol p) → RedOK A (solN ch sol p) (eqN ch sol p) res) :
    RedOK A sol p res :=
  more_rhs A sol p (red p) (pv ch p) (pcf ch p) hpre (red_iff hpre.2.1 h0 hg)
    (red_normal hpre.2.1) (red_atoms p) (pivot_facts ch hpre.2.1 h0).1 res ih

/-- `reduceEq` gives what `RedOK` says, by induction on the sum of the
absolute values of the coefficients. -/
theorem reduceEq_ok (A : List Atom) (ch : TheoryChoice) :
    ∀ (n : Nat) (sol : Sol) (p : Affine), p.sumAbs < n → Pre sol p →
      RedOK A sol p (reduceEq ch sol p)
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, sol, p, hn, hpre => by
    by_cases h0 : p.coeffs = []
    · exact redOK_nil A ch sol p hpre h0
    by_cases hg : Int.emod p.const (p.gcdCoeffs : Int) = 0
    · by_cases hm : (red p).minAbs = 1
      · exact redOK_unit A ch sol p hpre h0 hg hm
      · have hlt := next_lt' ch sol p hpre.2.1 (fun u hu => (hpre.2.2 u hu).2) h0 hm
        have ih : Pre (solN ch sol p) (eqN ch sol p) →
            RedOK A (solN ch sol p) (eqN ch sol p) (reduceEq ch (solN ch sol p) (eqN ch sol p)) :=
          fun h => reduceEq_ok A ch n _ _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) h
        rw [reduceEq_more' ch sol h0 hg hm hlt]
        exact more_inst A ch sol p hpre h0 hg _ ih
    · exact redOK_ndvd A ch sol p h0 hg

/-! ## A run of `solveWork` -/

/-- Every atom of the expression is one of `A`. -/
abbrev AtomsIn (A : List Atom) (e : Affine) : Prop := ∀ u ∈ e.coeffs, u.1 ∈ A

abbrev LinkIn (A : List Atom) (l : Link) : Prop := AtomsIn A l.eq ∧ ∀ d ∈ l.diffs, AtomsIn A d

/-- What a run keeps: a well-formed solution above every atom of `A`, whose
parameters are determined by the values it gives `A`. -/
abbrev Inv (A : List Atom) (sol : Sol) : Prop :=
  WF sol ∧ (∀ a ∈ A, a < sol.next) ∧ AllDet A sol

theorem eval_on {A : List Atom} {e : Affine} (he : AtomsIn A e) {v w : Atom → Int}
    (h : ∀ a ∈ A, v a = w a) : e.eval v = e.eval w :=
  eval_congr e (fun u hu => h u.1 (he u hu))

theorem pre_apply {A : List Atom} {sol : Sol} {e : Affine} (hinv : Inv A sol) (he : AtomsIn A e) :
    Pre sol (sol.apply e) :=
  ⟨hinv.1, Sol.apply_normal sol e, apply_atoms sol hinv.1 e (fun u hu => hinv.2.1 _ (he u hu))⟩

theorem det_apply {A : List Atom} {sol : Sol} {e : Affine} (hinv : Inv A sol) (he : AtomsIn A e) :
    ∀ u ∈ (sol.apply e).coeffs, Det A sol u.1 :=
  bind_keys (Det A sol) sol.lookup e (fun u hu w hw => hinv.2.2 u.1 (he u hu) w hw)

theorem step_none {A : List Atom} {ch : TheoryChoice} {sol : Sol} {e : Affine} (hinv : Inv A sol)
    (he : AtomsIn A e) (h : reduceEq ch sol (sol.apply e) = none) (t : Atom → Int) :
    e.eval (vals sol t) ≠ 0 := by
  have hok := reduceEq_ok A ch _ sol (sol.apply e) (Nat.lt_succ_self _) (pre_apply hinv he)
  rw [h] at hok
  rw [← apply_eval]
  exact redOK_none_inv hok t

theorem step_some {A : List Atom} {ch : TheoryChoice} {sol : Sol} {e : Affine} {sol' : Sol}
    (hinv : Inv A sol) (he : AtomsIn A e) (h : reduceEq ch sol (sol.apply e) = some sol') :
    Inv A sol' ∧ sol'.apply e = 0 ∧ (∀ f, sol.apply f = 0 → sol'.apply f = 0) ∧
      ∀ t, e.eval (vals sol t) = 0 → ∃ t', ∀ a ∈ A, vals sol' t' a = vals sol t a := by
  have hok := reduceEq_ok A ch _ sol (sol.apply e) (Nat.lt_succ_self _) (pre_apply hinv he)
  rw [h] at hok
  obtain ⟨hwf, hnext, ⟨σ, hv, hz, hc⟩, hdet⟩ := redOK_some_inv hok
  have hzero : ∀ f, sol.apply f = 0 → sol'.apply f = 0 := by
    intro f hf
    apply (Affine.eval_eq_zero_iff (Sol.apply_normal sol' f)).mp
    intro t
    rw [apply_eval, hv t, ← apply_eval, hf, eval_zero]
  refine ⟨⟨hwf, fun a ha => Nat.lt_of_lt_of_le (hinv.2.1 a ha) hnext,
    hdet hinv.2.2 (det_apply hinv he)⟩, ?_, hzero, ?_⟩
  · apply (Affine.eval_eq_zero_iff (Sol.apply_normal sol' e)).mp
    intro t
    rw [apply_eval, hv t, ← apply_eval]
    exact hz t
  · intro t ht
    obtain ⟨t', ht'⟩ := hc t (by rw [apply_eval]; exact ht)
    refine ⟨t', fun a ha => ?_⟩
    rw [hv t']
    exact eval_congr (sol.lookup a)
      (fun u hu => ht' u.1 ((lookup_atoms sol hinv.1 a u hu).2 (hinv.2.1 a ha)))

theorem ready_diffs {sol : Sol} {l : Link} (h : Link.ready sol l = true) :
    ∀ d ∈ l.diffs, sol.apply d = 0 := by
  intro d hd
  unfold Link.ready at h
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.1 d hd)

theorem ready_false_zero {sol : Sol} {l : Link} (h : Link.ready sol l = false)
    (hd : ∀ d ∈ l.diffs, sol.apply d = 0) : sol.apply l.eq = 0 := by
  have hall : l.diffs.all (fun d => sol.apply d == 0) = true :=
    List.all_eq_true.mpr (fun d hd' => beq_iff_eq.mpr (hd d hd'))
  cases hq : (sol.apply l.eq == 0)
  · exfalso
    have : Link.ready sol l = true := by
      rw [Link.ready, hall, hq]
      all_goals rfl
    rw [h] at this
    exact absurd this (by decide)
  · exact beq_iff_eq.mp hq

/-- The body of `solveWork` at the index `i` its choice picks. -/
def body (ch : TheoryChoice) (sol : Sol) (eqs : List Affine) (ls : List Link) (i : Nat) :
    Option Sol :=
  if (eqs ++ (ls.filter (Link.ready sol)).map Link.eq).length = 0 then some sol
  else if i < eqs.length then
    match takeAt eqs i with
    | none => some sol
    | some (e, ⟨rest, _h⟩) =>
      match reduceEq ch sol (sol.apply e) with
      | none => none
      | some sol' => solveWork ch sol' rest ls
  else
    match takeNthWhere (Link.ready sol) (i - eqs.length) ls with
    | none => some sol
    | some (l, ⟨rest, _h⟩) =>
      match reduceEq ch sol (sol.apply l.eq) with
      | none => none
      | some sol' => solveWork ch sol' eqs rest

theorem solveWork_body (ch : TheoryChoice) (sol : Sol) (eqs : List Affine) (ls : List Link) :
    solveWork ch sol eqs ls = body ch sol eqs ls
      (ch.solveNext ((eqs ++ (ls.filter (Link.ready sol)).map Link.eq).map sol.apply) %
        (eqs ++ (ls.filter (Link.ready sol)).map Link.eq).length) := by
  rw [solveWork]
  try rfl

/-- Induction along a run of `solveWork`: it ends where nothing is left to
solve, or solves an equality or a ready link and goes on with fewer. -/
theorem solveWork_induct (ch : TheoryChoice) (P : Sol → List Affine → List Link → Option Sol → Prop)
    (hDone : ∀ (sol : Sol) (ls : List Link), (∀ l ∈ ls, Link.ready sol l = false) →
      P sol [] ls (some sol))
    (hEqNone : ∀ (sol : Sol) (eqs : List Affine) (ls : List Link) (e : Affine)
      (rest : List Affine), (∀ y, y ∈ eqs ↔ y = e ∨ y ∈ rest) →
      reduceEq ch sol (sol.apply e) = none → P sol eqs ls none)
    (hEqSome : ∀ (sol : Sol) (eqs : List Affine) (ls : List Link) (e : Affine)
      (rest : List Affine) (sol' : Sol),
      (∀ y, y ∈ eqs ↔ y = e ∨ y ∈ rest) → reduceEq ch sol (sol.apply e) = some sol' →
      P sol' rest ls (solveWork ch sol' rest ls) → P sol eqs ls (solveWork ch sol' rest ls))
    (hLinkNone : ∀ (sol : Sol) (eqs : List Affine) (ls : List Link) (l : Link)
      (rest : List Link), Link.ready sol l = true →
      (∀ y, y ∈ ls ↔ y = l ∨ y ∈ rest) → reduceEq ch sol (sol.apply l.eq) = none →
      P sol eqs ls none)
    (hLinkSome : ∀ (sol : Sol) (eqs : List Affine) (ls : List Link) (l : Link)
      (rest : List Link) (sol' : Sol), Link.ready sol l = true →
      (∀ y, y ∈ ls ↔ y = l ∨ y ∈ rest) → reduceEq ch sol (sol.apply l.eq) = some sol' →
      P sol' eqs rest (solveWork ch sol' eqs rest) → P sol eqs ls (solveWork ch sol' eqs rest))
    (sol : Sol) (eqs : List Affine) (ls : List Link) : P sol eqs ls (solveWork ch sol eqs ls) := by
  have step : ∀ (sol : Sol) (eqs : List Affine) (ls : List Link),
      (∀ (sol' : Sol) (eqs' : List Affine) (ls' : List Link),
        eqs'.length + ls'.length < eqs.length + ls.length →
        P sol' eqs' ls' (solveWork ch sol' eqs' ls')) →
      P sol eqs ls (solveWork ch sol eqs ls) := by
    intro sol eqs ls ih
    rw [solveWork_body]
    by_cases hc : (eqs ++ (ls.filter (Link.ready sol)).map Link.eq).length = 0
    · have hlen : eqs.length + (ls.filter (Link.ready sol)).length = 0 := by
        rw [List.length_append, List.length_map] at hc
        exact hc
      have he : eqs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hl : ∀ l ∈ ls, Link.ready sol l = false := by
        intro l hl
        cases h : Link.ready sol l
        · rfl
        · have := List.length_pos_of_mem (List.mem_filter.mpr ⟨hl, h⟩)
          omega
      have hb : ∀ i, body ch sol eqs ls i = some sol := fun i => by
        unfold body
        rw [ite_eq_left hc]
      rw [hb, he]
      exact hDone sol ls hl
    · have key : ∀ i, i < (eqs ++ (ls.filter (Link.ready sol)).map Link.eq).length →
          P sol eqs ls (body ch sol eqs ls i) := by
        intro i hi
        unfold body
        rw [ite_eq_right hc]
        by_cases hie : i < eqs.length
        · rw [ite_eq_left hie]
          obtain ⟨e, rest, hr, he⟩ := takeAt_isSome eqs i hie
          have hmem := takeAt_mem eqs i e rest hr he
          rw [he]
          show P sol eqs ls (match reduceEq ch sol (sol.apply e) with
            | none => none
            | some sol' => solveWork ch sol' rest ls)
          split
          · next hred => exact hEqNone sol eqs ls e rest hmem hred
          · next sol' hred =>
            exact hEqSome sol eqs ls e rest sol' hmem hred (ih sol' rest ls (by omega))
        · rw [ite_eq_right hie]
          have hk : i - eqs.length < (ls.filter (Link.ready sol)).length := by
            rw [List.length_append, List.length_map] at hi
            omega
          obtain ⟨l, rest, hr, hl⟩ := takeNthWhere_isSome (Link.ready sol) (i - eqs.length) ls hk
          obtain ⟨hready, hmem⟩ := takeNthWhere_mem (Link.ready sol) _ ls l rest hr hl
          rw [hl]
          show P sol eqs ls (match reduceEq ch sol (sol.apply l.eq) with
            | none => none
            | some sol' => solveWork ch sol' eqs rest)
          split
          · next hred => exact hLinkNone sol eqs ls l rest hready hmem hred
          · next sol' hred =>
            exact hLinkSome sol eqs ls l rest sol' hready hmem hred (ih sol' eqs rest (by omega))
      exact key _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hc))
  suffices H : ∀ (n : Nat) (sol : Sol) (eqs : List Affine) (ls : List Link),
      eqs.length + ls.length ≤ n → P sol eqs ls (solveWork ch sol eqs ls) from
    H _ sol eqs ls (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro sol eqs ls hn
    exact step sol eqs ls (fun _ _ _ h => absurd h (by omega))
  | succ n ih =>
    intro sol eqs ls hn
    exact step sol eqs ls (fun sol' eqs' ls' h => ih sol' eqs' ls' (by omega))

/-- A run that gives a solution leaves every equality and every link whose
differences are zero zero, and keeps what was zero zero. -/
theorem run_some (A : List Atom) (ch : TheoryChoice) (sol : Sol) (eqs : List Affine)
    (ls : List Link) :
    ∀ res, solveWork ch sol eqs ls = some res → Inv A sol → (∀ e ∈ eqs, AtomsIn A e) →
      (∀ l ∈ ls, LinkIn A l) →
      Inv A res ∧ (∀ e ∈ eqs, res.apply e = 0) ∧
      (∀ l ∈ ls, (∀ d ∈ l.diffs, res.apply d = 0) → res.apply l.eq = 0) ∧
      (∀ f, sol.apply f = 0 → res.apply f = 0) := by
  refine solveWork_induct ch (fun sol eqs ls r => ∀ res, r = some res → Inv A sol →
      (∀ e ∈ eqs, AtomsIn A e) → (∀ l ∈ ls, LinkIn A l) →
      Inv A res ∧ (∀ e ∈ eqs, res.apply e = 0) ∧
      (∀ l ∈ ls, (∀ d ∈ l.diffs, res.apply d = 0) → res.apply l.eq = 0) ∧
      (∀ f, sol.apply f = 0 → res.apply f = 0)) ?_ ?_ ?_ ?_ ?_ sol eqs ls
  · intro sol ls hready res hres hinv _ _
    obtain rfl : sol = res := Option.some.inj hres
    refine ⟨hinv, fun e he => by simp at he, fun l hl hd => ready_false_zero (hready l hl) hd,
      fun f hf => hf⟩
  · intro sol eqs ls e rest _ _ res hres
    simp at hres
  · intro sol eqs ls e rest sol' hmem hred ih res hres hinv heqs hls
    have he : AtomsIn A e := heqs e ((hmem e).mpr (Or.inl rfl))
    obtain ⟨hinv', hze, hmono, _⟩ := step_some hinv he hred
    obtain ⟨hinvr, hzr, hlr, hmonor⟩ := ih res hres hinv'
      (fun e2 h2 => heqs e2 ((hmem e2).mpr (Or.inr h2))) hls
    refine ⟨hinvr, fun e2 h2 => ?_, hlr, fun f hf => hmonor f (hmono f hf)⟩
    rcases (hmem e2).mp h2 with h | h
    · rw [h]
      exact hmonor e hze
    · exact hzr e2 h
  · intro sol eqs ls l rest _ _ _ res hres
    simp at hres
  · intro sol eqs ls l rest sol' _ hmem hred ih res hres hinv heqs hls
    have hl : LinkIn A l := hls l ((hmem l).mpr (Or.inl rfl))
    obtain ⟨hinv', hze, hmono, _⟩ := step_some hinv hl.1 hred
    obtain ⟨hinvr, hzr, hlr, hmonor⟩ := ih res hres hinv' heqs
      (fun l2 h2 => hls l2 ((hmem l2).mpr (Or.inr h2)))
    refine ⟨hinvr, hzr, fun l2 h2 hd => ?_, fun f hf => hmonor f (hmono f hf)⟩
    rcases (hmem l2).mp h2 with h | h
    · rw [h]
      exact hmonor _ hze
    · exact hlr l2 h hd

/-- A run gives a solution that gives every valuation of a nonempty set the
solution it starts from gives, when the set makes every equality true and each
link whose differences vanish on the whole set one value. -/
theorem run_complete (A : List Atom) (ch : TheoryChoice) (sol : Sol) (eqs : List Affine)
    (ls : List Link) :
    ∀ S : (Atom → Int) → Prop, (∃ v, S v) → Inv A sol → (∀ e ∈ eqs, AtomsIn A e) →
      (∀ l ∈ ls, LinkIn A l) → (∀ v, S v → ∀ e ∈ eqs, e.eval v = 0) →
      (∀ l ∈ ls, (∀ d ∈ l.diffs, ∀ v, S v → d.eval v = 0) → ∀ v, S v → l.eq.eval v = 0) →
      (∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals sol t a) →
      ∃ res, solveWork ch sol eqs ls = some res ∧ ∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals res t a := by
  refine solveWork_induct ch (fun sol eqs ls r => ∀ S : (Atom → Int) → Prop, (∃ v, S v) →
      Inv A sol → (∀ e ∈ eqs, AtomsIn A e) → (∀ l ∈ ls, LinkIn A l) →
      (∀ v, S v → ∀ e ∈ eqs, e.eval v = 0) →
      (∀ l ∈ ls, (∀ d ∈ l.diffs, ∀ v, S v → d.eval v = 0) → ∀ v, S v → l.eq.eval v = 0) →
      (∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals sol t a) →
      ∃ res, r = some res ∧ ∀ v, S v → ∃ t, ∀ a ∈ A, v a = vals res t a) ?_ ?_ ?_ ?_ ?_ sol eqs ls
  · intro sol ls _ S _ _ _ _ _ _ hS
    exact ⟨sol, rfl, hS⟩
  · intro sol eqs ls e rest hmem hred S hne hinv heqs _ h2 _ hS
    exfalso
    have hemem : e ∈ eqs := (hmem e).mpr (Or.inl rfl)
    have he : AtomsIn A e := heqs e hemem
    obtain ⟨v, hv⟩ := hne
    obtain ⟨t, ht⟩ := hS v hv
    exact step_none hinv he hred t (by rw [← eval_on he ht]; exact h2 v hv e hemem)
  · intro sol eqs ls e rest sol' hmem hred ih S hne hinv heqs hls h2 h3 hS
    have hemem : e ∈ eqs := (hmem e).mpr (Or.inl rfl)
    have he : AtomsIn A e := heqs e hemem
    obtain ⟨hinv', _, _, hc⟩ := step_some hinv he hred
    refine ih S hne hinv' (fun e2 h => heqs e2 ((hmem e2).mpr (Or.inr h))) hls
      (fun v hv e2 h => h2 v hv e2 ((hmem e2).mpr (Or.inr h))) h3 ?_
    intro v hv
    obtain ⟨t, ht⟩ := hS v hv
    obtain ⟨t', ht'⟩ := hc t (by rw [← eval_on he ht]; exact h2 v hv e hemem)
    exact ⟨t', fun a ha => (ht a ha).trans (ht' a ha).symm⟩
  · intro sol eqs ls l rest hready hmem hred S hne hinv _ hls _ h3 hS
    exfalso
    have hlmem : l ∈ ls := (hmem l).mpr (Or.inl rfl)
    have hl : LinkIn A l := hls l hlmem
    have hd : ∀ d ∈ l.diffs, ∀ v, S v → d.eval v = 0 := fun d hd v hv => by
      obtain ⟨t, ht⟩ := hS v hv
      rw [eval_on (hl.2 d hd) ht, ← apply_eval, ready_diffs hready d hd, eval_zero]
    have hz := h3 l hlmem hd
    obtain ⟨v, hv⟩ := hne
    obtain ⟨t, ht⟩ := hS v hv
    exact step_none hinv hl.1 hred t (by rw [← eval_on hl.1 ht]; exact hz v hv)
  · intro sol eqs ls l rest sol' hready hmem hred ih S hne hinv heqs hls h2 h3 hS
    have hlmem : l ∈ ls := (hmem l).mpr (Or.inl rfl)
    have hl : LinkIn A l := hls l hlmem
    have hd : ∀ d ∈ l.diffs, ∀ v, S v → d.eval v = 0 := fun d hd v hv => by
      obtain ⟨t, ht⟩ := hS v hv
      rw [eval_on (hl.2 d hd) ht, ← apply_eval, ready_diffs hready d hd, eval_zero]
    have hz := h3 l hlmem hd
    obtain ⟨hinv', _, _, hc⟩ := step_some hinv hl.1 hred
    refine ih S hne hinv' heqs (fun l2 h => hls l2 ((hmem l2).mpr (Or.inr h))) h2
      (fun l2 h => h3 l2 ((hmem l2).mpr (Or.inr h))) ?_
    intro v hv
    obtain ⟨t, ht⟩ := hS v hv
    obtain ⟨t', ht'⟩ := hc t (by rw [← eval_on hl.1 ht]; exact hz v hv)
    exact ⟨t', fun a ha => (ht a ha).trans (ht' a ha).symm⟩

/-- A run starts from no equality solved, with its parameters above `A`. -/
theorem fresh_inv {A : List Atom} {n : Atom} (h : ∀ a ∈ A, a < n) : Inv A ⟨[], n⟩ := by
  refine ⟨by intro t ht; simp at ht, h, ?_⟩
  intro a ha u hu
  have hl : (⟨[], n⟩ : Sol).lookup a = Affine.var a := rfl
  rw [hl] at hu
  simp only [Affine.var, List.mem_singleton] at hu
  rw [hu]
  intro t t' htt
  have h := htt a ha
  rw [vals_init, vals_init] at h
  exact h

theorem init_inv (A : List Atom) : Inv A ⟨[], freshAbove A⟩ := fresh_inv fun _ ha => lt_freshAbove ha

/-- Two vectors that give the atoms of `A` the same values agree on every
parameter the solution writes them over. -/
theorem params_det {A : List Atom} {sol : Sol} (hall : AllDet A sol) :
    ∀ t t' : Atom → Int,
      (∀ a ∈ A, (sol.apply (Affine.var a)).eval t = (sol.apply (Affine.var a)).eval t') →
      ∀ q ∈ sol.params A, t q = t' q := by
  intro t t' htt q hq
  have htt' : ∀ a ∈ A, vals sol t a = vals sol t' a := fun a ha => by
    rw [← apply_var_eval, ← apply_var_eval]
    exact htt a ha
  unfold Sol.params at hq
  rcases mem_foldl_append (fun a => (sol.apply (Affine.var a)).atoms) A [] q
      (mem_of_mem_dedup hq) with h | ⟨a, ha, hqa⟩
  · simp at h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hqa
    have hd : ∀ w ∈ (sol.apply (Affine.var a)).coeffs, Det A sol w.1 :=
      bind_keys (Det A sol) sol.lookup (Affine.var a) (fun u hu w hw => by
        simp only [Affine.var, List.mem_singleton] at hu
        rw [hu] at hw
        exact hall a ha w hw)
    exact hd u hu t t' htt'

/-! ## The problem's equalities and links -/

/-- The equalities of a set of literals, as `solve` takes them. -/
def eqsOf (ls : List Lit) : List Affine := ls.filterMap (fun l => match l with
  | .eq e => some e
  | _ => none)

theorem solve_eq (ch : TheoryChoice) (reads : List Read) (ls : List Lit) :
    solve ch reads ls = solveWork ch ⟨[], freshAbove (litAtoms ls ++ readAtoms reads)⟩ (eqsOf ls)
      (links ls reads) := rfl

theorem mem_eqsOf {ls : List Lit} {e : Affine} : e ∈ eqsOf ls ↔ Lit.eq e ∈ ls := by
  unfold eqsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    cases l with
    | eq e' =>
      simp only [Option.some.injEq] at h
      rw [← h]
      exact hl
    | _ => simp at h
  · intro h
    exact ⟨_, h, rfl⟩

theorem eq_in {A : List Atom} {a b : Atom} (ha : a ∈ A) (hb : b ∈ A) :
    AtomsIn A (Affine.var a - Affine.var b) :=
  sub_keys (· ∈ A) _ _ (var_keys (· ∈ A) a ha) (var_keys (· ∈ A) b hb)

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

theorem mem_pathAtoms {path : List Step} {e : Affine} {x : Atom} (h : Step.sub e ∈ path)
    (hx : x ∈ e.atoms) : x ∈ pathAtoms path := by
  unfold pathAtoms
  exact foldl_sub (fun acc s x hx => by cases s <;> simp [hx]) (fun acc e x hx => by simp [hx])
    path [] e x h hx

theorem atom_in_reads {reads : List Read} {r : Read} (hr : r ∈ reads) {ls : List Lit} :
    r.atom ∈ litAtoms ls ++ readAtoms reads :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩))

theorem path_in_reads {reads : List Read} {r : Read} (hr : r ∈ reads) {e : Affine}
    (he : Step.sub e ∈ r.path) {ls : List Lit} : AtomsIn (litAtoms ls ++ readAtoms reads) e :=
  fun _ hu => List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨r, hr, List.mem_cons_of_mem _ (mem_pathAtoms he (mem_atoms_of hu))⟩))

theorem path_in_lit {ls : List Lit} {v v' : Nat} {p p' : List Step} {b : Bool}
    (h : Lit.same v p v' p' b ∈ ls) {e : Affine} (he : Step.sub e ∈ p ∨ Step.sub e ∈ p')
    {reads : List Read} : AtomsIn (litAtoms ls ++ readAtoms reads) e := by
  intro u hu
  refine List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, h, ?_⟩))
  show u.1 ∈ pathAtoms p ++ pathAtoms p'
  rcases he with he | he
  · exact List.mem_append.mpr (Or.inl (mem_pathAtoms he (mem_atoms_of hu)))
  · exact List.mem_append.mpr (Or.inr (mem_pathAtoms he (mem_atoms_of hu)))

theorem eq_atoms_in {ls : List Lit} {e : Affine} (h : Lit.eq e ∈ ls) {reads : List Read} :
    AtomsIn (litAtoms ls ++ readAtoms reads) e := fun _ hu =>
  List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨_, h, mem_atoms_of hu⟩))

theorem mem_stepDiffs {p q : List Step} {d : Affine} (h : d ∈ stepDiffs p q) :
    ∃ a b, (Step.sub a, Step.sub b) ∈ p.zip q ∧ d = a - b := by
  unfold stepDiffs at h
  obtain ⟨⟨x, y⟩, hxy, h⟩ := List.mem_filterMap.mp h
  cases x with
  | sel l => cases y <;> simp at h
  | sub a =>
    cases y with
    | sel l => simp at h
    | sub b =>
      simp only [Option.some.injEq] at h
      exact ⟨a, b, hxy, h.symm⟩

theorem sub_mem_stepDiffs {p q : List Step} {a b : Affine}
    (h : (Step.sub a, Step.sub b) ∈ p.zip q) : a - b ∈ stepDiffs p q :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem stepDiffs_in {A : List Atom} {p q : List Step}
    (hp : ∀ e, Step.sub e ∈ p → AtomsIn A e) (hq : ∀ e, Step.sub e ∈ q → AtomsIn A e) :
    ∀ d ∈ stepDiffs p q, AtomsIn A d := by
  intro d hd
  obtain ⟨a, b, hab, rfl⟩ := mem_stepDiffs hd
  have hz := List.of_mem_zip hab
  exact sub_keys (· ∈ A) a b (hp a hz.1) (hq b hz.2)

theorem mem_readPairs : ∀ {reads : List Read} {pr : Read × Read}, pr ∈ readPairs reads →
    pr.1 ∈ reads ∧ pr.2 ∈ reads ∧ sameShape pr.1 pr.2 = true
  | [], _, h => by simp [readPairs] at h
  | r :: rest, pr, h => by
    rw [readPairs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      rw [List.mem_filter, Bool.and_eq_true] at hs
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hs.1, hs.2.1⟩
    · obtain ⟨h1, h2, h3⟩ := mem_readPairs h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

theorem readPairs_sublist {l m : List Read} (sub : l.Sublist m) :
    ∀ pr ∈ readPairs l, pr ∈ readPairs m := by
  induction sub with
  | slnil => exact fun _ h => h
  | cons _ _ ih =>
    intro pr h
    rw [readPairs]
    exact List.mem_append_right _ (ih pr h)
  | cons_cons _ sub ih =>
    intro pr h
    rw [readPairs, List.mem_append] at h ⊢
    rcases h with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      rw [List.mem_filter] at hs
      exact Or.inl (List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨sub.subset hs.1, hs.2⟩, rfl⟩)
    · exact Or.inr (ih pr h)

theorem underRead_some {v : Nat} {p : List Step} {r : Read} {q : List Step} {d : List Affine}
    (h : underRead v p r = some (q, d)) :
    r.ver = v ∧ stepsShape (r.path.take p.length) p = true ∧ q = r.path.drop p.length ∧
      d = stepDiffs (r.path.take p.length) p := by
  unfold underRead at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.1.symm, h.2.symm⟩
  · simp at h

theorem mem_sameLinks {ls : List Lit} {reads : List Read} {k : Link}
    (h : k ∈ sameLinks ls reads) :
    ∃ v p v' p', Lit.same v p v' p' true ∈ ls ∧ ∃ r ∈ reads, ∃ s ∈ reads, ∃ q d q' d',
      underRead v p r = some (q, d) ∧ underRead v' p' s = some (q', d') ∧ r.atom ≠ s.atom ∧
      stepsShape q q' = true ∧ k = ⟨r.atom, s.atom, d ++ d' ++ stepDiffs q q'⟩ := by
  unfold sameLinks at h
  obtain ⟨lit, hlit, hk⟩ := List.mem_flatMap.mp h
  cases lit with
  | same v p v' p' b =>
    cases b with
    | false => simp at hk
    | true =>
      simp only [List.mem_flatMap] at hk
      obtain ⟨r, hr, hk⟩ := hk
      split at hk
      · simp at hk
      · next q d hu =>
        obtain ⟨s, hs, hk⟩ := List.mem_filterMap.mp hk
        split at hk
        · next q' d' hu' =>
          split at hk
          · next hc =>
            rw [Bool.and_eq_true, bne_iff_ne] at hc
            simp only [Option.some.injEq] at hk
            exact ⟨v, p, v', p', hlit, r, hr, s, hs, q, d, q', d', hu, hu', hc.1, hc.2, hk.symm⟩
          · simp at hk
        · simp at hk
  | _ => simp at hk

theorem sameLinks_mono {ls ls' : List Lit} {reads reads' : List Read}
    (hl : ∀ x ∈ ls, x ∈ ls') (hr : ∀ x ∈ reads, x ∈ reads') {k : Link}
    (h : k ∈ sameLinks ls reads) : k ∈ sameLinks ls' reads' := by
  obtain ⟨v, p, v', p', hlit, r, hr0, s, hs0, q, d, q', d', hu, hu', hne, hsh, rfl⟩ :=
    mem_sameLinks h
  unfold sameLinks
  refine List.mem_flatMap.mpr ⟨_, hl _ hlit, ?_⟩
  try dsimp only
  refine List.mem_flatMap.mpr ⟨r, hr _ hr0, ?_⟩
  try dsimp only
  rw [hu]
  try dsimp only
  refine List.mem_filterMap.mpr ⟨s, hr _ hs0, ?_⟩
  try dsimp only
  rw [hu']
  try dsimp only
  have hc : (r.atom != s.atom && stepsShape q q') = true := by
    rw [Bool.and_eq_true, bne_iff_ne]
    exact ⟨hne, hsh⟩
  exact ite_eq_left hc

theorem links_mono {ls ls' : List Lit} {reads rs : List Read} (hr : reads.Sublist rs)
    (hsub : ∀ l ∈ ls, l ∈ ls')
    {k : Link} (h : k ∈ links ls reads) : k ∈ links ls' rs := by
  unfold links at h ⊢
  rcases List.mem_append.mp h with h | h
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp h
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨pr, readPairs_sublist hr pr hpr, rfl⟩))
  · exact List.mem_append.mpr (Or.inr (sameLinks_mono hsub
      (fun _ hx => hr.subset hx) h))

theorem links_in {ls : List Lit} {reads : List Read} {k : Link} (h : k ∈ links ls reads) :
    LinkIn (litAtoms ls ++ readAtoms reads) k := by
  unfold links at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2, _⟩ := mem_readPairs hpr
    exact ⟨eq_in (atom_in_reads h1) (atom_in_reads h2),
      stepDiffs_in (p := pr.1.path) (q := pr.2.path) (fun e he => path_in_reads h1 he)
        (fun e he => path_in_reads h2 he)⟩
  · obtain ⟨v, p, v', p', hlit, r, hr, s, hs, q, ds, q', ds', hu, hu', _, _, rfl⟩ := mem_sameLinks h
    obtain ⟨_, _, hq, hd⟩ := underRead_some hu
    obtain ⟨_, _, hq', hd'⟩ := underRead_some hu'
    refine ⟨eq_in (atom_in_reads hr) (atom_in_reads hs), ?_⟩
    intro dd hdd
    rcases List.mem_append.mp hdd with hdd | hdd
    · rcases List.mem_append.mp hdd with hdd | hdd
      · rw [hd] at hdd
        exact stepDiffs_in (fun e he => path_in_reads hr (mem_of_mem_take' _ _ _ he))
          (fun e he => path_in_lit hlit (Or.inl he)) dd hdd
      · rw [hd'] at hdd
        exact stepDiffs_in (fun e he => path_in_reads hs (mem_of_mem_take' _ _ _ he))
          (fun e he => path_in_lit hlit (Or.inr he)) dd hdd
    · rw [hq, hq'] at hdd
      exact stepDiffs_in (fun e he => path_in_reads hr (mem_of_mem_drop' _ _ _ he))
        (fun e he => path_in_reads hs (mem_of_mem_drop' _ _ _ he)) dd hdd

/-- Two paths of one shape whose subscripts differ by zero are one concrete
path. -/
theorem vals_of_zip (v : Atom → Int) : ∀ (p q : List Step), p.length = q.length →
    (∀ z ∈ p.zip q, Step.shapeEq z.1 z.2 = true) →
    (∀ a b, (Step.sub a, Step.sub b) ∈ p.zip q → (a - b).eval v = 0) →
    p.map (Step.val v) = q.map (Step.val v)
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: p, y :: q, hl, hs, hd => by
    have hxy : Step.shapeEq x y = true := hs (x, y) (by simp)
    have ih := vals_of_zip v p q (by simpa using hl) (fun z hz => hs z (by simp [hz]))
      (fun a b h => hd a b (by simp [h]))
    rw [List.map_cons, List.map_cons, ih]
    congr 1
    cases x with
    | sel a =>
      cases y with
      | sel b =>
        have hab : a = b := by simpa [Step.shapeEq] using hxy
        rw [hab]
      | sub b => simp [Step.shapeEq] at hxy
    | sub a =>
      cases y with
      | sel b => simp [Step.shapeEq] at hxy
      | sub b =>
        have h0 := hd a b (by simp)
        rw [eval_sub'] at h0
        show PathVal.sub (a.eval v) = PathVal.sub (b.eval v)
        rw [show a.eval v = b.eval v by omega]

theorem vals_of_shape (v : Atom → Int) (p q : List Step) (hs : stepsShape p q = true)
    (hd : ∀ d ∈ stepDiffs p q, d.eval v = 0) : p.map (Step.val v) = q.map (Step.val v) := by
  unfold stepsShape at hs
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hs
  exact vals_of_zip v p q hs.1 hs.2 (fun a b h => hd _ (sub_mem_stepDiffs h))

/-- At a valuation whose reads are their versions' contents and that makes
the positive unchanged atoms true, the two reads of a link whose differences
are zero are one value. -/
theorem links_sound {I : Interp} {reads : List Read} {ls : List Lit} (hco : ReadsCoherent I reads)
    (hsame : ∀ v p v' p', Lit.same v p v' p' true ∈ ls → (Lit.same v p v' p' true).holds I)
    {k : Link} (hk : k ∈ links ls reads) (hd : ∀ d ∈ k.diffs, d.eval I.val = 0) :
    k.eq.eval I.val = 0 := by
  have hval : I.val k.a = I.val k.b → k.eq.eval I.val = 0 := fun h => by
    show (Affine.var k.a - Affine.var k.b).eval I.val = 0
    rw [eval_sub', Affine.eval_var, Affine.eval_var, h]
    omega
  apply hval
  unfold links at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hk
    obtain ⟨h1, h2, hsh⟩ := mem_readPairs hpr
    rw [sameShape, Bool.and_eq_true, beq_iff_eq] at hsh
    have hpath := vals_of_shape I.val pr.1.path pr.2.path hsh.2 hd
    show I.val pr.1.atom = I.val pr.2.atom
    rw [hco _ h1, hco _ h2, hsh.1, hpath]
  · obtain ⟨v, p, v', p', hlit, r, hr, s, hs, q, ds, q', ds', hu, hu', _, hsh, rfl⟩ :=
      mem_sameLinks hk
    obtain ⟨hv1, hs1, hq, hd1⟩ := underRead_some hu
    obtain ⟨hv2, hs2, hq', hd2⟩ := underRead_some hu'
    have hd' : ∀ x ∈ ds ++ ds' ++ stepDiffs q q', x.eval I.val = 0 := hd
    have e1 := vals_of_shape I.val _ _ hs1 (fun x hx => hd' x (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl (by rw [hd1]; exact hx))))))
    have e2 := vals_of_shape I.val _ _ hs2 (fun x hx => hd' x (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inr (by rw [hd2]; exact hx))))))
    have e3 := vals_of_shape I.val q q' hsh (fun x hx => hd' x (List.mem_append.mpr (Or.inr hx)))
    have hsm : ∀ Q, I.mem v (p.map (Step.val I.val) ++ Q) = I.mem v' (p'.map (Step.val I.val) ++ Q) :=
      (hsame v p v' p' hlit : (∀ Q, I.mem v (p.map (Step.val I.val) ++ Q) =
        I.mem v' (p'.map (Step.val I.val) ++ Q)) ↔ true = true).mpr rfl
    have hr' : r.path.map (Step.val I.val) = p.map (Step.val I.val) ++ q.map (Step.val I.val) := by
      rw [← e1, hq, ← List.map_append, List.take_append_drop]
    have hs' : s.path.map (Step.val I.val) = p'.map (Step.val I.val) ++ q'.map (Step.val I.val) := by
      rw [← e2, hq', ← List.map_append, List.take_append_drop]
    show I.val r.atom = I.val s.atom
    rw [hco r hr, hco s hs, hr', hs', hv1, hv2, hsm, e3]

/-! ## The statements -/

/-- `DerSolveExact`'s first part: a valuation of the problem is one the
solution gives. -/
theorem solve_complete : ∀ (ch : TheoryChoice) (reads : List Read) (ls : List Lit) (I : Interp),
    ReadsCoherent I reads →
    (∀ e, Lit.eq e ∈ ls → e.eval I.val = 0) →
    (∀ v p v' p', Lit.same v p v' p' true ∈ ls → (Lit.same v p v' p' true).holds I) →
    ∃ sol, solve ch reads ls = some sol ∧ sol.gives (litAtoms ls ++ readAtoms reads) I.val := by
  intro ch reads ls I hco heq hsame
  rw [solve_eq]
  obtain ⟨res, hres, hS⟩ := run_complete (litAtoms ls ++ readAtoms reads) ch _ (eqsOf ls)
    (links ls reads) (fun v => v = I.val) ⟨I.val, rfl⟩ (init_inv _)
    (fun e he => eq_atoms_in (mem_eqsOf.mp he)) (fun l hl => links_in hl)
    (fun v (hv : v = I.val) e he => by rw [hv]; exact heq e (mem_eqsOf.mp he))
    (fun l hl hd v (hv : v = I.val) => by
      rw [hv]
      exact links_sound hco hsame hl (fun d hd' => hd d hd' I.val rfl))
    (fun v _ => ⟨v, fun a _ => by rw [vals_init]⟩)
  obtain ⟨t, ht⟩ := hS I.val rfl
  exact ⟨res, hres, t, fun a ha => (ht a ha).trans (apply_var_eval res a t).symm⟩

/-- `DerSolveExact`'s second part: what a solution makes true, and its
parameters one to one. -/
theorem solve_some : ∀ (ch : TheoryChoice) (reads : List Read) (ls : List Lit) (sol : Sol),
    solve ch reads ls = some sol →
      (∀ (t : Atom → Int) (e : Affine), Lit.eq e ∈ ls →
        e.eval (fun a => (sol.apply (Affine.var a)).eval t) = 0) ∧
      (∀ l ∈ links ls reads, (∀ d ∈ l.diffs, sol.apply d = 0) → sol.apply l.eq = 0) ∧
      (∀ t t' : Atom → Int,
        (∀ a ∈ litAtoms ls ++ readAtoms reads,
          (sol.apply (Affine.var a)).eval t = (sol.apply (Affine.var a)).eval t') →
        ∀ q ∈ sol.params (litAtoms ls ++ readAtoms reads), t q = t' q) := by
  intro ch reads ls sol h
  rw [solve_eq] at h
  obtain ⟨hinv, hz, hl, _⟩ := run_some (litAtoms ls ++ readAtoms reads) ch _ _ _ sol h
    (init_inv _) (fun e he => eq_atoms_in (mem_eqsOf.mp he)) (fun l hl => links_in hl)
  refine ⟨fun t e he => ?_, hl, params_det hinv.2.2⟩
  rw [eval_apply_var, hz e (mem_eqsOf.mpr he), eval_zero]

/-- The larger problem's solution gives only valuations the smaller
problem's solution gives, and the smaller problem has one, where every literal
of the smaller is one of the larger's, in any order. -/
theorem solve_mono_sub (ch ch' : TheoryChoice) {reads rs : List Read} (hr : reads.Sublist rs) (ls ls' : List Lit)
    (hsub : ∀ l ∈ ls, l ∈ ls') (sol' : Sol) (h' : solve ch' rs ls' = some sol') :
    ∃ sol, solve ch reads ls = some sol ∧
      ∀ v, sol'.gives (litAtoms ls' ++ readAtoms rs) v →
        sol.gives (litAtoms ls ++ readAtoms reads) v := by
  rw [solve_eq] at h' ⊢
  obtain ⟨_, hz', hl', _⟩ := run_some (litAtoms ls' ++ readAtoms rs) ch' _ _ _
    sol' h' (init_inv _) (fun e he => eq_atoms_in (mem_eqsOf.mp he)) (fun l hl => links_in hl)
  obtain ⟨res, hres, hS⟩ := run_complete (litAtoms ls ++ readAtoms reads) ch _ (eqsOf ls)
    (links ls reads) (fun v => sol'.gives (litAtoms ls' ++ readAtoms rs) v)
    ⟨vals sol' (fun _ => 0), ⟨fun _ => 0, fun a _ => (apply_var_eval sol' a _).symm⟩⟩
    (init_inv _) (fun e he => eq_atoms_in (mem_eqsOf.mp he)) (fun l hl => links_in hl)
    (fun v hv e he => by
      obtain ⟨t, ht⟩ := hv
      have hmem : Lit.eq e ∈ ls' := hsub _ (mem_eqsOf.mp he)
      have he' : AtomsIn (litAtoms ls' ++ readAtoms rs) e := eq_atoms_in hmem
      rw [eval_on he' (fun a ha => (ht a ha).trans (apply_var_eval sol' a t)), ← apply_eval,
        hz' e (mem_eqsOf.mpr hmem), eval_zero])
    (fun l hl hd v hv => by
      have hl2 : l ∈ links ls' rs := links_mono hr hsub hl
      have hin := links_in hl2
      have hdz : ∀ d ∈ l.diffs, sol'.apply d = 0 := fun d hdd => by
        apply (Affine.eval_eq_zero_iff (Sol.apply_normal sol' d)).mp
        intro t
        rw [apply_eval]
        exact hd d hdd (vals sol' t) ⟨t, fun a _ => (apply_var_eval sol' a t).symm⟩
      have hez := hl' l hl2 hdz
      obtain ⟨t, ht⟩ := hv
      rw [eval_on hin.1 (fun a ha => (ht a ha).trans (apply_var_eval sol' a t)), ← apply_eval,
        hez, eval_zero])
    (fun v _ => ⟨v, fun a _ => by rw [vals_init]⟩)
  refine ⟨res, hres, fun v hv => ?_⟩
  obtain ⟨t, ht⟩ := hS v hv
  exact ⟨t, fun a ha => (ht a ha).trans (apply_var_eval res a t).symm⟩

/-- The larger problem's solution gives only valuations the smaller
problem's solution gives, and the smaller problem has one. -/
theorem solve_mono (ch ch' : TheoryChoice) (reads rs : List Read) (ls ms : List Lit) (sol' : Sol)
    (h' : solve ch' (reads ++ rs) (ls ++ ms) = some sol') :
    ∃ sol, solve ch reads ls = some sol ∧
      ∀ v, sol'.gives (litAtoms (ls ++ ms) ++ readAtoms (reads ++ rs)) v →
        sol.gives (litAtoms ls ++ readAtoms reads) v :=
  solve_mono_sub ch ch' (List.sublist_append_left reads rs) ls (ls ++ ms) (fun _ hl => List.mem_append_left _ hl) sol' h'

end Kernel.Der.SolveProof

namespace Kernel

open Der Der.SolveProof

/-- DER-1 step 3: the equalities alone are solved exactly, a run of
`solveWork` with no link. -/
theorem derSolveEqsExact : DerSolveEqsExact := by
  intro ch eqs
  have hA : ∀ e ∈ eqs, AtomsIn (atomsOfAll eqs) e := fun e he u hu =>
    List.mem_flatMap.mpr ⟨e, he, mem_atoms_of hu⟩
  have hsol : solveEqs ch eqs = solveWork ch ⟨[], freshAbove (atomsOfAll eqs)⟩ eqs [] := rfl
  have hnl : ∀ l ∈ ([] : List Link), LinkIn (atomsOfAll eqs) l := fun l hl => by simp at hl
  have hcomplete : ∀ v, (∀ e ∈ eqs, e.eval v = 0) →
      ∃ res, solveWork ch ⟨[], freshAbove (atomsOfAll eqs)⟩ eqs [] = some res ∧
        ∃ t, ∀ a ∈ atomsOfAll eqs, v a = vals res t a := by
    intro v hv
    obtain ⟨res, hres, hS⟩ := run_complete (atomsOfAll eqs) ch _ eqs [] (fun w => w = v) ⟨v, rfl⟩
      (init_inv _) hA hnl (fun w (hw : w = v) e he => by rw [hw]; exact hv e he)
      (fun l hl => by simp at hl) (fun w _ => ⟨w, fun a _ => by rw [vals_init]⟩)
    exact ⟨res, hres, hS v rfl⟩
  constructor
  · constructor
    · intro h ⟨v, hv⟩
      obtain ⟨res, hres, _⟩ := hcomplete v hv
      rw [hsol, hres] at h
      cases h
    · intro h
      cases hs : solveEqs ch eqs with
      | none => rfl
      | some sol =>
        exfalso
        rw [hsol] at hs
        obtain ⟨_, hz, _, _⟩ := run_some (atomsOfAll eqs) ch _ eqs [] sol hs (init_inv _) hA hnl
        exact h ⟨vals sol (fun _ => 0), fun e he => by rw [← apply_eval, hz e he, eval_zero]⟩
  · intro sol hs
    rw [hsol] at hs
    obtain ⟨hinv, hz, _, _⟩ := run_some (atomsOfAll eqs) ch _ eqs [] sol hs (init_inv _) hA hnl
    refine ⟨fun t e he => ?_, fun v hv => ?_, params_det hinv.2.2⟩
    · rw [eval_apply_var, hz e he, eval_zero]
    · obtain ⟨res, hres, t, ht⟩ := hcomplete v hv
      rw [hs] at hres
      cases hres
      exact ⟨t, fun a ha => (ht a ha).trans (apply_var_eval _ a t).symm⟩

/-- DER-1 step 3: the solving with reads made one value is exact. -/
theorem derSolveExact : DerSolveExact := by
  refine ⟨solve_complete, solve_some, ?_, ?_⟩
  · intro ch ch' reads rs ls ms h
    cases h' : solve ch' (reads ++ rs) (ls ++ ms) with
    | none => rfl
    | some sol' =>
      obtain ⟨sol, hs, _⟩ := solve_mono ch ch' reads rs ls ms sol' h'
      rw [h] at hs
      cases hs
  · intro ch ch' reads rs ls ms sol sol' h h' v hv
    obtain ⟨sol2, hs, hg⟩ := solve_mono ch ch' reads rs ls ms sol' h'
    rw [h] at hs
    cases hs
    exact hg v hv

end Kernel
