import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationStatements

/-!
# The proofs of DER-1's integer solving

The proofs of `DerSolveEqsExact` and `DerSolveExact`: the theory step's
integer solving is exact, alone and with the reads it makes one value.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises; it takes none.

The route: one step of `reduceEq` writes an atom `x` of the equality over the
parameters left and, unless its coefficient is `1` or `-1`, a new parameter;
the solutions the new solution gives are those the old one gives that make
the equality true (`reduceEq_spec`), each parameter of the new solution is
determined by the values it gives the problem's atoms, and the sum of the
absolute values of the coefficients falls, so the step never gives up on an
equality that has a solution. Along a run of `solveWork`, every equality and
every link fired is zero at the end (`solveWork_some`), and a set of
valuations that makes the equalities true and each link whose differences
vanish on the whole set one value stays inside what the run gives
(`solveWork_complete`): a larger problem's solutions are such a set for a
smaller one, which gives the two monotonicity parts of `DerSolveExact`.
-/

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
    · rw [takeNthWhere, if_pos hc] at h
      simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1, fun y => List.mem_cons⟩
    · rw [takeNthWhere, if_neg hc] at h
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
    · exact ⟨a, rest, by simp, by rw [takeNthWhere, if_pos hc]⟩
    · have hk : (if p a then k - 1 else k) < (rest.filter p).length := by
        by_cases hpa : p a = true
        · have hk0 : k ≠ 0 := by
            intro h0
            apply hc
            simp [hpa, h0]
          rw [List.filter_cons_of_pos hpa, List.length_cons] at h
          rw [if_pos hpa]
          omega
        · rw [List.filter_cons_of_neg hpa] at h
          rw [if_neg hpa]
          exact h
      obtain ⟨x, r, hr, he⟩ := takeNthWhere_isSome p _ rest hk
      refine ⟨x, a :: r, by simp only [List.length_cons]; omega, ?_⟩
      rw [takeNthWhere, if_neg hc, he]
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
    rcases mem_dedup_foldl rest _ x h with h | h
    · by_cases hc : acc.contains a = true
      · rw [if_pos hc] at h
        exact Or.inl h
      · rw [if_neg hc] at h
        rcases List.mem_append.mp h with h | h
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
  unfold Nat.min
  split <;> omega

theorem nmax_cases (a b : Nat) : (Nat.max a b = b ∧ a ≤ b) ∨ (Nat.max a b = a ∧ b < a) := by
  unfold Nat.max
  split <;> omega

theorem foldl_max_ge : ∀ (l : List Atom) (m : Nat),
    m ≤ l.foldl (fun m a => Nat.max m (a + 1)) m ∧
      ∀ a ∈ l, a < l.foldl (fun m a => Nat.max m (a + 1)) m
  | [], m => ⟨Nat.le_refl m, fun a h => by simp at h⟩
  | b :: rest, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge rest (Nat.max m (b + 1))
    simp only [List.foldl_cons]
    have hm := nmax_cases m (b + 1)
    refine ⟨by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with h | h
    · rw [h]; omega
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

theorem ediv_eq (a b : Int) : Int.ediv a b = a / b := rfl

theorem emod_eq (a b : Int) : Int.emod a b = a % b := rfl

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
    · rw [dropZero, if_pos h, terms_dropZero v rest, Affine.terms_cons, h, Int.zero_mul,
        Int.zero_add]
    · rw [dropZero, if_neg h, Affine.terms_cons, Affine.terms_cons, terms_dropZero v rest]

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

theorem terms_map_add (v : Atom → Int) (f g : Atom × Int → Int) : ∀ l : List (Atom × Int),
    Affine.terms v (l.map (fun u => (u.1, f u + g u))) =
      Affine.terms v (l.map (fun u => (u.1, f u))) + Affine.terms v (l.map (fun u => (u.1, g u)))
  | [] => rfl
  | u :: rest => by
    simp only [List.map_cons, Affine.terms_cons]
    rw [terms_map_add v f g rest, Int.add_mul]
    omega

theorem terms_ext (v : Atom → Int) (f g : Atom × Int → Int) : ∀ l : List (Atom × Int),
    (∀ u ∈ l, f u = g u) →
      Affine.terms v (l.map (fun u => (u.1, f u))) = Affine.terms v (l.map (fun u => (u.1, g u)))
  | [], _ => rfl
  | u :: rest, h => by
    simp only [List.map_cons, Affine.terms_cons]
    rw [h u List.mem_cons_self, terms_ext v f g rest (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem terms_self (v : Atom → Int) : ∀ l : List (Atom × Int),
    Affine.terms v (l.map (fun u => (u.1, u.2))) = Affine.terms v l
  | [] => rfl
  | u :: rest => by
    simp only [List.map_cons, Affine.terms_cons]
    rw [terms_self v rest]

/-- The terms keep their sum where the valuation is changed only off their
atoms. -/
theorem terms_upd (v : Atom → Int) (x : Atom) (z : Int) (l : List (Atom × Int))
    (h : ∀ u ∈ l, u.1 ≠ x) : Affine.terms (upd v x z) l = Affine.terms v l :=
  terms_congr _ _ l (fun u hu => upd_ne v x z (h u hu))

/-! ### Coefficients -/

theorem cf_of_mem : ∀ {l : List (Atom × Int)}, l.Pairwise (fun a b => a.1 < b.1) →
    ∀ {u : Atom × Int}, u ∈ l → Affine.cf l u.1 = u.2
  | [], _, _, h => by simp at h
  | w :: rest, hp, u, hu => by
    rw [List.pairwise_cons] at hp
    unfold Affine.cf
    rw [Affine.terms_cons]
    rcases List.mem_cons.mp hu with h | h
    · subst h
      have h0 : Affine.terms (fun y => if y = u.1 then 1 else 0) rest = 0 :=
        Affine.cf_of_not_key rest u.1 (fun v hv => (Nat.ne_of_lt (hp.1 v hv)).symm)
      rw [h0]
      simp
    · have hne : w.1 ≠ u.1 := Nat.ne_of_lt (hp.1 u h)
      have h1 : Affine.terms (fun y => if y = u.1 then 1 else 0) rest = u.2 := cf_of_mem hp.2 h
      rw [h1]
      simp [hne]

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
      simp [Sol.lookup, Sol.assign, List.find?]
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
  dsimp only at hw
  by_cases h : u.1 = x
  · have e : (if (u.1 == x) = true then r else Affine.var u.1) = r := if_pos (by simp [h])
    rw [e] at hw
    exact hr w hw
  · have e : (if (u.1 == x) = true then r else Affine.var u.1) = Affine.var u.1 :=
      if_neg (by simp [h])
    rw [e] at hw
    simp only [Affine.var, List.mem_singleton] at hw
    rw [hw]
    exact hp u hu h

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
  rw [reduceEq_eq, if_pos h']

theorem reduceEq_ndvd (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) ≠ 0) : reduceEq ch sol e = none := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simpa using hg
  rw [reduceEq_eq, if_neg h1, if_pos h2]

theorem reduceEq_unit (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (hm : (red e).minAbs = 1) :
    reduceEq ch sol e = some (sol.assign (pivotOf ch (red e))
      (unitRhs (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))))) := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : ¬ (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simp [hg]
  have h3 : ((red e).minAbs == 1) = true := by simp [hm]
  rw [reduceEq_eq, if_neg h1, if_neg h2, if_pos h3]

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
  rw [reduceEq_eq, if_neg h1, if_neg h2, if_neg h3, below, dif_pos hlt]

theorem reduceEq_more_ge (ch : TheoryChoice) (sol : Sol) {e : Affine} (h : e.coeffs ≠ [])
    (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (hm : (red e).minAbs ≠ 1)
    (hge : ¬ ((red e).substAtom (pivotOf ch (red e))
      (rhsOf (red e) (pivotOf ch (red e)) ((red e).coeff (pivotOf ch (red e))) sol.next)).sumAbs <
        e.sumAbs) :
    reduceEq ch sol e = none := by
  have h1 : ¬ (e.coeffs.isEmpty = true) := by simpa using h
  have h2 : ¬ (Int.emod e.const (e.gcdCoeffs : Int) != 0) = true := by simp [hg]
  have h3 : ¬ ((red e).minAbs == 1) = true := by simp [hm]
  rw [reduceEq_eq, if_neg h1, if_neg h2, if_neg h3, below, dif_neg hge]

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
  Affine.divExact_normal hn (fun t ht => Affine.gcdCoeffs_dvd ht)

/-- The equality is its divided form times the divisor. -/
theorem eval_red {e : Affine} (hg : Int.emod e.const (e.gcdCoeffs : Int) = 0) (v : Atom → Int) :
    e.eval v = (red e).eval v * (e.gcdCoeffs : Int) :=
  (Affine.eval_divExact v e _ (Int.dvd_of_emod_eq_zero hg)
    (fun t ht => Affine.gcdCoeffs_dvd ht)).symm

theorem red_atoms (e : Affine) (P : Atom → Prop) (h : ∀ u ∈ e.coeffs, P u.1) :
    ∀ u ∈ (red e).coeffs, P u.1 := by
  intro u hu
  rw [red_coeffs] at hu
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
  exact h w hw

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

end Kernel.Der.SolveProof