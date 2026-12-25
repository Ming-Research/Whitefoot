import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationProof.Solve
import Whitefoot.DerivationProof.FM
import Whitefoot.DerivationProof.Theory
import Whitefoot.DerivationProof.Decide
import Whitefoot.DerivationStatements

/-!
# The proof that the derivation's outcome is the same under every strategy

The proof of `DerChoiceFree` (#840): the order of splits and probes, and the
theory step's choices, do not change a problem's outcome. It is an
implication from the three statements of the theory step over sets of
literals, `DerTheorySetMonotone`, `DerSolvedSetMonotone` and
`DerInertLiterals` (`derChoiceFree_of`); it does not read
`Problem.WellFormed`. `research/investigations/spec-redesign/DER-1-ORDER.md`,
"What a proof of `DerChoiceFree` needs under mode 6", sketches the route, and
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names the statements this file may take as premises.

The route, in the sections below:

- Under the premises, whether literals are contradictory, and what the
  solutions fix, depend only on the set of literals and grow with it, under
  every choice of the theory step; so do a branch's near atoms, which are its
  literals' and a set fixed for the problem, the pairs of reads open at the
  root being the same under every choice.
- Every branch a decision reaches from the root tracks it (`Tracks`): each
  join choice is a root choice with the cases probing at some of its
  literals left, each root choice is there or decided, and each fact or
  instance is pending or asserted. Settling ends where a round changes
  nothing (`Settled`): each near choice has every case consistent and not
  one case, and no pending premise is entailed.
- Reflection (`reflect_settle`): a branch of another strategy whose literals
  are among those of a settled branch `L` that is not closed (`Base`), and of
  literals `L`'s solutions already decide (`Fixed`), stays so as it settles,
  and is not closed. At the root this makes both strategies settle to one set
  of literals and one set of undecided joins (`undecided_same`).
- The walk (`walk`): an open leaf `L` of one strategy's tree (`open_leaf`,
  `Leaf`) gives an open leaf of the other's, taking at each split the case `L`
  took or a case `L`'s solutions decide (`pick`), so neither strategy closes
  every branch unless the other does (`allClosed_imp`). A pair of reads open
  at a branch is open at the root (`pair_open_root`), so its cases name only
  near values, and the disequalities of `L`'s literals are items (`NO`).
-/

namespace Kernel.Der.Order

/-- The premises: the three statements of the theory step over sets. -/
structure Prem : Prop where
  set : DerTheorySetMonotone
  sol : DerSolvedSetMonotone
  inert : DerInertLiterals

/-! ## Lists -/

theorem takeAt_split {α : Type} (l : List α) :
    ∀ (i : Nat) (x : α) (r : List α) (h : r.length < l.length),
      takeAt l i = some (x, ⟨r, h⟩) → ∃ l1 l2, l = l1 ++ x :: l2 ∧ r = l1 ++ l2 := by
  induction l with
  | nil => intro i x r h ht; simp [takeAt] at ht
  | cons a rest ih =>
    intro i x r h ht
    cases i with
    | zero =>
      simp only [takeAt, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨[], rest, rfl, rfl⟩
    | succ i =>
      rcases hr : takeAt rest i with _ | ⟨x', r', h'⟩
      · simp [takeAt, hr] at ht
      · simp only [takeAt, hr, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨l1, l2, h1, h2⟩ := ih i x' r' h' hr
        exact ⟨a :: l1, l2, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem takeNthWhere_split {α : Type} (p : α → Bool) (l : List α) :
    ∀ (k : Nat) (x : α) (r : List α) (h : r.length < l.length),
      takeNthWhere p k l = some (x, ⟨r, h⟩) → ∃ l1 l2, l = l1 ++ x :: l2 ∧ r = l1 ++ l2 := by
  induction l with
  | nil => intro k x r h ht; simp [takeNthWhere] at ht
  | cons a rest ih =>
    intro k x r h ht
    by_cases hc : (p a && k == 0) = true
    · rw [takeNthWhere, ite_eq_left hc] at ht
      simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨[], rest, rfl, rfl⟩
    · rw [takeNthWhere, ite_eq_right hc] at ht
      rcases hr : takeNthWhere p (if p a then k - 1 else k) rest with _ | ⟨x', r', h'⟩
      · rw [hr] at ht
        simp at ht
      · rw [hr] at ht
        simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        obtain ⟨l1, l2, h1, h2⟩ := ih _ x' r' h' hr
        exact ⟨a :: l1, l2, by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- `takeNthWhere` gives none only where at most `k` elements hold of the
predicate. -/
theorem takeNthWhere_none {α : Type} (p : α → Bool) (l : List α) :
    ∀ (k : Nat), takeNthWhere p k l = none → (l.filter p).length ≤ k := by
  induction l with
  | nil => intro k _; simp
  | cons a rest ih =>
    intro k ht
    by_cases hc : (p a && k == 0) = true
    · rw [takeNthWhere, ite_eq_left hc] at ht
      cases ht
    · rw [takeNthWhere, ite_eq_right hc] at ht
      rcases hr : takeNthWhere p (if p a then k - 1 else k) rest with _ | ⟨x', r', h'⟩
      · have h1 := ih _ hr
        by_cases hp : p a = true
        · rw [List.filter_cons_of_pos hp, List.length_cons]
          rw [ite_eq_left hp] at h1
          have hk : k ≠ 0 := by
            intro hk0
            apply hc
            simp [hp, hk0]
          omega
        · rw [List.filter_cons_of_neg hp]
          rw [ite_eq_right hp] at h1
          exact h1
      · rw [hr] at ht
        simp at ht

theorem mem_mid {α : Type} {x y : α} {A l1 l2 : List α} :
    x ∈ A ++ (l1 ++ y :: l2) ↔ x ∈ A ++ y :: (l1 ++ l2) := by
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | (h | (h | h)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | (h | (h | h)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem mem_cons_mid {α : Type} {x y : α} {A B : List α} :
    x ∈ A ++ y :: B ↔ x = y ∨ x ∈ A ++ B := by
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem length_ne_one {α : Type} {l : List α} (h : ∀ x, l ≠ [x]) : l.length ≠ 1 := by
  intro hl
  rcases l with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp at hl
  · exact h x rfl
  · simp at hl

theorem filter_single {α : Type} (p : α → Bool) (x : α) :
    [x].filter p = [] ∨ [x].filter p = [x] := by
  by_cases h : p x = true
  · exact Or.inr (List.filter_cons_of_pos h)
  · exact Or.inl (List.filter_cons_of_neg h)

/-! ## Expressions -/

theorem foldl_keys (P : Atom → Prop) :
    ∀ (q l : List (Atom × Int)), (∀ u ∈ l, P u.1) → (∀ u ∈ q, P u.1) →
      ∀ t ∈ q.foldl (fun acc t => Affine.addTerm acc t.1 t.2) l, P t.1
  | [], _, hl, _ => hl
  | u :: q, l, hl, hq => by
    rw [List.foldl_cons]
    exact foldl_keys P q _ (Affine.addTerm_keys P l u.1 u.2 (hq u List.mem_cons_self) hl)
      (fun v hv => hq v (List.mem_cons_of_mem _ hv))

theorem atoms_add (p q : Affine) : ∀ a ∈ (Affine.add p q).atoms, a ∈ p.atoms ∨ a ∈ q.atoms := by
  intro a ha
  unfold Affine.atoms at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact foldl_keys (fun x => x ∈ p.atoms ∨ x ∈ q.atoms) q.coeffs p.coeffs
    (fun u hu => Or.inl (List.mem_map_of_mem hu)) (fun u hu => Or.inr (List.mem_map_of_mem hu)) t ht

theorem atoms_scale (k : Int) (p : Affine) : ∀ a ∈ (Affine.scale k p).atoms, a ∈ p.atoms := by
  intro a ha
  unfold Affine.atoms at ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  unfold Affine.scale at ht
  split at ht
  · simp [Affine.ofConst] at ht
  · dsimp only at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    unfold Affine.atoms
    exact List.mem_map.2 ⟨u, hu, rfl⟩

theorem atoms_ofConst (k : Int) : ∀ a ∈ (Affine.ofConst k).atoms, False := by
  intro a ha
  simp [Affine.atoms, Affine.ofConst] at ha

/-- The atoms of a sum and a difference are among the operands' atoms. -/
theorem atoms_add_in {p q : Affine} {A : List Atom} (hp : ∀ a ∈ p.atoms, a ∈ A)
    (hq : ∀ a ∈ q.atoms, a ∈ A) : ∀ a ∈ (p + q).atoms, a ∈ A := by
  intro a ha
  rcases atoms_add p q a ha with h | h
  · exact hp a h
  · exact hq a h

theorem atoms_sub_in {p q : Affine} {A : List Atom} (hp : ∀ a ∈ p.atoms, a ∈ A)
    (hq : ∀ a ∈ q.atoms, a ∈ A) : ∀ a ∈ (p - q).atoms, a ∈ A := by
  intro a ha
  rcases atoms_add p (Affine.scale (-1) q) a ha with h | h
  · exact hp a h
  · exact hq a (atoms_scale (-1) q a h)

theorem atoms_const_in (k : Int) {A : List Atom} : ∀ a ∈ (Affine.ofConst k).atoms, a ∈ A :=
  fun a ha => (atoms_ofConst k a ha).elim

theorem atoms_one_in {A : List Atom} : ∀ a ∈ (1 : Affine).atoms, a ∈ A := atoms_const_in 1

theorem atoms_zero_in {A : List Atom} : ∀ a ∈ (0 : Affine).atoms, a ∈ A := atoms_const_in 0

/-! ## Expressions written over the parameters -/

theorem apply_eval_add (sol : Sol) (p q : Affine) (t : Atom → Int) :
    (sol.apply (p + q)).eval t = (sol.apply p).eval t + (sol.apply q).eval t := by
  rw [Sol.eval_apply, Sol.eval_apply, Sol.eval_apply, Affine.add_def, Affine.eval_add]

theorem apply_eval_sub (sol : Sol) (p q : Affine) (t : Atom → Int) :
    (sol.apply (p - q)).eval t = (sol.apply p).eval t - (sol.apply q).eval t := by
  rw [Sol.eval_apply, Sol.eval_apply, Sol.eval_apply, Affine.sub_def, Affine.eval_sub]

theorem apply_eval_const (sol : Sol) (k : Int) (t : Atom → Int) :
    (sol.apply (Affine.ofConst k)).eval t = k := by
  rw [Sol.eval_apply, Affine.eval_ofConst]

theorem apply_eval_one (sol : Sol) (t : Atom → Int) : (sol.apply 1).eval t = 1 := by
  rw [Affine.one_def, apply_eval_const]

theorem apply_eval_zero (sol : Sol) (t : Atom → Int) : (sol.apply 0).eval t = 0 := by
  rw [Affine.zero_def, apply_eval_const]

theorem apply_eq_iff (sol : Sol) (p q : Affine) :
    sol.apply p = sol.apply q ↔ ∀ t, (sol.apply p).eval t = (sol.apply q).eval t :=
  (Affine.eval_eq_iff (Sol.apply_normal sol p) (Sol.apply_normal sol q)).symm

theorem apply_zero_iff (sol : Sol) (p : Affine) :
    sol.apply p = 0 ↔ ∀ t, (sol.apply p).eval t = 0 :=
  (Affine.eval_eq_zero_iff (Sol.apply_normal sol p)).symm

theorem apply_sub_zero (sol : Sol) (p q : Affine) :
    sol.apply (p - q) = 0 ↔ sol.apply p = sol.apply q := by
  rw [apply_zero_iff, apply_eq_iff]
  constructor
  · intro h t
    have := h t
    rw [apply_eval_sub] at this
    omega
  · intro h t
    rw [apply_eval_sub, h t]
    omega

/-- An expression written over the parameters whose value is `k` at every
parameter vector is the constant `k`. -/
theorem const_of_eval {sol : Sol} {p : Affine} {k : Int} (h : ∀ t, (sol.apply p).eval t = k) :
    (sol.apply p).isConst = true ∧ (sol.apply p).const = k := by
  have hc : (sol.apply p).isConst = true :=
    (Sol.apply_isConst sol p).2 (fun v w => by rw [h v, h w])
  exact ⟨hc, by rw [← TheoryProof.eval_of_isConst hc (fun _ => 0), h]⟩

theorem eval_of_const {sol : Sol} {p : Affine} (h : (sol.apply p).isConst = true) (t : Atom → Int) :
    (sol.apply p).eval t = (sol.apply p).const :=
  TheoryProof.eval_of_isConst h t

theorem eq_zero_of_const {p : Affine} (h1 : p.isConst = true) (h2 : p.const = 0) : p = 0 := by
  rcases p with ⟨k, l⟩
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons _ _ => simp [Affine.isConst] at h1
  dsimp only at h2
  subst hl
  subst h2
  rfl

theorem sameUpToSign_iff (sol : Sol) (e d : Affine) :
    sameUpToSign sol e d = true ↔ sol.apply e = sol.apply d ∨ sol.apply e = sol.apply (0 - d) := by
  unfold sameUpToSign
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

/-- Two expressions the solutions write alike, or one as the other's
negation: their values at each parameter vector. -/
theorem sign_eval {sol : Sol} {e d : Affine}
    (h : sol.apply e = sol.apply d ∨ sol.apply e = sol.apply (0 - d)) :
    (∀ t, (sol.apply e).eval t = (sol.apply d).eval t) ∨
      (∀ t, (sol.apply e).eval t = - (sol.apply d).eval t) := by
  rcases h with h | h
  · exact Or.inl (fun t => by rw [h])
  · refine Or.inr (fun t => ?_)
    rw [h, apply_eval_sub, apply_eval_zero]
    omega

/-! ## What the solutions fix as literals are added -/

/-- Every expression over the atoms `A` that `sol` fixes at zero, or at a
constant, `sol'` fixes the same way. -/
def Finer (sol sol' : Sol) (A : List Atom) : Prop :=
  ∀ e : Affine, (∀ a ∈ e.atoms, a ∈ A) →
    (sol.apply e = 0 → sol'.apply e = 0) ∧
    ((sol.apply e).isConst = true →
      (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const)

theorem finer_of (H : Prem) {ch ch' : TheoryChoice} {reads : List Read} {ls ls' : List Lit}
    {sol sol' : Sol} (hs : solve ch reads ls = some sol) (hs' : solve ch' reads ls' = some sol')
    (hsub : ∀ l ∈ ls, l ∈ ls') : Finer sol sol' (litAtoms ls ++ readAtoms reads) :=
  (H.sol ch ch' reads ls ls' hsub).2 sol sol' hs hs'

theorem Finer.mono {sol sol' : Sol} {A A' : List Atom} (h : Finer sol sol' A)
    (hA : ∀ a ∈ A', a ∈ A) : Finer sol sol' A' :=
  fun e he => h e (fun a ha => hA a (he a ha))

theorem Finer.zero {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (h0 : sol.apply e = 0) : sol'.apply e = 0 :=
  (h e he).1 h0

theorem Finer.nonzero {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (h0 : sol'.apply e ≠ 0) : sol.apply e ≠ 0 :=
  fun h1 => h0 (h.zero he h1)

theorem Finer.const {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hk : (sol.apply e).isConst = true) :
    (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const :=
  (h e he).2 hk

/-- Two expressions the solutions write alike are written alike by finer
solutions. -/
theorem Finer.same {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e d : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hd : ∀ a ∈ d.atoms, a ∈ A) (hed : sol.apply e = sol.apply d) :
    sol'.apply e = sol'.apply d :=
  (apply_sub_zero sol' e d).1 (h.zero (atoms_sub_in he hd) ((apply_sub_zero sol e d).2 hed))

theorem Finer.sign {sol sol' : Sol} {A : List Atom} (h : Finer sol sol' A) {e d : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ A) (hd : ∀ a ∈ d.atoms, a ∈ A)
    (hed : sol.apply e = sol.apply d ∨ sol.apply e = sol.apply (0 - d)) :
    sol'.apply e = sol'.apply d ∨ sol'.apply e = sol'.apply (0 - d) := by
  rcases hed with hed | hed
  · exact Or.inl (h.same he hd hed)
  · exact Or.inr (h.same he (atoms_sub_in atoms_zero_in hd) hed)

/-! ## The theory step's tests -/

theorem theory_of_ne {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} (he : Lit.ne e ∈ ls) (h0 : sol.apply e = 0) :
    theory ch reads ls = true :=
  (TheoryProof.theory_eq_true derFMDecidesRational hs).2
    (Or.inr (Or.inr (Or.inl ⟨e, he, beq_iff_eq.2 h0⟩)))

theorem theory_of_le {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} (he : Lit.le e ∈ ls)
    (hk : (sol.apply e).isConst = true) (hp : 0 < (sol.apply e).const) :
    theory ch reads ls = true := by
  refine (TheoryProof.theory_eq_true derFMDecidesRational hs).2
    (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
  rintro ⟨x, d, hd, hall⟩
  have h1 := hall e he
  have hc : (sol.apply e).coeffs = [] := by
    cases h : (sol.apply e).coeffs with
    | nil => rfl
    | cons _ _ => simp [Affine.isConst, h] at hk
  rw [TheoryProof.strictRow_nil hc, Affine.evalScaled_eq, hc, Affine.terms_nil, Int.add_zero] at h1
  exact Int.not_le.2 (Int.mul_pos hp hd) h1

theorem theory_of_excl {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} {s : List Int} (he : Lit.excl e s ∈ ls)
    (hk : (sol.apply e).isConst = true) (hm : (sol.apply e).const ∈ s) :
    theory ch reads ls = true :=
  (TheoryProof.theory_eq_true derFMDecidesRational hs).2
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, s, he, hk, List.contains_iff_mem.2 hm⟩))))

/-- The solutions make every equality literal zero. -/
theorem zero_of_eq {ch : TheoryChoice} {reads : List Read} {ls : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) {e : Affine} (he : Lit.eq e ∈ ls) : sol.apply e = 0 := by
  rw [apply_zero_iff]
  intro t
  rw [TheoryProof.eval_apply_solVal]
  exact (derSolveExact.2.1 ch reads ls sol hs).1 t e he

/-- A disequality or bound that finer solutions make zero, or the constant
`1`, makes the larger list contradictory: an expression held apart from zero
by `sol` is zero at `sol'` only where the theory step finds the literals of
`sol'` contradictory. -/
theorem heldApart_zero {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A)
    {ls ls' : List Lit} (hsub : ∀ l ∈ ls, l ∈ ls') (hA : ∀ a ∈ litAtoms ls, a ∈ A)
    {ch : TheoryChoice} {reads : List Read} (hs : solve ch reads ls' = some sol')
    {d : Affine} (hd : ∀ a ∈ d.atoms, a ∈ A) (hne : sol.apply d ≠ 0)
    (hh : heldApart sol ls d = true) (h0 : sol'.apply d = 0) : theory ch reads ls' = true := by
  unfold heldApart at hh
  rcases Bool.or_eq_true_iff.1 hh with hk | hany
  · exfalso
    obtain ⟨_, hc⟩ := hF.const hd hk
    rw [h0] at hc
    exact hne (eq_zero_of_const hk (by rw [← hc]; rfl))
  · obtain ⟨l, hl, hm⟩ := List.any_eq_true.1 hany
    have hlA : ∀ a ∈ l.atoms, a ∈ A := fun a ha =>
      hA a (List.mem_flatMap.2 ⟨l, hl, ha⟩)
    cases l with
    | ne e =>
      have hs1 := hF.sign hlA hd ((sameUpToSign_iff sol e d).1 hm)
      refine theory_of_ne hs (hsub _ hl) ?_
      rw [apply_zero_iff]
      intro t
      rcases sign_eval hs1 with h2 | h2
      · have h3 := h2 t
        rw [h0, Affine.zero_def, Affine.eval_ofConst] at h3
        omega
      · have h3 := h2 t
        rw [h0, Affine.zero_def, Affine.eval_ofConst] at h3
        omega
    | le e =>
      have he1 : ∀ a ∈ (e - 1).atoms, a ∈ A := atoms_sub_in hlA atoms_one_in
      have hs1 := hF.sign he1 hd ((sameUpToSign_iff sol (e - 1) d).1 hm)
      have hv : ∀ t, (sol'.apply e).eval t = 1 := by
        intro t
        have h3 : (sol'.apply (e - 1)).eval t = 0 := by
          rcases sign_eval hs1 with h2 | h2
          · have h4 := h2 t
            rw [h0, Affine.zero_def, Affine.eval_ofConst] at h4
            omega
          · have h4 := h2 t
            rw [h0, Affine.zero_def, Affine.eval_ofConst] at h4
            omega
        rw [apply_eval_sub, apply_eval_one] at h3
        omega
      obtain ⟨hk, hc⟩ := const_of_eval hv
      exact theory_of_le hs (hsub _ hl) hk (by rw [hc]; decide)
    | _ => simp at hm

/-- A difference held apart by some literals is held apart by more. -/
theorem heldApart_more {sol : Sol} {ls ls' : List Lit} (hsub : ∀ l ∈ ls, l ∈ ls') {d : Affine}
    (hh : heldApart sol ls d = true) : heldApart sol ls' d = true := by
  unfold heldApart at hh ⊢
  rcases Bool.or_eq_true_iff.1 hh with hk | hany
  · rw [hk, Bool.true_or]
  · obtain ⟨l, hl, hm⟩ := List.any_eq_true.1 hany
    exact Bool.or_eq_true_iff.2 (Or.inr (List.any_eq_true.2 ⟨l, hsub l hl, hm⟩))

/-- A difference held apart by coarser solutions is held apart by finer
ones, where they do not make it zero. -/
theorem heldApart_lift {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A)
    {ls ls' : List Lit} (hsub : ∀ l ∈ ls, l ∈ ls') (hA : ∀ a ∈ litAtoms ls, a ∈ A)
    {d : Affine} (hd : ∀ a ∈ d.atoms, a ∈ A) (hh : heldApart sol ls d = true) :
    heldApart sol' ls' d = true := by
  unfold heldApart at hh ⊢
  rcases Bool.or_eq_true_iff.1 hh with hk | hany
  · rw [(hF.const hd hk).1, Bool.true_or]
  · obtain ⟨l, hl, hm⟩ := List.any_eq_true.1 hany
    have hlA : ∀ a ∈ l.atoms, a ∈ A := fun a ha =>
      hA a (List.mem_flatMap.2 ⟨l, hl, ha⟩)
    refine Bool.or_eq_true_iff.2 (Or.inr (List.any_eq_true.2 ⟨l, hsub l hl, ?_⟩))
    cases l with
    | ne e =>
      exact (sameUpToSign_iff sol' e d).2 (hF.sign hlA hd ((sameUpToSign_iff sol e d).1 hm))
    | le e =>
      exact (sameUpToSign_iff sol' (e - 1) d).2
        (hF.sign (atoms_sub_in hlA atoms_one_in) hd ((sameUpToSign_iff sol (e - 1) d).1 hm))
    | _ => simp at hm

/-! ## Two strategies' contexts -/

/-- What the contexts of two strategies share: the reads, bounds, instances
and definitions, and, as sets, the atoms of the pairs of reads open at the
root. -/
structure Alike (c c' : Ctx) : Prop where
  reads : c'.reads = c.reads
  bounds : c'.bounds = c.bounds
  insts : c'.insts = c.insts
  defs : c'.defs = c.defs
  pairs : ∀ a ∈ c'.rootPairs, a ∈ c.rootPairs

theorem alike_refl (c : Ctx) : Alike c c := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem append_sub {α : Type} {a b b' : List α} (h : ∀ x ∈ b, x ∈ b') :
    ∀ x ∈ a ++ b, x ∈ a ++ b' := by
  intro x hx
  rcases List.mem_append.1 hx with h1 | h1
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (h x h1)

theorem sub_append_left {α : Type} {a b c : List α} (h : ∀ x ∈ a, x ∈ c) :
    ∀ x ∈ a ++ b, x ∈ c ++ b := by
  intro x hx
  rcases List.mem_append.1 hx with h1 | h1
  · exact List.mem_append_left _ (h x h1)
  · exact List.mem_append_right _ h1

/-- Contradiction depends on the set of literals and grows with it, under any
choice of the theory step. -/
theorem contra_sub (H : Prem) {c c' : Ctx} (hA : Alike c c') {ls ls' : List Lit}
    (h : ∀ l ∈ ls, l ∈ ls') (hc : c'.contra ls = true) : c.contra ls' = true := by
  unfold Ctx.contra at hc ⊢
  rw [hA.reads, hA.bounds] at hc
  exact H.set _ _ _ _ _ (append_sub h) hc

theorem live_of_sub (H : Prem) {c : Ctx} {ls cs : List Lit} (hc : c.contra ls = false)
    (h : ∀ l ∈ cs, l ∈ ls) : c.contra (ls ++ cs) = false := by
  cases h1 : c.contra (ls ++ cs)
  · rfl
  · have h2 := contra_sub H (alike_refl c) (fun l hl => by
      rcases List.mem_append.1 hl with h3 | h3
      · exact h3
      · exact h l h3) h1
    rw [hc] at h2
    cases h2

theorem entails_sub (H : Prem) {c c' : Ctx} (hA : Alike c c') {ls ls' : List Lit}
    (h : ∀ l ∈ ls, l ∈ ls') {q : Lit} (he : c'.entails ls q = true) : c.entails ls' q = true := by
  unfold Ctx.entails at he ⊢
  rw [List.all_eq_true] at he ⊢
  intro w hw
  exact contra_sub H hA (sub_append_left h) (he w hw)

/-- Filtering cases by consistency with more literals after fewer is
filtering by the more. -/
theorem filter_filter_live {c c' : Ctx} {S S' : List Lit}
    (himp : ∀ cs, c'.contra (S ++ cs) = true → c.contra (S' ++ cs) = true)
    (l : List (List Lit)) :
    (l.filter (fun cs => !c'.contra (S ++ cs))).filter (fun cs => !c.contra (S' ++ cs)) =
      l.filter (fun cs => !c.contra (S' ++ cs)) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro cs _
  cases h1 : c.contra (S' ++ cs)
  · have h2 : c'.contra (S ++ cs) = false := by
      cases h3 : c'.contra (S ++ cs)
      · rfl
      · have h4 := himp cs h3
        rw [h1] at h4
        cases h4
    simp [h2]
  · simp

/-! ## Near atoms -/

/-- The near atoms of a branch with the literals `ls` (`Ctx.nearAtoms`). -/
def nearSet (c : Ctx) (ls : List Lit) : List Atom :=
  litAtoms ls ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    c.rootPairs

theorem nearAtoms_eq (c : Ctx) (b : Branch) : c.nearAtoms b = nearSet c b.lits := rfl

/-- A join choice is near at the literals `ls`: its value or a value it
names is a near atom. -/
def IsNear (c : Ctx) (ls : List Lit) (ch : Choice) : Prop :=
  ∃ a ∈ ch.atom :: ch.names, a ∈ nearSet c ls

theorem mem_litAtoms {ls : List Lit} {l : Lit} (hl : l ∈ ls) {a : Atom} (ha : a ∈ l.atoms) :
    a ∈ litAtoms ls :=
  List.mem_flatMap.2 ⟨l, hl, ha⟩

theorem litAtoms_sub {ls ls' : List Lit} (h : ∀ l ∈ ls, l ∈ ls') :
    ∀ a ∈ litAtoms ls, a ∈ litAtoms ls' := by
  intro a ha
  unfold litAtoms at ha
  obtain ⟨l, hl, hal⟩ := List.mem_flatMap.1 ha
  exact mem_litAtoms (h l hl) hal

theorem litAtoms_near (c : Ctx) {ls : List Lit} : ∀ a ∈ litAtoms ls, a ∈ nearSet c ls := by
  intro a ha
  unfold nearSet
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))

theorem nearSet_mono {c c' : Ctx} (hA : Alike c c') {ls ls' : List Lit}
    (h : ∀ a ∈ litAtoms ls, a ∈ nearSet c ls') : ∀ a ∈ nearSet c' ls, a ∈ nearSet c ls' := by
  intro a ha
  unfold nearSet at ha
  rw [hA.insts, hA.defs] at ha
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact h a ha
      · unfold nearSet
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · unfold nearSet
      exact List.mem_append_left _ (List.mem_append_right _ ha)
  · unfold nearSet
    exact List.mem_append_right _ (hA.pairs a ha)

theorem isNear_mono {c c' : Ctx} (hA : Alike c c') {ls ls' : List Lit}
    (h : ∀ a ∈ litAtoms ls, a ∈ nearSet c ls') {ch : Choice} (hn : IsNear c' ls ch) :
    IsNear c ls' ch := by
  obtain ⟨a, ha, hb⟩ := hn
  exact ⟨a, ha, nearSet_mono hA h a hb⟩

theorem isNear_sub {c : Ctx} {ls ls' : List Lit} (h : ∀ l ∈ ls, l ∈ ls') {ch : Choice}
    (hn : IsNear c ls ch) : IsNear c ls' ch :=
  isNear_mono (alike_refl c) (fun a ha => litAtoms_near c a (litAtoms_sub h a ha)) hn

theorem isNear_same {c : Ctx} {ls : List Lit} {ch ch' : Choice} (ha : ch'.atom = ch.atom)
    (hn' : ch'.names = ch.names) (h : IsNear c ls ch) : IsNear c ls ch' := by
  obtain ⟨a, hm, hb⟩ := h
  exact ⟨a, by rw [ha, hn']; exact hm, hb⟩

theorem isNear_of_any {c : Ctx} {near : Atom → Bool} {ls : List Lit}
    (hn : ∀ a, near a = true → a ∈ nearSet c ls) {ch : Choice}
    (h : (ch.atom :: ch.names).any near = true) : IsNear c ls ch := by
  obtain ⟨a, ha, hb⟩ := List.any_eq_true.1 h
  exact ⟨a, ha, hn a hb⟩

theorem any_of_isNear {c : Ctx} {b : Branch} {ch : Choice} (h : IsNear c b.lits ch) :
    (ch.atom :: ch.names).any (fun a => (c.nearAtoms b).contains a) = true := by
  obtain ⟨a, ha, hb⟩ := h
  exact List.any_eq_true.2 ⟨a, ha, List.contains_iff_mem.2 hb⟩

theorem near_contains (c : Ctx) (b : Branch) :
    ∀ a, (fun a => (c.nearAtoms b).contains a) a = true → a ∈ nearSet c b.lits :=
  fun _ h => List.contains_iff_mem.1 h

/-! ## Branches that track the root -/

/-- `ch` is the root choice `ch0` with the cases probing left: all of them,
or, where `ch0` is near, those consistent with some of the literals `ls`. -/
structure Left (c : Ctx) (ls : List Lit) (ch0 ch : Choice) : Prop where
  join : ch.join = ch0.join
  atom : ch.atom = ch0.atom
  names : ch.names = ch0.names
  cases : ch.cases = ch0.cases ∨ (IsNear c ls ch0 ∧ ∃ S : List Lit, (∀ l ∈ S, l ∈ ls) ∧
    ch.cases = ch0.cases.filter (fun cs => !c.contra (S ++ cs)))

theorem left_refl (c : Ctx) (ls : List Lit) (ch : Choice) : Left c ls ch ch :=
  ⟨rfl, rfl, rfl, Or.inl rfl⟩

theorem Left.mono {c : Ctx} {ls ls' : List Lit} {ch0 ch : Choice} (h : Left c ls ch0 ch)
    (hs : ∀ l ∈ ls, l ∈ ls') : Left c ls' ch0 ch := by
  refine ⟨h.join, h.atom, h.names, ?_⟩
  rcases h.cases with h1 | ⟨hn, S, hS, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨isNear_sub hs hn, S, fun l hl => hs l (hS l hl), h1⟩

theorem Left.sub {c : Ctx} {ls : List Lit} {ch0 ch : Choice} (h : Left c ls ch0 ch) :
    ∀ x ∈ ch.cases, x ∈ ch0.cases := by
  intro x hx
  rcases h.cases with h1 | ⟨_, S, _, h1⟩
  · rw [h1] at hx
    exact hx
  · rw [h1] at hx
    exact (List.mem_filter.1 hx).1

theorem Left.near_iff {c : Ctx} {ls : List Lit} {ch0 ch : Choice} (h : Left c ls ch0 ch)
    {c' : Ctx} {ls' : List Lit} : IsNear c' ls' ch ↔ IsNear c' ls' ch0 :=
  ⟨isNear_same h.atom.symm h.names.symm, isNear_same h.atom h.names⟩

/-- A choice's cases consistent with the literals are its root choice's. -/
theorem Left.filter (H : Prem) {c : Ctx} {ls : List Lit} {ch0 ch : Choice} (h : Left c ls ch0 ch) :
    ch.cases.filter (fun cs => !c.contra (ls ++ cs)) =
      ch0.cases.filter (fun cs => !c.contra (ls ++ cs)) := by
  rcases h.cases with h1 | ⟨_, S, hS, h1⟩
  · rw [h1]
  · rw [h1]
    exact filter_filter_live (fun cs hc => contra_sub H (alike_refl c) (sub_append_left hS) hc) _

/-- The root choice `ch0` was decided: near, with one case left at some of
the literals `ls`, and that case among them. -/
def Decided (c : Ctx) (ls : List Lit) (ch0 : Choice) : Prop :=
  IsNear c ls ch0 ∧ ∃ (S cs : List Lit), (∀ l ∈ S, l ∈ ls) ∧
    ch0.cases.filter (fun x => !c.contra (S ++ x)) = [cs] ∧ ∀ l ∈ cs, l ∈ ls

theorem Decided.mono {c : Ctx} {ls ls' : List Lit} {ch0 : Choice} (h : Decided c ls ch0)
    (hs : ∀ l ∈ ls, l ∈ ls') : Decided c ls' ch0 := by
  obtain ⟨hn, S, cs, hS, hf, hcs⟩ := h
  exact ⟨isNear_sub hs hn, S, cs, fun l hl => hs l (hS l hl), hf, fun l hl => hs l (hcs l hl)⟩

/-- A branch, given by its literals, join choices and pending facts and
instances, reached from the root `R`: its literals hold `Q` and the root's,
each choice is a root choice with cases left, each root choice is there or
decided, and each root fact or instance is pending or asserted. -/
structure Tracks (c : Ctx) (Q : Lit → Prop) (R : Branch) (ls : List Lit) (chs : List Choice)
    (pend : List Impl) : Prop where
  good : ∀ l ∈ ls, Q l
  lits : ∀ l ∈ R.lits, l ∈ ls
  choices : ∀ ch ∈ chs, ∃ ch0 ∈ R.choices, Left c ls ch0 ch
  roots : ∀ ch0 ∈ R.choices, (∃ ch ∈ chs, Left c ls ch0 ch) ∨ Decided c ls ch0
  pending : ∀ i ∈ pend, i ∈ R.pending
  asserted : ∀ i ∈ R.pending, i ∈ pend ∨ i.concl ∈ ls

abbrev TB (c : Ctx) (Q : Lit → Prop) (R b : Branch) : Prop :=
  Tracks c Q R b.lits b.choices b.pending

/-- `Q` holds of every literal settling can add to a branch of the root. -/
structure RootGood (Q : Lit → Prop) (R : Branch) : Prop where
  choices : ∀ ch0 ∈ R.choices, ∀ cs ∈ ch0.cases, ∀ l ∈ cs, Q l
  pending : ∀ i ∈ R.pending, Q i.concl

theorem rootGood_true (R : Branch) : RootGood (fun _ => True) R :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem tracks_root (c : Ctx) {Q : Lit → Prop} {R : Branch} (hQ : ∀ l ∈ R.lits, Q l) :
    TB c Q R R :=
  ⟨hQ, fun _ h => h, fun ch h => ⟨ch, h, left_refl c _ ch⟩,
    fun ch0 h => Or.inl ⟨ch0, h, left_refl c _ ch0⟩, fun _ h => h, fun _ h => Or.inl h⟩

theorem Tracks.addLits {c : Ctx} {Q : Lit → Prop} {R : Branch} {ls ls' : List Lit}
    {chs : List Choice} {pend : List Impl} (h : Tracks c Q R ls chs pend)
    (hs : ∀ l ∈ ls, l ∈ ls') (hQ : ∀ l ∈ ls', l ∈ ls ∨ Q l) : Tracks c Q R ls' chs pend := by
  refine ⟨fun l hl => ?_, fun l hl => hs l (h.lits l hl), fun ch hch => ?_, fun ch0 hch0 => ?_,
    h.pending, fun i hi => ?_⟩
  · rcases hQ l hl with h1 | h1
    · exact h.good l h1
    · exact h1
  · obtain ⟨ch0, h0, hl⟩ := h.choices ch hch
    exact ⟨ch0, h0, hl.mono hs⟩
  · rcases h.roots ch0 hch0 with ⟨ch, hch, hl⟩ | hd
    · exact Or.inl ⟨ch, hch, hl.mono hs⟩
    · exact Or.inr (hd.mono hs)
  · rcases h.asserted i hi with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (hs _ h1)

theorem Tracks.perm {c : Ctx} {Q : Lit → Prop} {R : Branch} {ls : List Lit}
    {chs chs' : List Choice} {pend pend' : List Impl} (h : Tracks c Q R ls chs pend)
    (hc : ∀ x, x ∈ chs ↔ x ∈ chs') (hp : ∀ i, i ∈ pend ↔ i ∈ pend') :
    Tracks c Q R ls chs' pend' := by
  refine ⟨h.good, h.lits, fun ch hch => h.choices ch ((hc ch).2 hch), fun ch0 hch0 => ?_,
    fun i hi => h.pending i ((hp i).2 hi), fun i hi => ?_⟩
  · rcases h.roots ch0 hch0 with ⟨ch, hch, hl⟩ | hd
    · exact Or.inl ⟨ch, (hc ch).1 hch, hl⟩
    · exact Or.inr hd
  · rcases h.asserted i hi with h1 | h1
    · exact Or.inl ((hp i).1 h1)
    · exact Or.inr h1

/-- A branch where a round of probing and asserting changes nothing: each
near choice has every case consistent and not one case, and no pending
premises are entailed. -/
structure Settled (c : Ctx) (b : Branch) : Prop where
  choices : ∀ ch ∈ b.choices, IsNear c b.lits ch →
    (∀ cs ∈ ch.cases, c.contra (b.lits ++ cs) = false) ∧ ch.cases.length ≠ 1
  pending : ∀ i ∈ b.pending, i.prem.all (c.entails b.lits) = false

theorem not_closed {c : Ctx} {b : Branch} (h : c.closed b = false) :
    c.contra b.lits = false ∧ ∀ ch ∈ b.choices, ch.cases ≠ [] := by
  unfold Ctx.closed at h
  cases h1 : c.contra b.lits
  · refine ⟨rfl, fun ch hch hc => ?_⟩
    have h3 : b.choices.any (fun ch => ch.cases.isEmpty) = true :=
      List.any_eq_true.2 ⟨ch, hch, by show ch.cases.isEmpty = true; simp [hc]⟩
    rw [h1, h3] at h
    simp at h
  · rw [h1] at h
    simp at h

/-- A settled choice that is near has the root choice's cases consistent
with the literals. -/
theorem settled_left (H : Prem) {c : Ctx} {b : Branch} (hS : Settled c b) {ch0 ch : Choice}
    (hch : ch ∈ b.choices) (hl : Left c b.lits ch0 ch) (hn : IsNear c b.lits ch) :
    ch.cases = ch0.cases.filter (fun cs => !c.contra (b.lits ++ cs)) := by
  have h1 : ch.cases.filter (fun cs => !c.contra (b.lits ++ cs)) = ch.cases :=
    List.filter_eq_self.2 (fun cs hcs => by simp [(hS.choices ch hch hn).1 cs hcs])
  rw [← hl.filter H, h1]

/-! ## One probe and one assertion -/

/-- What probing one choice does: a near choice with one consistent case
adds it, a near choice with any other number keeps its consistent cases, and
a choice that is not near stays. -/
theorem probeOne_cases (c : Ctx) (near : Atom → Bool) (acc : Branch) (ch : Choice) :
    ((ch.atom :: ch.names).any near = true ∧ ∃ cs,
        ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) = [cs] ∧
        c.probeOne near acc ch = { acc with lits := acc.lits ++ cs }) ∨
    ((ch.atom :: ch.names).any near = true ∧
        (∀ cs, ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) ≠ [cs]) ∧
        c.probeOne near acc ch = { acc with choices := acc.choices ++
          [{ ch with cases := ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) }] }) ∨
    (¬ (ch.atom :: ch.names).any near = true ∧
        c.probeOne near acc ch = { acc with choices := acc.choices ++ [ch] }) := by
  simp only [Ctx.probeOne]
  split
  · rename_i hn
    generalize hleft : List.filter (fun cs => !c.contra (acc.lits ++ cs)) ch.cases = left
    rcases left with _ | ⟨x, _ | ⟨y, zs⟩⟩
    · exact Or.inr (Or.inl ⟨hn, (fun cs h => by simp at h), rfl⟩)
    · exact Or.inl ⟨hn, x, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hn, (fun cs h => by simp at h), rfl⟩)
  · rename_i hn
    exact Or.inr (Or.inr ⟨hn, rfl⟩)

theorem probeOne_pending (c : Ctx) (near : Atom → Bool) (acc : Branch) (ch : Choice) :
    (c.probeOne near acc ch).pending = acc.pending := by
  rcases probeOne_cases c near acc ch with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he]

theorem probeEach_pending (c : Ctx) (near : Atom → Bool) :
    ∀ (n : Nat) (acc : Branch) (todo : List Choice), todo.length < n →
      (c.probeEach near acc todo).pending = acc.pending
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, acc, todo, hn => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · rfl
    · show (c.probeEach near (c.probeOne near acc ch) rest).pending = acc.pending
      rw [probeEach_pending c near n _ rest (by omega), probeOne_pending]

/-- `takeAt` at an index below the length takes something. -/
theorem takeAt_nil {α : Type} {l : List α} {k : Nat}
    (h : takeAt l (k % l.length) = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons t ts =>
    exfalso
    obtain ⟨x, r, hx, _⟩ := FM.takeAt_spec (t :: ts) (k % (t :: ts).length)
      (Nat.mod_lt _ (by simp))
    rw [h] at hx
    cases hx

/-- One step of asserting, as `Decide.assertStep`. -/
theorem assertStep_cases (c : Ctx) (acc : Branch) (i : Impl) :
    (i.prem.all (c.entails acc.lits) = true ∧
        Decide.assertStep c acc i = { acc with lits := acc.lits ++ [i.concl] }) ∨
    (¬ i.prem.all (c.entails acc.lits) = true ∧
        Decide.assertStep c acc i = { acc with pending := acc.pending ++ [i] }) := by
  unfold Decide.assertStep
  split
  · rename_i h
    exact Or.inl ⟨h, rfl⟩
  · rename_i h
    exact Or.inr ⟨h, rfl⟩

/-! ## Settling keeps a branch tracking the root -/

theorem probeOne_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    {near : Atom → Bool} {acc : Branch} {ch : Choice} {rest : List Choice}
    (hn : ∀ a, near a = true → a ∈ nearSet c acc.lits)
    (h : Tracks c Q R acc.lits (acc.choices ++ ch :: rest) acc.pending) :
    Tracks c Q R (c.probeOne near acc ch).lits ((c.probeOne near acc ch).choices ++ rest)
      (c.probeOne near acc ch).pending := by
  obtain ⟨ch0, hch0, hl0⟩ := h.choices ch (List.mem_append_right _ List.mem_cons_self)
  have hmem : ∀ x, x ∈ acc.choices ++ ch :: rest ↔ x = ch ∨ x ∈ acc.choices ++ rest :=
    fun _ => mem_cons_mid
  rcases probeOne_cases c near acc ch with ⟨hnr, cs, hf, he⟩ | ⟨hnr, hf, he⟩ | ⟨hnr, he⟩
  · rw [he]
    show Tracks c Q R (acc.lits ++ cs) (acc.choices ++ rest) acc.pending
    have hs : ∀ l ∈ acc.lits, l ∈ acc.lits ++ cs := fun l hl => List.mem_append_left _ hl
    have hnear : IsNear c acc.lits ch := isNear_of_any hn hnr
    have hdec : ∀ ch1, Left c acc.lits ch1 ch → Decided c (acc.lits ++ cs) ch1 := by
      intro ch1 hl1
      refine ⟨isNear_sub hs (hl1.near_iff.1 hnear), acc.lits, cs, hs, ?_,
        fun l hl => List.mem_append_right _ hl⟩
      rw [← hl1.filter H]
      exact hf
    have hcs : ∀ l ∈ cs, Q l := by
      have hm : cs ∈ ch.cases := (List.mem_filter.1 (by rw [hf]; exact List.mem_singleton_self cs)).1
      exact hR.choices ch0 hch0 cs (hl0.sub cs hm)
    refine ⟨fun l hl => ?_, fun l hl => hs l (h.lits l hl), fun x hx => ?_, fun ch1 hch1 => ?_,
      h.pending, fun i hi => ?_⟩
    · rcases List.mem_append.1 hl with h1 | h1
      · exact h.good l h1
      · exact hcs l h1
    · obtain ⟨ch1, h1, hl1⟩ := h.choices x ((hmem x).2 (Or.inr hx))
      exact ⟨ch1, h1, hl1.mono hs⟩
    · rcases h.roots ch1 hch1 with ⟨x, hx, hl1⟩ | hd
      · rcases (hmem x).1 hx with rfl | hx'
        · exact Or.inr (hdec ch1 hl1)
        · exact Or.inl ⟨x, hx', hl1.mono hs⟩
      · exact Or.inr (hd.mono hs)
    · rcases h.asserted i hi with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hs _ h1)
  · rw [he]
    show Tracks c Q R acc.lits ((acc.choices ++
      [{ ch with cases := ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) }]) ++ rest) acc.pending
    have hnear : IsNear c acc.lits ch := isNear_of_any hn hnr
    have hrep : ∀ ch1, Left c acc.lits ch1 ch →
        Left c acc.lits ch1 { ch with cases := ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) } := by
      intro ch1 hl1
      refine ⟨hl1.join, hl1.atom, hl1.names, Or.inr ⟨hl1.near_iff.1 hnear, acc.lits,
        fun l hl => hl, ?_⟩⟩
      exact hl1.filter H
    refine Tracks.perm (c := c) (ls := acc.lits) (chs := acc.choices ++
      { ch with cases := ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) } :: rest) ?_ ?_
      (fun _ => Iff.rfl)
    · refine ⟨h.good, h.lits, fun x hx => ?_, fun ch1 hch1 => ?_, h.pending, h.asserted⟩
      · rcases (mem_cons_mid (x := x)).1 hx with rfl | hx'
        · exact ⟨ch0, hch0, hrep ch0 hl0⟩
        · exact h.choices x ((hmem x).2 (Or.inr hx'))
      · rcases h.roots ch1 hch1 with ⟨x, hx, hl1⟩ | hd
        · rcases (hmem x).1 hx with rfl | hx'
          · exact Or.inl ⟨_, (mem_cons_mid (x := _)).2 (Or.inl rfl), hrep ch1 hl1⟩
          · exact Or.inl ⟨x, (mem_cons_mid (x := x)).2 (Or.inr hx'), hl1⟩
        · exact Or.inr hd
    · intro x
      rw [List.append_assoc]
      exact Iff.rfl
  · rw [he]
    show Tracks c Q R acc.lits ((acc.choices ++ [ch]) ++ rest) acc.pending
    rw [List.append_assoc]
    exact h

theorem probeEach_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    (near : Atom → Bool) :
    ∀ (n : Nat) (acc : Branch) (todo : List Choice), todo.length < n →
      (∀ a, near a = true → a ∈ nearSet c acc.lits) →
      Tracks c Q R acc.lits (acc.choices ++ todo) acc.pending →
      TB c Q R (c.probeEach near acc todo)
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, acc, todo, hn, hnear, h => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · have he : todo = [] := takeAt_nil htk
      subst he
      rw [List.append_nil] at h
      exact h
    · show TB c Q R (c.probeEach near (c.probeOne near acc ch) rest)
      obtain ⟨l1, l2, h1, h2⟩ := takeAt_split todo _ ch rest hlt htk
      have h' : Tracks c Q R acc.lits (acc.choices ++ ch :: rest) acc.pending := by
        refine h.perm (fun x => ?_) (fun _ => Iff.rfl)
        rw [h1, h2]
        exact mem_mid
      have hstep := probeOne_tracks H hR hnear h'
      refine probeEach_tracks H hR near n _ rest (by omega) ?_ hstep
      intro a ha
      obtain ⟨xs, hxs⟩ := Decide.probeOne_ext c near (base := acc) ⟨[], (List.append_nil _).symm⟩ ch
      have h3 := hnear a ha
      rw [hxs]
      exact nearSet_mono (alike_refl c) (fun b hb => litAtoms_near c b
        (litAtoms_sub (fun l hl => List.mem_append_left _ hl) b hb)) a h3

theorem probePass_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    {b : Branch} (h : TB c Q R b) : TB c Q R (c.probePass b) := by
  unfold Ctx.probePass
  exact probeEach_tracks H hR _ (b.choices.length + 1) { b with choices := [] } b.choices (by omega)
    (near_contains c b) (by rw [List.nil_append]; exact h)

theorem assertFold_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R) :
    ∀ (todo : List Impl) (acc : Branch), Tracks c Q R acc.lits acc.choices (acc.pending ++ todo) →
      TB c Q R (todo.foldl (Decide.assertStep c) acc)
  | [], acc, h => by rw [List.append_nil] at h; exact h
  | i :: todo, acc, h => by
    rw [List.foldl_cons]
    apply assertFold_tracks H hR todo
    have hiR : i ∈ R.pending := h.pending i (List.mem_append_right _ List.mem_cons_self)
    rcases assertStep_cases c acc i with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]
      show Tracks c Q R (acc.lits ++ [i.concl]) acc.choices (acc.pending ++ todo)
      have hs : ∀ l ∈ acc.lits, l ∈ acc.lits ++ [i.concl] := fun l hl => List.mem_append_left _ hl
      refine ⟨fun l hl => ?_, fun l hl => hs l (h.lits l hl), fun ch hch => ?_, fun ch0 hch0 => ?_,
        fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_append.1 hl with h1 | h1
        · exact h.good l h1
        · rw [List.mem_singleton] at h1
          subst h1
          exact hR.pending i hiR
      · obtain ⟨ch0, h0, hl⟩ := h.choices ch hch
        exact ⟨ch0, h0, hl.mono hs⟩
      · rcases h.roots ch0 hch0 with ⟨ch, hch, hl⟩ | hd
        · exact Or.inl ⟨ch, hch, hl.mono hs⟩
        · exact Or.inr (hd.mono hs)
      · exact h.pending j (append_sub (fun x hx => List.mem_cons_of_mem _ hx) j hj)
      · rcases h.asserted j hj with h1 | h1
        · rcases (mem_cons_mid (A := acc.pending) (B := todo)).1 h1 with rfl | h2
          · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
          · exact Or.inl h2
        · exact Or.inr (hs _ h1)
    · rw [he]
      show Tracks c Q R acc.lits acc.choices ((acc.pending ++ [i]) ++ todo)
      rw [List.append_assoc]
      exact h

theorem assertPass_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    {b : Branch} (h : TB c Q R b) : TB c Q R (c.assertPass b) := by
  rw [Decide.assertPass_eq]
  exact assertFold_tracks H hR b.pending { b with pending := [] } (by rw [List.nil_append]; exact h)

theorem settle_tracks_lt (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R) :
    ∀ (n : Nat) (b : Branch), b.measure < n → TB c Q R b → TB c Q R (c.settle b)
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, h => by
    have h' := assertPass_tracks H hR (probePass_tracks H hR h)
    unfold Ctx.settle
    try dsimp only
    rcases hbel : below Branch.measure (c.assertPass (c.probePass b)) b with _ | ⟨b'', hlt⟩
    · exact h'
    · have he : b'' = c.assertPass (c.probePass b) := Decide.below_val hbel
      subst he
      exact settle_tracks_lt H hR n _ (by omega) h'

theorem settle_tracks (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    {b : Branch} (h : TB c Q R b) : TB c Q R (c.settle b) :=
  settle_tracks_lt H hR (b.measure + 1) b (by omega) h

theorem settle_sub (c : Ctx) (b : Branch) : ∀ l ∈ b.lits, l ∈ (c.settle b).lits := by
  obtain ⟨xs, hxs⟩ := Decide.settle_ext c b
  intro l hl
  rw [hxs]
  exact List.mem_append_left _ hl

/-! ## Settling ends in a settled branch -/

/-- The cases of a list of choices and their number. -/
def tsum (l : List Choice) : Nat := (l.map (fun ch => 1 + ch.cases.length)).sum

theorem foldl_add {α : Type} (f : α → Nat) :
    ∀ (l : List α) (k : Nat), l.foldl (fun n x => n + f x) k = k + (l.map f).sum
  | [], k => by simp
  | x :: l, k => by
    rw [List.foldl_cons, foldl_add f l, List.map_cons, List.sum_cons]
    omega

theorem tsum_eq (l : List Choice) :
    tsum l = l.length + l.foldl (fun n ch => n + ch.cases.length) 0 := by
  rw [foldl_add, Nat.zero_add]
  unfold tsum
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem measure_eq (b : Branch) : b.measure = b.pending.length + tsum b.choices := by
  unfold Branch.measure
  rw [tsum_eq]
  omega

theorem tsum_append (l l' : List Choice) : tsum (l ++ l') = tsum l + tsum l' := by
  unfold tsum
  rw [List.map_append, List.sum_append]

theorem tsum_single (ch : Choice) : tsum [ch] = 1 + ch.cases.length := by
  simp [tsum]

theorem tsum_mid (l1 l2 : List Choice) (ch : Choice) :
    tsum (l1 ++ ch :: l2) = tsum (l1 ++ l2) + (1 + ch.cases.length) := by
  rw [tsum_append, tsum_append, show ch :: l2 = [ch] ++ l2 from rfl, tsum_append, tsum_single]
  omega

/-- What a probe round that took nothing from the measure leaves: the same
literals and pending facts, the same choices, and each near choice with every
case consistent and not one case. -/
structure Still (c : Ctx) (near : Atom → Bool) (acc : Branch) (todo : List Choice) (r : Branch) :
    Prop where
  lits : r.lits = acc.lits
  pending : r.pending = acc.pending
  choices : ∀ x, x ∈ r.choices ↔ x ∈ acc.choices ∨ x ∈ todo
  near : ∀ ch ∈ todo, (ch.atom :: ch.names).any near = true →
    (∀ cs ∈ ch.cases, c.contra (acc.lits ++ cs) = false) ∧ ∀ y, ch.cases ≠ [y]

theorem length_filter_le' {α : Type} (p : α → Bool) (l : List α) : (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

theorem probeEach_still (c : Ctx) (near : Atom → Bool) :
    ∀ (n : Nat) (acc : Branch) (todo : List Choice), todo.length < n →
      (c.probeEach near acc todo).measure ≤ acc.measure + tsum todo ∧
      ((c.probeEach near acc todo).measure = acc.measure + tsum todo →
        Still c near acc todo (c.probeEach near acc todo))
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, acc, todo, hn => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · have he : todo = [] := takeAt_nil htk
      subst he
      refine ⟨by simp [tsum], fun _ => ⟨rfl, rfl, fun x => ?_, fun ch h => (List.not_mem_nil h).elim⟩⟩
      simp
    · show (c.probeEach near (c.probeOne near acc ch) rest).measure ≤ acc.measure + tsum todo ∧
        ((c.probeEach near (c.probeOne near acc ch) rest).measure = acc.measure + tsum todo →
          Still c near acc todo (c.probeEach near (c.probeOne near acc ch) rest))
      obtain ⟨l1, l2, h1, h2⟩ := takeAt_split todo _ ch rest hlt htk
      have htodo : tsum todo = tsum rest + (1 + ch.cases.length) := by rw [h1, h2, tsum_mid]
      obtain ⟨ih1, ih2⟩ := probeEach_still c near n (c.probeOne near acc ch) rest (by omega)
      have hmem : ∀ x, x ∈ todo ↔ x = ch ∨ x ∈ rest := by
        intro x
        rw [h1, h2]
        exact mem_cons_mid
      rcases probeOne_cases c near acc ch with ⟨_, cs, _, he⟩ | ⟨hnr, hf, he⟩ | ⟨hnr, he⟩
      · rw [he] at ih1 ih2 ⊢
        have hm : ({ acc with lits := acc.lits ++ cs } : Branch).measure = acc.measure := by
          simp only [measure_eq]
        rw [hm] at ih1
        refine ⟨by omega, fun heq => ?_⟩
        exfalso
        omega
      · rw [he] at ih1 ih2 ⊢
        have hm : ({ acc with choices := acc.choices ++
            [{ ch with cases := ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) }] } : Branch).measure =
            acc.measure + (1 + (ch.cases.filter (fun x => !c.contra (acc.lits ++ x))).length) := by
          simp only [measure_eq, tsum_append, tsum_single]
          omega
        rw [hm] at ih1 ih2
        have hle := length_filter_le' (fun x => !c.contra (acc.lits ++ x)) ch.cases
        refine ⟨by omega, fun heq => ?_⟩
        have hall : (ch.cases.filter (fun x => !c.contra (acc.lits ++ x))).length = ch.cases.length := by
          omega
        have hst := ih2 (by omega)
        have hfe : ch.cases.filter (fun x => !c.contra (acc.lits ++ x)) = ch.cases :=
          List.filter_eq_self.2 (List.length_filter_eq_length_iff.1 hall)
        have hcons : ∀ cs ∈ ch.cases, c.contra (acc.lits ++ cs) = false := by
          intro cs hcs
          have := List.length_filter_eq_length_iff.1 hall cs hcs
          simpa using this
        rw [hfe] at hst hf ⊢
        refine ⟨hst.lits, hst.pending, fun x => ?_, fun ch' hch' hn' => ?_⟩
        · rw [hst.choices x, hmem x]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h3 | h3) | h3)
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h3)
          · rintro (h3 | h3 | h3)
            · exact Or.inl (Or.inl h3)
            · exact Or.inl (Or.inr h3)
            · exact Or.inr h3
        · rcases (hmem ch').1 hch' with rfl | h3
          · exact ⟨hcons, hf⟩
          · have h4 := hst.near ch' h3 hn'
            exact h4
      · rw [he] at ih1 ih2 ⊢
        have hm : ({ acc with choices := acc.choices ++ [ch] } : Branch).measure =
            acc.measure + (1 + ch.cases.length) := by
          simp only [measure_eq, tsum_append, tsum_single]
          omega
        rw [hm] at ih1 ih2
        refine ⟨by omega, fun heq => ?_⟩
        have hst := ih2 (by omega)
        refine ⟨hst.lits, hst.pending, fun x => ?_, fun ch' hch' hn' => ?_⟩
        · rw [hst.choices x, hmem x]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ((h3 | h3) | h3)
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr h3)
          · rintro (h3 | h3 | h3)
            · exact Or.inl (Or.inl h3)
            · exact Or.inl (Or.inr h3)
            · exact Or.inr h3
        · rcases (hmem ch').1 hch' with rfl | h3
          · exact absurd hn' hnr
          · exact hst.near ch' h3 hn'

theorem probePass_still (c : Ctx) (b : Branch) :
    (c.probePass b).measure ≤ b.measure ∧
      ((c.probePass b).measure = b.measure →
        (c.probePass b).lits = b.lits ∧ (c.probePass b).pending = b.pending ∧
        (∀ x, x ∈ (c.probePass b).choices ↔ x ∈ b.choices) ∧
        ∀ ch ∈ b.choices, IsNear c b.lits ch →
          (∀ cs ∈ ch.cases, c.contra (b.lits ++ cs) = false) ∧ ch.cases.length ≠ 1) := by
  have hm : ({ b with choices := [] } : Branch).measure + tsum b.choices = b.measure := by
    simp only [measure_eq, tsum, List.map_nil, List.sum_nil, Nat.add_zero]
  obtain ⟨h1, h2⟩ := probeEach_still c (fun a => (c.nearAtoms b).contains a) (b.choices.length + 1)
    { b with choices := [] } b.choices (by omega)
  unfold Ctx.probePass
  rw [hm] at h1 h2
  refine ⟨h1, fun heq => ?_⟩
  have hs := h2 heq
  refine ⟨hs.lits, hs.pending, fun x => ?_, fun ch hch hn => ?_⟩
  · rw [hs.choices x]
    simp
  · obtain ⟨hc, hne⟩ := hs.near ch hch (any_of_isNear (b := b) hn)
    exact ⟨hc, length_ne_one hne⟩

theorem assertFold_still (c : Ctx) :
    ∀ (todo : List Impl) (acc : Branch),
      (todo.foldl (Decide.assertStep c) acc).measure ≤ acc.measure + todo.length ∧
      ((todo.foldl (Decide.assertStep c) acc).measure = acc.measure + todo.length →
        (todo.foldl (Decide.assertStep c) acc).lits = acc.lits ∧
        (todo.foldl (Decide.assertStep c) acc).choices = acc.choices ∧
        (∀ i, i ∈ (todo.foldl (Decide.assertStep c) acc).pending ↔ i ∈ acc.pending ∨ i ∈ todo) ∧
        ∀ i ∈ todo, i.prem.all (c.entails acc.lits) = false)
  | [], acc => by
    refine ⟨by simp, fun _ => ⟨rfl, rfl, fun i => by simp, fun i h => (List.not_mem_nil h).elim⟩⟩
  | i :: todo, acc => by
    rw [List.foldl_cons]
    rcases assertStep_cases c acc i with ⟨hent, he⟩ | ⟨hent, he⟩
    · rw [he]
      obtain ⟨h1, _⟩ := assertFold_still c todo { acc with lits := acc.lits ++ [i.concl] }
      have hm : ({ acc with lits := acc.lits ++ [i.concl] } : Branch).measure = acc.measure := by
        simp only [measure_eq]
      rw [hm] at h1
      refine ⟨by simp only [List.length_cons]; omega, fun heq => ?_⟩
      exfalso
      simp only [List.length_cons] at heq
      omega
    · rw [he]
      obtain ⟨h1, h2⟩ := assertFold_still c todo { acc with pending := acc.pending ++ [i] }
      have hm : ({ acc with pending := acc.pending ++ [i] } : Branch).measure = acc.measure + 1 := by
        simp only [measure_eq, List.length_append, List.length_singleton]
        omega
      rw [hm] at h1 h2
      refine ⟨by simp only [List.length_cons]; omega, fun heq => ?_⟩
      simp only [List.length_cons] at heq
      obtain ⟨hl, hc, hp, hn⟩ := h2 (by omega)
      refine ⟨hl, hc, fun j => ?_, fun j hj => ?_⟩
      · rw [hp j]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((h3 | h3) | h3)
          · exact Or.inl h3
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr h3)
        · rintro (h3 | h3 | h3)
          · exact Or.inl (Or.inl h3)
          · exact Or.inl (Or.inr h3)
          · exact Or.inr h3
      · rcases List.mem_cons.1 hj with rfl | h3
        · cases h4 : j.prem.all (c.entails acc.lits)
          · rfl
          · exact absurd h4 hent
        · exact hn j h3

theorem assertPass_still (c : Ctx) (b : Branch) :
    (c.assertPass b).measure ≤ b.measure ∧
      ((c.assertPass b).measure = b.measure →
        (c.assertPass b).lits = b.lits ∧ (c.assertPass b).choices = b.choices ∧
        (∀ i, i ∈ (c.assertPass b).pending ↔ i ∈ b.pending) ∧
        ∀ i ∈ b.pending, i.prem.all (c.entails b.lits) = false) := by
  have hm : ({ b with pending := [] } : Branch).measure + b.pending.length = b.measure := by
    simp only [measure_eq, List.length_nil]
    omega
  rw [Decide.assertPass_eq]
  obtain ⟨h1, h2⟩ := assertFold_still c b.pending { b with pending := [] }
  rw [hm] at h1 h2
  refine ⟨h1, fun heq => ?_⟩
  obtain ⟨hl, hc, hp, hn⟩ := h2 heq
  refine ⟨hl, hc, fun i => ?_, hn⟩
  rw [hp i]
  simp

theorem below_none {α : Type} {f : α → Nat} {a b : α} (h : below f a b = none) : ¬ f a < f b := by
  unfold below at h
  intro hlt
  rw [dite_eq_left hlt] at h
  cases h

theorem settle_settled_lt (c : Ctx) :
    ∀ (n : Nat) (b : Branch), b.measure < n → Settled c (c.settle b)
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn => by
    unfold Ctx.settle
    try dsimp only
    rcases hbel : below Branch.measure (c.assertPass (c.probePass b)) b with _ | ⟨b'', hlt⟩
    · have hnl := below_none hbel
      obtain ⟨hp1, hp2⟩ := probePass_still c b
      obtain ⟨ha1, ha2⟩ := assertPass_still c (c.probePass b)
      have e1 : (c.probePass b).measure = b.measure := by omega
      have e2 : (c.assertPass (c.probePass b)).measure = (c.probePass b).measure := by omega
      obtain ⟨pl, _, pc, pn⟩ := hp2 e1
      obtain ⟨al, ac, ap, an⟩ := ha2 e2
      refine ⟨fun ch hch hnear => ?_, fun i hi => ?_⟩
      · rw [ac] at hch
        rw [al, pl] at hnear ⊢
        exact pn ch ((pc ch).1 hch) hnear
      · rw [al]
        exact an i ((ap i).1 hi)
    · have he : b'' = c.assertPass (c.probePass b) := Decide.below_val hbel
      subst he
      exact settle_settled_lt c n _ (by omega)

theorem settle_settled (c : Ctx) (b : Branch) : Settled c (c.settle b) :=
  settle_settled_lt c (b.measure + 1) b (by omega)

/-! ## One step of the decision -/

/-- What `decideBranch` gives `false` from: the settled branch is not
closed, has solutions, and either no item of the list is open or the item
taken has a case whose branch is decided `false`. -/
theorem decide_false_cases {c : Ctx} {items : List Item} {b0 : Branch}
    (hd : c.decideBranch items b0 = false) :
    c.closed (c.settle b0) = false ∧ ∃ sol,
      solve c.strat.theory c.reads (c.bounds ++ (c.settle b0).lits) = some sol ∧
      ((∀ it ∈ items, c.isOpen (c.settle b0) sol it = false) ∨
        ∃ it rest, (∀ x, x ∈ items ↔ x = it ∨ x ∈ rest) ∧ rest.length < items.length ∧
          c.isOpen (c.settle b0) sol it = true ∧ ∃ cs ∈ c.itemCases sol it,
            c.decideBranch rest { c.settle b0 with lits := (c.settle b0).lits ++ cs } = false) := by
  unfold Ctx.decideBranch at hd
  try dsimp only at hd
  by_cases hcl : c.closed (c.settle b0) = true
  · rw [ite_eq_left hcl] at hd
    cases hd
  · rw [ite_eq_right hcl] at hd
    refine ⟨Bool.eq_false_iff.2 hcl, ?_⟩
    generalize hbdef : c.settle b0 = b at hd ⊢
    rcases hsol : solve c.strat.theory c.reads (c.bounds ++ b.lits) with _ | sol
    · rw [hsol] at hd
      simp at hd
    · rw [hsol] at hd
      try dsimp only at hd
      refine ⟨sol, rfl, ?_⟩
      by_cases hemp : (items.filter (c.isOpen b sol)).isEmpty = true
      · left
        intro it hit
        cases h1 : c.isOpen b sol it
        · rfl
        · exfalso
          have h2 : it ∈ items.filter (c.isOpen b sol) := List.mem_filter.2 ⟨hit, h1⟩
          rw [List.isEmpty_iff.1 hemp] at h2
          exact List.not_mem_nil h2
      · rw [ite_eq_right hemp] at hd
        right
        rcases htk : takeNthWhere (c.isOpen b sol)
            (c.strat.split (List.filter (c.isOpen b sol) items) %
              (List.filter (c.isOpen b sol) items).length) items with _ | ⟨it, rest, hrest⟩
        · exfalso
          have h1 := takeNthWhere_none _ _ _ htk
          have h2 : 0 < (List.filter (c.isOpen b sol) items).length := by
            cases h3 : List.filter (c.isOpen b sol) items with
            | nil => rw [h3] at hemp; exact absurd rfl hemp
            | cons _ _ => simp
          have h3 := Nat.mod_lt (c.strat.split (List.filter (c.isOpen b sol) items)) h2
          omega
        · rw [htk] at hd
          try dsimp only at hd
          obtain ⟨l1, l2, h1, h2⟩ := takeNthWhere_split _ items _ it rest hrest htk
          refine ⟨it, rest, fun x => ?_, hrest, Decide.takeNthWhere_spec _ items _ it rest hrest htk, ?_⟩
          · rw [h1, h2]
            exact mem_cons_mid
          · obtain ⟨cs, hcs, hf⟩ := List.all_eq_false.1 hd
            exact ⟨cs, hcs, Bool.eq_false_iff.2 hf⟩

/-- `decideBranch` gives `false` where the settled branch is not closed, has
solutions, and every item it can take has a case whose branch is decided
`false`. -/
theorem decide_false_of {c : Ctx} {items : List Item} {b0 : Branch}
    (hcl : c.closed (c.settle b0) = false) {sol : Sol}
    (hs : solve c.strat.theory c.reads (c.bounds ++ (c.settle b0).lits) = some sol)
    (hstep : ∀ it rest, it ∈ items → (∀ x ∈ rest, x ∈ items) → rest.length < items.length →
      c.isOpen (c.settle b0) sol it = true → ∃ cs ∈ c.itemCases sol it,
        c.decideBranch rest { c.settle b0 with lits := (c.settle b0).lits ++ cs } = false) :
    c.decideBranch items b0 = false := by
  have hnc : ¬ (c.closed (c.settle b0) = true) := by rw [hcl]; exact Bool.false_ne_true
  unfold Ctx.decideBranch
  try dsimp only
  rw [ite_eq_right hnc]
  generalize hbdef : c.settle b0 = b at hs hstep
  rw [hs]
  try dsimp only
  split
  · rfl
  · rcases htk : takeNthWhere (c.isOpen b sol)
        (c.strat.split (List.filter (c.isOpen b sol) items) %
          (List.filter (c.isOpen b sol) items).length) items with _ | ⟨it, rest, hrest⟩
    · rfl
    · obtain ⟨l1, l2, h1, h2⟩ := takeNthWhere_split _ items _ it rest hrest htk
      obtain ⟨cs, hcs, hf⟩ := hstep it rest (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
        (fun x hx => by
          rw [h1]
          rw [h2] at hx
          exact (mem_cons_mid (y := it)).2 (Or.inr hx))
        hrest (Decide.takeNthWhere_spec _ items _ it rest hrest htk)
      show (c.itemCases sol it).all (fun cs => c.decideBranch rest { b with lits := b.lits ++ cs }) = false
      exact Decide.all_false_of hcs hf

/-! ## The items of the problem -/

/-- Every `ne` literal a literal can reach through its ways and negations, at
the polarity `pol`, is an item of `U`. -/
def NO (U : List Item) : Lit → Bool → Prop
  | .ne e, pol => pol = true → Item.ne e ∈ U
  | .eq e, pol => pol = false → Item.ne e ∈ U
  | .band a b, pol => NO U a pol ∧ NO U b pol
  | .bor a b, pol => NO U a pol ∧ NO U b pol
  | .bxor a b, _ => NO U a true ∧ NO U a false ∧ NO U b true ∧ NO U b false
  | .bnot a, pol => NO U a (!pol)
  | .le _, _ => True
  | .excl _ _, _ => True
  | .inSet _ _, _ => True
  | .dom _ _ _, _ => True
  | .same _ _ _ _ _, _ => True

theorem NO_neg (U : List Item) :
    ∀ l : Lit, (NO U l.neg true ↔ NO U l false) ∧ (NO U l.neg false ↔ NO U l true)
  | .le _ => by simp [Lit.neg, NO]
  | .eq _ => by simp [Lit.neg, NO]
  | .ne _ => by simp [Lit.neg, NO]
  | .excl _ _ => by simp [Lit.neg, NO]
  | .inSet _ _ => by simp [Lit.neg, NO]
  | .dom _ _ _ => by simp [Lit.neg, NO]
  | .same _ _ _ _ _ => by simp [Lit.neg, NO]
  | .band a b => by
    obtain ⟨ha1, ha2⟩ := NO_neg U a
    obtain ⟨hb1, hb2⟩ := NO_neg U b
    simp [Lit.neg, NO, ha1, ha2, hb1, hb2]
  | .bor a b => by
    obtain ⟨ha1, ha2⟩ := NO_neg U a
    obtain ⟨hb1, hb2⟩ := NO_neg U b
    simp [Lit.neg, NO, ha1, ha2, hb1, hb2]
  | .bxor a b => by
    obtain ⟨ha1, ha2⟩ := NO_neg U a
    simp only [Lit.neg, NO, ha1, ha2]
    constructor <;> constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, h3, h4⟩
  | .bnot a => by
    simp [Lit.neg, NO]

/-- A way of a literal whose reachable `ne` literals are items has only such
literals. -/
theorem NO_ways {U : List Item} : ∀ (l : Lit), NO U l true → ∀ w ∈ Lit.ways l, ∀ m ∈ w, NO U m true
  | .band a b, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw
    subst hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · exact h.1
    · exact h.2
  | .bor a b, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl
    · rw [List.mem_singleton] at hm; subst hm; exact h.1
    · rw [List.mem_singleton] at hm; subst hm; exact h.2
  | .bxor a b, h, w, hw, m, hm => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Lit.ways, List.mem_cons, List.mem_nil_iff, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · exact h1
      · exact (NO_neg U b).1.2 h4
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl
      · exact (NO_neg U a).1.2 h2
      · exact h3
  | .bnot a, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw
    subst hw
    rw [List.mem_singleton] at hm
    subst hm
    exact (NO_neg U a).1.2 h
  | .inSet e s, _, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_map] at hw
    obtain ⟨k, _, rfl⟩ := hw
    rw [List.mem_singleton] at hm
    subst hm
    simp [NO]
  | .le e, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h
  | .eq e, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h
  | .ne e, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h
  | .excl e s, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h
  | .dom p cs pos, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h
  | .same v q v' q' pos, h, w, hw, m, hm => by
    simp only [Lit.ways, List.mem_singleton] at hw; subst hw
    rw [List.mem_singleton] at hm; subst hm; exact h

/-- A literal every `ne` literal of whose closure at `pol` is an item reaches
only items. -/
theorem NO_clos {U : List Item} :
    ∀ (x : Lit) (pol : Bool), (∀ e, Lit.ne e ∈ Lit.clos pol x → Item.ne e ∈ U) → NO U x pol
  | .le _, _, _ => by simp [NO]
  | .eq e, pol, h => by
    intro hp
    subst hp
    exact h e (by simp [Lit.clos, Lit.neg])
  | .ne e, pol, h => by
    intro hp
    subst hp
    exact h e (by simp [Lit.clos])
  | .excl _ _, _, _ => by simp [NO]
  | .inSet _ _, _, _ => by simp [NO]
  | .dom _ _ _, _, _ => by simp [NO]
  | .same _ _ _ _ _, _, _ => by simp [NO]
  | .band a b, pol, h =>
    ⟨NO_clos a pol (fun e he => h e (by
        simp only [Lit.clos]; exact List.mem_cons_of_mem _ (List.mem_append_left _ he))),
      NO_clos b pol (fun e he => h e (by
        simp only [Lit.clos]; exact List.mem_cons_of_mem _ (List.mem_append_right _ he)))⟩
  | .bor a b, pol, h =>
    ⟨NO_clos a pol (fun e he => h e (by
        simp only [Lit.clos]; exact List.mem_cons_of_mem _ (List.mem_append_left _ he))),
      NO_clos b pol (fun e he => h e (by
        simp only [Lit.clos]; exact List.mem_cons_of_mem _ (List.mem_append_right _ he)))⟩
  | .bxor a b, pol, h => by
    have hm : ∀ e, Lit.ne e ∈ Lit.clos true a ++ Lit.clos false a ++ Lit.clos true b ++
        Lit.clos false b → Item.ne e ∈ U := fun e he => h e (by
      simp only [Lit.clos]; exact List.mem_cons_of_mem _ he)
    refine ⟨NO_clos a true (fun e he => hm e ?_), NO_clos a false (fun e he => hm e ?_),
      NO_clos b true (fun e he => hm e ?_), NO_clos b false (fun e he => hm e ?_)⟩ <;>
      simp only [List.mem_append] <;> simp [he]
  | .bnot a, pol, h =>
    NO_clos a (!pol) (fun e he => h e (by simp only [Lit.clos]; exact List.mem_cons_of_mem _ he))

/-- The literals the items of a completed problem are drawn from. -/
def srcLits (st : St) : List Lit :=
  st.lits ++ st.facts.map (·.concl) ++ st.insts.map (·.concl) ++
    st.defs.flatMap (fun d => d.cases.flatMap id) ++
    st.choices.flatMap (fun ch => ch.cases.flatMap id)

theorem mem_universe (st : St) (it : Item) :
    it ∈ itemUniverse st ↔
      (∃ l ∈ dedup ((srcLits st).flatMap (Lit.clos true)), itemOf l = some it) ∨
      (∃ pr ∈ readPairs st.reads, ∃ d ∈ subDiffs pr.1 pr.2, it = Item.ne d) ∨
      (∃ d ∈ st.defs, it = Item.defn d.atom) ∨
      (∃ pr ∈ readPairs st.reads, it = Item.pair pr.1 pr.2) := by
  unfold itemUniverse
  rw [FM.mem_dedup]
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_map]
  unfold srcLits
  constructor
  · rintro (((⟨l, hl, hi⟩ | ⟨pr, hpr, d, hd, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨pr, hpr, rfl⟩)
    · exact Or.inl ⟨l, hl, hi⟩
    · exact Or.inr (Or.inl ⟨pr, hpr, d, hd, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨d, hd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨pr, hpr, rfl⟩))
  · rintro (⟨l, hl, hi⟩ | ⟨pr, hpr, d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨pr, hpr, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨l, hl, hi⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨pr, hpr, d, hd, rfl⟩))
    · exact Or.inl (Or.inr ⟨d, hd, rfl⟩)
    · exact Or.inr ⟨pr, hpr, rfl⟩

theorem itemOf_ne (e : Affine) : itemOf (Lit.ne e) = some (Item.ne e) := rfl

theorem itemOf_pair {l : Lit} {r r' : Read} : itemOf l ≠ some (Item.pair r r') := by
  unfold itemOf
  split
  · simp
  · split <;> simp

theorem src_NO (st : St) : ∀ x ∈ srcLits st, NO (itemUniverse st) x true := by
  intro x hx
  apply NO_clos
  intro e he
  refine (mem_universe st _).2 (Or.inl ⟨Lit.ne e, ?_, itemOf_ne e⟩)
  rw [FM.mem_dedup]
  exact List.mem_flatMap.2 ⟨x, hx, he⟩

theorem pair_of_universe {st : St} {r r' : Read} (h : Item.pair r r' ∈ itemUniverse st) :
    (r, r') ∈ readPairs st.reads := by
  rcases (mem_universe st _).1 h with ⟨l, _, hl⟩ | ⟨pr, _, d, _, hd⟩ | ⟨d, _, hd⟩ | ⟨pr, hpr, hd⟩
  · exact (itemOf_pair hl).elim
  · cases hd
  · cases hd
  · cases hd
    exact hpr

theorem ne_of_pair {st : St} {r r' : Read} (h : (r, r') ∈ readPairs st.reads) {d : Affine}
    (hd : d ∈ subDiffs r r') : Item.ne d ∈ itemUniverse st :=
  (mem_universe st _).2 (Or.inr (Or.inl ⟨(r, r'), h, d, hd, rfl⟩))

theorem readPairs_mem : ∀ {reads : List Read} {r r' : Read}, (r, r') ∈ readPairs reads →
    r ∈ reads ∧ r' ∈ reads
  | [], _, _, h => by simp [readPairs] at h
  | x :: rest, r, r', h => by
    unfold readPairs at h
    rcases List.mem_append.1 h with h1 | h1
    · obtain ⟨s, hs, he⟩ := List.mem_map.1 h1
      cases he
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_filter.1 hs).1⟩
    · obtain ⟨h2, h3⟩ := readPairs_mem h1
      exact ⟨List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩

/-- The gaps of an exclusion are bounds of its expression against members of
its set. -/
theorem gap_lits (e : Affine) (s : List Int) : ∀ cs ∈ gaps e s, ∀ l ∈ cs,
    ∃ k : Int, l = Lit.le (e - Affine.ofConst k + 1) ∨ l = Lit.le (Affine.ofConst k - e + 1) := by
  intro cs hcs l hl
  cases s with
  | nil =>
    simp only [gaps, List.mem_singleton] at hcs
    subst hcs
    exact (List.not_mem_nil hl).elim
  | cons s0 t =>
    rw [Decide.gaps_cons] at hcs
    rcases List.mem_append.1 hcs with h1 | h1
    · rcases List.mem_append.1 h1 with h2 | h2
      · rw [List.mem_singleton] at h2
        subst h2
        rw [List.mem_singleton] at hl
        exact ⟨s0, Or.inl hl⟩
      · obtain ⟨ab, _, hab⟩ := List.mem_filterMap.1 h2
        unfold Decide.gapOf at hab
        split at hab
        · cases hab
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl
          · exact ⟨ab.1, Or.inr rfl⟩
          · exact ⟨ab.2, Or.inl rfl⟩
        · cases hab
    · rw [List.mem_singleton] at h1
      subst h1
      rw [List.mem_singleton] at hl
      exact ⟨_, Or.inr hl⟩

/-! ## Literals a leaf's solutions already decide -/

/-- A literal the solutions `solL` of the branch `L` already decide
(`Der.Inert`), over its atoms and the reads, near at `L`, and, for a
disequality, held apart at `L`. -/
def Fixed (c : Ctx) (L : Branch) (solL : Sol) (m : Lit) : Prop :=
  Der.Inert solL (c.bounds ++ L.lits) m ∧
  (∀ a ∈ m.atoms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads) ∧
  (∀ a ∈ m.atoms, a ∈ nearSet c L.lits) ∧
  (∀ d, m = Lit.ne d → heldApart solL L.lits d = true)

theorem fixed_shape {c : Ctx} {L : Branch} {solL : Sol} {m : Lit} (h : Fixed c L solL m) :
    (∃ d, m = Lit.eq d) ∨ (∃ d, m = Lit.ne d) ∨ (∃ f, m = Lit.le f) := by
  obtain ⟨hi, _⟩ := h
  cases m with
  | eq d => exact Or.inl ⟨d, rfl⟩
  | ne d => exact Or.inr (Or.inl ⟨d, rfl⟩)
  | le f => exact Or.inr (Or.inr ⟨f, rfl⟩)
  | _ => exact False.elim hi

theorem litAtoms_bounds {c : Ctx} {ls : List Lit} :
    ∀ a ∈ litAtoms ls, a ∈ litAtoms (c.bounds ++ ls) ++ readAtoms c.reads := by
  intro a ha
  exact List.mem_append_left _ (litAtoms_sub (fun l hl => List.mem_append_right _ hl) a ha)

theorem atoms_bounds_mono {c : Ctx} {ls ls' : List Lit} (h : ∀ l ∈ ls, l ∈ ls') :
    ∀ a ∈ litAtoms (c.bounds ++ ls) ++ readAtoms c.reads,
      a ∈ litAtoms (c.bounds ++ ls') ++ readAtoms c.reads := by
  intro a ha
  rcases List.mem_append.1 ha with h1 | h1
  · exact List.mem_append_left _ (litAtoms_sub (append_sub h) a h1)
  · exact List.mem_append_right _ h1

/-- A literal a leaf's solutions decide is decided by the solutions of more
literals, unless the theory step finds those contradictory. -/
theorem fixed_kept (H : Prem) {c : Ctx} {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {X : List Lit} {solX : Sol}
    (hX : solve c.strat.theory c.reads (c.bounds ++ (L.lits ++ X)) = some solX)
    (hT : theory c.strat.theory c.reads (c.bounds ++ (L.lits ++ X)) = false)
    {m : Lit} (hm : Fixed c L solL m) : Der.Inert solX (c.bounds ++ (L.lits ++ X)) m := by
  have hsub : ∀ l ∈ c.bounds ++ L.lits, l ∈ c.bounds ++ (L.lits ++ X) := by
    intro l hl
    rcases List.mem_append.1 hl with h1 | h1
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_append_left _ h1)
  have hF := finer_of H hLs hX hsub
  obtain ⟨hi, hat, _, hh⟩ := hm
  cases m with
  | eq d => exact hF.zero hat hi
  | ne d =>
    refine ⟨fun h0 => ?_, heldApart_lift hF (ls := L.lits) (fun l hl => List.mem_append_right _
      (List.mem_append_left _ hl)) litAtoms_bounds hat (hh d rfl)⟩
    have h1 := heldApart_zero hF (ls := L.lits) (fun l hl => List.mem_append_right _
      (List.mem_append_left _ hl)) litAtoms_bounds hX hat hi.1 (hh d rfl) h0
    rw [hT] at h1
    cases h1
  | le f =>
    rcases hi with ⟨hk, hle⟩ | ⟨g, hg, hfg⟩
    · obtain ⟨hk', hc⟩ := hF.const hat hk
      exact Or.inl ⟨hk', by rw [hc]; exact hle⟩
    · refine Or.inr ⟨g, hsub _ hg, hF.same hat (fun a ha => ?_) hfg⟩
      exact List.mem_append_left _ (mem_litAtoms hg ha)
  | _ => exact False.elim hi

/-- The literals of a list that are not among a leaf's. -/
def extra (L : Branch) (S : List Lit) : List Lit := S.filter (fun l => !L.lits.contains l)

theorem extra_fixed {c : Ctx} {L : Branch} {solL : Sol} {S : List Lit}
    (hS : ∀ l ∈ S, l ∈ L.lits ∨ Fixed c L solL l) : ∀ m ∈ extra L S, Fixed c L solL m := by
  intro m hm
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
  rcases hS m h1 with h3 | h3
  · exfalso
    have h4 : L.lits.contains m = true := List.contains_iff_mem.2 h3
    rw [h4] at h2
    cases h2
  · exact h3

theorem mem_extra {L : Branch} {S : List Lit} {l : Lit} (hl : l ∈ S) :
    l ∈ L.lits ∨ l ∈ extra L S := by
  by_cases h : l ∈ L.lits
  · exact Or.inl h
  · refine Or.inr (List.mem_filter.2 ⟨hl, ?_⟩)
    have h1 : L.lits.contains l = false := by
      cases h2 : L.lits.contains l
      · rfl
      · exact absurd (List.contains_iff_mem.1 h2) h
    rw [h1]
    rfl

theorem fixed_atoms {c : Ctx} {L : Branch} {solL : Sol} {ms : List Lit}
    (hms : ∀ m ∈ ms, Fixed c L solL m) :
    ∀ a ∈ litAtoms ms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads := by
  intro a ha
  obtain ⟨m, hm, ham⟩ := List.mem_flatMap.1 ha
  exact (hms m hm).2.1 a ham

/-- A set contradictory in the other strategy's context whose literals are
among a leaf's and literals its solutions decide makes the leaf's literals
contradictory with the same additions. -/
theorem contra_transfer (H : Prem) {c c' : Ctx} (hA : Alike c c') {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {S : List Lit}
    (hS : ∀ l ∈ S, l ∈ L.lits ∨ Fixed c L solL l) (X : List Lit)
    (h : c'.contra (S ++ X) = true) : c.contra (L.lits ++ X) = true := by
  unfold Ctx.contra at h ⊢
  rw [hA.reads, hA.bounds] at h
  rcases hX : solve c.strat.theory c.reads (c.bounds ++ (L.lits ++ X)) with _ | solX
  · exact TheoryProof.theory_none hX
  · cases hT : theory c.strat.theory c.reads (c.bounds ++ (L.lits ++ X))
    · exfalso
      have hms := extra_fixed hS
      have hin : ∀ m ∈ extra L S, Der.Inert solX (c.bounds ++ (L.lits ++ X)) m :=
        fun m hm => fixed_kept H hLs hX hT (hms m hm)
      have hat : ∀ a ∈ litAtoms (extra L S),
          a ∈ litAtoms (c.bounds ++ (L.lits ++ X)) ++ readAtoms c.reads := by
        intro a ha
        exact atoms_bounds_mono (fun l hl => List.mem_append_left _ hl) a (fixed_atoms hms a ha)
      have hbig : theory c'.strat.theory c.reads (c.bounds ++ (L.lits ++ X) ++ extra L S) = true := by
        refine H.set _ _ _ _ _ (fun l hl => ?_) h
        rcases List.mem_append.1 hl with h1 | h1
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · rcases List.mem_append.1 h1 with h2 | h2
          · rcases mem_extra (L := L) h2 with h3 | h3
            · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ h3))
            · exact List.mem_append_right _ h3
          · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ h2))
      have h1 := (H.inert c.strat.theory c'.strat.theory c.reads _ _ solX hX hin hat).2 hbig
      rw [hT] at h1
      cases h1
    · rfl

theorem entails_transfer (H : Prem) {c c' : Ctx} (hA : Alike c c') {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {S : List Lit}
    (hS : ∀ l ∈ S, l ∈ L.lits ∨ Fixed c L solL l) {q : Lit} (h : c'.entails S q = true) :
    c.entails L.lits q = true := by
  unfold Ctx.entails at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro w hw
  exact contra_transfer H hA hLs hS w (h w hw)

theorem live_transfer (H : Prem) {c c' : Ctx} (hA : Alike c c') {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {S : List Lit}
    (hS : ∀ l ∈ S, l ∈ L.lits ∨ Fixed c L solL l) (X : List Lit)
    (hX : c.contra (L.lits ++ X) = false) : c'.contra (S ++ X) = false := by
  cases h : c'.contra (S ++ X)
  · rfl
  · rw [contra_transfer H hA hLs hS X h] at hX
    cases hX

/-- The other strategy's branch has solutions, and an expression over the
reads it fixes at zero the leaf's solutions fix at zero. -/
theorem solve_transfer (H : Prem) {c c' : Ctx} (hA : Alike c c') {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {S : List Lit}
    (hS : ∀ l ∈ S, l ∈ L.lits ∨ Fixed c L solL l) :
    ∃ solB, solve c'.strat.theory c'.reads (c'.bounds ++ S) = some solB ∧
      ∀ d : Affine, (∀ a ∈ d.atoms, a ∈ readAtoms c.reads) → solB.apply d = 0 → solL.apply d = 0 := by
  have hms := extra_fixed hS
  have hin : ∀ m ∈ extra L S, Der.Inert solL (c.bounds ++ L.lits) m := fun m hm => (hms m hm).1
  obtain ⟨⟨sol', hs', hback⟩, _⟩ :=
    H.inert c.strat.theory c.strat.theory c.reads _ _ solL hLs hin (fixed_atoms hms)
  have hsub : ∀ l ∈ c.bounds ++ S, l ∈ c.bounds ++ L.lits ++ extra L S := by
    intro l hl
    rcases List.mem_append.1 hl with h1 | h1
    · exact List.mem_append_left _ (List.mem_append_left _ h1)
    · rcases mem_extra (L := L) h1 with h2 | h2
      · exact List.mem_append_left _ (List.mem_append_right _ h2)
      · exact List.mem_append_right _ h2
  rw [hA.reads, hA.bounds]
  rcases hB : solve c'.strat.theory c.reads (c.bounds ++ S) with _ | solB
  · have h1 := (H.sol c'.strat.theory c.strat.theory c.reads _ _ hsub).1 hB
    rw [hs'] at h1
    cases h1
  · refine ⟨solB, rfl, fun d hd h0 => ?_⟩
    have hF := finer_of H hB hs' hsub
    have h1 := hF.zero (fun a ha => List.mem_append_right _ (hd a ha)) h0
    exact (hback d (fun a ha => List.mem_append_right _ (hd a ha))).1 h1

/-! ## Reflection: the other strategy's branch settles within the leaf -/

/-- What a branch that is settled and not closed gives the reflection. -/
structure Base (c : Ctx) (Q : Lit → Prop) (R L : Branch) (solL : Sol) : Prop where
  tracks : TB c Q R L
  settled : Settled c L
  live : c.contra L.lits = false
  nonempty : ∀ ch ∈ L.choices, ch.cases ≠ []
  sol : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL

theorem filter_length_mono {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | x :: l, h => by
    have ih := filter_length_mono l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h x List.mem_cons_self hp)]
      simp only [List.length_cons]
      omega
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q x = true
      · rw [List.filter_cons_of_pos hq]
        simp only [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg hq]
        exact ih

/-- A case of a root choice consistent with the leaf stays among the cases
the other strategy's branch keeps. -/
theorem keep_case (H : Prem) {c c' : Ctx} (hA : Alike c c') {L : Branch} {solL : Sol}
    (hLs : solve c.strat.theory c.reads (c.bounds ++ L.lits) = some solL) {ls : List Lit}
    (hls : ∀ l ∈ ls, l ∈ L.lits ∨ Fixed c L solL l) {ch0 ch : Choice} (hl : Left c' ls ch0 ch)
    {x : List Lit} (hx : x ∈ ch0.cases) (hc : c.contra (L.lits ++ x) = false) : x ∈ ch.cases := by
  rcases hl.cases with h1 | ⟨_, S, hS, h1⟩
  · rw [h1]
    exact hx
  · rw [h1]
    refine List.mem_filter.2 ⟨hx, ?_⟩
    rw [live_transfer H hA hLs (fun l hl => hls l (hS l hl)) x hc]
    rfl

/-- A case among a leaf's literals is consistent with them. -/
theorem live_of_lits (H : Prem) {c : Ctx} {L : Branch} (hlive : c.contra L.lits = false)
    {x : List Lit} (hx : ∀ l ∈ x, l ∈ L.lits) : c.contra (L.lits ++ x) = false :=
  live_of_sub H hlive hx

/-- Probing one choice of the other strategy's branch adds only the leaf's
literals. -/
theorem reflect_probeOne (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {near : Atom → Bool} {acc : Branch} {ch : Choice}
    {rest : List Choice} (hn : ∀ a, near a = true → a ∈ nearSet c' acc.lits)
    (hacc : ∀ l ∈ acc.lits, l ∈ L.lits ∨ Fixed c L solL l)
    (h : Tracks c' (fun _ => True) R acc.lits (acc.choices ++ ch :: rest) acc.pending) :
    ∀ l ∈ (c'.probeOne near acc ch).lits, l ∈ acc.lits ∨ l ∈ L.lits := by
  obtain ⟨ch0, hch0, hl0⟩ := h.choices ch (List.mem_append_right _ List.mem_cons_self)
  have hlitA : ∀ a ∈ litAtoms acc.lits, a ∈ nearSet c L.lits := by
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatMap.1 ha
    rcases hacc l hl with h1 | h1
    · exact litAtoms_near c a (mem_litAtoms h1 hal)
    · exact h1.2.2.1 a hal
  rcases probeOne_cases c' near acc ch with ⟨hnr, cs, hf, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩
  · rw [he]
    intro l hl
    rcases List.mem_append.1 hl with h1 | h1
    · exact Or.inl h1
    · right
      have hnear : IsNear c L.lits ch0 :=
        isNear_mono hA hlitA (hl0.near_iff.1 (isNear_of_any hn hnr))
      have hfB : ch0.cases.filter (fun x => !c'.contra (acc.lits ++ x)) = [cs] := by
        rw [← hl0.filter H]
        exact hf
      rcases hL.tracks.roots ch0 hch0 with ⟨chL, hchL, hlL⟩ | ⟨_, S, cs0, hS, hf0, hcs0⟩
      · exfalso
        have hnL : IsNear c L.lits chL := hlL.near_iff.2 hnear
        have hsl := settled_left H hL.settled hchL hlL hnL
        have hne := hL.nonempty chL hchL
        have hlen := (hL.settled.choices chL hchL hnL).2
        have hmono := filter_length_mono (p := fun x => !c.contra (L.lits ++ x))
          (q := fun x => !c'.contra (acc.lits ++ x)) ch0.cases (fun x _ hx => by
            have h2 : c.contra (L.lits ++ x) = false := by simpa using hx
            rw [live_transfer H hA hL.sol hacc x h2]
            rfl)
        rw [hfB, ← hsl] at hmono
        simp only [List.length_singleton] at hmono
        cases h3 : chL.cases with
        | nil => exact hne h3
        | cons y ys =>
          rw [h3] at hlen hmono
          cases ys with
          | nil => exact hlen rfl
          | cons _ _ => simp at hmono
      · have hcs0m : cs0 ∈ ch0.cases :=
          (List.mem_filter.1 (by rw [hf0]; exact List.mem_singleton_self cs0)).1
        have hlive := live_of_lits H hL.live hcs0
        have h2 : cs0 ∈ ch0.cases.filter (fun x => !c'.contra (acc.lits ++ x)) := by
          refine List.mem_filter.2 ⟨hcs0m, ?_⟩
          rw [live_transfer H hA hL.sol hacc cs0 hlive]
          rfl
        rw [hfB, List.mem_singleton] at h2
        subst h2
        exact hcs0 l h1
  · rw [he]
    intro l hl
    exact Or.inl hl
  · rw [he]
    intro l hl
    exact Or.inl hl

theorem reflect_probeEach (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) (near : Atom → Bool) {base : List Lit}
    (hbase : ∀ l ∈ base, l ∈ L.lits ∨ Fixed c L solL l) :
    ∀ (n : Nat) (acc : Branch) (todo : List Choice), todo.length < n →
      (∀ a, near a = true → a ∈ nearSet c' acc.lits) →
      (∀ l ∈ acc.lits, l ∈ base ∨ l ∈ L.lits) →
      Tracks c' (fun _ => True) R acc.lits (acc.choices ++ todo) acc.pending →
      ∀ l ∈ (c'.probeEach near acc todo).lits, l ∈ base ∨ l ∈ L.lits
  | 0, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, acc, todo, hn, hnear, hlits, h => by
    unfold Ctx.probeEach
    rcases htk : takeAt todo (c'.strat.probe todo % todo.length) with _ | ⟨ch, rest, hlt⟩
    · exact hlits
    · show ∀ l ∈ (c'.probeEach near (c'.probeOne near acc ch) rest).lits, l ∈ base ∨ l ∈ L.lits
      obtain ⟨l1, l2, h1, h2⟩ := takeAt_split todo _ ch rest hlt htk
      have h' : Tracks c' (fun _ => True) R acc.lits (acc.choices ++ ch :: rest) acc.pending := by
        refine h.perm (fun x => ?_) (fun _ => Iff.rfl)
        rw [h1, h2]
        exact mem_mid
      have hacc : ∀ l ∈ acc.lits, l ∈ L.lits ∨ Fixed c L solL l := by
        intro l hl
        rcases hlits l hl with h3 | h3
        · exact hbase l h3
        · exact Or.inl h3
      have hstep := probeOne_tracks H (rootGood_true R) hnear h'
      have hlits' := reflect_probeOne H hA hL hnear hacc h'
      refine reflect_probeEach H hA hL near hbase n _ rest (by omega) ?_ ?_ hstep
      · intro a ha
        obtain ⟨xs, hxs⟩ := Decide.probeOne_ext c' near (base := acc) ⟨[], (List.append_nil _).symm⟩ ch
        rw [hxs]
        exact nearSet_mono (alike_refl c') (fun b hb => litAtoms_near c' b
          (litAtoms_sub (fun l hl => List.mem_append_left _ hl) b hb)) a (hnear a ha)
      · intro l hl
        rcases hlits' l hl with h3 | h3
        · exact hlits l h3
        · exact Or.inr h3

theorem reflect_probePass (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {b : Branch}
    (hb : ∀ l ∈ b.lits, l ∈ L.lits ∨ Fixed c L solL l) (h : TB c' (fun _ => True) R b) :
    ∀ l ∈ (c'.probePass b).lits, l ∈ b.lits ∨ l ∈ L.lits := by
  unfold Ctx.probePass
  exact reflect_probeEach H hA hL _ hb (b.choices.length + 1) { b with choices := [] } b.choices
    (by omega) (near_contains c' b) (fun l hl => Or.inl hl) (by rw [List.nil_append]; exact h)

theorem reflect_assertFold (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {base : List Lit}
    (hbase : ∀ l ∈ base, l ∈ L.lits ∨ Fixed c L solL l) :
    ∀ (todo : List Impl) (acc : Branch), (∀ l ∈ acc.lits, l ∈ base ∨ l ∈ L.lits) →
      Tracks c' (fun _ => True) R acc.lits acc.choices (acc.pending ++ todo) →
      ∀ l ∈ (todo.foldl (Decide.assertStep c') acc).lits, l ∈ base ∨ l ∈ L.lits
  | [], acc, hl, _ => hl
  | i :: todo, acc, hl, h => by
    rw [List.foldl_cons]
    have hacc : ∀ l ∈ acc.lits, l ∈ L.lits ∨ Fixed c L solL l := by
      intro l hl'
      rcases hl l hl' with h3 | h3
      · exact hbase l h3
      · exact Or.inl h3
    have hiR : i ∈ R.pending := h.pending i (List.mem_append_right _ List.mem_cons_self)
    rcases assertStep_cases c' acc i with ⟨hent, he⟩ | ⟨_, he⟩
    · rw [he]
      have hconcl : i.concl ∈ L.lits := by
        rcases hL.tracks.asserted i hiR with h1 | h1
        · exfalso
          have h2 := hL.settled.pending i h1
          have h3 : i.prem.all (c.entails L.lits) = true := by
            rw [List.all_eq_true] at hent ⊢
            intro q hq
            exact entails_transfer H hA hL.sol hacc (hent q hq)
          rw [h2] at h3
          cases h3
        · exact h1
      refine reflect_assertFold H hA hL hbase todo _ (fun l hl' => ?_) ?_
      · rcases List.mem_append.1 hl' with h1 | h1
        · exact hl l h1
        · rw [List.mem_singleton] at h1
          subst h1
          exact Or.inr hconcl
      · have hs : ∀ l ∈ acc.lits, l ∈ acc.lits ++ [i.concl] := fun l h1 => List.mem_append_left _ h1
        refine ⟨fun _ _ => trivial, fun l h1 => hs l (h.lits l h1), fun ch hch => ?_,
          fun ch0 hch0 => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · obtain ⟨ch0, h0, hl0⟩ := h.choices ch hch
          exact ⟨ch0, h0, hl0.mono hs⟩
        · rcases h.roots ch0 hch0 with ⟨ch, hch, hl0⟩ | hd
          · exact Or.inl ⟨ch, hch, hl0.mono hs⟩
          · exact Or.inr (hd.mono hs)
        · exact h.pending j (append_sub (fun x hx => List.mem_cons_of_mem _ hx) j hj)
        · rcases h.asserted j hj with h1 | h1
          · rcases (mem_cons_mid (A := acc.pending) (B := todo)).1 h1 with rfl | h2
            · exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
            · exact Or.inl h2
          · exact Or.inr (hs _ h1)
    · rw [he]
      refine reflect_assertFold H hA hL hbase todo _ hl ?_
      show Tracks c' (fun _ => True) R acc.lits acc.choices ((acc.pending ++ [i]) ++ todo)
      rw [List.append_assoc]
      exact h

theorem reflect_assertPass (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {b : Branch}
    (hb : ∀ l ∈ b.lits, l ∈ L.lits ∨ Fixed c L solL l) (h : TB c' (fun _ => True) R b) :
    ∀ l ∈ (c'.assertPass b).lits, l ∈ b.lits ∨ l ∈ L.lits := by
  rw [Decide.assertPass_eq]
  exact reflect_assertFold H hA hL hb b.pending { b with pending := [] } (fun l hl => Or.inl hl)
    (by rw [List.nil_append]; exact h)

theorem reflect_settle_lt (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) :
    ∀ (n : Nat) (b : Branch), b.measure < n → (∀ l ∈ b.lits, l ∈ L.lits ∨ Fixed c L solL l) →
      TB c' (fun _ => True) R b → ∀ l ∈ (c'.settle b).lits, l ∈ b.lits ∨ l ∈ L.lits
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, hb, h => by
    have hR0 := rootGood_true R
    have hp := reflect_probePass H hA hL hb h
    have hpb : ∀ l ∈ (c'.probePass b).lits, l ∈ L.lits ∨ Fixed c L solL l := by
      intro l hl
      rcases hp l hl with h1 | h1
      · exact hb l h1
      · exact Or.inl h1
    have hpt := probePass_tracks H hR0 h
    have ha := reflect_assertPass H hA hL hpb hpt
    have hab : ∀ l ∈ (c'.assertPass (c'.probePass b)).lits, l ∈ b.lits ∨ l ∈ L.lits := by
      intro l hl
      rcases ha l hl with h1 | h1
      · exact hp l h1
      · exact Or.inr h1
    unfold Ctx.settle
    try dsimp only
    rcases hbel : below Branch.measure (c'.assertPass (c'.probePass b)) b with _ | ⟨b'', hlt⟩
    · exact hab
    · have he : b'' = c'.assertPass (c'.probePass b) := Decide.below_val hbel
      subst he
      have hrec := reflect_settle_lt H hA hL n _ (by omega) (fun l hl => by
          rcases hab l hl with h1 | h1
          · exact hb l h1
          · exact Or.inl h1) (assertPass_tracks H hR0 hpt)
      intro l hl
      rcases hrec l hl with h1 | h1
      · exact hab l h1
      · exact Or.inr h1

/-- A choice of the other strategy's branch keeps a case. -/
theorem keep_nonempty (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {ls : List Lit}
    (hls : ∀ l ∈ ls, l ∈ L.lits ∨ Fixed c L solL l) (hlitA : ∀ a ∈ litAtoms ls, a ∈ nearSet c L.lits)
    {ch0 ch : Choice} (hch0 : ch0 ∈ R.choices) (hl : Left c' ls ch0 ch) : ∃ x, x ∈ ch.cases := by
  rcases hL.tracks.roots ch0 hch0 with ⟨chL, hchL, hlL⟩ | ⟨_, S, cs0, hS, hf0, hcs0⟩
  · cases hx : chL.cases with
    | nil => exact (hL.nonempty chL hchL hx).elim
    | cons x xs =>
      have hxL : x ∈ chL.cases := by rw [hx]; exact List.mem_cons_self
      have hx0 : x ∈ ch0.cases := hlL.sub x hxL
      rcases hl.cases with h1 | ⟨hn, S', hS', h1⟩
      · exact ⟨x, by rw [h1]; exact hx0⟩
      · have hnL : IsNear c L.lits chL := hlL.near_iff.2 (isNear_mono hA hlitA hn)
        have hc := (hL.settled.choices chL hchL hnL).1 x hxL
        exact ⟨x, keep_case H hA hL.sol hls hl hx0 hc⟩
  · exact ⟨cs0, keep_case H hA hL.sol hls hl
      (List.mem_filter.1 (by rw [hf0]; exact List.mem_singleton_self cs0)).1
      (live_of_lits H hL.live hcs0)⟩

/-- The other strategy's branch, settled, is not closed and has solutions. -/
theorem reflect_settle (H : Prem) {c c' : Ctx} (hA : Alike c c') {Q : Lit → Prop} {R L : Branch}
    {solL : Sol} (hL : Base c Q R L solL) {b : Branch}
    (hb : ∀ l ∈ b.lits, l ∈ L.lits ∨ Fixed c L solL l) (h : TB c' (fun _ => True) R b) :
    (∀ l ∈ (c'.settle b).lits, l ∈ b.lits ∨ l ∈ L.lits) ∧ TB c' (fun _ => True) R (c'.settle b) ∧
      c'.closed (c'.settle b) = false := by
  have hR0 := rootGood_true R
  have hl := reflect_settle_lt H hA hL (b.measure + 1) b (by omega) hb h
  have ht := settle_tracks H hR0 h
  have hB : ∀ l ∈ (c'.settle b).lits, l ∈ L.lits ∨ Fixed c L solL l := by
    intro l h1
    rcases hl l h1 with h2 | h2
    · exact hb l h2
    · exact Or.inl h2
  refine ⟨hl, ht, ?_⟩
  have hlive : c'.contra (c'.settle b).lits = false := by
    have h1 := live_transfer H hA hL.sol hB [] (by rw [List.append_nil]; exact hL.live)
    rw [List.append_nil] at h1
    exact h1
  unfold Ctx.closed
  rw [hlive, Bool.false_or]
  apply Decide.any_false_of
  intro ch hch
  show ch.cases.isEmpty = false
  obtain ⟨ch0, hch0, hl0⟩ := ht.choices ch hch
  have hlitA : ∀ a ∈ litAtoms (c'.settle b).lits, a ∈ nearSet c L.lits := by
    intro a ha
    obtain ⟨l, h1, hal⟩ := List.mem_flatMap.1 ha
    rcases hB l h1 with h2 | h2
    · exact litAtoms_near c a (mem_litAtoms h2 hal)
    · exact h2.2.2.1 a hal
  obtain ⟨x, hx⟩ := keep_nonempty H hA hL hB hlitA hch0 hl0
  cases h1 : ch.cases with
  | nil => rw [h1] at hx; exact absurd hx List.not_mem_nil
  | cons _ _ => rfl

/-! ## Pairs of reads -/

theorem any_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.any_cons, List.any_cons, h x List.mem_cons_self,
      any_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The atoms of a difference of two reads' subscripts are their paths'. -/
theorem subDiffs_atoms {r r' : Read} {d : Affine} (hd : d ∈ subDiffs r r') :
    ∀ a ∈ d.atoms, a ∈ pathAtoms r.path ++ pathAtoms r'.path := by
  obtain ⟨a, b, hab, rfl⟩ := TheoryProof.mem_stepDiffs (p := r.path) (q := r'.path) hd
  have hz := List.of_mem_zip hab
  exact atoms_sub_in (fun x hx => List.mem_append_left _ (TheoryProof.mem_pathAtoms hz.1 hx))
    (fun x hx => List.mem_append_right _ (TheoryProof.mem_pathAtoms hz.2 hx))

theorem pair_paths_in {reads : List Read} {r r' : Read} (hr : r ∈ reads) (hr' : r' ∈ reads) :
    ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ readAtoms reads := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ h⟩
  · exact List.mem_flatMap.2 ⟨r', hr', List.mem_cons_of_mem _ h⟩

/-- Whether a pair of reads is open at the literals `ls` (`Ctx.isOpen`). -/
def pairOpen (sol : Sol) (ls : List Lit) (r r' : Read) : Bool :=
  !(pairDiffs sol r r').isEmpty && !((pairDiffs sol r r').any (heldApart sol ls))

theorem isOpen_pair (c : Ctx) (b : Branch) (sol : Sol) (r r' : Read) :
    c.isOpen b sol (.pair r r') = pairOpen sol b.lits r r' := rfl

theorem mem_pairDiffs {sol : Sol} {r r' : Read} {d : Affine} :
    d ∈ pairDiffs sol r r' ↔ d ∈ subDiffs r r' ∧ sol.apply d ≠ 0 := by
  unfold pairDiffs
  rw [List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

theorem pairOpen_iff {sol : Sol} {ls : List Lit} {r r' : Read} :
    pairOpen sol ls r r' = true ↔
      (∃ d ∈ subDiffs r r', sol.apply d ≠ 0) ∧
        ∀ d ∈ subDiffs r r', sol.apply d ≠ 0 → heldApart sol ls d = false := by
  unfold pairOpen
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun d hd hne => ?_⟩
    · cases h3 : pairDiffs sol r r' with
      | nil => rw [h3] at h1; simp at h1
      | cons d ds =>
        have hm : d ∈ pairDiffs sol r r' := by rw [h3]; exact List.mem_cons_self
        exact ⟨d, (mem_pairDiffs.1 hm).1, (mem_pairDiffs.1 hm).2⟩
    · cases h4 : heldApart sol ls d
      · rfl
      · have h5 : (pairDiffs sol r r').any (heldApart sol ls) = true :=
          List.any_eq_true.2 ⟨d, mem_pairDiffs.2 ⟨hd, hne⟩, h4⟩
        rw [h5] at h2
        cases h2
  · rintro ⟨⟨d, hd, hne⟩, h2⟩
    refine ⟨?_, ?_⟩
    · cases h3 : pairDiffs sol r r' with
      | nil =>
        have hm := mem_pairDiffs.2 ⟨hd, hne⟩
        rw [h3] at hm
        exact absurd hm List.not_mem_nil
      | cons _ _ => rfl
    · cases h5 : (pairDiffs sol r r').any (heldApart sol ls)
      · rfl
      · obtain ⟨x, hx, hh⟩ := List.any_eq_true.1 h5
        rw [h2 x (mem_pairDiffs.1 hx).1 (mem_pairDiffs.1 hx).2] at hh
        cases hh

theorem heldApart_eq {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A) (hF' : Finer sol' sol A)
    {ls : List Lit} (hA : ∀ a ∈ litAtoms ls, a ∈ A) {d : Affine} (hd : ∀ a ∈ d.atoms, a ∈ A) :
    heldApart sol ls d = heldApart sol' ls d := by
  cases h1 : heldApart sol ls d
  · cases h2 : heldApart sol' ls d
    · rfl
    · have h3 := heldApart_lift hF' (fun l hl => hl) hA hd h2
      rw [h1] at h3
      cases h3
  · exact (heldApart_lift hF (fun l hl => hl) hA hd h1).symm

/-- Solutions that fix the same expressions open the same pairs of reads. -/
theorem pairOpen_eq {sol sol' : Sol} {A : List Atom} (hF : Finer sol sol' A) (hF' : Finer sol' sol A)
    {ls : List Lit} (hA : ∀ a ∈ litAtoms ls, a ∈ A) {r r' : Read}
    (hd : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ A) :
    pairOpen sol ls r r' = pairOpen sol' ls r r' := by
  have hds : pairDiffs sol r r' = pairDiffs sol' r r' := by
    unfold pairDiffs
    apply List.filter_congr
    intro d hdm
    by_cases h0 : sol.apply d = 0
    · rw [h0, hF.zero (hd d hdm) h0]
    · have h1 : ¬ sol'.apply d = 0 := fun h => h0 (hF'.zero (hd d hdm) h)
      have e1 : (sol.apply d == 0) = false := by simpa using h0
      have e2 : (sol'.apply d == 0) = false := by simpa using h1
      rw [e1, e2]
  unfold pairOpen
  rw [hds, any_congr' (l := pairDiffs sol' r r')
    (fun d hdm => heldApart_eq hF hF' hA (hd d (mem_pairDiffs.1 hdm).1))]

/-- The pairs of reads open at a branch do not depend on the theory step's
choices. -/
theorem openPairAtoms_eq (H : Prem) {c c' : Ctx} (hr : c'.reads = c.reads) (hb : c'.bounds = c.bounds)
    (b : Branch) : c'.openPairAtoms b = c.openPairAtoms b := by
  unfold Ctx.openPairAtoms
  rw [hr, hb]
  rcases h1 : solve c.strat.theory c.reads (c.bounds ++ b.lits) with _ | sol
  · rw [(H.sol c.strat.theory c'.strat.theory c.reads _ _ (fun l hl => hl)).1 h1]
  · rcases h2 : solve c'.strat.theory c.reads (c.bounds ++ b.lits) with _ | sol'
    · have h3 := (H.sol c'.strat.theory c.strat.theory c.reads _ _ (fun l hl => hl)).1 h2
      rw [h1] at h3
      cases h3
    · have hF := finer_of H h2 h1 (fun l hl => hl)
      have hF' := finer_of H h1 h2 (fun l hl => hl)
      dsimp only
      congr 1
      apply List.filter_congr
      intro pr hpr
      obtain ⟨r, r'⟩ := pr
      obtain ⟨hr1, hr2⟩ := readPairs_mem hpr
      show c'.isOpen b sol' (Item.pair r r') = c.isOpen b sol (Item.pair r r')
      rw [isOpen_pair, isOpen_pair]
      exact pairOpen_eq hF hF' litAtoms_bounds
        (fun d hd a ha => List.mem_append_right _ (pair_paths_in hr1 hr2 a (subDiffs_atoms hd a ha)))

theorem ctx_rootPairs (H : Prem) (e : Elab) (s s' : Strategy) :
    (e.ctx s').rootPairs = (e.ctx s).rootPairs :=
  openPairAtoms_eq H (c := ⟨s, e.st.reads, e.st.bounds, e.st.insts, e.st.defs, []⟩)
    (c' := ⟨s', e.st.reads, e.st.bounds, e.st.insts, e.st.defs, []⟩) rfl rfl e.root

theorem ctx_alike (H : Prem) (e : Elab) (s s' : Strategy) : Alike (e.ctx s) (e.ctx s') :=
  ⟨rfl, rfl, rfl, rfl, fun a h => by rw [ctx_rootPairs H e s s'] at h; exact h⟩

theorem mem_openPairAtoms {c : Ctx} {b : Branch} {sol : Sol}
    (hs : solve c.strat.theory c.reads (c.bounds ++ b.lits) = some sol) {r r' : Read}
    (hpr : (r, r') ∈ readPairs c.reads) (hop : pairOpen sol b.lits r r' = true) :
    ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ c.openPairAtoms b := by
  intro a ha
  unfold Ctx.openPairAtoms
  rw [hs]
  exact List.mem_flatMap.2 ⟨(r, r'), List.mem_filter.2 ⟨hpr, hop⟩,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩

/-- A pair of reads open at a branch that is not contradictory and holds the
root's literals is open at the root. -/
theorem pair_open_root (H : Prem) {c : Ctx} {R B : Branch} (hRB : ∀ l ∈ R.lits, l ∈ B.lits)
    (hlive : c.contra B.lits = false) {solB : Sol}
    (hB : solve c.strat.theory c.reads (c.bounds ++ B.lits) = some solB) {r r' : Read}
    (hd : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ readAtoms c.reads)
    (hopen : pairOpen solB B.lits r r' = true) :
    ∃ solR, solve c.strat.theory c.reads (c.bounds ++ R.lits) = some solR ∧
      pairOpen solR R.lits r r' = true := by
  have hsub : ∀ l ∈ c.bounds ++ R.lits, l ∈ c.bounds ++ B.lits := append_sub hRB
  rcases hR : solve c.strat.theory c.reads (c.bounds ++ R.lits) with _ | solR
  · have h1 := (H.sol c.strat.theory c.strat.theory c.reads _ _ hsub).1 hR
    rw [hB] at h1
    cases h1
  · refine ⟨solR, rfl, ?_⟩
    have hF := finer_of H hR hB hsub
    have hdA : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms,
        a ∈ litAtoms (c.bounds ++ R.lits) ++ readAtoms c.reads :=
      fun d hd' a ha => List.mem_append_right _ (hd d hd' a ha)
    have hlA : ∀ a ∈ litAtoms R.lits, a ∈ litAtoms (c.bounds ++ R.lits) ++ readAtoms c.reads :=
      litAtoms_bounds
    obtain ⟨⟨d0, hd0, hne0⟩, hfree⟩ := pairOpen_iff.1 hopen
    refine pairOpen_iff.2 ⟨⟨d0, hd0, hF.nonzero (hdA d0 hd0) hne0⟩, fun d hdm hne => ?_⟩
    cases hh : heldApart solR R.lits d
    · rfl
    · exfalso
      have hneB : solB.apply d ≠ 0 := by
        intro h0
        have h1 : c.contra B.lits = true :=
          heldApart_zero hF (fun l hl => List.mem_append_right _ (hRB l hl)) hlA hB (hdA d hdm) hne hh h0
        rw [hlive] at h1
        cases h1
      have h2 := heldApart_lift hF hRB hlA (hdA d hdm) hh
      rw [hfree d hdm hneB] at h2
      cases h2

/-! ## Definitions -/

theorem itemCases_defn {c : Ctx} {sol : Sol} {a : Atom} {cs : List Lit}
    (h : cs ∈ c.itemCases sol (.defn a)) :
    ∃ d, c.defs.find? (fun d => d.atom == a) = some d ∧ cs ∈ d.cases := by
  simp only [Ctx.itemCases] at h
  split at h
  · rename_i d hd
    exact ⟨d, hd, h⟩
  · exact absurd h List.not_mem_nil

theorem itemCases_defn_of {c : Ctx} {sol : Sol} {a : Atom} {d : Def}
    (hf : c.defs.find? (fun d => d.atom == a) = some d) {cs : List Lit} (h : cs ∈ d.cases) :
    cs ∈ c.itemCases sol (.defn a) := by
  simp only [Ctx.itemCases, hf]
  exact h

theorem isOpen_defn_eq {c : Ctx} {b : Branch} {sol : Sol} {a : Atom} {d : Def}
    (hf : c.defs.find? (fun d => d.atom == a) = some d) :
    c.isOpen b sol (.defn a) = !(d.cases.any (fun cs => cs.all (fun l => b.lits.contains l))) := by
  simp only [Ctx.isOpen, hf]

theorem defn_open {c : Ctx} {b : Branch} {sol : Sol} {a : Atom}
    (h : c.isOpen b sol (.defn a) = true) : ∃ d, c.defs.find? (fun d => d.atom == a) = some d := by
  cases hf : c.defs.find? (fun d => d.atom == a) with
  | none =>
    have h1 : c.isOpen b sol (.defn a) = false := by simp only [Ctx.isOpen, hf]
    rw [h1] at h
    cases h
  | some d => exact ⟨d, rfl⟩

theorem defn_closed {c : Ctx} {b : Branch} {sol : Sol} {a : Atom} {d : Def}
    (hf : c.defs.find? (fun d => d.atom == a) = some d) (h : c.isOpen b sol (.defn a) = false) :
    ∃ cs ∈ d.cases, ∀ l ∈ cs, l ∈ b.lits := by
  rw [isOpen_defn_eq hf] at h
  cases h1 : d.cases.any (fun cs => cs.all (fun l => b.lits.contains l))
  · rw [h1] at h
    cases h
  · obtain ⟨cs, hcs, hall⟩ := List.any_eq_true.1 h1
    exact ⟨cs, hcs, fun l hl => List.contains_iff_mem.1 (List.all_eq_true.1 hall l hl)⟩

/-! ## An open leaf -/

/-- The leaf split the item on its way: at some of its literals, with their
solutions, it took a case of the item that is among its literals. -/
def Split (c : Ctx) (L : Branch) (it : Item) : Prop :=
  ∃ (ls : List Lit) (sol : Sol) (cs : List Lit), (∀ l ∈ ls, l ∈ L.lits) ∧
    solve c.strat.theory c.reads (c.bounds ++ ls) = some sol ∧ cs ∈ c.itemCases sol it ∧
      ∀ l ∈ cs, l ∈ L.lits

/-- A decision that is `false` reaches a settled leaf that is not closed, at
which each item is closed or was split on the way. -/
theorem open_leaf (H : Prem) {c : Ctx} {Q : Lit → Prop} {R : Branch} (hR : RootGood Q R)
    {U : List Item}
    (hQ : ∀ (b : Branch) (sol : Sol) (it : Item), it ∈ U → TB c Q R b → c.isOpen b sol it = true →
      ∀ cs ∈ c.itemCases sol it, ∀ l ∈ cs, Q l) :
    ∀ (n : Nat) (items : List Item) (b0 : Branch), items.length < n → (∀ x ∈ items, x ∈ U) →
      TB c Q R b0 → c.decideBranch items b0 = false →
      ∃ L solL, Base c Q R L solL ∧ (∀ l ∈ b0.lits, l ∈ L.lits) ∧
        ∀ x ∈ items, c.isOpen L solL x = false ∨ Split c L x
  | 0, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, items, b0, hn, hU, hb0, hd => by
    obtain ⟨hcl, sol, hsol, hcase⟩ := decide_false_cases hd
    have ht := settle_tracks H hR hb0
    obtain ⟨hlive, hne⟩ := not_closed hcl
    rcases hcase with hno | ⟨it, rest, hmem, hlen, hopen, cs, hcs, hd'⟩
    · exact ⟨c.settle b0, sol, ⟨ht, settle_settled c b0, hlive, hne, hsol⟩, settle_sub c b0,
        fun x hx => Or.inl (hno x hx)⟩
    · have hitU : it ∈ U := hU it ((hmem it).2 (Or.inl rfl))
      have hcsQ := hQ _ sol it hitU ht hopen cs hcs
      have hb1 : TB c Q R { c.settle b0 with lits := (c.settle b0).lits ++ cs } :=
        Tracks.addLits ht (fun l hl => List.mem_append_left _ hl) (fun l hl => by
          rcases List.mem_append.1 hl with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (hcsQ l h1))
      obtain ⟨L, solL, hL, hsub, hrest⟩ := open_leaf H hR hQ n rest _ (by omega)
        (fun x hx => hU x ((hmem x).2 (Or.inr hx))) hb1 hd'
      refine ⟨L, solL, hL, fun l hl => hsub l (List.mem_append_left _ (settle_sub c b0 l hl)),
        fun x hx => ?_⟩
      rcases (hmem x).1 hx with rfl | hx'
      · exact Or.inr ⟨(c.settle b0).lits, sol, cs, fun l hl => hsub l (List.mem_append_left _ hl),
          hsol, hcs, fun l hl => hsub l (List.mem_append_right _ hl)⟩
      · exact hrest x hx'

theorem src_lits {st : St} {l : Lit} (h : l ∈ st.lits) : l ∈ srcLits st := by
  unfold srcLits
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

theorem src_concl {st : St} {i : Impl} (h : i ∈ st.facts ++ st.insts) : i.concl ∈ srcLits st := by
  unfold srcLits
  rcases List.mem_append.1 h with h1 | h1
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨i, h1, rfl⟩))))
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨i, h1, rfl⟩)))

theorem src_choice {st : St} {ch : Choice} (hch : ch ∈ st.choices) {cs : List Lit}
    (hcs : cs ∈ ch.cases) {l : Lit} (hl : l ∈ cs) : l ∈ srcLits st := by
  unfold srcLits
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨ch, hch, List.mem_flatMap.2 ⟨cs, hcs, hl⟩⟩)

theorem src_defn {st : St} {d : Def} (hd : d ∈ st.defs) {cs : List Lit} (hcs : cs ∈ d.cases)
    {l : Lit} (hl : l ∈ cs) : l ∈ srcLits st := by
  unfold srcLits
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨d, hd, List.mem_flatMap.2 ⟨cs, hcs, hl⟩⟩))

/-- Every literal settling can add to a branch of the completed problem's
root reaches only disequalities that are items. -/
theorem root_NO (st : St) :
    RootGood (fun l => NO (itemUniverse st) l true) ⟨st.lits, st.choices, st.facts ++ st.insts⟩ :=
  ⟨fun _ hch _ hcs l hl => src_NO st l (src_choice hch hcs hl),
    fun _ hi => src_NO st _ (src_concl hi)⟩

/-- A case of an item of the problem open at a branch whose literals reach
only items reaches only items. -/
theorem items_NO {c : Ctx} {st : St} (hdefs : c.defs = st.defs) {R : Branch} :
    ∀ (b : Branch) (sol : Sol) (it : Item), it ∈ itemUniverse st →
      TB c (fun l => NO (itemUniverse st) l true) R b → c.isOpen b sol it = true →
      ∀ cs ∈ c.itemCases sol it, ∀ l ∈ cs, NO (itemUniverse st) l true
  | b, _, .comb l, _, ht, hopen, cs, hcs, m, hm => by
    have h1 : b.lits.contains l = true := hopen
    exact NO_ways l (ht.good l (List.contains_iff_mem.1 h1)) cs hcs m hm
  | _, _, .excl e s, _, _, _, cs, hcs, m, hm => by
    obtain ⟨k, rfl | rfl⟩ := gap_lits e s cs hcs m hm <;> trivial
  | _, _, .ne e, _, _, _, cs, hcs, m, hm => by
    have h1 : cs ∈ [[Lit.le (e + 1)], [Lit.le (1 - e)]] := hcs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
    rcases h1 with rfl | rfl <;> (rw [List.mem_singleton] at hm; subst hm; trivial)
  | _, _, .defn a, _, _, _, cs, hcs, m, hm => by
    obtain ⟨d, hf, hcs'⟩ := itemCases_defn hcs
    have hd : d ∈ st.defs := by rw [← hdefs]; exact List.mem_of_find?_eq_some hf
    exact src_NO st m (src_defn hd hcs' hm)
  | _, sol, .pair r r', hU, _, _, cs, hcs, m, hm => by
    have hpr := pair_of_universe hU
    have h1 : cs ∈ (pairDiffs sol r r').map Lit.eq :: (pairDiffs sol r r').map (fun d => [Lit.ne d]) :=
      hcs
    rcases List.mem_cons.1 h1 with rfl | h2
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hm
      intro h
      cases h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h2
      rw [List.mem_singleton] at hm
      subst hm
      intro _
      exact ne_of_pair hpr (mem_pairDiffs.1 hd).1

/-- An open leaf of one strategy's tree: settled, not closed, its literals
reaching only items, and each item closed at it or split on its way. -/
structure Leaf (c : Ctx) (U : List Item) (R L : Branch) (solL : Sol) : Prop where
  base : Base c (fun l => NO U l true) R L solL
  items : ∀ x ∈ U, c.isOpen L solL x = false ∨ Split c L x

/-! ## The walk -/

/-- The valuation of the parameters at zero, through a solution. -/
def solInterp (sol : Sol) : Interp := ⟨TheoryProof.solVal sol (fun _ => 0), fun _ _ => true, fun _ _ => 0⟩

/-- An exclusion whose expression the solutions fix outside its set has a gap
each of whose bounds the solutions fix at or below zero. -/
theorem gaps_const {sol : Sol} {e : Affine} {s : List Int} (hk : (sol.apply e).isConst = true)
    (hm : (sol.apply e).const ∉ s) :
    ∃ cs ∈ gaps e s, ∀ l ∈ cs, ∃ f, l = Lit.le f ∧ (∀ a ∈ f.atoms, a ∈ e.atoms) ∧
      (sol.apply f).isConst = true ∧ (sol.apply f).const ≤ 0 := by
  have hv : e.eval (solInterp sol).val ∉ s := by
    show e.eval (TheoryProof.solVal sol (fun _ => 0)) ∉ s
    rw [← TheoryProof.eval_apply_solVal, eval_of_const hk]
    exact hm
  obtain ⟨cs, hcs, hall⟩ := Decide.gaps_cover (solInterp sol) e s hv
  refine ⟨cs, hcs, fun l hl => ?_⟩
  have hh : l.holds (solInterp sol) := hall l hl
  obtain ⟨k, rfl | rfl⟩ := gap_lits e s cs hcs l hl
  · have hval : ∀ t, (sol.apply (e - Affine.ofConst k + 1)).eval t = (sol.apply e).const - k + 1 := by
      intro t
      rw [apply_eval_add, apply_eval_sub, apply_eval_const, apply_eval_one, eval_of_const hk]
    obtain ⟨h1, h2⟩ := const_of_eval hval
    have h3 : (sol.apply (e - Affine.ofConst k + 1)).eval (fun _ => 0) ≤ 0 := by
      rw [TheoryProof.eval_apply_solVal]
      exact hh
    rw [hval] at h3
    exact ⟨_, rfl, atoms_add_in (atoms_sub_in (fun a h => h) (atoms_const_in k)) atoms_one_in, h1,
      by rw [h2]; exact h3⟩
  · have hval : ∀ t, (sol.apply (Affine.ofConst k - e + 1)).eval t = k - (sol.apply e).const + 1 := by
      intro t
      rw [apply_eval_add, apply_eval_sub, apply_eval_const, apply_eval_one, eval_of_const hk]
    obtain ⟨h1, h2⟩ := const_of_eval hval
    have h3 : (sol.apply (Affine.ofConst k - e + 1)).eval (fun _ => 0) ≤ 0 := by
      rw [TheoryProof.eval_apply_solVal]
      exact hh
    rw [hval] at h3
    exact ⟨_, rfl, atoms_add_in (atoms_sub_in (atoms_const_in k) (fun a h => h)) atoms_one_in, h1,
      by rw [h2]; exact h3⟩

theorem fixed_le_const {c : Ctx} {L : Branch} {solL : Sol} {f : Affine}
    (hk : (solL.apply f).isConst = true) (hle : (solL.apply f).const ≤ 0)
    (hat : ∀ a ∈ f.atoms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads)
    (hn : ∀ a ∈ f.atoms, a ∈ nearSet c L.lits) : Fixed c L solL (Lit.le f) :=
  ⟨Or.inl ⟨hk, hle⟩, hat, hn, fun _ h => by cases h⟩

theorem fixed_le_same {c : Ctx} {L : Branch} {solL : Sol} {f g : Affine}
    (hg : Lit.le g ∈ L.lits) (hfg : solL.apply f = solL.apply g)
    (hat : ∀ a ∈ f.atoms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads)
    (hn : ∀ a ∈ f.atoms, a ∈ nearSet c L.lits) : Fixed c L solL (Lit.le f) :=
  ⟨Or.inr ⟨g, List.mem_append_right _ hg, hfg⟩, hat, hn, fun _ h => by cases h⟩

theorem fixed_eq {c : Ctx} {L : Branch} {solL : Sol} {d : Affine} (h0 : solL.apply d = 0)
    (hat : ∀ a ∈ d.atoms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads)
    (hn : ∀ a ∈ d.atoms, a ∈ nearSet c L.lits) : Fixed c L solL (Lit.eq d) :=
  ⟨h0, hat, hn, fun _ h => by cases h⟩

theorem fixed_ne {c : Ctx} {L : Branch} {solL : Sol} {d : Affine} (hne : solL.apply d ≠ 0)
    (hh : heldApart solL L.lits d = true)
    (hat : ∀ a ∈ d.atoms, a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads)
    (hn : ∀ a ∈ d.atoms, a ∈ nearSet c L.lits) : Fixed c L solL (Lit.ne d) :=
  ⟨⟨hne, heldApart_more (fun _ hl => List.mem_append_right _ hl) hh⟩, hat, hn,
    fun _ h => by cases h; exact hh⟩

theorem one_fixed {c : Ctx} {L : Branch} {solL : Sol} {m : Lit}
    (h : m ∈ L.lits ∨ Fixed c L solL m) : ∀ x ∈ [m], x ∈ L.lits ∨ Fixed c L solL x := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact h

/-- A combination open at the other strategy's branch is the leaf's, or a
literal its solutions decide, which holds in its one way. -/
theorem pick_comb {c c' : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL)
    {B : Branch} (hB : ∀ l ∈ B.lits, l ∈ L.lits ∨ Fixed c L solL l) {solB : Sol} {l : Lit}
    (hU : Item.comb l ∈ U) (hopen : c'.isOpen B solB (.comb l) = true) :
    ∃ cs ∈ c'.itemCases solB (.comb l), ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
  have h0 : B.lits.contains l = true := hopen
  rcases hB l (List.contains_iff_mem.1 h0) with hlL | hfx
  · rcases hL.items _ hU with hcl | ⟨_, _, cs, _, _, hcs, hcsL⟩
    · have h1 : c.isOpen L solL (.comb l) = true := List.contains_iff_mem.2 hlL
      rw [h1] at hcl
      cases hcl
    · exact ⟨cs, hcs, fun m hm => Or.inl (hcsL m hm)⟩
  · refine ⟨[l], ?_, one_fixed (Or.inr hfx)⟩
    rcases fixed_shape hfx with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨f, rfl⟩ <;> exact List.mem_singleton_self _

/-- An exclusion open at the other strategy's branch is the leaf's: split on
the way, or fixed by its solutions outside its set, in a gap. -/
theorem pick_excl {c c' : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL)
    {B : Branch} (hB : ∀ l ∈ B.lits, l ∈ L.lits ∨ Fixed c L solL l) {solB : Sol} {e : Affine}
    {s : List Int} (hU : Item.excl e s ∈ U) (hopen : c'.isOpen B solB (.excl e s) = true) :
    ∃ cs ∈ c'.itemCases solB (.excl e s), ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
  have h0 : (B.lits.contains (Lit.excl e s) && !(solB.apply e).isConst) = true := hopen
  have hxB : Lit.excl e s ∈ B.lits := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 h0).1
  have hxL : Lit.excl e s ∈ L.lits := by
    rcases hB _ hxB with h | h
    · exact h
    · rcases fixed_shape h with ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨f, hd⟩ <;> cases hd
  rcases hL.items _ hU with hcl | ⟨_, _, cs, _, _, hcs, hcsL⟩
  · have hcl' : (L.lits.contains (Lit.excl e s) && !(solL.apply e).isConst) = false := hcl
    have hk : (solL.apply e).isConst = true := by
      rw [List.contains_iff_mem.2 hxL] at hcl'
      cases h2 : (solL.apply e).isConst
      · rw [h2] at hcl'
        cases hcl'
      · rfl
    have hm : (solL.apply e).const ∉ s := by
      intro hm
      have h1 : c.contra L.lits = true :=
        theory_of_excl hL.base.sol (List.mem_append_right _ hxL) hk hm
      rw [hL.base.live] at h1
      cases h1
    obtain ⟨cs, hcs, hall⟩ := gaps_const hk hm
    refine ⟨cs, hcs, fun m hm' => Or.inr ?_⟩
    obtain ⟨f, rfl, hf, hfk, hfle⟩ := hall m hm'
    exact fixed_le_const hfk hfle
      (fun a ha => litAtoms_bounds a (mem_litAtoms hxL (hf a ha)))
      (fun a ha => litAtoms_near c a (mem_litAtoms hxL (hf a ha)))
  · exact ⟨cs, hcs, fun m hm => Or.inl (hcsL m hm)⟩

/-- A disequality open at the other strategy's branch has a side the leaf
took or its solutions decide. -/
theorem pick_ne {c c' : Ctx} {U : List Item} {R L : Branch} {solL : Sol} (hL : Leaf c U R L solL)
    {B : Branch} (hB : ∀ l ∈ B.lits, l ∈ L.lits ∨ Fixed c L solL l) {solB : Sol} {e : Affine}
    (hU : Item.ne e ∈ U) (hopen : c'.isOpen B solB (.ne e) = true) :
    ∃ cs ∈ c'.itemCases solB (.ne e), ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
  have h0 : (B.lits.contains (Lit.ne e) && !(solB.apply e).isConst) = true := hopen
  have hxB : Lit.ne e ∈ B.lits := List.contains_iff_mem.1 (Bool.and_eq_true_iff.1 h0).1
  have hlo : [Lit.le (e + 1)] ∈ c'.itemCases solB (.ne e) := List.mem_cons_self
  have hhi : [Lit.le (1 - e)] ∈ c'.itemCases solB (.ne e) :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have heA : ∀ a ∈ e.atoms, (a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads) ∧
      a ∈ nearSet c L.lits := by
    rcases hB _ hxB with h | h
    · exact fun a ha => ⟨litAtoms_bounds a (mem_litAtoms h ha), litAtoms_near c a (mem_litAtoms h ha)⟩
    · exact fun a ha => ⟨h.2.1 a ha, h.2.2.1 a ha⟩
  have hatlo : ∀ a ∈ (e + 1).atoms, a ∈ e.atoms := atoms_add_in (fun a h => h) atoms_one_in
  have hathi : ∀ a ∈ (1 - e).atoms, a ∈ e.atoms := atoms_sub_in atoms_one_in (fun a h => h)
  have hconst : ∀ f, (∀ a ∈ f.atoms, a ∈ e.atoms) → (solL.apply f).isConst = true →
      (solL.apply f).const ≤ 0 → Fixed c L solL (Lit.le f) := fun f hf hk hle =>
    fixed_le_const hk hle (fun a ha => (heA a (hf a ha)).1) (fun a ha => (heA a (hf a ha)).2)
  have hlit : ∀ g, Lit.le g ∈ L.lits → ∀ f, (∀ a ∈ f.atoms, a ∈ e.atoms) →
      (∀ t, (solL.apply f).eval t = (solL.apply g).eval t) → Fixed c L solL (Lit.le f) :=
    fun g hg f hf hv => fixed_le_same hg ((apply_eq_iff solL f g).2 hv)
      (fun a ha => (heA a (hf a ha)).1) (fun a ha => (heA a (hf a ha)).2)
  rcases hL.items _ hU with hcl | ⟨_, _, cs, _, _, hcs, hcsL⟩
  · have hcl' : (L.lits.contains (Lit.ne e) && !(solL.apply e).isConst) = false := hcl
    have hne : solL.apply e ≠ 0 := by
      rcases hB _ hxB with h | h
      · intro h0
        have h1 : c.contra L.lits = true := theory_of_ne hL.base.sol (List.mem_append_right _ h) h0
        rw [hL.base.live] at h1
        cases h1
      · exact h.1.1
    by_cases hk : (solL.apply e).isConst = true
    · have hk0 : (solL.apply e).const ≠ 0 := fun h => hne (eq_zero_of_const hk h)
      by_cases hneg : (solL.apply e).const < 0
      · have hval : ∀ t, (solL.apply (e + 1)).eval t = (solL.apply e).const + 1 := fun t => by
          rw [apply_eval_add, apply_eval_one, eval_of_const hk]
        obtain ⟨h1, h2⟩ := const_of_eval hval
        exact ⟨_, hlo, one_fixed (Or.inr (hconst _ hatlo h1 (by rw [h2]; omega)))⟩
      · have hval : ∀ t, (solL.apply (1 - e)).eval t = 1 - (solL.apply e).const := fun t => by
          rw [apply_eval_sub, apply_eval_one, eval_of_const hk]
        obtain ⟨h1, h2⟩ := const_of_eval hval
        exact ⟨_, hhi, one_fixed (Or.inr (hconst _ hathi h1 (by rw [h2]; omega)))⟩
    · have hkf : (solL.apply e).isConst = false := Bool.eq_false_iff.2 hk
      have hxL : Lit.ne e ∉ L.lits := by
        intro h
        rw [List.contains_iff_mem.2 h, hkf] at hcl'
        cases hcl'
      have hfx : Fixed c L solL (Lit.ne e) := by
        rcases hB _ hxB with h | h
        · exact absurd h hxL
        · exact h
      have hh : heldApart solL L.lits e = true := hfx.2.2.2 e rfl
      unfold heldApart at hh
      rw [hkf, Bool.false_or] at hh
      obtain ⟨l, hl, hm⟩ := List.any_eq_true.1 hh
      cases l with
      | ne e' =>
        have hs : solL.apply e' = solL.apply e ∨ solL.apply e' = solL.apply (0 - e) :=
          (sameUpToSign_iff solL e' e).1 hm
        have hk' : (solL.apply e').isConst = false := by
          cases h3 : (solL.apply e').isConst
          · rfl
          · exfalso
            apply hk
            refine (Sol.apply_isConst solL e).2 (fun t t' => ?_)
            have h5 : (solL.apply e').eval t = (solL.apply e').const := eval_of_const h3 t
            have h6 : (solL.apply e').eval t' = (solL.apply e').const := eval_of_const h3 t'
            rcases sign_eval hs with h4 | h4
            · have h7 := h4 t
              have h8 := h4 t'
              omega
            · have h7 := h4 t
              have h8 := h4 t'
              omega
        have hopenL : c.isOpen L solL (.ne e') = true := by
          show (L.lits.contains (Lit.ne e') && !(solL.apply e').isConst) = true
          rw [List.contains_iff_mem.2 hl, hk'] <;> rfl
        have hU' : Item.ne e' ∈ U := hL.base.tracks.good _ hl rfl
        rcases hL.items _ hU' with hcl2 | ⟨_, _, cs', _, _, hcs', hcsL'⟩
        · rw [hopenL] at hcl2
          cases hcl2
        · have hcs2 : cs' ∈ [[Lit.le (e' + 1)], [Lit.le (1 - e')]] := hcs'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcs2
          rcases sign_eval hs with h4 | h4 <;> rcases hcs2 with rfl | rfl
          · refine ⟨_, hlo, one_fixed (Or.inr
              (hlit _ (hcsL' _ List.mem_cons_self) _ hatlo (fun t => ?_)))⟩
            have h7 := h4 t
            rw [apply_eval_add, apply_eval_add, apply_eval_one]
            omega
          · refine ⟨_, hhi, one_fixed (Or.inr
              (hlit _ (hcsL' _ List.mem_cons_self) _ hathi (fun t => ?_)))⟩
            have h7 := h4 t
            rw [apply_eval_sub, apply_eval_sub, apply_eval_one]
            omega
          · refine ⟨_, hhi, one_fixed (Or.inr
              (hlit _ (hcsL' _ List.mem_cons_self) _ hathi (fun t => ?_)))⟩
            have h7 := h4 t
            rw [apply_eval_sub, apply_eval_add, apply_eval_one]
            omega
          · refine ⟨_, hlo, one_fixed (Or.inr
              (hlit _ (hcsL' _ List.mem_cons_self) _ hatlo (fun t => ?_)))⟩
            have h7 := h4 t
            rw [apply_eval_add, apply_eval_sub, apply_eval_one]
            omega
      | le f =>
        have hs : solL.apply (f - 1) = solL.apply e ∨ solL.apply (f - 1) = solL.apply (0 - e) :=
          (sameUpToSign_iff solL (f - 1) e).1 hm
        rcases sign_eval hs with h4 | h4
        · refine ⟨_, hlo, one_fixed (Or.inr (hlit f hl _ hatlo (fun t => ?_)))⟩
          have h5 := h4 t
          rw [apply_eval_sub, apply_eval_one] at h5
          rw [apply_eval_add, apply_eval_one]
          omega
        · refine ⟨_, hhi, one_fixed (Or.inr (hlit f hl _ hathi (fun t => ?_)))⟩
          have h5 := h4 t
          rw [apply_eval_sub, apply_eval_one] at h5
          rw [apply_eval_sub, apply_eval_one]
          omega
      | _ => simp at hm
  · exact ⟨cs, hcs, fun m hm => Or.inl (hcsL m hm)⟩

/-- A definition open at the other strategy's branch has a case among the
leaf's literals. -/
theorem pick_defn {c c' : Ctx} (hA : Alike c c') {U : List Item} {R L : Branch} {solL : Sol}
    (hL : Leaf c U R L solL) {B : Branch} {solB : Sol} {a : Atom} (hU : Item.defn a ∈ U)
    (hopen : c'.isOpen B solB (.defn a) = true) :
    ∃ cs ∈ c'.itemCases solB (.defn a), ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
  obtain ⟨d, hf⟩ := defn_open hopen
  have hf' : c.defs.find? (fun d => d.atom == a) = some d := by rw [← hA.defs]; exact hf
  rcases hL.items _ hU with hcl | ⟨_, _, cs, _, _, hcs, hcsL⟩
  · obtain ⟨cs, hcs, hall⟩ := defn_closed hf' hcl
    exact ⟨cs, itemCases_defn_of hf hcs, fun m hm => Or.inl (hall m hm)⟩
  · obtain ⟨d', hf2, hcs2⟩ := itemCases_defn hcs
    rw [hf'] at hf2
    cases hf2
    exact ⟨cs, itemCases_defn_of hf hcs2, fun m hm => Or.inl (hcsL m hm)⟩

/-- A pair of reads open at the other strategy's branch has a case the leaf
took or its solutions decide: every difference zero, or one apart. -/
theorem pick_pair (H : Prem) {c c' : Ctx} (hA : Alike c c') {U : List Item} {R L : Branch}
    {solL : Sol} (hL : Leaf c U R L solL) {B : Branch} (hRB : ∀ l ∈ R.lits, l ∈ B.lits)
    (hlive : c'.contra B.lits = false) {solB : Sol}
    (hsB : solve c'.strat.theory c'.reads (c'.bounds ++ B.lits) = some solB)
    (hzero : ∀ d : Affine, (∀ a ∈ d.atoms, a ∈ readAtoms c.reads) → solB.apply d = 0 →
      solL.apply d = 0)
    (hroot : ∀ r r' solR, (r, r') ∈ readPairs c'.reads →
      solve c'.strat.theory c'.reads (c'.bounds ++ R.lits) = some solR →
      pairOpen solR R.lits r r' = true → ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ c'.rootPairs)
    {r r' : Read} (hpr : (r, r') ∈ readPairs c'.reads) (hU : Item.pair r r' ∈ U)
    (hopen : c'.isOpen B solB (.pair r r') = true) :
    ∃ cs ∈ c'.itemCases solB (.pair r r'), ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
  obtain ⟨hr, hr'⟩ := readPairs_mem hpr
  have hr1 : r ∈ c.reads := by rw [← hA.reads]; exact hr
  have hr2 : r' ∈ c.reads := by rw [← hA.reads]; exact hr'
  have hdR : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ readAtoms c.reads :=
    fun d hd a ha => pair_paths_in hr1 hr2 a (subDiffs_atoms hd a ha)
  have hdR' : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ readAtoms c'.reads := by
    rw [hA.reads]
    exact hdR
  have hopen' : pairOpen solB B.lits r r' = true := hopen
  obtain ⟨solR, hsR, hopR⟩ := pair_open_root H hRB hlive hsB hdR' hopen'
  have hnear : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms, a ∈ nearSet c L.lits := by
    intro d hd a ha
    have h1 := hroot r r' solR hpr hsR hopR a (subDiffs_atoms hd a ha)
    unfold nearSet
    exact List.mem_append_right _ (hA.pairs a h1)
  have hat : ∀ d ∈ subDiffs r r', ∀ a ∈ d.atoms,
      a ∈ litAtoms (c.bounds ++ L.lits) ++ readAtoms c.reads :=
    fun d hd a ha => List.mem_append_right _ (hdR d hd a ha)
  have hcases : c'.itemCases solB (.pair r r') =
      (pairDiffs solB r r').map Lit.eq :: (pairDiffs solB r r').map (fun d => [Lit.ne d]) := rfl
  rw [hcases]
  have heq : (∀ d ∈ subDiffs r r', solB.apply d ≠ 0 → solL.apply d = 0) →
      ∃ cs ∈ (pairDiffs solB r r').map Lit.eq :: (pairDiffs solB r r').map (fun d => [Lit.ne d]),
        ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
    intro h0
    refine ⟨_, List.mem_cons_self, fun m hm => Or.inr ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hd1, hd2⟩ := mem_pairDiffs.1 hd
    exact fixed_eq (h0 d hd1 hd2) (hat d hd1) (hnear d hd1)
  have hne : ∀ d ∈ subDiffs r r', solL.apply d ≠ 0 →
      (Lit.ne d ∈ L.lits ∨ Fixed c L solL (Lit.ne d)) →
      ∃ cs ∈ (pairDiffs solB r r').map Lit.eq :: (pairDiffs solB r r').map (fun d => [Lit.ne d]),
        ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m := by
    intro d hd hd0 hm
    have hB0 : solB.apply d ≠ 0 := fun h => hd0 (hzero d (hdR d hd) h)
    exact ⟨[Lit.ne d], List.mem_cons_of_mem _ (List.mem_map.2 ⟨d, mem_pairDiffs.2 ⟨hd, hB0⟩, rfl⟩),
      one_fixed hm⟩
  rcases hL.items _ hU with hcl | ⟨ls, sol, cs, hls, hs, hcs, hcsL⟩
  · have hcl' : pairOpen solL L.lits r r' = false := hcl
    by_cases hall : ∀ d ∈ subDiffs r r', solL.apply d = 0
    · exact heq (fun d hd _ => hall d hd)
    · have hex : ∃ d ∈ subDiffs r r', solL.apply d ≠ 0 := by
        apply Classical.byContradiction
        intro hno
        exact hall (fun d hd => Classical.byContradiction (fun h => hno ⟨d, hd, h⟩))
      have hh : ∃ d ∈ subDiffs r r', solL.apply d ≠ 0 ∧ heldApart solL L.lits d = true := by
        apply Classical.byContradiction
        intro hno
        have h1 : pairOpen solL L.lits r r' = true := pairOpen_iff.2 ⟨hex, fun d hd hd0 => by
          cases h2 : heldApart solL L.lits d
          · rfl
          · exact absurd ⟨d, hd, hd0, h2⟩ hno⟩
        rw [hcl'] at h1
        cases h1
      obtain ⟨d, hd, hd0, hhd⟩ := hh
      exact hne d hd hd0 (Or.inr (fixed_ne hd0 hhd (hat d hd) (hnear d hd)))
  · have hcs' : cs ∈ (pairDiffs sol r r').map Lit.eq :: (pairDiffs sol r r').map (fun d => [Lit.ne d]) :=
      hcs
    have hFs := finer_of H hs hL.base.sol (append_sub hls)
    rcases List.mem_cons.1 hcs' with rfl | hcs2
    · apply heq
      intro d hd _
      by_cases h0 : sol.apply d = 0
      · exact hFs.zero (fun a ha => List.mem_append_right _ (hdR d hd a ha)) h0
      · exact zero_of_eq hL.base.sol (List.mem_append_right _
          (hcsL _ (List.mem_map.2 ⟨d, mem_pairDiffs.2 ⟨hd, h0⟩, rfl⟩)))
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs2
      have hdL : Lit.ne d ∈ L.lits := hcsL _ List.mem_cons_self
      obtain ⟨hd1, _⟩ := mem_pairDiffs.1 hd
      have hd0 : solL.apply d ≠ 0 := by
        intro h0
        have h1 : c.contra L.lits = true := theory_of_ne hL.base.sol (List.mem_append_right _ hdL) h0
        rw [hL.base.live] at h1
        cases h1
      exact hne d hd1 hd0 (Or.inl hdL)

/-- Every item open at the other strategy's settled branch has a case whose
literals are the leaf's or decided by its solutions. -/
theorem pick (H : Prem) {c c' : Ctx} (hA : Alike c c') {U : List Item} {R L : Branch} {solL : Sol}
    (hL : Leaf c U R L solL)
    (hpairs : ∀ r r', Item.pair r r' ∈ U → (r, r') ∈ readPairs c'.reads)
    (hroot : ∀ r r' solR, (r, r') ∈ readPairs c'.reads →
      solve c'.strat.theory c'.reads (c'.bounds ++ R.lits) = some solR →
      pairOpen solR R.lits r r' = true → ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ c'.rootPairs)
    {B : Branch} (hB : ∀ l ∈ B.lits, l ∈ L.lits ∨ Fixed c L solL l) (hRB : ∀ l ∈ R.lits, l ∈ B.lits)
    (hlive : c'.contra B.lits = false) {solB : Sol}
    (hsB : solve c'.strat.theory c'.reads (c'.bounds ++ B.lits) = some solB)
    (hzero : ∀ d : Affine, (∀ a ∈ d.atoms, a ∈ readAtoms c.reads) → solB.apply d = 0 →
      solL.apply d = 0) :
    ∀ (it : Item), it ∈ U → c'.isOpen B solB it = true →
      ∃ cs ∈ c'.itemCases solB it, ∀ m ∈ cs, m ∈ L.lits ∨ Fixed c L solL m
  | .comb _, hU, hopen => pick_comb hL hB hU hopen
  | .excl _ _, hU, hopen => pick_excl hL hB hU hopen
  | .ne _, hU, hopen => pick_ne hL hB hU hopen
  | .defn _, hU, hopen => pick_defn hA hL hU hopen
  | .pair r r', hU, hopen => pick_pair H hA hL hRB hlive hsB hzero hroot (hpairs r r' hU) hU hopen

/-- The walk: a branch of the other strategy whose literals are the leaf's or
decided by its solutions is decided `false`, taking at each split a case of
the same kind. -/
theorem walk (H : Prem) {c c' : Ctx} (hA : Alike c c') {U : List Item} {R L : Branch} {solL : Sol}
    (hL : Leaf c U R L solL)
    (hpairs : ∀ r r', Item.pair r r' ∈ U → (r, r') ∈ readPairs c'.reads)
    (hroot : ∀ r r' solR, (r, r') ∈ readPairs c'.reads →
      solve c'.strat.theory c'.reads (c'.bounds ++ R.lits) = some solR →
      pairOpen solR R.lits r r' = true → ∀ a ∈ pathAtoms r.path ++ pathAtoms r'.path, a ∈ c'.rootPairs) :
    ∀ (n : Nat) (items : List Item) (B0 : Branch), items.length < n → (∀ x ∈ items, x ∈ U) →
      (∀ l ∈ B0.lits, l ∈ L.lits ∨ Fixed c L solL l) → TB c' (fun _ => True) R B0 →
      c'.decideBranch items B0 = false
  | 0, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, items, B0, hn, hU, hB0, ht0 => by
    obtain ⟨hlits, ht, hcl⟩ := reflect_settle H hA hL.base hB0 ht0
    have hB : ∀ l ∈ (c'.settle B0).lits, l ∈ L.lits ∨ Fixed c L solL l := by
      intro l hl
      rcases hlits l hl with h1 | h1
      · exact hB0 l h1
      · exact Or.inl h1
    obtain ⟨solB, hsB, hzero⟩ := solve_transfer H hA hL.base.sol hB
    have hlive := (not_closed hcl).1
    apply decide_false_of hcl hsB
    intro it rest hit hrest hlen hopen
    obtain ⟨cs, hcs, hcsL⟩ := pick H hA hL hpairs hroot hB ht.lits hlive hsB hzero it (hU it hit) hopen
    refine ⟨cs, hcs, walk H hA hL hpairs hroot n rest _ (by omega) (fun x hx => hU x (hrest x hx)) ?_ ?_⟩
    · intro l hl
      rcases List.mem_append.1 hl with h1 | h1
      · exact hB l h1
      · exact hcsL l h1
    · exact Tracks.addLits ht (fun l hl => List.mem_append_left _ hl) (fun _ _ => Or.inr trivial)

/-- Neither strategy leaves a branch of the completed problem open unless the
other does. -/
theorem allClosed_imp (H : Prem) (e : Elab) (s s' : Strategy) (h : e.allClosed s = false) :
    e.allClosed s' = false := by
  have hA := ctx_alike H e s s'
  have hR : RootGood (fun l => NO (itemUniverse e.st) l true) e.root := root_NO e.st
  have hT : TB (e.ctx s) (fun l => NO (itemUniverse e.st) l true) e.root e.root :=
    tracks_root _ (fun l hl => src_NO e.st l (src_lits hl))
  have h' : (e.ctx s).decideBranch (itemUniverse e.st) e.root = false := h
  obtain ⟨L, solL, hbase, hsub, hitems⟩ := open_leaf H hR (items_NO (c := e.ctx s) (st := e.st) rfl)
    ((itemUniverse e.st).length + 1) (itemUniverse e.st) e.root (by omega) (fun x hx => hx) hT h'
  exact walk H hA ⟨hbase, hitems⟩ (fun r r' hU => pair_of_universe hU)
    (fun r r' solR hpr hsR hop =>
      mem_openPairAtoms (c := ⟨s', e.st.reads, e.st.bounds, e.st.insts, e.st.defs, []⟩) (b := e.root)
        hsR hpr hop)
    ((itemUniverse e.st).length + 1) (itemUniverse e.st) e.root (by omega) (fun x hx => hx)
    (fun l hl => Or.inl (hsub l hl)) (tracks_root _ (fun _ _ => trivial))

/-! ## The joins left undecided -/

/-- One step of `Elab.undecided`. -/
def undecStep (acc : List Nat) (ch : Choice) : List Nat :=
  if ch.cases.length ≥ 2 then insertSorted ch.join acc else acc

theorem mem_insertSorted (n x : Nat) : ∀ l : List Nat, x ∈ insertSorted n l ↔ x = n ∨ x ∈ l
  | [] => by simp [insertSorted]
  | m :: rest => by
    by_cases h1 : n < m
    · have e1 : insertSorted n (m :: rest) = n :: m :: rest := by simp [insertSorted, h1]
      rw [e1, List.mem_cons]
    · by_cases h2 : n = m
      · subst h2
        have e1 : insertSorted n (n :: rest) = n :: rest := by simp [insertSorted]
        rw [e1, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inr h
      · have e1 : insertSorted n (m :: rest) = m :: insertSorted n rest := by
          simp [insertSorted, h1, h2]
        rw [e1, List.mem_cons, mem_insertSorted n x rest, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem sorted_insertSorted (n : Nat) :
    ∀ l : List Nat, l.Pairwise (· < ·) → (insertSorted n l).Pairwise (· < ·)
  | [], _ => by simp [insertSorted]
  | m :: rest, h => by
    rw [List.pairwise_cons] at h
    by_cases h1 : n < m
    · have e1 : insertSorted n (m :: rest) = n :: m :: rest := by simp [insertSorted, h1]
      rw [e1, List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, h.1, h.2⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact Nat.lt_trans h1 (h.1 y hy)
    · by_cases h2 : n = m
      · subst h2
        have e1 : insertSorted n (n :: rest) = n :: rest := by simp [insertSorted]
        rw [e1, List.pairwise_cons]
        exact h
      · have e1 : insertSorted n (m :: rest) = m :: insertSorted n rest := by
          simp [insertSorted, h1, h2]
        rw [e1, List.pairwise_cons]
        refine ⟨fun y hy => ?_, sorted_insertSorted n rest h.2⟩
        rcases (mem_insertSorted n y rest).1 hy with rfl | hy
        · omega
        · exact h.1 y hy

theorem undecStep_spec (acc : List Nat) (ch : Choice) (h : acc.Pairwise (· < ·)) :
    (undecStep acc ch).Pairwise (· < ·) ∧
      ∀ x, x ∈ undecStep acc ch ↔ x ∈ acc ∨ (ch.join = x ∧ 2 ≤ ch.cases.length) := by
  unfold undecStep
  by_cases hc : ch.cases.length ≥ 2
  · rw [ite_eq_left hc]
    refine ⟨sorted_insertSorted _ _ h, fun x => ?_⟩
    rw [mem_insertSorted]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr ⟨h1.symm, hc⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨h1, _⟩)
      · exact Or.inr h1
      · exact Or.inl h1.symm
  · rw [ite_eq_right hc]
    refine ⟨h, fun x => ⟨Or.inl, fun h1 => ?_⟩⟩
    rcases h1 with h1 | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 hc

theorem undec_fold : ∀ (chs : List Choice) (acc : List Nat), acc.Pairwise (· < ·) →
    (chs.foldl undecStep acc).Pairwise (· < ·) ∧
    ∀ x, x ∈ chs.foldl undecStep acc ↔ x ∈ acc ∨ ∃ ch ∈ chs, ch.join = x ∧ 2 ≤ ch.cases.length
  | [], acc, h => ⟨h, fun x => by simp⟩
  | ch :: chs, acc, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := undecStep_spec acc ch h
    obtain ⟨ih1, ih2⟩ := undec_fold chs (undecStep acc ch) h1
    refine ⟨ih1, fun x => ?_⟩
    rw [ih2 x, h2 x]
    constructor
    · rintro ((h3 | ⟨h3, h4⟩) | ⟨y, hy, h5⟩)
      · exact Or.inl h3
      · exact Or.inr ⟨ch, List.mem_cons_self, h3, h4⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h5⟩
    · rintro (h3 | ⟨y, hy, h5⟩)
      · exact Or.inl (Or.inl h3)
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact Or.inl (Or.inr h5)
        · exact Or.inr ⟨y, hy, h5⟩

theorem eq_of_sorted (l : List Nat) : ∀ (l' : List Nat), l.Pairwise (· < ·) →
    l'.Pairwise (· < ·) → (∀ x, x ∈ l ↔ x ∈ l') → l = l' := by
  induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b _ => exact absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => exact absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
    | cons b l' =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with h3 | h3
        · exact h3
        · rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with h4 | h4
          · exact h4.symm
          · have h5 := h2.1 a h3
            have h6 := h1.1 b h4
            omega
      subst hab
      have hl : l = l' := by
        apply ih l' h1.2 h2.2
        intro x
        constructor
        · intro hx
          rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with h3 | h3
          · have h4 := h1.1 x hx
            omega
          · exact h3
        · intro hx
          rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with h3 | h3
          · have h4 := h2.1 x hx
            omega
          · exact h3
      rw [hl]

/-- The undecided joins depend only on which joins have a choice with two
cases or more. -/
theorem undecided_eq {chs chs' : List Choice}
    (h : ∀ j, (∃ ch ∈ chs, ch.join = j ∧ 2 ≤ ch.cases.length) ↔
      (∃ ch ∈ chs', ch.join = j ∧ 2 ≤ ch.cases.length)) :
    chs.foldl undecStep [] = chs'.foldl undecStep [] := by
  obtain ⟨p1, m1⟩ := undec_fold chs [] List.Pairwise.nil
  obtain ⟨p2, m2⟩ := undec_fold chs' [] List.Pairwise.nil
  apply eq_of_sorted _ _ p1 p2
  intro x
  rw [m1, m2]
  constructor
  · rintro (h1 | h1)
    · exact absurd h1 List.not_mem_nil
    · exact Or.inr ((h x).1 h1)
  · rintro (h1 | h1)
    · exact absurd h1 List.not_mem_nil
    · exact Or.inr ((h x).2 h1)

theorem contra_eq (H : Prem) {c c' : Ctx} (hA : Alike c c') (hA' : Alike c' c) {ls ls' : List Lit}
    (h1 : ∀ l ∈ ls, l ∈ ls') (h2 : ∀ l ∈ ls', l ∈ ls) : c.contra ls = c'.contra ls' := by
  cases hc : c.contra ls
  · cases hc' : c'.contra ls'
    · rfl
    · have h3 := contra_sub H hA h2 hc'
      rw [hc] at h3
      cases h3
  · exact (contra_sub H hA' h1 hc).symm

/-- A root choice that settling leaves with two cases or more: probed, its
cases consistent with the literals; not probed, all of them. -/
def TwoLeft (c : Ctx) (ls : List Lit) (ch0 : Choice) : Prop :=
  (IsNear c ls ch0 → 2 ≤ (ch0.cases.filter (fun cs => !c.contra (ls ++ cs))).length) ∧
    (¬ IsNear c ls ch0 → 2 ≤ ch0.cases.length)

theorem twoLeft_iff (H : Prem) {c c' : Ctx} (hA : Alike c c') (hA' : Alike c' c) {ls ls' : List Lit}
    (h1 : ∀ l ∈ ls, l ∈ ls') (h2 : ∀ l ∈ ls', l ∈ ls) (ch0 : Choice) :
    TwoLeft c ls ch0 ↔ TwoLeft c' ls' ch0 := by
  have hn : IsNear c ls ch0 ↔ IsNear c' ls' ch0 :=
    ⟨isNear_mono hA' (fun a ha => litAtoms_near c' a (litAtoms_sub h1 a ha)),
     isNear_mono hA (fun a ha => litAtoms_near c a (litAtoms_sub h2 a ha))⟩
  have hf : ch0.cases.filter (fun cs => !c.contra (ls ++ cs)) =
      ch0.cases.filter (fun cs => !c'.contra (ls' ++ cs)) := by
    apply List.filter_congr
    intro cs _
    rw [contra_eq H hA hA' (sub_append_left h1) (sub_append_left h2)]
  unfold TwoLeft
  rw [hf]
  constructor
  · rintro ⟨g1, g2⟩
    exact ⟨fun h => g1 (hn.2 h), fun h => g2 (fun h' => h (hn.1 h'))⟩
  · rintro ⟨g1, g2⟩
    exact ⟨fun h => g1 (hn.1 h), fun h => g2 (fun h' => h (hn.2 h'))⟩

/-- At a settled branch that is not closed, a join has a choice with two
cases or more exactly where a root choice of it is left with two or more. -/
theorem undec_iff (H : Prem) {c : Ctx} {Q : Lit → Prop} {R L : Branch} {solL : Sol}
    (hL : Base c Q R L solL) (j : Nat) :
    (∃ ch ∈ L.choices, ch.join = j ∧ 2 ≤ ch.cases.length) ↔
      ∃ ch0 ∈ R.choices, ch0.join = j ∧ TwoLeft c L.lits ch0 := by
  constructor
  · rintro ⟨ch, hch, hj, hlen⟩
    obtain ⟨ch0, hch0, hl⟩ := hL.tracks.choices ch hch
    refine ⟨ch0, hch0, by rw [← hl.join]; exact hj, fun hn => ?_, fun hn => ?_⟩
    · rw [← settled_left H hL.settled hch hl (hl.near_iff.2 hn)]
      exact hlen
    · rcases hl.cases with h1 | ⟨h1, _⟩
      · rw [← h1]
        exact hlen
      · exact absurd h1 hn
  · rintro ⟨ch0, hch0, hj, hG1, hG2⟩
    rcases hL.tracks.roots ch0 hch0 with ⟨ch, hch, hl⟩ | ⟨hn, S, cs, hS, hf, _⟩
    · refine ⟨ch, hch, by rw [hl.join]; exact hj, ?_⟩
      by_cases hn : IsNear c L.lits ch0
      · rw [settled_left H hL.settled hch hl (hl.near_iff.2 hn)]
        exact hG1 hn
      · rcases hl.cases with h1 | ⟨h1, _⟩
        · rw [h1]
          exact hG2 hn
        · exact absurd h1 hn
    · exfalso
      have h1 := hG1 hn
      have h2 := filter_length_mono (p := fun cs => !c.contra (L.lits ++ cs))
        (q := fun x => !c.contra (S ++ x)) ch0.cases (fun x _ hx => by
          show (!c.contra (S ++ x)) = true
          have hx' : (!c.contra (L.lits ++ x)) = true := hx
          cases h3 : c.contra (S ++ x)
          · rfl
          · have h4 := contra_sub H (alike_refl c) (sub_append_left hS) h3
            rw [h4] at hx'
            cases hx')
      rw [hf, List.length_singleton] at h2
      omega

/-- Where one strategy leaves a branch open, both leave the same joins
undecided at the root. -/
theorem undecided_same (H : Prem) (e : Elab) (s s' : Strategy) (h : e.allClosed s = false) :
    e.undecided s = e.undecided s' := by
  have hA := ctx_alike H e s s'
  have hA' := ctx_alike H e s' s
  have h' : (e.ctx s).decideBranch (itemUniverse e.st) e.root = false := h
  obtain ⟨hcl, sol, hsol, _⟩ := decide_false_cases h'
  have hbase : Base (e.ctx s) (fun _ => True) e.root ((e.ctx s).settle e.root) sol :=
    ⟨settle_tracks H (rootGood_true _) (tracks_root _ (fun _ _ => trivial)), settle_settled _ _,
      (not_closed hcl).1, (not_closed hcl).2, hsol⟩
  obtain ⟨hl1, ht1, hcl1⟩ := reflect_settle H hA hbase (b := e.root)
    (fun l hl => Or.inl (settle_sub _ _ l hl)) (tracks_root _ (fun _ _ => trivial))
  have hsub1 : ∀ l ∈ ((e.ctx s').settle e.root).lits, l ∈ ((e.ctx s).settle e.root).lits :=
    fun l hl => (hl1 l hl).elim (fun h2 => settle_sub _ _ l h2) id
  obtain ⟨sol', hsol', _⟩ := solve_transfer H hA hsol (S := ((e.ctx s').settle e.root).lits)
    (fun l hl => Or.inl (hsub1 l hl))
  have hbase' : Base (e.ctx s') (fun _ => True) e.root ((e.ctx s').settle e.root) sol' :=
    ⟨ht1, settle_settled _ _, (not_closed hcl1).1, (not_closed hcl1).2, hsol'⟩
  obtain ⟨hl2, _, _⟩ := reflect_settle H hA' hbase' (b := e.root)
    (fun l hl => Or.inl (settle_sub _ _ l hl)) (tracks_root _ (fun _ _ => trivial))
  have hsub2 : ∀ l ∈ ((e.ctx s).settle e.root).lits, l ∈ ((e.ctx s').settle e.root).lits :=
    fun l hl => (hl2 l hl).elim (fun h2 => settle_sub _ _ l h2) id
  show ((e.ctx s).settle e.root).choices.foldl undecStep [] =
    ((e.ctx s').settle e.root).choices.foldl undecStep []
  apply undecided_eq
  intro j
  rw [undec_iff H hbase j, undec_iff H hbase' j]
  constructor
  · rintro ⟨ch0, hch0, hj, hG⟩
    exact ⟨ch0, hch0, hj, (twoLeft_iff H hA hA' hsub2 hsub1 ch0).1 hG⟩
  · rintro ⟨ch0, hch0, hj, hG⟩
    exact ⟨ch0, hch0, hj, (twoLeft_iff H hA hA' hsub2 hsub1 ch0).2 hG⟩

/-! ## The theorem -/

/-- `DerChoiceFree` from the theory step's three statements over sets of
literals. -/
theorem derChoiceFree_of (hSet : DerTheorySetMonotone) (hSol : DerSolvedSetMonotone)
    (hIn : DerInertLiterals) : DerChoiceFree := by
  intro s s' p _
  have H : Prem := ⟨hSet, hSol, hIn⟩
  have hAC : ∀ e : Elab, e.allClosed s = e.allClosed s' := fun e => by
    cases h1 : e.allClosed s
    · exact (allClosed_imp H e s s' h1).symm
    · cases h2 : e.allClosed s'
      · rw [allClosed_imp H e s' s h2] at h1
        cases h1
      · rfl
  unfold derive
  dsimp only
  generalize elaborate p .negated = e
  generalize elaborate p .asserted = e'
  rw [hAC e, hAC e']
  cases e.ceiling with
  | some w => rfl
  | none =>
    by_cases hc : e.allClosed s' = true
    · simp [hc]
    · rw [undecided_same H e s s' (by rw [hAC e]; exact Bool.eq_false_iff.2 hc)]

end Kernel.Der.Order
