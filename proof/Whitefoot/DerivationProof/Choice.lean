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
- Reflection (`Ref`): a branch of another strategy whose literals are among
  those of a settled branch `L` that is not closed, and of literals `L`'s
  solutions already decide, stays so as it settles, and is not closed. At
  the root this makes both strategies settle to one set of literals and one
  set of undecided joins.
- The walk: an open leaf `L` of one strategy's tree gives an open leaf of the
  other's, taking at each split the case `L` took or the case `L`'s solutions
  select, so neither strategy closes every branch unless the other does.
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
          rw [if_pos hp] at h1
          have hk : k ≠ 0 := by
            intro hk0
            apply hc
            simp [hp, hk0]
          omega
        · rw [List.filter_cons_of_neg hp]
          rw [if_neg hp] at h1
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
    exact List.mem_map_of_mem hu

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
  rw [TheoryProof.tighten_nil hc, Affine.evalScaled_eq, hc, Affine.terms_nil, Int.add_zero] at h1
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
  dsimp only
  cases h1 : c.contra (S' ++ cs) <;> cases h2 : c'.contra (S ++ cs)
  · rfl
  · have h3 := himp cs h2
    rw [h1] at h3
    cases h3
  · rfl
  · rfl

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
    · exact Or.inr (Or.inl ⟨hn, fun cs h => by cases h, rfl⟩)
    · exact Or.inl ⟨hn, x, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨hn, fun cs h => by cases h, rfl⟩)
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

end Kernel.Der.Order
