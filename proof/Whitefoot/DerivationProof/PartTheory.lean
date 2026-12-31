module

public import Whitefoot.DerivationProof.PartBounds
public import Whitefoot.DerivationProof.Compose

/-! # Arithmetic literals that add no theory clash -/

@[expose] public section


namespace Kernel.Der.Parts

open TheoryProof

/-- An extra literal at a solution of the whole's equalities. -/
inductive Extra (s : Sol) (ls : List Lit) : Lit → Prop where
  | eq (e : Affine) (h : s.apply e = 0) : Extra s ls (.eq e)
  | ne (e : Affine) (nz : s.apply e ≠ 0)
      (cov : ∀ x d, (∀ g, Lit.le g ∈ ls → (strictRow s ls g).evalScaled x d ≤ 0) →
        Covered (apartFrom s ls) x d (s.apply e)) : Extra s ls (.ne e)
  | le (e : Affine) (h : (∃ k : Int, k ≤ 0 ∧ ∀ t, (s.apply e).eval t = k) ∨
      ∃ g, Lit.le g ∈ ls ∧ s.apply e = s.apply g) : Extra s ls (.le e)

theorem no_apart_zero {s : Sol} {ls : List Lit} (h : ¬ Tests s ls) :
    ∀ q ∈ apartFrom s ls, ¬ ∀ t, q.eval t = 0 := by
  intro q hq hz
  apply h
  rcases apartFrom_zero hq hz with h | h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

theorem point {s : Sol} {ls : List Lit} (h : ¬ Tests s ls) :
    ∃ (x : Atom → Int) (d : Int), 0 < d ∧
      ∀ e, Lit.le e ∈ ls → (strictRow s ls e).evalScaled x d ≤ 0 := by
  exact Classical.byContradiction fun hn => h (.inr (.inr (.inr (.inr (.inr (.inr hn))))))

theorem raw_bound {s : Sol} {ls : List Lit} (h : ¬ Tests s ls)
    {x : Atom → Int} {d : Int} (hd : 0 < d) {e : Affine}
    (hb : (strictRow s ls e).evalScaled x d ≤ 0) : (s.apply e).evalScaled x d ≤ 0 := by
  obtain ⟨V, hv, _, hx, _⟩ := row_end (Sol.apply_normal s e) apartFrom_normal (no_apart_zero h)
    (g := 1) (by omega) (fun u _ => Int.one_dvd u.2) hd hb
  have := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt hd)
  rw [Int.zero_mul] at this
  omega

private theorem extra_rows {s : Sol} {ls : List Lit} {j : Lit} (hj : Extra s ls j)
    (h : ¬ Tests s ls) {x : Atom → Int} {d : Int} (hd : 0 < d)
    (rows : ∀ e, Lit.le e ∈ ls → (strictRow s ls e).evalScaled x d ≤ 0) :
    ∀ e, Lit.le e ∈ j :: ls → (strictRow s (j :: ls) e).evalScaled x d ≤ 0 := by
  intro e he
  cases hj with
  | eq g _ =>
    have m : Lit.le e ∈ ls := by simpa using he
    simpa [strictRow, apartFrom] using rows e m
  | le g hg =>
    have hp : apartFrom s (.le g :: ls) = apartFrom s ls := by simp [apartFrom]
    unfold strictRow
    rw [hp]
    rcases List.mem_cons.mp he with he | he
    · cases he
      rcases hg with ⟨k, hk, hv⟩ | ⟨f, hf, heq⟩
      · have hc := (Sol.apply_isConst s e).mpr (fun t u => by rw [hv, hv])
        change (strictRow s ls e).evalScaled x d ≤ 0
        rw [strictRow_nil (List.isEmpty_iff.mp hc), scaled_eval, hv, hv]
        have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d - 1 by omega) hk
        omega
      · rw [heq]
        exact rows f hf
    · exact rows e he
  | ne g _ hc =>
    have m : Lit.le e ∈ ls := by simpa using he
    have hp : apartFrom s (.ne g :: ls) = s.apply g :: apartFrom s ls := by simp [apartFrom]
    apply strict_covered apartFrom_normal apartFrom_normal (no_apart_zero h) hd _ _
      (tighten_apply_normal s e) (rows e m)
    · intro q hq
      rw [hp] at hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc x d rows
      · exact .inr (.inl ⟨q, hq, .inl fun _ => rfl⟩)
    · intro p hp' hpn q hq hqn
      rw [hp] at hp' hq
      exact ((List.mem_cons.mp hp').resolve_right hpn).trans
        ((List.mem_cons.mp hq).resolve_right hqn).symm

theorem Extra.no_tests {s : Sol} {ls : List Lit} {j : Lit} (hj : Extra s ls j)
    (h : ¬ Tests s ls) : ¬ Tests s (j :: ls) := by
  intro ht
  obtain ⟨x, d, hd, rows⟩ := point h
  rcases ht with hx | hd' | hs | ⟨e, he, hz⟩ | he | hi | hf
  · apply h
    left
    cases hj <;> simpa [exclClash_iff] using hx
  · apply h
    right; left
    cases hj <;> simpa [domClash_iff] using hd'
  · apply h
    right; right; left
    cases hj <;> simpa [sameClash_iff] using hs
  · rcases List.mem_cons.mp he with he | he
    · subst j
      cases hj with
      | ne _ hn _ => exact hn (beq_iff_eq.mp hz)
    · exact h (.inr (.inr (.inr (.inl ⟨e, he, hz⟩))))
  · apply h
    right; right; right; right; left
    cases hj <;> simpa using he
  · apply h
    right; right; right; right; right; left
    cases hj <;> simpa using hi
  · exact hf ⟨x, d, hd, extra_rows hj h hd rows⟩

open SolveProof in
theorem Extra.no_clash {ch : TheoryChoice} {reads : List Read} {s : Sol} {ls : List Lit} {j : Lit}
    (hj : Extra s ls j) (hs : solve ch reads ls = some s) (h : ¬ Tests s ls) :
    theory ch reads (j :: ls) ≠ true := by
  let A := litAtoms (j :: ls) ++ readAtoms reads
  have hlinks : links (j :: ls) reads = links ls reads := by
    cases hj <;> simp [links, sameLinks]
  obtain ⟨heq, hlink, _⟩ := solve_some _ _ _ _ hs
  obtain ⟨res, hr, hv⟩ := run_complete A ch _ (eqsOf (j :: ls)) (links (j :: ls) reads)
    (s.gives A) ⟨_, gives_solVal s A (fun _ => 0)⟩ (init_inv _)
    (fun _ hm => eq_atoms_in (mem_eqsOf.mp hm)) (fun _ hm => links_in hm)
    (fun v hvg e he => by
      obtain ⟨t, ht⟩ := hvg
      rw [eval_on (eq_atoms_in (reads := reads) (mem_eqsOf.mp he)) (w := solVal s t) ht, ← eval_apply_solVal]
      rcases List.mem_cons.mp (mem_eqsOf.mp he) with he | he
      · subst j
        cases hj with
        | eq _ hz => rw [hz, eval_zero]
      · rw [eval_apply_solVal]
        exact heq t e he)
    (fun l hl hd v hvg => by
      have hz : ∀ g ∈ l.diffs, s.apply g = 0 := by
        intro g hg
        apply (Order.apply_zero_iff s g).mpr
        intro t
        rw [eval_apply_solVal]
        exact hd g hg _ (gives_solVal s A t)
      obtain ⟨t, ht⟩ := hvg
      rw [eval_on (links_in hl).1 (w := solVal s t) ht, ← eval_apply_solVal,
        hlink l (hlinks ▸ hl) hz, eval_zero])
    (fun v _ => ⟨v, fun _ _ => by rw [vals_init]⟩)
  have hr' : solve ch reads (j :: ls) = some res := by rw [solve_eq]; exact hr
  have R : ∀ v, s.gives A v → res.gives A v := by
    intro v hvg
    obtain ⟨t, ht⟩ := hv v hvg
    exact ⟨t, fun a ha => (ht a ha).trans (apply_var_eval res a t).symm⟩
  intro ht
  exact hj.no_tests h (tests_lift R (fun _ hl _ ha => mem_A_of_lit reads hl ha)
    (fun _ hm => hm) ((theory_eq_true derFMDecidesRational hr').mp ht))

structure Good (c : Ctx) (L : List Lit) (s : Sol) : Prop where
  solved : solve c.strat.theory c.reads L = some s
  ok : ¬ Tests s L

variable {c : Ctx} {L M N ls : List Lit} {s : Sol} {j : Lit}

theorem good_of (h : theory c.strat.theory c.reads L ≠ true) : ∃ s, Good c L s := by
  cases hs : solve c.strat.theory c.reads L with
  | none => exact (h (theory_none hs)).elim
  | some s => exact ⟨s, hs, fun ht => h ((theory_eq_true derFMDecidesRational hs).mpr ht)⟩

theorem Good.zero (h : Good c L s) {e : Affine} (he : Lit.eq e ∈ L) : s.apply e = 0 := by
  apply (Order.apply_zero_iff s e).mpr
  intro t
  rw [eval_apply_solVal]
  exact (SolveProof.solve_some _ _ _ _ h.solved).1 t e he

theorem Good.nonzero (h : Good c L s) {e : Affine} (he : Lit.ne e ∈ L) : s.apply e ≠ 0 :=
  fun hz => h.ok (.inr (.inr (.inr (.inl ⟨e, he, beq_iff_eq.mpr hz⟩))))

theorem scaled_sum {p q : Affine} (h : ∀ t, p.eval t + q.eval t = 1)
    (x : Atom → Int) (d : Int) : p.evalScaled x d + q.evalScaled x d = d := by
  rw [scaled_eval, scaled_eval]
  have hx := h x
  have hz := congrArg (fun a => (d - 1) * a) (h (fun _ => 0))
  rw [Int.mul_add, Int.mul_one] at hz
  omega

theorem Good.impossible (h : Good c L s) {e : Affine} (he : Lit.le e ∈ L)
    (hv : ∀ t, (s.apply e).eval t = 1) : False := by
  obtain ⟨x, d, hd, rows⟩ := point h.ok
  have hx := raw_bound h.ok hd (rows e he)
  rw [scaled_eval, hv, hv, Int.mul_one] at hx
  omega

theorem apply_one (s : Sol) (t : Atom → Int) : (s.apply 1).eval t = 1 := by
  rw [Sol.eval_apply, Affine.one_def, Affine.eval_ofConst]

theorem apply_add (s : Sol) (a b : Affine) (t : Atom → Int) :
    (s.apply (a + b)).eval t = (s.apply a).eval t + (s.apply b).eval t := by
  rw [Sol.eval_apply, Sol.eval_apply, Sol.eval_apply, Affine.add_def, Affine.eval_add]

theorem Good.exclude (h : Good c L s) (hj : Extra s L j) {w : List Lit}
    (hw : w ∈ failing j) (hm : w ⊆ L) : False := by
  cases hj with
  | eq e hz =>
    simp only [failing, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h.impossible (hm List.mem_cons_self) fun t => by
        rw [apply_add, apply_one, hz, SolveProof.eval_zero, Int.zero_add]
    · exact h.impossible (hm List.mem_cons_self) fun t => by
        rw [Order.apply_eval_sub, apply_one, hz, SolveProof.eval_zero, Int.sub_zero]
  | ne e hn _ =>
    have he : w = [Lit.eq e] := List.mem_singleton.mp hw
    subst w
    exact hn (h.zero (hm List.mem_cons_self))
  | le e he =>
    have hw' : w = [Lit.le (1 - e)] := List.mem_singleton.mp hw
    subst w
    obtain ⟨x, d, hd, rows⟩ := point h.ok
    have hx := raw_bound h.ok hd (rows (1 - e) (hm List.mem_cons_self))
    have hs := scaled_sum (p := s.apply (1 - e)) (q := s.apply e)
      (fun t => by rw [Order.apply_eval_sub, apply_one]; omega) x d
    rcases he with ⟨k, hk, hv⟩ | ⟨g, hg, he⟩
    · rw [scaled_eval (s.apply e), hv, hv] at hs
      have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d - 1 by omega) hk
      omega
    · rw [he] at hs
      have := raw_bound h.ok hd (rows g hg)
      omega

/-- Quantifying over extensions keeps the same justification under a trial. -/
def Always (c : Ctx) (M : List Lit) (P : List Lit → Sol → Prop) : Prop :=
  ∀ ⦃L s⦄, c.bounds ++ M ⊆ L → Good c L s → P L s

def Follows (c : Ctx) (M : List Lit) (j : Lit) : Prop :=
  Always c M fun L s => Extra s L j

theorem Always.mono {P : List Lit → Sol → Prop} (h : Always c M P) (sub : M ⊆ N) :
    Always c N P := by
  intro L s hL hs
  apply h _ hs
  intro l hl
  exact hL (List.mem_append.mpr ((List.mem_append.mp hl).imp id (fun x => sub x)))

theorem Follows.entails (h : Follows c M j) : c.entails M j = true := by
  apply List.all_eq_true.mpr
  intro w hw
  apply Classical.byContradiction
  intro hn
  obtain ⟨s, hs⟩ := good_of (c := c) (L := c.bounds ++ (M ++ w)) hn
  have sub : c.bounds ++ M ⊆ c.bounds ++ (M ++ w) := by
    intro l hl
    rw [← List.append_assoc]
    exact List.mem_append_left _ hl
  exact hs.exclude (h sub hs) hw (fun _ hl => List.mem_append_right _ (List.mem_append_right _ hl))

theorem follows_clash (h : ∀ l ∈ ls, l ∈ M ∨ Follows c M l)
    (hc : c.clash ls = true) : c.clash M = true := by
  suffices aux : ∀ (xs : List Lit), (∀ l ∈ xs, l ∈ M ∨ Follows c M l) →
      theory c.strat.theory c.reads (xs ++ (c.bounds ++ M)) = true → c.clash M = true by
    apply aux ls h
    apply derTheorySetMonotone c.strat.theory c.strat.theory c.reads (c.bounds ++ ls) _ _ hc
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_right _ (List.mem_append_left _ hl)
    · exact List.mem_append_left _ hl
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro ha ht
    apply ih (fun l hl => ha l (List.mem_cons_of_mem _ hl))
    rcases ha a List.mem_cons_self with hm | hf
    · apply derTheorySetMonotone c.strat.theory c.strat.theory c.reads _ _ _ ht
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact List.mem_append_right _ (List.mem_append_right _ hm)
      · exact hl
    · apply Classical.byContradiction
      intro hn
      obtain ⟨s, hs⟩ := good_of (c := c) hn
      exact (hf (fun _ hl => List.mem_append_right _ hl) hs).no_clash hs.solved hs.ok ht

end Kernel.Der.Parts
