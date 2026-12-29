import Whitefoot.DerivationProof.PartBounds
import Whitefoot.DerivationProof.Compose

/-! # Arithmetic literals that add no theory clash -/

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
      obtain ⟨t, ht⟩ := gives_eval hvg
      rw [ht e (eq_atoms_in (mem_eqsOf.mp he))]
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
      obtain ⟨t, ht⟩ := gives_eval hvg
      rw [ht l.eq (links_in hl).1, hlink l (hlinks ▸ hl) hz, eval_zero])
    (fun v _ => ⟨v, fun _ _ => by rw [vals_init]⟩)
  have hr' : solve ch reads (j :: ls) = some res := by rw [solve_eq]; exact hr
  have R : ∀ v, s.gives A v → res.gives A v := by
    intro v hvg
    obtain ⟨t, ht⟩ := hv v hvg
    exact ⟨t, fun a ha => (ht a ha).trans (apply_var_eval res a t).symm⟩
  intro ht
  exact hj.no_tests h (tests_lift R (fun _ hl _ ha => mem_A_of_lit reads hl ha)
    (fun _ hm => hm) ((theory_eq_true derFMDecidesRational hr').mp ht))

end Kernel.Der.Parts
