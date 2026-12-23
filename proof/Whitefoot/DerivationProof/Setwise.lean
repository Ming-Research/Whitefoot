import Whitefoot.DerivationProof.Solve
import Whitefoot.DerivationProof.FM
import Whitefoot.DerivationProof.Theory

/-!
# The proofs of the theory step over sets of literals

The proofs of `DerTheorySetMonotone`, `DerSolvedSetMonotone` and
`DerInertLiterals` (#841): the theory step's verdict depends on the set of
literals and grows with it, what its solutions fix is kept as literals are
added, and literals its solutions already decide change nothing.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names what this file reads: it starts after items 798, 799 and 800
merged, reads their lemmas directly and takes no premise.

The route: solving a list that holds every literal of another, in any order,
gives only valuations solving the other gives (`solve_mono_sub`), and each
test of the theory step then lifts from the one to the other (`tests_lift`).
Literals the solutions of `ls` already decide make no equality or link that
those solutions do not make true, so solving `ls ++ ms` gives every valuation
solving `ls` gives (`run_complete`); each test of the larger set then holds
of the solutions of `ls`, and drops the decided literals (`inert_tests`).
-/

namespace Kernel.Der.SetwiseProof

open TheoryProof

/-- Where the equalities of `ls` have no integer solution, those of a list
that holds every literal of `ls` have none either. -/
theorem solve_none_sub {ch ch' : TheoryChoice} {reads : List Read} {ls ls' : List Lit}
    (hsub : ∀ l ∈ ls, l ∈ ls') (h : solve ch reads ls = none) : solve ch' reads ls' = none := by
  cases h' : solve ch' reads ls' with
  | none => rfl
  | some sol' =>
    have h'' : solve ch' (reads ++ []) ls' = some sol' := by rw [List.append_nil]; exact h'
    obtain ⟨sol, hs, _⟩ := SolveProof.solve_mono_sub ch ch' reads [] ls ls' hsub sol' h''
    rw [h] at hs
    cases hs

/-- A list that holds every literal of another has solutions that give only
valuations the other's give. -/
theorem solve_sub {ch ch' : TheoryChoice} {reads : List Read} {ls ls' : List Lit}
    (hsub : ∀ l ∈ ls, l ∈ ls') {sol' : Sol} (h' : solve ch' reads ls' = some sol') :
    ∃ sol, solve ch reads ls = some sol ∧
      ∀ v, sol'.gives (litAtoms ls' ++ readAtoms reads) v →
        sol.gives (litAtoms ls ++ readAtoms reads) v := by
  have h'' : solve ch' (reads ++ []) ls' = some sol' := by rw [List.append_nil]; exact h'
  have hm := SolveProof.solve_mono_sub ch ch' reads [] ls ls' hsub sol' h''
  simp only [List.append_nil] at hm
  exact hm

/-- A literal of `ls ++ ms` that no decided literal can be is one of `ls`. -/
theorem mem_of_not_inert {sol : Sol} {ls ms : List Lit} (hin : ∀ m ∈ ms, Der.Inert sol ls m)
    {l : Lit} (hl : l ∈ ls ++ ms) (hn : ¬ Der.Inert sol ls l) : l ∈ ls := by
  rcases List.mem_append.mp hl with h | h
  · exact h
  · exact absurd (hin _ h) hn

/-- Decided literals are no unchanged atom, so they make no link. -/
theorem inert_links {sol : Sol} {ls ms : List Lit} {reads : List Read}
    (hin : ∀ m ∈ ms, Der.Inert sol ls m) {k : Link} (h : k ∈ links (ls ++ ms) reads) :
    k ∈ links ls reads := by
  unfold links at h ⊢
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · refine List.mem_append_right _ ?_
    unfold sameLinks at h ⊢
    obtain ⟨lit, hlit, hk⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp hlit with hl | hl
    · exact List.mem_flatMap.mpr ⟨lit, hl, hk⟩
    · cases lit with
      | same v p v' p' b => exact False.elim (hin _ hl)
      | _ => simp at hk

/-- Solving `ls` with literals its solutions already decide gives every
valuation solving `ls` gives. -/
theorem inert_solve {ch ch' : TheoryChoice} {reads : List Read} {ls ms : List Lit} {sol : Sol}
    (hs : solve ch reads ls = some sol) (hin : ∀ m ∈ ms, Der.Inert sol ls m)
    (hat : ∀ a ∈ litAtoms ms, a ∈ litAtoms ls ++ readAtoms reads) :
    ∃ res, solve ch' reads (ls ++ ms) = some res ∧
      ∀ v, sol.gives (litAtoms ls ++ readAtoms reads) v →
        res.gives (litAtoms (ls ++ ms) ++ readAtoms reads) v := by
  rw [SolveProof.solve_eq] at hs ⊢
  obtain ⟨_, hz, hlk, _⟩ := SolveProof.run_some (litAtoms ls ++ readAtoms reads) ch _ _ _ sol hs
    (SolveProof.init_inv _) (fun e he => SolveProof.eq_atoms_in (SolveProof.mem_eqsOf.mp he))
    (fun l hl => SolveProof.links_in hl)
  have hA'A : ∀ a ∈ litAtoms (ls ++ ms) ++ readAtoms reads, a ∈ litAtoms ls ++ readAtoms reads := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨l, hl, hal⟩ := List.mem_flatMap.mp ha
      rcases List.mem_append.mp hl with hl | hl
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, hal⟩)
      · exact hat a (List.mem_flatMap.mpr ⟨l, hl, hal⟩)
    · exact List.mem_append_right _ ha
  obtain ⟨res, hres, hS⟩ := SolveProof.run_complete (litAtoms (ls ++ ms) ++ readAtoms reads) ch' _
    (SolveProof.eqsOf (ls ++ ms)) (links (ls ++ ms) reads)
    (fun v => sol.gives (litAtoms ls ++ readAtoms reads) v)
    ⟨SolveProof.vals sol (fun _ => 0),
      ⟨fun _ => 0, fun a _ => (SolveProof.apply_var_eval sol a _).symm⟩⟩
    (SolveProof.init_inv _)
    (fun e he => SolveProof.eq_atoms_in (SolveProof.mem_eqsOf.mp he))
    (fun l hl => SolveProof.links_in hl)
    (fun v hv e he => by
      obtain ⟨t, ht⟩ := hv
      have hmem : Lit.eq e ∈ ls ++ ms := SolveProof.mem_eqsOf.mp he
      have hz0 : sol.apply e = 0 := by
        rcases List.mem_append.mp hmem with h | h
        · exact hz e (SolveProof.mem_eqsOf.mpr h)
        · exact hin _ h
      have he' : SolveProof.AtomsIn (litAtoms ls ++ readAtoms reads) e := fun u hu =>
        hA'A _ (SolveProof.eq_atoms_in hmem u hu)
      rw [SolveProof.eval_on he' (fun a ha => (ht a ha).trans (SolveProof.apply_var_eval sol a t)),
        ← SolveProof.apply_eval, hz0, SolveProof.eval_zero])
    (fun l hl hd v hv => by
      have hl2 : l ∈ links ls reads := inert_links hin hl
      have hin2 := SolveProof.links_in hl2
      have hdz : ∀ d ∈ l.diffs, sol.apply d = 0 := fun d hdd => by
        apply (Affine.eval_eq_zero_iff (Sol.apply_normal sol d)).mp
        intro t
        rw [SolveProof.apply_eval]
        exact hd d hdd (SolveProof.vals sol t)
          ⟨t, fun a _ => (SolveProof.apply_var_eval sol a t).symm⟩
      have hez := hlk l hl2 hdz
      obtain ⟨t, ht⟩ := hv
      rw [SolveProof.eval_on hin2.1
          (fun a ha => (ht a ha).trans (SolveProof.apply_var_eval sol a t)),
        ← SolveProof.apply_eval, hez, SolveProof.eval_zero])
    (fun v _ => ⟨v, fun a _ => by rw [SolveProof.vals_init]⟩)
  refine ⟨res, hres, fun v hv => ?_⟩
  obtain ⟨t, ht⟩ := hS v hv
  exact ⟨t, fun a ha => (ht a ha).trans (SolveProof.apply_var_eval res a t).symm⟩

/-- Literals the solutions of `ls` already decide make no row of `ls` fail
where every row of `ls` holds. A disequality among them holds apart a
difference that is constant, or is one of `ls` up to sign, or is a bound of
`ls` less one up to sign; the last takes a bound past no value that bound's
own row does not. -/
theorem inert_row {sol : Sol} {ls ms : List Lit} (hin : ∀ m ∈ ms, Der.Inert sol ls m)
    (hne : ∀ q ∈ apartFrom sol ls, ¬ ∀ t, q.eval t = 0) {x : Atom → Int} {d : Int} (hd : 0 < d)
    (hall : ∀ e, Lit.le e ∈ ls → (strictRow sol ls e).evalScaled x d ≤ 0) {e : Affine}
    (he : Lit.le e ∈ ls) : (strictRow sol (ls ++ ms) e).evalScaled x d ≤ 0 := by
  have hrow := hall e he
  by_cases hc : (sol.apply e).coeffs = []
  · rw [strictRow_nil hc] at hrow ⊢
    exact hrow
  have hF := tighten_apply_normal sol e
  have hFc : (tighten (sol.apply e)).coeffs ≠ [] := by
    rw [tighten_eq hc]
    intro h0
    exact hc (List.map_eq_nil_iff.mp h0)
  unfold strictRow at hrow ⊢
  obtain ⟨k, hk, _, hstop⟩ := strictEnd_spec (apartFrom sol ls) (tighten (sol.apply e)) hF
    apartFrom_normal
  obtain ⟨k2, hk2, hlow, _⟩ := strictEnd_spec (apartFrom sol (ls ++ ms)) (tighten (sol.apply e)) hF
    apartFrom_normal
  rw [hk, evalScaled_up] at hrow
  rw [hk2, evalScaled_up]
  generalize tighten (sol.apply e) = F at hF hFc hrow hstop hlow ⊢
  have hinv : ∀ j : Nat, j ≤ k2 → ∃ W : Int, (j : Int) ≤ W ∧ F.evalScaled x d + W * d ≤ 0 ∧
      ∀ q ∈ apartFrom sol ls, ∀ m : Int, m ≠ 0 → ¬ ∀ t, q.eval t = m * (F.eval t + W) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨k, by omega, hrow, fun q hq m hm hev => ?_⟩
      have h1 := hstop q hq
      have h2 : (F.up k).multipleOf q = true :=
        (multipleOf_iff (up_normal hF k) (apartFrom_normal q hq)).mpr
          ⟨hFc, m, hm, fun t => by rw [eval_up]; exact hev t⟩
      rw [h1] at h2
      cases h2
    | succ j ih =>
      intro hj
      obtain ⟨W, hjW, hW, hno⟩ := ih (by omega)
      by_cases hlt : (j : Int) < W
      · exact ⟨W, by omega, hW, hno⟩
      · have hWj : W = (j : Int) := by omega
        obtain ⟨q, hq, hm⟩ := hlow j (by omega)
        obtain ⟨_, m, hm0, hev⟩ := (multipleOf_iff (up_normal hF j) (apartFrom_normal q hq)).mp hm
        have hev' : ∀ t, q.eval t = m * (F.eval t + W) := by
          intro t
          rw [hev t, eval_up, hWj]
        have hold : q ∉ apartFrom sol ls := fun h => hno q h m hm0 hev'
        have hms : ∃ g, Lit.ne g ∈ ms ∧ q = sol.apply g := by
          rcases mem_apartFrom.mp hq with ⟨g, hg, rfl⟩ | ⟨g, s, n, hg, hn, rfl⟩
          · rcases List.mem_append.mp hg with h | h
            · exact absurd (mem_apartFrom.mpr (Or.inl ⟨g, h, rfl⟩)) hold
            · exact ⟨g, h, rfl⟩
          · rcases List.mem_append.mp hg with h | h
            · exact absurd (mem_apartFrom.mpr (Or.inr ⟨g, s, n, h, hn, rfl⟩)) hold
            · exact False.elim (hin _ h)
        obtain ⟨g, hg, hqg⟩ := hms
        have hg2 : heldApart sol ls g = true := (hin _ hg).2
        rw [hqg] at hev'
        rcases heldApart_values hg2 with hcon | ⟨s, hs, ⟨g', hg', hv⟩ | ⟨g', hg', hv⟩⟩
        · exfalso
          obtain ⟨t0, t1, hne'⟩ := two_values hF hFc
          have h1 : m * (F.eval t0 + W) = m * (F.eval t1 + W) := by
            rw [← hev' t0, ← hev' t1, eval_of_isConst hcon, eval_of_isConst hcon]
          have h2 := Int.eq_of_mul_eq_mul_left hm0 h1
          exact hne' (by omega)
        · exfalso
          refine hno _ (mem_apartFrom.mpr (Or.inl ⟨g', hg', rfl⟩)) (s * m) ?_ (fun t => ?_)
          · intro h0
            rcases Int.mul_eq_zero.mp h0 with h1 | h1
            · omega
            · exact hm0 h1
          · rw [hv t, hev' t, Int.mul_assoc]
        · have hsm : s * m ≠ 0 := by
            intro h0
            rcases Int.mul_eq_zero.mp h0 with h1 | h1
            · omega
            · exact hm0 h1
          have hv' : ∀ t, (sol.apply g').eval t = s * m * (F.eval t + W) + 1 := by
            intro t
            rw [hv t, hev' t, Int.mul_assoc]
          have hrow' := hall g' hg'
          unfold strictRow at hrow'
          have hGn := Sol.apply_normal sol g'
          generalize sol.apply g' = G at hv' hrow' hGn
          generalize s * m = L at hsm hv'
          have hc0 : G.const = L * (F.const + W) + 1 := by
            have h1 := hv' (fun _ => 0)
            rwa [Affine.eval_eq, Affine.eval_eq, Affine.terms_zero, Affine.terms_zero, Int.add_zero,
              Int.add_zero] at h1
          have hcf : ∀ u ∈ G.coeffs, L ∣ u.2 := by
            intro u hu
            have h1 := hv' (fun a => if a = u.1 then 1 else 0)
            rw [Affine.eval_eq] at h1
            have h2 : Affine.terms (fun a => if a = u.1 then 1 else 0) G.coeffs = u.2 := cf_of_mem hGn hu
            rw [h2] at h1
            refine ⟨F.eval (fun a => if a = u.1 then 1 else 0) - F.const, ?_⟩
            rw [Int.mul_add] at h1 hc0
            rw [Int.mul_sub]
            omega
          have hterms : ∀ y, Affine.terms y G.coeffs = L * Affine.terms y F.coeffs := by
            intro y
            have h1 := hv' y
            rw [Affine.eval_eq, Affine.eval_eq, hc0, Int.mul_add, Int.mul_add, Int.mul_add] at h1
            omega
          have hGx : G.evalScaled x d = L * (F.evalScaled x d + W * d) + d := by
            rw [Affine.evalScaled_eq, Affine.evalScaled_eq, hterms, hc0, Int.add_mul, Int.one_mul,
              Int.mul_assoc, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
            omega
          by_cases hL : 0 < L
          · obtain ⟨V, hV0, ⟨w, hw⟩, hVx, hVn⟩ :=
              row_end hGn apartFrom_normal hne hL hcf hd hrow'
            have hw' : V - 1 = L * (F.const + W + w) := by
              rw [Int.mul_add]
              omega
            generalize F.const + W + w = n at hw'
            have hn : n < 0 := by
              apply Classical.byContradiction
              intro h1
              have h2 := Int.mul_nonneg (Int.le_of_lt hL) (show 0 ≤ n by omega)
              omega
            refine ⟨W - n, by omega, ?_, fun p hp m' hm' hpe => ?_⟩
            · have h1 : L * (F.evalScaled x d + (W - n) * d) ≤ 0 := by
                have h2 : V * d = L * n * d + d := by
                  have h3 : V = L * n + 1 := by omega
                  rw [h3, Int.add_mul, Int.one_mul]
                rw [hGx, h2] at hVx
                rw [Int.mul_add] at hVx ⊢
                rw [Int.sub_mul, Int.mul_sub, ← Int.mul_assoc L n d]
                omega
              apply Classical.byContradiction
              intro h2
              have h3 := Int.mul_pos hL
                (show 0 < F.evalScaled x d + (W - n) * d by omega)
              omega
            · apply hVn p hp m' hm'
              intro t
              rw [hpe t, hv' t, Int.mul_left_comm]
              congr 1
              rw [Int.mul_add, Int.mul_sub, Int.mul_add]
              omega
          · exfalso
            have hcf' : ∀ u ∈ G.coeffs, -L ∣ u.2 := fun u hu => Int.neg_dvd.mpr (hcf u hu)
            obtain ⟨V, hV0, _, hVx, _⟩ :=
              row_end hGn apartFrom_normal hne (show 0 < -L by omega) hcf' hd hrow'
            have h1 := Int.mul_le_mul_of_nonneg_right hV0 (Int.le_of_lt hd)
            rw [Int.zero_mul] at h1
            have h2 := Int.mul_nonneg (show 0 ≤ -L by omega)
              (show 0 ≤ -(F.evalScaled x d + W * d) by omega)
            rw [Int.neg_mul_neg] at h2
            omega
  obtain ⟨W, hkW, hW, _⟩ := hinv k2 (Nat.le_refl k2)
  have h1 := Int.mul_le_mul_of_nonneg_right hkW (Int.le_of_lt hd)
  omega

/-- A test that holds of the solutions of `ls` over `ls` with literals they
already decide holds over `ls` alone. -/
theorem inert_tests {sol : Sol} {ls ms : List Lit} (hin : ∀ m ∈ ms, Der.Inert sol ls m)
    (h : Tests sol (ls ++ ms)) : Tests sol ls := by
  unfold Tests at h ⊢
  rcases h with hd | hc | ⟨e, he, h0⟩ | ⟨e, s, he, hk, hm⟩ | hf
  · left
    obtain ⟨p, c, c', h1, h2, hlen, hz⟩ := domClash_iff.mp hd
    exact domClash_iff.mpr ⟨p, c, c', mem_of_not_inert hin h1 (fun h => h),
      mem_of_not_inert hin h2 (fun h => h), hlen, hz⟩
  · right; left
    obtain ⟨v, p, v', p', h1, hr⟩ := sameClash_iff.mp hc
    refine sameClash_iff.mpr ⟨v, p, v', p', mem_of_not_inert hin h1 (fun h => h), ?_⟩
    rcases hr with hr | ⟨w, q, w', q', h2, hr⟩
    · exact Or.inl hr
    · exact Or.inr ⟨w, q, w', q', mem_of_not_inert hin h2 (fun h => h), hr⟩
  · right; right; left
    refine ⟨e, ?_, h0⟩
    rcases List.mem_append.mp he with h | h
    · exact h
    · exact absurd (beq_iff_eq.mp h0) (hin _ h).1
  · right; right; right; left
    exact ⟨e, s, mem_of_not_inert hin he (fun h => h), hk, hm⟩
  · by_cases hz : ∃ q ∈ apartFrom sol ls, ∀ t, q.eval t = 0
    · obtain ⟨q, hq, h0⟩ := hz
      rcases apartFrom_zero hq h0 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · right; right; right; right
      rintro ⟨x, d, hd, hall⟩
      apply hf
      refine ⟨x, d, hd, fun f hf' => ?_⟩
      have hrow := fun e he => inert_row hin (fun q hq h0 => hz ⟨q, hq, h0⟩) hd hall (e := e) he
      rcases List.mem_append.mp hf' with h | h
      · exact hrow f h
      · have hi : ((sol.apply f).isConst = true ∧ (sol.apply f).const ≤ 0) ∨
            ∃ e, Lit.le e ∈ ls ∧ sol.apply f = sol.apply e := hin _ h
        rcases hi with ⟨hk, hc⟩ | ⟨e, he, heq⟩
        · have hnil : (sol.apply f).coeffs = [] := List.isEmpty_iff.mp hk
          rw [strictRow_nil hnil, Affine.evalScaled_eq, hnil, Affine.terms_nil]
          have hcd := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hd)
          rw [Int.zero_mul] at hcd
          omega
        · have h1 := hrow e he
          unfold strictRow at h1 ⊢
          rw [heq]
          exact h1

end Kernel.Der.SetwiseProof

namespace Kernel

open Der Der.TheoryProof Der.SetwiseProof

/-- DER-1 step 4: a set contradictory under one choice of the theory step
makes any list holding its literals, in any order and with repeats,
contradictory under any other. -/
theorem derTheorySetMonotone : DerTheorySetMonotone := by
  intro ch ch' reads ls ls' hsub h
  cases hs' : solve ch' reads ls' with
  | none => exact theory_none hs'
  | some sol' =>
    obtain ⟨sol, hs, R⟩ := solve_sub (ch := ch) hsub hs'
    exact (theory_eq_true derFMDecidesRational hs').mpr
      (tests_lift R (fun l hl a ha => mem_A_of_lit reads hl ha) hsub
        ((theory_eq_true derFMDecidesRational hs).mp h))

/-- DER-1 step 3's solutions as literals are added: no integer solution stays
none, and what the solutions fix at zero or at a constant stays fixed. -/
theorem derSolvedSetMonotone : DerSolvedSetMonotone := by
  intro ch ch' reads ls ls' hsub
  refine ⟨solve_none_sub hsub, fun sol sol' hs hs' e he => ?_⟩
  obtain ⟨sol0, hs0, R⟩ := solve_sub (ch := ch) hsub hs'
  rw [hs] at hs0
  cases hs0
  exact ⟨fun h0 => beq_iff_eq.mp (zero_lift R he (beq_iff_eq.mpr h0)), const_lift R he⟩

/-- DER-1 step 4: literals the solutions of a set already decide fix nothing
more and make the set contradictory only where it was. -/
theorem derInertLiterals : DerInertLiterals := by
  intro ch ch' reads ls ms sol hs hin hat
  obtain ⟨res, hres, R'⟩ := inert_solve (ch' := ch') hs hin hat
  have hAA' : ∀ a ∈ litAtoms ls ++ readAtoms reads, a ∈ litAtoms (ls ++ ms) ++ readAtoms reads := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨l, hl, hal⟩ := List.mem_flatMap.mp ha
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_append_left _ hl, hal⟩)
    · exact List.mem_append_right _ ha
  refine ⟨⟨res, hres, fun e he => ⟨fun h0 => ?_, fun hk => ?_⟩⟩, fun ht => ?_⟩
  · exact beq_iff_eq.mp (zero_lift R' (fun a ha => hAA' a (he a ha)) (beq_iff_eq.mpr h0))
  · exact (const_lift R' (fun a ha => hAA' a (he a ha)) hk).1
  · exact (theory_eq_true derFMDecidesRational hs).mpr
      (inert_tests hin (tests_lift (ls' := ls ++ ms) R'
        (fun l hl a ha => mem_A_of_lit reads hl ha) (fun _ hl => hl)
        ((theory_eq_true derFMDecidesRational hres).mp ht)))

end Kernel
