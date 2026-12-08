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
    · exact absurd (beq_iff_eq.mp h0) (hin _ h)
  · right; right; right; left
    exact ⟨e, s, mem_of_not_inert hin he (fun h => h), hk, hm⟩
  · right; right; right; right
    rintro ⟨x, d, hd, hall⟩
    apply hf
    refine ⟨x, d, hd, fun f hf' => ?_⟩
    rcases List.mem_append.mp hf' with h | h
    · exact hall f h
    · have hi : ((sol.apply f).isConst = true ∧ (sol.apply f).const ≤ 0) ∨
          ∃ e, Lit.le e ∈ ls ∧ sol.apply f = sol.apply e := hin _ h
      rcases hi with ⟨hk, hc⟩ | ⟨e, he, heq⟩
      · have hnil : (sol.apply f).coeffs = [] := List.isEmpty_iff.mp hk
        rw [tighten_nil hnil, Affine.evalScaled_eq, hnil, Affine.terms_nil]
        have hcd := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hd)
        rw [Int.zero_mul] at hcd
        omega
      · rw [heq]
        exact hall e he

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
