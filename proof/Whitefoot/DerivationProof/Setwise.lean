module

public import Whitefoot.DerivationProof.Solve
public import Whitefoot.DerivationProof.FM
public import Whitefoot.DerivationProof.Theory

/-!
# The proofs of the theory step over sets of literals

The proofs of `DerTheorySetMonotone` and `DerSolvedSetMonotone` (#841): the
theory step's verdict depends on the set of literals and grows with it, and
what its solutions fix is kept as literals are added.
`research/investigations/spec-redesign/LEAN-L9.md`, "The pieces of the
proofs", names what this file reads: it reads the lemmas of the other proofs
of the theory step directly and takes no premise.

The route: solving a list that holds every literal of another, in any order,
gives only valuations solving the other gives (`solve_sub`), and each test of
the theory step then lifts from the one to the other (`tests_lift`).
-/

@[expose] public section


namespace Kernel.Der.SetwiseProof

open TheoryProof

/-- Where the equalities of `ls` have no integer solution, those of a list
that holds every literal of `ls` have none either. -/
theorem solve_none_sub {ch ch' : TheoryChoice} {reads : List Read} {ls ls' : List Lit}
    (hsub : ∀ l ∈ ls, l ∈ ls') (h : solve ch reads ls = none) : solve ch' reads ls' = none := by
  cases h' : solve ch' reads ls' with
  | none => rfl
  | some sol' =>
    obtain ⟨sol, hs, _⟩ := SolveProof.solve_mono_sub ch ch' (List.Sublist.refl reads) ls ls' hsub sol' h'
    rw [h] at hs
    cases hs

/-- A list that holds every literal of another has solutions that give only
valuations the other's give. -/
theorem solve_sub {ch ch' : TheoryChoice} {reads : List Read} {ls ls' : List Lit}
    (hsub : ∀ l ∈ ls, l ∈ ls') {sol' : Sol} (h' : solve ch' reads ls' = some sol') :
    ∃ sol, solve ch reads ls = some sol ∧
      ∀ v, sol'.gives (litAtoms ls' ++ readAtoms reads) v →
        sol.gives (litAtoms ls ++ readAtoms reads) v := by
  exact SolveProof.solve_mono_sub ch ch' (List.Sublist.refl reads) ls ls' hsub sol' h'

/-- Adding reads in their original order also preserves a theory clash. -/
theorem theory_sublist {ch ch' : TheoryChoice} {reads rs : List Read} {ls ls' : List Lit}
    (hr : reads.Sublist rs) (hsub : ∀ l ∈ ls, l ∈ ls') (h : theory ch reads ls = true) :
    theory ch' rs ls' = true := by
  cases hs' : solve ch' rs ls' with
  | none => exact theory_none hs'
  | some sol' =>
    obtain ⟨sol, hs, R⟩ := SolveProof.solve_mono_sub ch ch' hr ls ls' hsub sol' hs'
    exact (theory_eq_true derFMDecidesRational hs').mpr
      (tests_lift R (fun _ hl _ ha => mem_A_of_lit reads hl ha) hsub
        ((theory_eq_true derFMDecidesRational hs).mp h))

end Kernel.Der.SetwiseProof

namespace Kernel

open Der Der.TheoryProof Der.SetwiseProof

/-- DER-1 step 4: a set contradictory under one choice of the theory step
makes any list holding its literals, in any order and with repeats,
contradictory under any other. -/
theorem derTheorySetMonotone : DerTheorySetMonotone := by
  intro ch ch' reads ls ls' hsub h
  exact theory_sublist (List.Sublist.refl reads) hsub h

/-- DER-1 step 3's solutions as literals are added: no integer solution stays
none, and what the solutions fix at zero or at a constant stays fixed. -/
theorem derSolvedSetMonotone : DerSolvedSetMonotone := by
  intro ch ch' reads ls ls' hsub
  refine ⟨solve_none_sub hsub, fun sol sol' hs hs' e he => ?_⟩
  obtain ⟨sol0, hs0, R⟩ := solve_sub (ch := ch) hsub hs'
  rw [hs] at hs0
  cases hs0
  exact ⟨fun h0 => beq_iff_eq.mp (zero_lift R he (beq_iff_eq.mpr h0)), const_lift R he⟩

end Kernel
