import Whitefoot.Derivation

/-!
# The statements of part L9

What the one derivation owes, each a closed `Prop`: the theory step is sound
and decides what DER-1 step 3 says it decides whatever order it takes; a set
stays contradictory as literals are added; the derivation's outcome is the
same under every strategy, and proved and refuted hold in every model of the
problem; a state contradictory to the derivation has no model; only the
problem's size puts it over a ceiling; and the basis decides only what the
derivation proves. `theorems.txt` lists each with whether it is proved.
-/

namespace Kernel

open Der

/-- DER-1 step 3: a set the theory step finds contradictory has no values
that make it true, its reads being the contents of their versions. -/
def DerTheorySound : Prop :=
  ∀ (ch : TheoryChoice) (reads : List Read) (ls : List Lit) (I : Interp),
    theory ch reads ls = true → ReadsCoherent I reads → ¬ ∀ l ∈ ls, Lit.holds I l

/-- DER-1 step 3: no choice of parameters or order of solving or of
elimination changes the theory step's verdict. -/
def DerTheoryChoiceFree : Prop :=
  ∀ (ch ch' : TheoryChoice) (reads : List Read) (ls : List Lit),
    theory ch reads ls = theory ch' reads ls

/-- DER-1 step 3: the equalities are solved over the integers, their integer
solutions written one to one over free integer parameters: there is no
solution exactly when solving gives none, every parameter vector gives a
solution, every solution comes from one, and two vectors that give one
solution agree on every parameter. -/
def DerSolveEqsExact : Prop :=
  ∀ (ch : TheoryChoice) (eqs : List Affine),
    (solveEqs ch eqs = none ↔ ¬ ∃ v : Atom → Int, ∀ e ∈ eqs, e.eval v = 0) ∧
    ∀ sol, solveEqs ch eqs = some sol →
      (∀ t : Atom → Int, ∀ e ∈ eqs, e.eval (fun a => (sol.apply (Affine.var a)).eval t) = 0) ∧
      (∀ v : Atom → Int, (∀ e ∈ eqs, e.eval v = 0) →
        ∃ t : Atom → Int, ∀ a ∈ atomsOfAll eqs, v a = (sol.apply (Affine.var a)).eval t) ∧
      (∀ t t' : Atom → Int,
        (∀ a ∈ atomsOfAll eqs, (sol.apply (Affine.var a)).eval t = (sol.apply (Affine.var a)).eval t') →
        ∀ q ∈ sol.params (atomsOfAll eqs), t q = t' q)

/-- DER-1 step 3: Fourier-Motzkin elimination, in any order, finds rows
`e <= 0` contradictory exactly when they have no rational solution, a
rational point being integers over a positive common denominator. -/
def DerFMDecidesRational : Prop :=
  ∀ (ch : TheoryChoice) (rows : List Affine),
    fm ch rows = true ↔ ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧ ∀ r ∈ rows, r.evalScaled x d ≤ 0

/-- DER-1 step 4: a set stays contradictory when literals, or reads, are
added to it. -/
def DerContradictionMonotone : Prop :=
  ∀ (ch : TheoryChoice) (reads rs : List Read) (ls ms : List Lit),
    theory ch reads ls = true → theory ch (reads ++ rs) (ls ++ ms) = true

/-- DER-1 step 4: the order of splits and probes, and the theory step's
choices, do not change the outcome of a well-formed problem. -/
def DerChoiceFree : Prop :=
  ∀ (s s' : Strategy) (p : Problem), p.WellFormed → derive s p = derive s' p

/-- DER-1, the outcome: an obligation proved holds, and one refuted fails,
for every valuation that makes the state true. -/
def DerOutcomesHold : Prop :=
  ∀ (s : Strategy) (p : Problem), p.WellFormed →
    (derive s p = .proved → ∀ I, Model p I → p.goal.holds I) ∧
    (derive s p = .refuted → ∀ I, Model p I → ¬ p.goal.holds I)

/-- DER-1, the outcome: a state contradictory to the derivation has no
valuation that makes it true, so it has no arrival [STATE-1]. -/
def DerContradictoryStateSound : Prop :=
  ∀ (s : Strategy) (p : Problem), p.WellFormed →
    contradictoryState s p = true → ¬ ∃ I, Model p I

/-- DER-2: the outcome is over a ceiling exactly when the problem, counted
after steps 1 and 2, exceeds one, whatever the strategy, the atoms' ceiling
named where both are exceeded. -/
def DerCeilingIsProblemSize : Prop :=
  ∀ (s : Strategy) (p : Problem) (c : Ceiling),
    derive s p = .over c ↔
      ceilingOf (elaborate p .negated).atomCount (elaborate p .negated).mostInstances = some c

/-- The outcomes `derive` gives where no ceiling is exceeded are no
ceiling. -/
theorem decidedNotOver (b1 b2 : Bool) (js : List Nat) (c : Ceiling) :
    (if b1 = true then Outcome.proved else if b2 = true then Outcome.refuted else Outcome.undecided js) ≠
      Outcome.over c := by
  cases b1 <;> cases b2 <;> simp

/-- The derivation is over a ceiling only in its first case, where the
completed problem's count names one; its other outcomes are no ceiling. -/
theorem derCeilingIsProblemSize : DerCeilingIsProblemSize := by
  intro s p c
  simp only [derive, Elab.ceiling]
  split
  · simp_all
  · constructor
    · intro h
      exact absurd h (decidedNotOver _ _ _ c)
    · intro h
      simp_all

/-- DER-3: an obligation the basis decides holds in every valuation that
makes the state true. -/
def DerBasisSound : Prop :=
  ∀ (ch : TheoryChoice) (p : Problem), p.WellFormed →
    basis ch p = true → ∀ I, Model p I → p.goal.holds I

/-- DER-3: what the basis decides, the derivation proves, unless the problem
is over a ceiling; so a stronger derivation decides no further redundancy. -/
def DerBasisWithinDerivation : Prop :=
  ∀ (s : Strategy) (p : Problem), p.WellFormed →
    basis s.theory p = true → (elaborate p .negated).ceiling = none → derive s p = .proved

end Kernel
