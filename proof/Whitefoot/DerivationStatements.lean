import Whitefoot.Derivation

/-!
# The statements of part L9

What the one derivation owes, each a closed `Prop`: the theory step is sound
and decides what DER-1 step 3 says it decides whatever order it takes; a set
stays contradictory as literals are added; the derivation's outcome is the
same under every strategy, and proved and refuted hold in every model of the
problem; a state contradictory to the derivation has no model; only the
problem's size puts it over a ceiling; and the basis decides only what the
derivation proves. Six more statements are the joints between the pieces
the proofs are split into: the solving with reads made one value is exact
(`DerSolveExact`), steps 1 and 2 lose no model (`DerElaborationSound`),
step 4 closes no branch a model makes true (`DerDecisionSound`), and the
theory step over sets of literals: its verdict depends on the set and grows
with it (`DerTheorySetMonotone`), what its solutions fix is kept as literals
are added (`DerSolvedSetMonotone`), and a literal its solutions already decide
changes nothing (`DerInertLiterals`).
`theorems.txt` lists each with whether it is proved, and
`research/investigations/spec-redesign/LEAN-L9.md` which item proves it.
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
rational point being integers over a positive common denominator. The rows
are normal (`Affine.Normal`), as every row the theory step hands it is,
written over the parameters, tightened and made strict: elimination reads a row's
coefficient of an atom as its one term for that atom. -/
def DerFMDecidesRational : Prop :=
  ∀ (ch : TheoryChoice) (rows : List Affine), (∀ r ∈ rows, r.Normal) →
    (fm ch rows = true ↔ ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧ ∀ r ∈ rows, r.evalScaled x d ≤ 0)

/-- DER-1 step 3, the solving with reads made one value, as the theory step
does it: a valuation whose reads are the contents of their versions and that
makes the equalities and the positive unchanged atoms true is one the
solution gives; every parameter vector makes the equalities true, and makes
each link whose subscripts agree at every solution one value; the parameters
are one to one; and solving more equalities and reads, in any order, finds
no solution where solving fewer found none, and otherwise only valuations
the fewer give. -/
def DerSolveExact : Prop :=
  (∀ (ch : TheoryChoice) (reads : List Read) (ls : List Lit) (I : Interp),
    ReadsCoherent I reads →
    (∀ e, Lit.eq e ∈ ls → e.eval I.val = 0) →
    (∀ v p v' p', Lit.same v p v' p' true ∈ ls → (Lit.same v p v' p' true).holds I) →
    ∃ sol, solve ch reads ls = some sol ∧ sol.gives (litAtoms ls ++ readAtoms reads) I.val) ∧
  (∀ (ch : TheoryChoice) (reads : List Read) (ls : List Lit) (sol : Sol),
    solve ch reads ls = some sol →
      (∀ (t : Atom → Int) (e : Affine), Lit.eq e ∈ ls →
        e.eval (fun a => (sol.apply (Affine.var a)).eval t) = 0) ∧
      (∀ l ∈ links ls reads, (∀ d ∈ l.diffs, sol.apply d = 0) → sol.apply l.eq = 0) ∧
      (∀ t t' : Atom → Int,
        (∀ a ∈ litAtoms ls ++ readAtoms reads,
          (sol.apply (Affine.var a)).eval t = (sol.apply (Affine.var a)).eval t') →
        ∀ q ∈ sol.params (litAtoms ls ++ readAtoms reads), t q = t' q)) ∧
  (∀ (ch ch' : TheoryChoice) (reads rs : List Read) (ls ms : List Lit),
    solve ch reads ls = none → solve ch' (reads ++ rs) (ls ++ ms) = none) ∧
  (∀ (ch ch' : TheoryChoice) (reads rs : List Read) (ls ms : List Lit) (sol sol' : Sol),
    solve ch reads ls = some sol → solve ch' (reads ++ rs) (ls ++ ms) = some sol' →
    ∀ v : Atom → Int, sol'.gives (litAtoms (ls ++ ms) ++ readAtoms (reads ++ rs)) v →
      sol.gives (litAtoms ls ++ readAtoms reads) v)

/-- DER-1 step 4: a set stays contradictory when literals, or reads, are
added to it. -/
def DerContradictionMonotone : Prop :=
  ∀ (ch : TheoryChoice) (reads rs : List Read) (ls ms : List Lit),
    theory ch reads ls = true → theory ch (reads ++ rs) (ls ++ ms) = true

/-- DER-1 step 4, "a set stays contradictory when literals are added to it",
of a set: where every literal of `ls` is one of `ls'`, in any order and
with any repeats, `ls` contradictory under one choice of the theory step
makes `ls'` contradictory under any other. `DerContradictionMonotone` adds
literals only at the end of one list, and `DerTheoryChoiceFree` keeps one
list, while two orders of splits and probes gather one set of literals in two
orders. -/
def DerTheorySetMonotone : Prop :=
  ∀ (ch ch' : TheoryChoice) (reads : List Read) (ls ls' : List Lit),
    (∀ l ∈ ls, l ∈ ls') → theory ch reads ls = true → theory ch' reads ls' = true

/-- DER-1 step 3's solutions, which step 4's open items read ("not fixed by
the solutions", "agree at every solution"), as literals are added: where
every literal of `ls` is one of `ls'`, equalities with no integer solution
keep none, and an expression over the atoms of `ls` and the reads that is
zero, or a constant, at every solution of `ls` is so, with the same
constant, at every solution of `ls'`, under any two choices of the theory
step. -/
def DerSolvedSetMonotone : Prop :=
  ∀ (ch ch' : TheoryChoice) (reads : List Read) (ls ls' : List Lit), (∀ l ∈ ls, l ∈ ls') →
    (solve ch reads ls = none → solve ch' reads ls' = none) ∧
    ∀ (sol sol' : Sol), solve ch reads ls = some sol → solve ch' reads ls' = some sol' →
      ∀ e : Affine, (∀ a ∈ e.atoms, a ∈ litAtoms ls ++ readAtoms reads) →
        (sol.apply e = 0 → sol'.apply e = 0) ∧
        ((sol.apply e).isConst = true →
          (sol'.apply e).isConst = true ∧ (sol'.apply e).const = (sol.apply e).const)

/-- A literal the solutions `sol` of the literals `ls` already decide: an
equality zero at every solution, a disequality not zero at every solution
and held apart (`heldApart`), so that it makes no bound strict that `ls` does
not, or a bound whose expression the solutions fix at or below zero or write as
they write a bound of `ls`. Its type is not `Prop`, so it is no statement. -/
def Der.Inert (sol : Sol) (ls : List Lit) : Lit → Prop
  | .eq e => sol.apply e = 0
  | .ne e => sol.apply e ≠ 0 ∧ heldApart sol ls e = true
  | .le f => ((sol.apply f).isConst = true ∧ (sol.apply f).const ≤ 0) ∨
      ∃ e, Lit.le e ∈ ls ∧ sol.apply f = sol.apply e
  | _ => False

/-- DER-1 step 4, an item a branch decides without a split, whose case is a
literal one order adds and another does not: literals `ms` over the atoms of
`ls` and the reads that the solutions of `ls` already decide (`Der.Inert`)
leave the equalities a solution that fixes nothing more, and make the set
contradictory only where `ls` is, under any two choices of the theory
step. -/
def DerInertLiterals : Prop :=
  ∀ (ch ch' : TheoryChoice) (reads : List Read) (ls ms : List Lit) (sol : Sol),
    solve ch reads ls = some sol → (∀ m ∈ ms, Inert sol ls m) →
    (∀ a ∈ litAtoms ms, a ∈ litAtoms ls ++ readAtoms reads) →
    (∃ sol', solve ch' reads (ls ++ ms) = some sol' ∧
      ∀ e : Affine, (∀ a ∈ e.atoms, a ∈ litAtoms ls ++ readAtoms reads) →
        (sol'.apply e = 0 → sol.apply e = 0) ∧
        ((sol'.apply e).isConst = true → (sol.apply e).isConst = true)) ∧
    (theory ch' reads (ls ++ ms) = true → theory ch reads ls = true)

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

/-- DER-1 steps 1 and 2: a valuation that makes a well-formed problem and its
obligation's use true extends, on the atoms the derivation introduces, to one
that makes the completed problem true. -/
def DerElaborationSound : Prop :=
  ∀ (p : Problem) (u : Use) (I : Interp), p.WellFormed → Model p I → Use.Holds u p.goal I →
    ∃ I' : Interp, (elaborate p u).st.Holds I' ∧ (∀ a, a < p.next → I'.val a = I.val a) ∧
      I'.dom = I.dom ∧ I'.mem = I.mem

/-- DER-1 step 4: where the theory step is sound, a completed problem every
branch of which the decision closes has no valuation that makes it true. -/
def DerDecisionSound : Prop :=
  DerTheorySound → ∀ (s : Strategy) (e : Elab) (I : Interp), e.st.Holds I → e.allClosed s = true → False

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
