import Whitefoot

/-!
# Inputs the statements of part L9 quantify over

Two inputs that the statements of `DerivationStatements.lean` would be false
of without a premise, each with the check that the premise excludes it; a
check that the rows the theory step hands to elimination meet the first
premise; an input that shows why `DerSolveExact` asks a valuation to make the
positive unchanged atoms true; and a problem that steps 1 and 2 complete, with
a valuation that makes the completed problem true (`St.Holds`) and one that
does not.

`fm` reads a row's coefficient of an atom as its first entry for that atom
(`Affine.coeff`), which is the coefficient only when the row is normal
(`Affine.Normal`). The row `1 + x - x <= 0`, written with `x` twice, has no
rational solution, yet `fm` finds no contradiction in it: eliminating `x`
classes the row by its first entry as an upper bound with no lower bound to
pair, and drops it. `DerFMDecidesRational` speaks only of normal rows, and the
theory step hands `fm` only such rows: it writes each over the parameters,
which sorts and merges it, and tightens it.
-/

namespace DerStatementCheck

open Kernel.Der

/-- `1 + x - x`, with the atom `x = 0` written twice. -/
def repeatedAtomRow : Affine := ⟨1, [(0, 1), (0, -1)]⟩

-- `fm` finds the row satisfiable.
#guard fm TheoryChoice.first [repeatedAtomRow] == false

/-- At every rational point the scaled row is the denominator, so `<= 0`
holds at none. -/
theorem repeatedAtomRow_scaled (x : Atom → Int) (d : Int) :
    repeatedAtomRow.evalScaled x d = d := by
  simp [repeatedAtomRow, Affine.evalScaled] <;> omega

/-- The row has no rational solution. -/
theorem repeatedAtomRow_infeasible :
    ¬ ∃ (x : Atom → Int) (d : Int), 0 < d ∧ ∀ r ∈ [repeatedAtomRow], r.evalScaled x d ≤ 0 := by
  intro ⟨x, d, hd, h⟩
  have := h repeatedAtomRow (by simp)
  rw [repeatedAtomRow_scaled] at this
  omega

-- The row is not normal, so `DerFMDecidesRational` does not speak of it.
#guard !decide repeatedAtomRow.Normal

/-! ## The rows the theory step hands to elimination

`3 + 4·x2 + 2·x0 - 4·x2 + 6·x1 <= 0`, written with `x2` twice and out of
order, as no operation writes a row, beside `x0 == 2·x1 + 1`. Written over the
parameters and tightened, as `theory` hands it to `fm`, it is `1 + x1 <= 0`,
which is normal. -/

def rawRow : Affine := ⟨3, [(2, 4), (0, 2), (2, -4), (1, 6)]⟩

def rowLits : List Lit := [.eq ⟨-1, [(0, 1), (1, -2)]⟩, .le rawRow]

#guard !decide rawRow.Normal
#guard match solve TheoryChoice.first [] rowLits with
  | some sol =>
    decide (tighten (sol.apply rawRow)).Normal && tighten (sol.apply rawRow) == Affine.mk 1 [(1, 1)]
  | none => false

/-! ## A range fact with two reads at one placeholder atom

The fact's meaning (`Schema.readVals`, `Schema.atTuple`) gives the atom the
first read's value, while its instance (`bindSchema`, `substGet`) puts the
last read in its place. Here the fact says the read of version 1 at `x` is
zero for `x` in `0..1`, and the instance says the read of version 2 at `0`,
the problem's read `0`, is zero, which proves the obligation `r0 == 0`, false
at a valuation that makes the problem true. `Problem.WellFormed` requires a
range fact's placeholders to be distinct, so no statement speaks of this
problem. -/

def dupSchema : Schema :=
  { vars := [⟨5, Affine.ofConst 0, some (Affine.ofConst 1)⟩],
    concls := [(Lit.eq (Affine.var 10), [])],
    reads := [⟨10, 1, [.sub (Affine.var 5)]⟩, ⟨10, 2, [.sub (Affine.var 5)]⟩] }

def dupProblem : Problem :=
  { facts := [], schemas := [dupSchema], reads := [⟨0, 2, [.sub (Affine.ofConst 0)]⟩],
    goal := .rel (.eq (Affine.var 0)), next := 11 }

#guard !decide dupProblem.WellFormed
#guard deriveCanon dupProblem == .proved

/-- Version 1 holds zero everywhere, version 2 seven; the read `0` is seven. -/
def dupI : Interp :=
  { val := fun a => if a = 0 then 7 else 0, dom := fun _ _ => false,
    mem := fun v _ => if v = 2 then 7 else 0 }

theorem dupI_model : Model dupProblem dupI where
  facts := by simp [dupProblem]
  bounds := by simp [dupProblem]
  ranges := by simp [dupProblem]
  schemas := by
    intro s hs xs _ _ _ c hc _
    simp [dupProblem] at hs
    subst hs
    simp [dupSchema] at hc
    subst hc
    simp [Lit.holds, Affine.eval, Affine.var, Schema.atTuple, Schema.readVals, dupSchema, dupI]
  reads := by
    intro r hr
    simp [dupProblem] at hr
    subst hr
    simp [dupI]
  vers := by simp [dupProblem]
  joins := by simp [dupProblem]

theorem dup_goal_fails : ¬ dupProblem.goal.holds dupI := by
  simp [dupProblem, Goal.holds, Lit.holds, Affine.eval, Affine.var, dupI]

/-! ## A positive unchanged atom that an equality contradicts

The unchanged atom says version 1 and version 2 are equal as whole values, so
their reads `r10` and `r11` along `.sel 0` are one value, while the equality
says `r10 - r11 == 1`. Solving finds no solution in either order. A valuation
whose reads are the contents of their versions makes the equality true, the
unchanged atom being false at it: `DerSolveExact`'s first part asks a
valuation to make the positive unchanged atoms true. -/

def sameReads : List Read := [⟨10, 1, [.sel 0]⟩, ⟨11, 2, [.sel 0]⟩]

def sameLits : List Lit := [.same 1 [] 2 [] true, .eq ⟨-1, [(10, 1), (11, -1)]⟩]

#guard (solve TheoryChoice.first sameReads sameLits).isNone
#guard (solve TheoryChoice.last sameReads sameLits).isNone

/-- Version 1 holds one everywhere and version 2 zero; `r10` is one and `r11`
zero. -/
def sameI : Interp :=
  { val := fun a => if a = 10 then 1 else 0, dom := fun _ _ => false,
    mem := fun v _ => if v = 1 then 1 else 0 }

theorem sameI_reads : ReadsCoherent sameI sameReads := by
  intro r hr
  simp only [sameReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem sameI_eqs : ∀ e, Lit.eq e ∈ sameLits → e.eval sameI.val = 0 := by
  intro e he
  simp [sameLits] at he
  subst he
  decide

theorem sameI_not_same : ¬ (Lit.same 1 [] 2 [] true).holds sameI := by
  intro h
  have h' : (∀ q, sameI.mem 1 (([] : List Step).map (Step.val sameI.val) ++ q) =
      sameI.mem 2 (([] : List Step).map (Step.val sameI.val) ++ q)) ↔ true = true := h
  have := h'.mpr rfl [.sel 0]
  revert this
  decide

/-! ## A problem steps 1 and 2 complete

The read `r0` (atom 0) of version 1 at `i` (atom 1), version 1 being version
0 with the value atom 3, which a fact makes 5, written at `j` (atom 2); the
range fact `forall k in 0..10: r(0, k) >= 0` over version 0, its bound
variable atom 10 and its read atom 11; and the obligation `r0 >= 1`. Its
negation, `r0 <= 0`, completed: step 2 opens `r0` by the write into one
definition, the value 5 where `i == j` and the read `r12` of version 0 at `i`
where `i != j`, and step 1 forms one instance of the range fact, at `i`,
which `r12` selects. -/

def oneEach : Problem :=
  { facts := [([], .eq (Affine.var 3 - 5))],
    schemas := [{ vars := [⟨10, 0, some (Affine.ofConst 10)⟩],
                  concls := [(ofCmp .ge (Affine.var 11) 0, [])],
                  reads := [⟨11, 0, [.sub (Affine.var 10)]⟩] }],
    reads := [⟨0, 1, [.sub (Affine.var 1)]⟩],
    vers := [(1, .write 0 [.sub (Affine.var 2)] (.atom 3))],
    goal := .rel (ofCmp .ge (Affine.var 0) 1),
    next := 12 }

#guard decide oneEach.WellFormed

/-- The completed problem, its expressions written in their normal form. -/
def oneEachSt : St :=
  { reads := [⟨0, 1, [.sub ⟨0, [(1, 1)]⟩]⟩, ⟨12, 0, [.sub ⟨0, [(1, 1)]⟩]⟩], next := 13,
    lits := [.eq ⟨-5, [(3, 1)]⟩, .le ⟨0, [(0, 1)]⟩], bounds := [], facts := [],
    insts := [⟨[.le ⟨0, [(1, -1)]⟩, .le ⟨-9, [(1, 1)]⟩], .le ⟨0, [(12, -1)]⟩⟩],
    defs := [⟨0, [[.eq ⟨0, [(1, 1), (2, -1)]⟩, .eq ⟨0, [(0, 1), (3, -1)]⟩],
                  [.ne ⟨0, [(1, 1), (2, -1)]⟩, .eq ⟨0, [(0, 1), (12, -1)]⟩]]⟩],
    choices := [], seen := [12, 0], formed := [(0, [⟨0, [(1, 1)]⟩])] }

-- `elaborate` is defined by well-founded recursion, which a proof does not
-- evaluate, so the elaboration is compared with `oneEachSt` field by field.
#guard (elaborate oneEach .negated).st.reads == oneEachSt.reads
#guard (elaborate oneEach .negated).st.next == oneEachSt.next
#guard (elaborate oneEach .negated).st.lits == oneEachSt.lits
#guard (elaborate oneEach .negated).st.bounds == oneEachSt.bounds
#guard (elaborate oneEach .negated).st.facts == oneEachSt.facts
#guard (elaborate oneEach .negated).st.insts == oneEachSt.insts
#guard ((elaborate oneEach .negated).st.defs.map (fun d => (d.atom, d.cases))) ==
  oneEachSt.defs.map (fun d => (d.atom, d.cases))
#guard (elaborate oneEach .negated).st.choices.isEmpty
#guard (elaborate oneEach .negated).st.seen == oneEachSt.seen
#guard (elaborate oneEach .negated).st.formed == oneEachSt.formed

/-- `i` is 1 and `j` 0, so `r0` is the old version's content at 1, as `r12`
is, zero; the written value, atom 3, is `x3`. -/
def oneEachI (x3 : Int) : Interp :=
  { val := fun a => if a = 1 then 1 else if a = 3 then x3 else 0,
    dom := fun _ _ => false, mem := fun _ _ => 0 }

/-- With the written value 5 the valuation makes the completed problem true,
through the definition's second case. -/
theorem oneEach_holds : oneEachSt.Holds (oneEachI 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [oneEachSt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro l hl
    simp only [oneEachSt, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [Lit.holds] <;> decide
  · intro i hi _
    simp only [oneEachSt, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simp only [Lit.holds]
    decide
  · intro d hd
    simp only [oneEachSt, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp only [Lit.holds] <;> decide
  · intro c hc
    simp [oneEachSt] at hc

/-- With the written value 4 the fact `x3 == 5` fails, and so does the
completed problem. -/
theorem oneEach_fails : ¬ oneEachSt.Holds (oneEachI 4) := by
  intro h
  have hl := h.2.1 (.eq ⟨-5, [(3, 1)]⟩) (by simp [oneEachSt])
  simp only [Lit.holds] at hl
  revert hl
  decide

end DerStatementCheck
