import Fixtures.Derivation

/-!
# Inputs the statements of part L9 quantify over

Two inputs that the statements of `DerivationStatements.lean` would be false
of without a premise, each with the check that the premise excludes it; a
check that the rows the theory step hands to elimination meet the first
premise; an input that shows why `DerSolveExact` asks a valuation to make the
positive unchanged atoms true; a problem that steps 1 and 2 complete, with
a valuation that makes the completed problem true (`St.Holds`) and one that
does not; and six well-formed problems whose outcome the order of splits and
probes changed under an earlier reading of DER-1 or an earlier model, each
with its one outcome now.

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
  domains := by intro _ _ _ h; cases h
  facts := by simp [dupProblem]
  bounds := by simp [dupProblem]
  ranges := by simp [dupProblem]
  schemas := by
    intro s hs _ xs _ _ _ c hc _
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
  truths := by simp [dupProblem]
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
    insts := [⟨[.le ⟨0, [(1, -1)]⟩, .le ⟨-9, [(1, 1)]⟩], .le ⟨0, [(12, -1)]⟩, []⟩],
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

/-! ## Six problems whose outcome the order changed

DER-1 step 4 says that the order of splits and probes does not change the
outcome (`DerChoiceFree`). Each problem below is well formed, and each had two
strategies with different outcomes under a reading of near that an earlier
model, which split the open items one after another, took (`research/investigations/spec-redesign/DER-1-ORDER.md` works each
through by hand). In the first three a value that made a join's choice near
was named only by an open item, and stopped being near once a split or a
probe closed that item. In `paramNear` a parameter of the solving took the
number of a value no literal names, so comparing values by the solutions made
the choice near in one order of the theory step and not in the other. In
`nearDropped` a join of three cases loses a case to probing, and a choice
whose names came from the cases it had left stopped being near. In `dupRead`
a pair of reads was an item by its two atoms and took its cases from another
read of one of them, naming a value no pair open at the root names. With near
atoms that only grow along a branch, compared as atoms, a choice's names
fixed when it is opened, and a pair an item by its two reads, each has one
outcome under the seven strategies below, and the first five one verdict on
their state. -/

def v (a : Atom) : Affine := Affine.var a

def sc (c : Int) (e : Affine) : Affine := Affine.scale c e

def sFifth : Strategy := ⟨TheoryChoice.first, fun _ => 4⟩

def sSettleLast : Strategy := ⟨TheoryChoice.first, fun _ => DerProbe.lastOf30⟩

def sSolveLast : Strategy := ⟨⟨fun l => l.length - 1, fun _ => 0, fun _ => 0⟩, fun _ => 0⟩

def sTheoryLast : Strategy := ⟨TheoryChoice.last, fun _ => 0⟩

/-- Seven strategies: the first of every choice, the last, a mix, the first
of the theory step's with the fifth or the last of what may settle a set
looked at first, the theory step's last equality solved first, and the last
of each of the theory step's own orders. -/
def orders : List Strategy :=
  [DerProbe.sFirst, DerProbe.sLast, DerProbe.sMid, sFifth, sSettleLast, sSolveLast, sTheoryLast]

-- Atoms: 0 join 7's selector, 1 its value x, 2 w, 3 r, 4 i, 5 p, 6 g,
-- 7 and 8 the values the join's inputs pass. The join's bounds say
-- `x <= -|w|` and both inputs pass a value in `0..=10`, while `w != 0`, so
-- the state has no valuation. `x` is named only by the case `i == p, r == x`
-- of the definition of the read `r`.
def nearBounds : Problem :=
  { facts := [([], .ne (v 2)), ([], ofCmp .le (v 3) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 9 }

#guard decide nearBounds.WellFormed
#guard orders.all (fun s => derive s nearBounds == .proved)
#guard orders.all (fun s => contradictoryState s nearBounds)

-- And 9 join 8's selector, 10 its value y, 11 o, 12 the value its inputs
-- pass. Join 8's one consistent case holds the literals `i != p, r == o` of
-- the definition's other case, and `w <= -1`: the order of probes alone
-- decides whether join 7 is tried against `w <= -1`.
def nearProbe : Problem :=
  { facts := [([], ofCmp .le (v 3) 1000), ([], ofCmp .le (v 10) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩, ⟨11, 0, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] },
              { id := 8, sel := 9, cases := [[.ne (v 4 - v 5), .eq (v 3 - v 11), .le (v 2 + 1)], [Lit.bot]],
                values := [(10, [some (v 12), some (v 12)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 13 }

#guard decide nearProbe.WellFormed
#guard orders.all (fun s => derive s nearProbe == .proved)
#guard orders.all (fun s => contradictoryState s nearProbe)

-- Atoms: 0 the selector, 1 x, 4 i, 5 j, 6 g, 7 and 8 the inputs' values,
-- 10 a[i], 11 a[j], 12 m, 13 q. Join 7's inputs' facts name `i`, the
-- subscript of `a[i]`, whose pair with `a[j]` is open at the root; the
-- unchanged atom, once taken, makes `i` and `j` one value and closes the
-- pair.
def nearSubscript : Problem :=
  { facts := [([], .bor (.same 30 [] 31 [] true) Lit.bot), ([], .le (v 10 - v 11)),
              ([.le (v 13)], ofCmp .le (v 1) 1000)],
    bounds := [.le (v 1 + 1)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨10, 20, [.sub (v 4)]⟩, ⟨11, 20, [.sub (v 5)]⟩, ⟨4, 30, [.sub (v 12)]⟩, ⟨5, 31, [.sub (v 12)]⟩],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])], names := [4] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 14 }

#guard decide nearSubscript.WellFormed
#guard orders.all (fun s => derive s nearSubscript == .proved)
#guard orders.all (fun s => contradictoryState s nearSubscript)

-- Atoms: 0 n, 1 m, 2 g, 3 and 4 the inputs' values, 5 x, 6 the selector.
-- `2n == 3m` and `m == 0`; solved first, `2n == 3m` needs a parameter,
-- numbered 5 above the atoms of the literals and the ranges, which is also
-- the number of `x`, named only by a fact under a condition. Both cases of
-- join 7 ask an input's value, in `0..=10`, to be at least 20.
def paramNear : Problem :=
  { facts := [([], .eq (sc 2 (v 0) - sc 3 (v 1))), ([], .eq (v 1)), ([.eq (v 6)], .le (v 5 - 100))],
    ranges := [(3, 0, 10), (4, 0, 10)],
    joins := [{ id := 7, sel := 6, cases := [[.le (20 - v 3)], [.le (20 - v 4)]],
                values := [(5, [some (v 3), some (v 4)])] }],
    goal := .rel (ofCmp .le (v 2) 0), next := 7 }

#guard decide paramNear.WellFormed
#guard orders.all (fun s => derive s paramNear == .undecided [7])
#guard orders.all (fun s => !contradictoryState s paramNear)

-- Atoms: 0 z, 1 w, 2 u, 3 g, 4 to 6 the values join 7's inputs pass, 7 its
-- value x, 8 its selector, 9 join 8's selector, 10 its value y, 11 the value
-- its inputs pass. Join 7's choice is near only through `z`, which its first
-- input's condition `z <= 0` and the fact `z >= 1` name; its other two
-- inputs hold `u <= 0`, the join's bound says `w <= u`, and join 8's one
-- consistent case holds `w >= 1`, so the state has no valuation.
def nearDropped : Problem :=
  { facts := [([], .le (1 - v 0)), ([], ofCmp .le (v 10) 1000), ([.eq (v 8)], .le (v 7 - 100))],
    bounds := [.le (v 1 - v 2)],
    joins := [{ id := 7, sel := 8, cases := [[.le (v 0)], [.le (v 2)], [.le (v 2)]],
                values := [(7, [some (v 4), some (v 5), some (v 6)])] },
              { id := 8, sel := 9, cases := [[.le (1 - v 1)], [Lit.bot]],
                values := [(10, [some (v 11), some (v 11)])] }],
    goal := .rel (ofCmp .le (v 3) 0), next := 12 }

#guard decide nearDropped.WellFormed
#guard orders.all (fun s => derive s nearDropped == .proved)
#guard orders.all (fun s => contradictoryState s nearDropped)

-- Atoms: 0 join 7's selector, 1 its value x, 4 i, 5 j, 6 g, 7 and 8 the
-- inputs' values, 9 y, 10 a[i] and also the read of version 40 at `t`,
-- 11 a[j], 12 m, 14 t. The fact `y <= 0 -> x - y <= 0`, whose condition is
-- never entailed, names `x` without making it near, so step 2 opens join 7's
-- choice. Join 7's bound `x <= -1` and its inputs' ranges exclude both of its
-- cases, and of the values it names only `t` is named elsewhere, by the read
-- of version 40 and the read at `m`. The pair a[i], a[j] is open at the root.
-- When a pair of reads was an item by its two atoms, its cases came from the
-- first read of each atom, here the one of version 40, and named `t`: split
-- first, the pair made join 7 near and the problem was proved, while the
-- combination split first made `t` and `j` one value, the pair stopped being
-- open and the problem stayed open. A pair names its two reads, so its cases
-- name `i` and `j`, join 7 is near in no order, and every order leaves it
-- undecided.
def dupRead : Problem :=
  { facts := [([], .bor (.same 30 [] 31 [] true) Lit.bot), ([.le (v 9)], .le (v 1 - v 9))],
    bounds := [.le (v 1 + 1)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨10, 40, [.sub (v 14)]⟩, ⟨10, 20, [.sub (v 4)]⟩, ⟨11, 20, [.sub (v 5)]⟩,
              ⟨14, 30, [.sub (v 12)]⟩, ⟨5, 31, [.sub (v 12)]⟩],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])], names := [14] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 15 }

#guard decide dupRead.WellFormed
#guard orders.all (fun s => derive s dupRead == .undecided [7])

-- DER-1: a join has one choice, whose cases give all of its joined values.
-- Atoms: 0 the selector, 1 x, 2 y. The join's three inputs pass (0, 3),
-- (3, 0) and (2, 2), so `x + 2y` is at most 6. A choice for each value would
-- leave 3 and 3 and keep the bound 6 open.
def threeArms (most : Int) : Problem :=
  { facts := [],
    bounds := [ofCmp .le (v 1) 3, ofCmp .le (v 2) 3],
    joins := [{ id := 7, sel := 0, cases := [[], [], []],
                values := [(1, [some 0, some 3, some 2]), (2, [some 3, some 0, some 2])] }],
    goal := .rel (ofCmp .le (v 1 + sc 2 (v 2)) (Affine.ofConst most)), next := 3 }

#guard decide (threeArms 6).WellFormed
#guard orders.all (fun s => derive s (threeArms 6) == .proved)
#guard orders.all (fun s => derive s (threeArms 5) != .proved)
#guard (byJoin (elaborate (threeArms 6) .negated).st.choices).map (·.cases.length) == [3]

end DerStatementCheck
