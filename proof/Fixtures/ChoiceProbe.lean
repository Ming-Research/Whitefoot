import Whitefoot
import Fixtures.Derivation
import Fixtures.DerivationTesting

/-!
# Item 803's second probe: a value the literals do not name, and near by value

A scratch file of item 803's research, not part of the model's checks and
removed by the next commit. It asks three things of the model of DER-1
step 4:

- whether the outcome of a well-formed problem can differ between two
  strategies that differ only in the theory step's order, through a
  parameter of the solving whose number is the number of a value no literal
  and no read names (`paramNear`);
- whether the outcome is one in every order when the values that make a
  join near only grow and a value is compared by its solutions only with
  values the literals and reads name (mode 4), or only by the atom that
  names it (mode 5);
- whether the theory step's verdict depends on the order or the repeats of
  its literals.

The last command reports counts as an error, which is how a run of the check
`proof` shows them.
-/

namespace ChoiceProbe

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

def k (c : Int) : Affine := Affine.ofConst c

def sc (c : Int) (e : Affine) : Affine := Affine.scale c e

/-! ## The decision with the reading of near as a parameter -/

/-- The values that make a join near where they only grow: the literals of
the branch, the instances, and every definition and every pair of reads of
the completed problem, a pair naming its two reads and their subscripts. -/
def grownAtoms (c : Ctx) (b : Branch) : List Atom :=
  litAtoms b.lits ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
    (readPairs c.reads).flatMap (fun pr => pr.1.atom :: pr.2.atom :: (pathAtoms pr.1.path ++ pathAtoms pr.2.path))

/-- The reads and subscripts of the pairs of reads open at the root. -/
def rootPairAtoms (c : Ctx) (root : Branch) : List Atom :=
  match solve c.strat.theory c.reads (c.bounds ++ root.lits) with
  | none => []
  | some sol =>
    ((readPairs c.reads).filter (fun pr => c.isOpen root sol (.pair pr.1.atom pr.2.atom))).flatMap
      (fun pr => pr.1.atom :: pr.2.atom :: (pathAtoms pr.1.path ++ pathAtoms pr.2.path))

/-- The grown values with the pairs of reads open at the root in place of
every pair: `rp` is their reads and subscripts. -/
def rootAtoms (c : Ctx) (rp : List Atom) (b : Branch) : List Atom :=
  litAtoms b.lits ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++ rp

/-- A value compared by its solutions only where both values are named by
the literals or the reads. -/
def namedValue (c : Ctx) (b : Branch) (atoms : List Atom) (sol? : Option Sol) : Atom → Bool :=
  let known := litAtoms (c.bounds ++ b.lits) ++ readAtoms c.reads
  fun a => atoms.contains a || (known.contains a && (match sol? with
    | none => false
    | some sol => atoms.any (fun n => known.contains n && sol.apply (Affine.var a - Affine.var n) == 0)))

/-- Mode 0 is the model's reading; mode 1 the grown values compared by their
solutions; mode 4 the grown values, compared by their solutions only where
both are named by the literals or the reads; mode 5 the grown values compared
as atoms; modes 6 and 7 are modes 5 and 4 with the pairs of reads open at the
root in place of every pair. -/
def nearV (mode : Nat) (c : Ctx) (rp : List Atom) (b : Branch) (sol? : Option Sol) : Atom → Bool :=
  if mode == 0 then nearValue (c.nearAtoms b sol?) sol?
  else if mode == 1 then nearValue (grownAtoms c b) sol?
  else if mode == 4 then namedValue c b (grownAtoms c b) sol?
  else if mode == 5 then fun a => (grownAtoms c b).contains a
  else if mode == 6 then fun a => (rootAtoms c rp b).contains a
  else namedValue c b (rootAtoms c rp b) sol?

def probePassV (mode : Nat) (c : Ctx) (rp : List Atom) (b : Branch) : Branch :=
  let sol? := solve c.strat.theory c.reads (c.bounds ++ b.lits)
  c.probeEach (nearV mode c rp b sol?) { b with choices := [] } b.choices

def settleV (mode : Nat) (c : Ctx) (rp : List Atom) (b : Branch) : Branch :=
  let b' := c.assertPass (probePassV mode c rp b)
  match below Branch.measure b' b with
  | some ⟨b'', _⟩ => settleV mode c rp b''
  | none => b'
termination_by b.measure

def decideV (mode : Nat) (c : Ctx) (rp : List Atom) (items : List Item) (b0 : Branch) : Bool :=
  let b := settleV mode c rp b0
  if c.closed b then true
  else
    match solve c.strat.theory c.reads (c.bounds ++ b.lits) with
    | none => true
    | some sol =>
      let opens := items.filter (c.isOpen b sol)
      if opens.isEmpty then false
      else
        match takeNthWhere (c.isOpen b sol) (c.strat.split opens % opens.length) items with
        | none => false
        | some (it, ⟨rest, _h⟩) =>
          (c.itemCases sol it).all (fun cs => decideV mode c rp rest { b with lits := b.lits ++ cs })
termination_by items.length

def allClosedV (mode : Nat) (e : Elab) (s : Strategy) : Bool :=
  decideV mode (e.ctx s) (rootPairAtoms (e.ctx s) e.root) (itemUniverse e.st) e.root

def undecidedV (mode : Nat) (e : Elab) (s : Strategy) : List Nat :=
  (settleV mode (e.ctx s) (rootPairAtoms (e.ctx s) e.root) e.root).choices.foldl (fun acc ch =>
    if ch.cases.length ≥ 2 then insertSorted ch.join acc else acc) []

def deriveV (mode : Nat) (s : Strategy) (p : Problem) : Outcome :=
  let e := elaborate p .negated
  match e.ceiling with
  | some w => .over w
  | none =>
    if allClosedV mode e s then .proved
    else
      let e' := elaborate p .asserted
      if e'.ceiling.isNone && allClosedV mode e' s then .refuted
      else .undecided (undecidedV mode e s)

def sSplitLast : Strategy := ⟨TheoryChoice.first, fun l => l.length - 1, fun _ => 0⟩

def sProbeLast : Strategy := ⟨TheoryChoice.first, fun _ => 0, fun l => l.length - 1⟩

/-- The first of each order but the theory step's, which solves the last
equality first. -/
def sSolveLast : Strategy := ⟨⟨fun l => l.length - 1, fun _ => 0, fun _ => 0⟩, fun _ => 0, fun _ => 0⟩

/-- The first of each order but the theory step's, which takes the last of
each of its own. -/
def sTheoryLast : Strategy := ⟨TheoryChoice.last, fun _ => 0, fun _ => 0⟩

def strats : List Strategy :=
  [DerProbe.sFirst, DerProbe.sLast, sSplitLast, sProbeLast, sSolveLast, sTheoryLast, DerProbe.sMid]

/-! ## A parameter numbered as a value no literal names -/

-- `2n == 3m` and `m == 0`, so `n` and `m` are 0. Solved first, `2n == 3m`
-- needs a parameter, numbered above the atoms the literals and reads name:
-- 5, which is also the number of join 7's value `x`, named only by a fact
-- under a condition. `m == 0` then solves the parameter to 0, and `x` reads
-- as one value with `n`, which a literal names. Solved last, no parameter is
-- needed. Both cases of join 7 are contradictory, their conditions asking
-- the inputs' values, in `0..=10`, to be at least 20.
-- Atoms: 0 `n`, 1 `m`, 2 `g`, 3 and 4 the inputs' values, 5 `x`, 6 the
-- selector.
def paramNear : Problem :=
  { facts := [([], .eq (sc 2 (v 0) - sc 3 (v 1))), ([], .eq (v 1)), ([.eq (v 6)], .le (v 5 - 100))],
    ranges := [(3, 0, 10), (4, 0, 10)],
    joins := [{ id := 7, sel := 6, cases := [[.le (20 - v 3)], [.le (20 - v 4)]],
                values := [(5, [some (v 3), some (v 4)])] }],
    goal := .rel (ofCmp .le (v 2) 0), next := 7 }

#guard decide paramNear.WellFormed
#guard derive DerProbe.sFirst paramNear == .proved
#guard derive sSolveLast paramNear == .undecided [7]
#guard contradictoryState DerProbe.sFirst paramNear
#guard !contradictoryState sSolveLast paramNear
#guard deriveV 1 DerProbe.sFirst paramNear == .proved
#guard deriveV 1 sSolveLast paramNear == .undecided [7]
#guard strats.all (fun s => deriveV 4 s paramNear == .undecided [7])
#guard strats.all (fun s => deriveV 5 s paramNear == .undecided [7])
#guard strats.all (fun s => deriveV 6 s paramNear == .undecided [7])
#guard strats.all (fun s => deriveV 7 s paramNear == .undecided [7])

/-! ## The three problems of the first probe -/

def nearBounds : Problem :=
  { facts := [([], .ne (v 2)), ([], ofCmp .le (v 3) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 9 }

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

def nearSubscript : Problem :=
  { facts := [([], .bor (.same 30 [] 31 [] true) Lit.bot), ([], .le (v 10 - v 11)),
              ([.le (v 13)], ofCmp .le (v 1) 1000)],
    bounds := [.le (v 1 + 1)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨10, 20, [.sub (v 4)]⟩, ⟨11, 20, [.sub (v 5)]⟩, ⟨4, 30, [.sub (v 12)]⟩, ⟨5, 31, [.sub (v 12)]⟩],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])], names := [4] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 14 }

#guard [nearBounds, nearProbe, nearSubscript].all (fun p => strats.all (fun s => deriveV 4 s p == .proved))
#guard [nearBounds, nearProbe, nearSubscript].all (fun p => strats.all (fun s => deriveV 5 s p == .proved))
#guard [nearBounds, nearProbe, nearSubscript].all (fun p => strats.all (fun s => deriveV 6 s p == .proved))
#guard [nearBounds, nearProbe, nearSubscript].all (fun p => strats.all (fun s => deriveV 7 s p == .proved))

/-! ## The fixtures and a family under the readings -/

def fixtureProblems : List (String × Problem) :=
  DerProbe.problems.filter (fun np => !(["manyAtoms", "manyInstances", "bothCeilings"].contains np.1)) ++
    (DerTesting.indexed DerTesting.joinProblems).map (fun ip => (s!"join{ip.1}", ip.2))

/-- The fixtures whose outcome under `mode`, in some order, is not the
model's in its first order. -/
def fixturesChanged (mode : Nat) : List String :=
  (fixtureProblems.filter (fun np =>
    strats.any (fun s => deriveV mode s np.2 != derive Strategy.canon np.2))).map (·.1)

def famFacts : List (List Lit × Lit) :=
  [([], .ne (v 2)),
   ([], ofCmp .le (v 3) 1000),
   ([], .bor (.eq (v 2 - 1)) (.eq (v 2 + 1))),
   ([], .ne (v 4 - v 5)),
   ([], .eq (v 4 - v 5)),
   ([], .le (v 11 - v 13 + 1)),
   ([.eq (v 0 - 1)], .le (1 - v 2)),
   ([], .bor (.le (v 4 - v 5 + 1)) (.le (v 5 - v 4 + 1))),
   ([.le (v 14)], ofCmp .le (v 1) 1000)]

def famBounds : List (List Lit) := [[], [.le (v 1 + v 2), .le (v 1 - v 2)], [.le (v 1 + 1)]]

def join7 : Join := { id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] }

def join8 : Join :=
  { id := 8, sel := 9, cases := [[.eq (v 0)], [.eq (v 0 - 1)]], values := [(10, [some (k 1), some (k 2)])] }

def famProblem (n : Nat) (fs : List (List Lit × Lit)) (bs : List Lit) : Problem :=
  { facts := fs ++ (if n % 2 == 1 then [([], Lit.le (v 10 - 1))] else []),
    bounds := bs,
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩, ⟨11, 0, [.sub (v 4)]⟩, ⟨13, 0, [.sub (v 5)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := if n % 2 == 1 then [join7, join8] else [join7],
    goal := .rel (if (n / 2) % 2 == 0 then ofCmp .le (v 6) 0 else ofCmp .ge (v 3) 0),
    next := 15 }

def family : List Problem :=
  let subsets : List (List (List Lit × Lit)) := [[]] ++ famFacts.map (fun f => [f]) ++ DerTesting.pairsOf famFacts
  let combos := subsets.flatMap (fun fs => famBounds.map (fun bs => (fs, bs)))
  (DerTesting.indexed combos).map (fun c => famProblem c.1 c.2.1 c.2.2)

def firstFew (l : List Nat) : String := toString (l.take 8) ++ "/" ++ toString l.length

/-! ## The theory step over the order and the repeats of its literals -/

/-- The sets of the testing whose verdict, under some order of the theory
step, differs when the literals are reversed, written twice, or rotated. -/
def theoryListDependent : List Nat :=
  ((DerTesting.indexed DerTesting.theorySets).filter (fun c =>
    DerTesting.theoryChoices.any (fun ch =>
      let t := theory ch [] c.2
      theory ch [] c.2.reverse != t || theory ch [] (c.2 ++ c.2) != t ||
        theory ch [] (c.2.drop 1 ++ c.2.take 1) != t))).map (·.1)

/-- The expressions the inert additions are drawn from. -/
def inertPool : List Affine :=
  [DerTesting.ax - DerTesting.ay, DerTesting.ax + DerTesting.ay - 2, sc 2 DerTesting.ay - 4, DerTesting.az,
   DerTesting.ax - 1, DerTesting.ay - sc 2 DerTesting.az, DerTesting.ax - DerTesting.ay - 1,
   sc 2 DerTesting.ax - sc 3 DerTesting.ay - 1, DerTesting.az - 1, DerTesting.ax + DerTesting.az]

/-- The sets of the testing, not contradictory, that some order of the
theory step finds contradictory once a literal is added that the set's
solutions already decide: an equality zero at every solution, a bound whose
expression the solutions fix at or below zero, or a disequality whose
expression they fix away from zero; added first or last. -/
def inertChanges : List (Nat × Nat) :=
  (DerTesting.indexed DerTesting.theorySets).flatMap (fun c =>
    if theoryCanon [] c.2 then []
    else match solve TheoryChoice.first [] c.2 with
      | none => []
      | some sol =>
        ((DerTesting.indexed inertPool).filter (fun e =>
          let a := sol.apply e.2
          let adds : List Lit :=
            (if a == 0 then [Lit.eq e.2] else []) ++
            (if a.isConst && decide (a.const ≤ 0) then [Lit.le e.2] else []) ++
            (if a.isConst && a.const != 0 then [Lit.ne e.2] else [])
          adds.any (fun m => DerTesting.theoryChoices.any (fun ch =>
            theory ch [] (c.2 ++ [m]) || theory ch [] (m :: c.2))))).map (fun e => (c.1, e.1)))

/-- How many inert additions the check above tried. -/
def inertTried : Nat :=
  (DerTesting.theorySets.map (fun c =>
    if theoryCanon [] c then 0
    else match solve TheoryChoice.first [] c with
      | none => 0
      | some sol => (inertPool.filter (fun e =>
          let a := sol.apply e
          a == 0 || a.isConst)).length)).foldl (· + ·) 0

def modes : List Nat := [0, 1, 4, 5, 6, 7]

def famTable : List (List (List Outcome)) :=
  family.map (fun p => modes.map (fun m => strats.map (fun s => deriveV m s p)))

def provedFirst (i : Nat) : Nat :=
  (famTable.filter (fun r => (r.getD i []).headD (.undecided []) == .proved)).length

/-- The family's problems whose outcome the order changes under the mode at
`i` of `modes`. -/
def orderChanges (i : Nat) : List Nat :=
  ((DerTesting.indexed famTable).filter (fun r =>
    let os := r.2.getD i []
    !(os.all (fun o => o == os.headD (.undecided []))))).map (·.1)

/-- The family's problems whose first-order outcome differs between the modes
at `i` and `j` of `modes`. -/
def firstDiffers (i j : Nat) : List Nat :=
  ((DerTesting.indexed famTable).filter (fun r =>
    (r.2.getD i []).headD (.undecided []) != (r.2.getD j []).headD (.undecided []))).map (·.1)

def say (text : String) : IO Unit := throw (IO.userError text)

#eval say s!"fixtures changed: mode 6 {fixturesChanged 6}, mode 7 {fixturesChanged 7}"

#eval say s!"family of {family.length}, {strats.length} orders, order changes: mode 0 {firstFew (orderChanges 0)}, mode 6 {firstFew (orderChanges 4)}, mode 7 {firstFew (orderChanges 5)}"

#eval say s!"first order differs: modes 5 and 6 {firstFew (firstDiffers 3 4)}, modes 4 and 7 {firstFew (firstDiffers 2 5)}, modes 6 and 7 {firstFew (firstDiffers 4 5)}"

#eval say s!"proved in the first order: mode 0 {provedFirst 0}, mode 5 {provedFirst 3}, mode 6 {provedFirst 4}, mode 7 {provedFirst 5}"

end ChoiceProbe
