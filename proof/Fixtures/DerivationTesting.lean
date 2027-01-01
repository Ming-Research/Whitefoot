import Whitefoot.Derivation
import Whitefoot.DerivationProof.Evaluate

/-!
# The one derivation checked against what its problems mean

Checks of part L9 over families of small problems, beside the hand-written
problems of `Derivation.lean`. Each check compares what the model gives with
a reference apart from the model:

- the meaning of a literal at integer values [REL-1]: comparisons over the
  integers, an exclusion as no member equal, a membership as one equal, and
  the truth rows, evaluated by `truth` here, at every point of a box that
  holds every value the problem's ranges and bounds allow, so a problem
  whose every point fails its goal has no valuation that makes the goal
  true;
- a join that took one of its cases [STATE-4], evaluated by `joinHolds`;
- DER-1's sentences that no choice of parameters or order of solving
  changes the theory step's verdict (step 3), that a set stays
  contradictory when literals are added (step 4), and that no order
  changes the outcome (step 4), each checked by
  running every problem under several orders;
- the two statements of the theory step over sets of literals that the
  proof of `DerChoiceFree` takes as premises, over sets with no reads and
  over sets whose reads the theory step makes one value;
- DER-2's two ceilings at their bounds, and DER-3's basis.

Each check lists what it fails on, so a failing `#guard_msgs` shows it.
-/

namespace DerTesting

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

def k (c : Int) : Affine := Affine.ofConst c

def sc (c : Int) (e : Affine) : Affine := Affine.scale c e

def ax : Affine := v 0

def ay : Affine := v 1

def az : Affine := v 2

/- A set evaluated by a problem that can add `x ≤ 0` and `y ≤ 0`. -/
private def small : Ctx := {
  strat := Strategy.canon, reads := [], bounds := [], facts := [], insts := []
  defs := [], choices := [], pairs := [], gains := [.le ax, .le ay] }

/- The literals after one source of the cases `cs`, or none where it refutes
them. Probing drops the case `1 ≤ 0`. A trial drops every case with `y ≤ 0`
too, unless it lies in a set known to be open. -/
private def after (trying : Bool) (ls : List Lit) (cs : List (List Lit)) (known : List (List Lit) := []) :
    Option (Option (List Lit)) :=
  (small.start ls).map fun p =>
    (small.step (fun q => if q.ls.contains (.le ay) then none else some q) (p, known)
      (if trying then .trial cs else .cases cs)).map (·.1.ls)

private def survivors (trying : Bool) : Bool :=
  let a := [Lit.le ax]
  let drop := if trying then [Lit.le ay] else [Lit.le (k 1)]
  after trying [] [drop, drop] == some none &&
    after trying [] [drop, drop, a] == some (some a) &&
    after trying [] [a, a] == some (some []) &&
    after trying [] [a, drop, a, drop] == some (some [])

#guard survivors false && survivors true
-- A held case leaves nothing to add, although a trial would drop them all.
#guard after true [.le ax] [[.le ay], [.le (k 1)]] == some none
#guard after true [.le ax] [[.le ax], [.le ay]] == some (some [.le ax])
-- A case that a set known to be open holds is left without a trial.
#guard after true [] [[.le ax], [.le ay]] == some (some [.le ax])
#guard after true [] [[.le ax], [.le ay]] [[.le ax, .le ay]] == some (some [])

/- Cases added one after another to a set kept with its solution: none where
the theory step finds them contradictory together. The atom 9 is none that
the problem names. -/
private def added (ls : List Lit) (ws : List (List Lit)) : Option Bool :=
  (small.start ls).map fun p => (ws.foldlM small.add p).isSome

private def agrees (ls : List Lit) (ws : List (List Lit)) (isOpen : Bool) : Bool :=
  added ls ws == some isOpen && small.clash (ls ++ ws.flatten) != isOpen

#guard agrees [.eq (ax - ay)] [[.le ax], [.le (k 1 - ay)]] false
#guard agrees [.eq (ax - ay)] [[.le ax], [.le (k 0 - ay)]] true
#guard agrees [.eq (sc 2 ax - ay)] [[.eq (ay - az)], [.eq (az - k 3)]] false
#guard agrees [.eq (sc 2 ax - ay)] [[.eq (ay - az)], [.eq (az - k 4)]] true
#guard agrees [.eq (sc 2 ax - sc 3 ay)] [[.eq (v 9 - ax)], [.eq (v 9 - k 2)]] false
#guard agrees [.eq (sc 2 ax - sc 3 ay)] [[.eq (v 9 - ax)], [.eq (v 9 - k 3)]] true

/-! ## The reference -/

/-- The value of an expression where atom `a` has the value `x[a]`. -/
def valueAt (x : List Int) (e : Affine) : Int :=
  e.coeffs.foldl (fun s t => s + t.2 * x.getD t.1 0) e.const

/-- The truth of a literal at the values `x` [REL-1]. Domain and unchanged
atoms take no part in these families. -/
def truth (x : List Int) : Lit → Bool
  | .le e => decide (valueAt x e ≤ 0)
  | .eq e => valueAt x e == 0
  | .ne e => valueAt x e != 0
  | .excl e s => !(s.contains (valueAt x e))
  | .inSet e s => s.contains (valueAt x e)
  | .band a b => truth x a && truth x b
  | .bor a b => truth x a || truth x b
  | .bxor a b => truth x a != truth x b
  | .bnot a => !(truth x a)
  | .dom .. => false
  | .same .. => false

/-- Every point of `n` values, each in `-b..=b`; atom `a` has the point's
element `a`. -/
def box : Nat → Int → List (List Int)
  | 0, _ => [[]]
  | n + 1, b => (List.range (2 * b.toNat + 1)).flatMap (fun (i : Nat) => (box n b).map (fun p => ((i : Int) - b) :: p))

/-- A join took one of its cases [STATE-4]: its selector is the case's
number, the case's conditions hold, and each joined value is the one the
case passes. -/
def joinHolds (x : List Int) (j : Join) : Bool :=
  (List.range j.cases.length).any (fun i =>
    x.getD j.sel 0 == (i : Int) && (j.cases.getD i []).all (truth x) &&
      j.values.all (fun val => match val.2.getD i none with
        | some e => x.getD val.1 0 == valueAt x e
        | none => true))

/-- The point makes the state of an integer problem true: each fact whose
condition holds, the bounds, the type ranges and the joins. -/
def stateHolds (p : Problem) (x : List Int) : Bool :=
  p.facts.all (fun f => !(f.1.all (truth x)) || truth x f.2) && p.bounds.all (truth x) &&
    p.ranges.all (fun r => decide (r.2.1 ≤ x.getD r.1 0) && decide (x.getD r.1 0 ≤ r.2.2)) &&
    p.joins.all (joinHolds x)

def goalTruth (p : Problem) (x : List Int) : Bool :=
  match p.goal with
  | .rel l => truth x l
  | .clause _ => false

/-! ## Families -/

def pairsOf {α : Type} : List α → List (List α)
  | [] => []
  | a :: rest => rest.map (fun b => [a, b]) ++ pairsOf rest

def triplesOf {α : Type} : List α → List (List α)
  | [] => []
  | a :: rest => (pairsOf rest).map (a :: ·) ++ triplesOf rest

def indexed {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).zip l

/-- Orders of the theory step: the first and the last of each list, the
middle, the second, and one that mixes them. -/
def chMid : TheoryChoice := ⟨fun l => l.length / 2, fun l => l.length / 2, fun l => l.length / 2⟩

def chSecond : TheoryChoice := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩

def chCross : TheoryChoice := ⟨fun l => l.length - 1, fun _ => 0, fun l => l.length / 2⟩

def theoryChoices : List TheoryChoice := [TheoryChoice.first, TheoryChoice.last, chMid, chSecond, chCross]

/-- Orders of the derivation: the first of each list, the last, and a mix. -/
def strategies : List Strategy :=
  [Strategy.canon, ⟨TheoryChoice.last, fun _ => 2329089562799⟩, ⟨chCross, fun ls => 5 * ls.length + 1⟩]

/-! ## DER-1 step 3 -/

/-- Literals over `x`, `y` and `z` whose equalities need integer solving
(`2x == 3y + 1`, `x + 2z == 1`), whose inequalities need tightening over the
parameters, with disequalities and exclusions that solving can fix. -/
def theoryPool : List Lit :=
  [.le (sc 2 ax - 1), .le (sc 2 ay - sc 2 ax + 1), .eq (sc 2 ax - sc 3 ay - 1), .eq (ax + ay + az - 2),
   .eq (sc 3 ax + sc 6 az - 3), .eq (ax - ay - 1), .ne (ax - ay), .ne (sc 2 ay - 4),
   .excl (ax + ay) [1, 2], .excl az [0], .le (ay - az), .le (az - ay + 1),
   .le (sc 3 az - sc 2 ax - 2), .eq (ay - sc 2 az)]

def theorySets : List (List Lit) := pairsOf theoryPool ++ triplesOf theoryPool

def satisfiable (n : Nat) (b : Int) (ls : List Lit) : Bool := (box n b).any (fun x => ls.all (truth x))

/- An exclusion and the negation of one with the same set are contradictory
where their expressions agree at every solution, by an equality too, and not
with another set or another value. -/
#guard theoryChoices.all fun ch =>
  theory ch [] [.excl ax [1, 4], .inSet ax [4, 1]] &&
  theory ch [] [.excl ax [1, 4], .eq (ax - ay), .inSet ay [1, 4]] &&
  !theory ch [] [.excl ax [1, 4], .inSet ax [1, 5]] &&
  !theory ch [] [.excl ax [1, 4], .inSet ay [1, 4]]

/-- The sets some order finds contradictory though a point makes every
literal true [DerTheorySound]. -/
def theoryUnsound : List Nat :=
  ((indexed theorySets).filter (fun c =>
    theoryChoices.any (fun ch => theory ch [] c.2) && satisfiable 3 4 c.2)).map (·.1)

/-- info: [] -/
#guard_msgs in
#eval theoryUnsound

/-- The sets whose verdict an order changes [DER-1 step 3, DerTheoryChoiceFree]. -/
def theoryOrderDependent : List Nat :=
  ((indexed theorySets).filter (fun c =>
    theoryChoices.any (fun ch => theory ch [] c.2 != theoryCanon [] c.2))).map (·.1)

/-- info: [] -/
#guard_msgs in
#eval theoryOrderDependent

/-- The contradictory sets that one more literal of the pool makes not
contradictory [DER-1 step 4, DerContradictionMonotone]. -/
def theoryNotMonotone : List (Nat × Nat) :=
  (indexed theorySets).flatMap (fun c =>
    if theoryCanon [] c.2 then
      ((indexed theoryPool).filter (fun m => !theoryCanon [] (m.2 :: c.2) || !theoryCanon [] (c.2 ++ [m.2]))).map
        (fun m => (c.1, m.1))
    else [])

/-- info: [] -/
#guard_msgs in
#eval theoryNotMonotone

/-- Equalities over `x`, `y` and `z`, some with no integer solution
(`2x + 4z == 1`) and some whose solution needs a change of variables. -/
def eqPool : List Affine :=
  [sc 2 ax - sc 3 ay - 1, ax + ay + az - 2, sc 3 ax + sc 6 az - 3, sc 4 ax + sc 6 ay - 2,
   sc 2 ax + sc 4 az - 1, ax - ay - 1, sc 6 ay - sc 10 az - 4]

def eqSets : List (List Affine) := eqPool.map (fun e => [e]) ++ pairsOf eqPool ++ triplesOf eqPool

/-- Parameter vectors, indexed by atom. -/
def paramVectors : List (List Int) :=
  [List.replicate 16 0, (List.range 16).map (fun (i : Nat) => (i : Int) % 3 - 1),
   (List.range 16).map (fun (i : Nat) => 2 * (i : Int) - 7)]

/-- The values of `x`, `y` and `z` a solution gives at a parameter vector. -/
def atAtoms (sol : Sol) (t : List Int) : List Int := (List.range 3).map (fun a => valueAt t (sol.apply (v a)))

/-- The sets of equalities that some order solves to none though a point
solves them, or to a solution that some parameter vector does not make one
[DER-1 step 3, DerSolveEqsExact]. -/
def solveWrong : List Nat :=
  ((indexed eqSets).filter (fun c => theoryChoices.any (fun ch =>
    match solveEqs ch c.2 with
    | none => (box 3 4).any (fun x => c.2.all (fun e => valueAt x e == 0))
    | some sol => paramVectors.any (fun t => !(c.2.all (fun e => valueAt (atAtoms sol t) e == 0)))))).map (·.1)

/-- info: [] -/
#guard_msgs in
#eval solveWrong

/-- Inequalities `e <= 0` with coefficients that share a divisor and bounds
that do not divide. -/
def rowPool : List Affine :=
  [sc 2 ax - 1, sc 2 ax + 1, sc 3 ax + sc 6 ay - 4, sc 4 ay - sc 2 az + 3, sc 6 ax - sc 9 az - 2,
   sc 2 ax + k (-3), sc 5 ay - 5, ax - ay]

/-- The inequalities whose tightening changes which integer points satisfy
them [DER-1 step 3: coefficients divided by their greatest common divisor,
the bound rounded down]. -/
def tightenWrong : List Nat :=
  ((indexed rowPool).filter (fun c => (box 3 4).any (fun x =>
    decide (valueAt x c.2 ≤ 0) != decide (valueAt x (tighten c.2) ≤ 0)))).map (·.1)

/-- info: [] -/
#guard_msgs in
#eval tightenWrong

/-- The value of `e` at the rational point `x / d`, scaled by `d > 0`. -/
def valueScaled (x : List Int) (d : Int) (e : Affine) : Int :=
  e.coeffs.foldl (fun s t => s + t.2 * x.getD t.1 0) (e.const * d)

/-- Inequalities over `x` and `y` with rational and no integer solutions. -/
def fmPool : List Affine :=
  [sc 2 ax - 1, 1 - sc 2 ax, sc 3 ay - sc 2 ax, sc 2 ax - sc 3 ay - 1, ax + ay - 1, sc 3 ax + sc 3 ay - 2,
   1 - ay, sc 2 ay - ax + 1]

def fmSets : List (List Affine) := pairsOf fmPool ++ triplesOf fmPool

/-- Rational points with denominators 1, 2, 3 and 6. -/
def ratPoints : List (List Int × Int) := [1, 2, 3, 6].flatMap (fun d => (box 2 12).map (fun x => (x, d)))

/-- The sets that some elimination order finds without a rational solution
though a rational point satisfies them, or whose verdict an order changes
[DER-1 step 3, DerFMDecidesRational]. -/
def fmWrong : List Nat :=
  ((indexed fmSets).filter (fun c =>
    theoryChoices.any (fun ch => fm ch c.2 != fm TheoryChoice.first c.2) ||
      (fm TheoryChoice.first c.2 && ratPoints.any (fun xd => c.2.all (fun e => decide (valueScaled xd.1 xd.2 e ≤ 0)))))).map
    (·.1)

/-- info: [] -/
#guard_msgs in
#eval fmWrong

/-! ## The theory step over sets of literals

`DerTheorySetMonotone` and `DerSolvedSetMonotone`, checked over `theorySets`, which name no read, and over `readSets`, whose
reads the theory step makes one value where their subscripts agree or an
unchanged atom says so. -/

/-- Reads of version 0 at `i`, `j` and `k` (atoms 0, 1 and 2): `a[i]`,
`a[j]` and `a[k]`, atoms 3, 4 and 5; and `b[i]`, atom 6, of version 1. -/
def poolReads : List Read :=
  [⟨3, 0, [.sub (v 0)]⟩, ⟨4, 0, [.sub (v 1)]⟩, ⟨5, 0, [.sub (v 2)]⟩, ⟨6, 1, [.sub (v 0)]⟩]

/-- Literals over the subscripts, the reads and the two versions: equalities
of subscripts, one needing integer solving, comparisons of subscripts that
make no read one value, bounds and a disequality over the reads, and the two
versions unchanged. -/
def readPool : List Lit :=
  [.eq (v 0 - v 1), .eq (sc 2 (v 0) - sc 2 (v 1)), .eq (v 1 - v 2), .le (v 0 - v 1), .le (v 1 - v 0),
   .ne (v 0 - v 2), .le (v 3), .le (1 - v 4), .ne (v 3 - v 4), .same 0 [] 1 [] true, .le (1 - v 6)]

def readSets : List (List Lit) := pairsOf readPool ++ triplesOf readPool

-- `i == j` makes `a[i]` and `a[j]` one value, so `a[i] <= 0` and `a[j] >= 1`
-- contradict each other with the reads, and are two values without them.
#guard theoryCanon poolReads [.eq (v 0 - v 1), .le (v 3), .le (1 - v 4)]
#guard !theoryCanon [] [.eq (v 0 - v 1), .le (v 3), .le (1 - v 4)]

/-- Expressions whose zero and constant answers are compared: over `x`, `y`
and `z`, and over the atoms of `readPool`. -/
def exprPool : List Affine :=
  [ax - ay, ax + ay - 2, sc 2 ay - 4, az, ax - 1, ay - sc 2 az, ax - ay - 1, sc 2 ax - sc 3 ay - 1, az - 1,
   ax + az]

def readExprs : List Affine :=
  [v 0 - v 1, v 1 - v 2, v 0 - v 2, v 3 - v 4, v 3 - v 6, v 4 - v 5, v 3, v 0 - 1, v 3 - v 5, v 6 - v 4]

/-- Whether every atom of `e` is one of `atoms`. -/
def within (atoms : List Atom) (e : Affine) : Bool := e.atoms.all (fun a => atoms.contains a)

/-- Whether `sol'` loses what `sol` fixes of the expressions `es`: one zero
at every solution of `sol` and not of `sol'`, or one constant at `sol` that
`sol'` does not fix to the same constant. -/
def loses (sol sol' : Sol) (es : List Affine) : Bool :=
  es.any (fun e =>
    let a := sol.apply e
    let a' := sol'.apply e
    (a == 0 && !(a' == 0)) || (a.isConst && !(a'.isConst && a'.const == a.const)))

-- The detectors see what they look for: the solutions of `x == 1` fix
-- `x - 1` at zero and those of no literal do not.
#guard match solve TheoryChoice.first [] [.eq (ax - 1)], solve TheoryChoice.first [] [] with
  | some s, some s' => loses s s' [ax - 1] && !loses s' s [ax - 1]
  | _, _ => false
#guard within [0, 1] (ax - ay) && !within [0] (ax - ay)

/-- The sets whose verdict, under some order of the theory step, is not the
first order's verdict of the set once its literals are reversed, written
twice, or rotated by one [DerTheorySetMonotone]. -/
def listDependent (reads : List Read) (sets : List (List Lit)) : List Nat :=
  ((indexed sets).filter (fun c =>
    let t := theoryCanon reads c.2
    theoryChoices.any (fun ch =>
      [c.2.reverse, c.2 ++ c.2, c.2.drop 1 ++ c.2.take 1].any (fun ls => theory ch reads ls != t)))).map
    (·.1)

/-- The sets and literals of the pool for which the set with the literal
added first or last, under some order of the theory step, has a solution
where the set has none, or loses what the set's solutions fix of the
expressions over its atoms and the reads [DerSolvedSetMonotone]. -/
def solvedNotKept (reads : List Read) (sets : List (List Lit)) (pool : List Lit) (exprs : List Affine) :
    List (Nat × Nat) :=
  (indexed sets).flatMap (fun c =>
    let es := exprs.filter (within (litAtoms c.2 ++ readAtoms reads))
    let sol? := solve TheoryChoice.first reads c.2
    ((indexed pool).filter (fun m =>
      theoryChoices.any (fun ch =>
        [c.2 ++ [m.2], m.2 :: c.2].any (fun ls =>
          match sol?, solve ch reads ls with
          | none, some _ => true
          | some sol, some sol' => loses sol sol' es
          | _, none => false)))).map (fun m => (c.1, m.1)))

/-- The contradictory sets of `readSets` that one more literal of the pool,
added first or last, makes not contradictory, the reads passed
[DerContradictionMonotone]. -/
def readNotMonotone : List (Nat × Nat) :=
  (indexed readSets).flatMap (fun c =>
    if theoryCanon poolReads c.2 then
      ((indexed readPool).filter (fun m =>
        !theoryCanon poolReads (m.2 :: c.2) || !theoryCanon poolReads (c.2 ++ [m.2]))).map
        (fun m => (c.1, m.1))
    else [])

/-- info: [] -/
#guard_msgs in
#eval listDependent [] theorySets

/-- info: [] -/
#guard_msgs in
#eval solvedNotKept [] theorySets theoryPool exprPool

/-- info: [] -/
#guard_msgs in
#eval readNotMonotone

/-- info: [] -/
#guard_msgs in
#eval listDependent poolReads readSets

/-- info: [] -/
#guard_msgs in
#eval solvedNotKept poolReads readSets readPool readExprs

/-! ## The derivation over integer problems -/

def showOutcome : Outcome → String
  | .proved => "proved"
  | .refuted => "refuted"
  | .undecided js => s!"undecided {js}"
  | .over .atoms => "over atoms"
  | .over .instances => "over instances"

/-- Whether a point of `models`, the points that make the state true,
contradicts the outcome [DER-1, the outcome; DerOutcomesHold]. -/
def contradicts (p : Problem) (models : List (List Int)) : Outcome → Bool
  | .proved => !(models.all (goalTruth p))
  | .refuted => models.any (goalTruth p)
  | _ => false

/-- What fails for one problem: outcomes that differ between orders
[DerChoiceFree], an outcome a point contradicts [DerOutcomesHold], a state
found contradictory that a point makes true [DerContradictoryStateSound],
and a basis that decides a goal a point fails [DerBasisSound] or that the
derivation does not prove [DerBasisWithinDerivation]. -/
def failures (pts : List (List Int)) (p : Problem) : List String :=
  let os := strategies.map (fun s => derive s p)
  let o := os.headD (.undecided [])
  let models := pts.filter (stateHolds p)
  (if os.all (· == o) then [] else ["order: " ++ toString (os.map showOutcome)]) ++
    (if os.any (contradicts p models) then ["a point contradicts " ++ toString (os.map showOutcome)] else []) ++
    (if contradictoryState Strategy.canon p && !models.isEmpty then ["contradictory, a point holds"] else []) ++
    (if basis TheoryChoice.first p then
      (if models.all (goalTruth p) then [] else ["basis, a point fails the goal"]) ++
        (if o == .proved then [] else ["basis decides, " ++ showOutcome o])
    else [])

def report (pts : List (List Int)) (ps : List Problem) : List (Nat × List String) :=
  ((indexed ps).map (fun ip => (ip.1, failures pts ip.2))).filter (fun r => !r.2.isEmpty)

/-- Facts over `x` and `y`, each within `-2..=2`: truth rows, disequalities,
exclusions with gaps of one value and of none, a membership, an inequality
that tightens, and facts whose condition is a comparison, a truth row or an
exclusion. -/
def factPool : List (List Lit × Lit) :=
  [([], .bor (.eq (ax - 1)) (.eq (ax + 1))), ([], .ne (ax - ay)), ([], .excl (ax + ay) [0]),
   ([], .bxor (.le ax) (.le ay)), ([], .inSet (ax - ay) [-1, 2]), ([], .le (sc 2 ax - sc 2 ay - 1)),
   ([], .excl ay [-1, 0, 2]), ([.le ax], .eq (ay - 1)), ([.bor (.eq ax) (.eq ay)], .le (ax + ay)),
   ([.excl ax [0]], .ne (ay - 2))]

def goalPool : List Lit :=
  [.le (ax + ay - 1), .ne ax, .bor (.eq ax) (.eq ay), .inSet ay [-1, 0, 1], .eq (ax + ay), .le (ay + 1)]

def intProblems : List Problem :=
  (factPool.map (fun f => [f]) ++ pairsOf factPool).flatMap (fun fs =>
    goalPool.map (fun g => { facts := fs, ranges := [(0, -2, 2), (1, -2, 2)], goal := .rel g, next := 2 }))

/-- info: [] -/
#guard_msgs in
#eval report (box 2 2) intProblems

/-! ## The derivation over a join -/

/-- A joined value `w`, atom 2: `x + 1` where the join took its first case,
under `x <= 0`, and 0 where it took its second, under `x >= 1`; its
selector, atom 0, is 0 or 1 by the join's bound. -/
def joinW : Join :=
  { id := 7, sel := 0, cases := [[.le (v 1)], [.le (1 - v 1)]], values := [(2, [some (v 1 + 1), some (k 0)])] }

def joinFacts : List (List (List Lit × Lit)) :=
  [[], [([], .ne (v 2))], [([], .le (v 1 + 1))], [([], .le (1 - v 2))], [([], .eq (v 1 - 1))]]

def joinGoals : List Lit := [.le (v 2 - 1), .ne (v 2 - 1), .le (v 2), .eq (v 2), .le (v 1 - v 2)]

def joinProblems : List Problem :=
  joinFacts.flatMap (fun fs => joinGoals.map (fun g =>
    { facts := fs, bounds := [.le (0 - v 0), .le (v 0 - 1)], ranges := [(1, -2, 2)], joins := [joinW],
      goal := .rel g, next := 3 }))

/-- info: [] -/
#guard_msgs in
#eval report (box 3 3) joinProblems

/-! ## Range facts with two bound variables, and STATE-3 below a place -/

/-- `forall (i in 0..n, j in 0..n) when i < j: a[i] <= a[j]` over the bound
`n`, its placeholders `base` to `base + 3`. -/
def sortedPair (n base : Atom) : Schema :=
  { vars := [⟨base, 0, some (v n)⟩, ⟨base + 1, 0, some (v n)⟩],
    guards := [ofCmp .lt (v base) (v (base + 1))],
    concls := [(ofCmp .le (v (base + 2)) (v (base + 3)), [])],
    reads := [⟨base + 2, 0, [.sub (v base)]⟩, ⟨base + 3, 0, [.sub (v (base + 1))]⟩] }

/-- `a` sorted below `m`, atom 1, is sorted below `n`, atom 0, where
`n <= m` [REL-1]: the negation's two fresh subscripts select the fact's one
instance at both, whose ranges and guard they entail. Without `n <= m` the
range clause may fail, and nothing refutes it. -/
def sortedPrefix (facts : List (List Lit × Lit)) : Problem :=
  { facts := facts, schemas := [sortedPair 1 10], goal := .clause (sortedPair 0 20), next := 30 }

#guard strategies.all (fun s => derive s (sortedPrefix [([], ofCmp .le (v 0) (v 1))]) == .proved)
#guard strategies.all (fun s => derive s (sortedPrefix []) == .undecided [])

/-- Version 1 writes the aggregate `value^.inner` (version 5, label 1) at
`rows[p]`; the read `rows[p][q]` of version 1, atom 3, is the read of
`value^.inner[q]`, atom 2, below the place [STATE-3]. Atoms 0 `p`, 1 `q`;
with the outer subscript `p'`, atom 4, in place of `p` the two may be apart,
and the read is the old version's. -/
def copyBelow (outer : Atom) : Problem :=
  { facts := [],
    reads := [⟨2, 5, [.sel 1, .sub (v 1)]⟩, ⟨3, 1, [.sub (v outer), .sub (v 1)]⟩],
    vers := [(1, .write 0 [.sub (v 0)] (.read 5 [.sel 1]))],
    goal := .rel (.eq (v 3 - v 2)), next := 5 }

#guard strategies.all (fun s => derive s (copyBelow 0) == .proved)
#guard strategies.all (fun s => derive s (copyBelow 4) == .undecided [])

/-! ## DER-2 at its bounds -/

#guard ceilingOf 4096 256 == none
#guard ceilingOf 4097 256 == some .atoms
#guard ceilingOf 4096 257 == some .instances
#guard ceilingOf 4097 257 == some .atoms

/-- `n` facts `a <= 0`, one atom each. -/
def atomsUpTo (n : Nat) : Problem :=
  { facts := (List.range n).map (fun i => ([], Lit.le (v i))), goal := .rel Lit.top, next := n }

#guard (elaborate (atomsUpTo 4096) .negated).atomCount == 4096
#guard (elaborate (atomsUpTo 4096) .negated).ceiling == none

/-- `n` atoms and the exclusion of 1, 2 and 3 for the first of them, which
adds its expression atom and its three members. -/
def atomsBesideExclusion (n : Nat) : Problem :=
  { atomsUpTo n with facts := (atomsUpTo n).facts ++ [([], .excl (v 0) [1, 2, 3])] }

#guard (elaborate (atomsBesideExclusion 4092) .negated).atomCount == 4096
#guard (elaborate (atomsBesideExclusion 4092) .negated).ceiling == none
#guard (elaborate (atomsBesideExclusion 4093) .negated).ceiling == some .atoms

/-- `forall (j in 0..): a[j] >= 0`, read at `0` to `n - 1`. -/
def nonneg : Schema :=
  { vars := [⟨300, 0, none⟩], concls := [(ofCmp .ge (v 301) 0, [])], reads := [⟨301, 0, [.sub (v 300)]⟩] }

def instancesAt (n : Nat) : Problem :=
  { facts := [], schemas := [nonneg], reads := (List.range n).map (fun i => ⟨i, 0, [.sub (k (i : Int))]⟩),
    goal := .rel (ofCmp .ge (v 0) 0), next := 302 }

#guard (elaborate (instancesAt 256) .negated).mostInstances == 256
#guard (elaborate (instancesAt 256) .negated).ceiling == none

end DerTesting
