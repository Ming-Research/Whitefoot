import Whitefoot
import Fixtures.Derivation
import Fixtures.DerivationTesting

/-!
# Item 803's probe: the order of splits and probes under four readings of near

A scratch file of item 803's research, not part of the model's checks: it is
replaced by the committed counterexamples before the work merges. It runs the
decision of DER-1 step 4 with the model's own functions and one changed
function, which values make a join's choice near:

- mode 0: the model's reading, the items open in the branch;
- mode 1: every definition and every pair of reads of the completed problem,
  open or not, a pair naming its two reads and their subscripts' atoms;
- mode 2: every choice is probed;
- mode 3: mode 1 with a pair naming its two reads only.

The last command reports counts over a family of problems as an error, which
is how a run of the check `proof` shows them.
-/

namespace ChoiceProbe

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

def k (c : Int) : Affine := Affine.ofConst c

/-! ## The decision with the reading of near as a parameter -/

def nearV (mode : Nat) (c : Ctx) (b : Branch) (sol? : Option Sol) : Atom → Bool :=
  if mode == 0 then nearValue (c.nearAtoms b sol?) sol?
  else if mode == 2 then fun _ => true
  else
    let atoms := litAtoms b.lits ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++
      (readPairs c.reads).flatMap (fun pr =>
        if mode == 1 then pr.1.atom :: pr.2.atom :: (pathAtoms pr.1.path ++ pathAtoms pr.2.path)
        else [pr.1.atom, pr.2.atom])
    nearValue atoms sol?

def probePassV (mode : Nat) (c : Ctx) (b : Branch) : Branch :=
  let sol? := solve c.strat.theory c.reads (c.bounds ++ b.lits)
  c.probeEach (nearV mode c b sol?) { b with choices := [] } b.choices

def settleV (mode : Nat) (c : Ctx) (b : Branch) : Branch :=
  let b' := c.assertPass (probePassV mode c b)
  match below Branch.measure b' b with
  | some ⟨b'', _⟩ => settleV mode c b''
  | none => b'
termination_by b.measure

def decideV (mode : Nat) (c : Ctx) (items : List Item) (b0 : Branch) : Bool :=
  let b := settleV mode c b0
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
          (c.itemCases sol it).all (fun cs => decideV mode c rest { b with lits := b.lits ++ cs })
termination_by items.length

def allClosedV (mode : Nat) (e : Elab) (s : Strategy) : Bool :=
  decideV mode (e.ctx s) (itemUniverse e.st) e.root

def undecidedV (mode : Nat) (e : Elab) (s : Strategy) : List Nat :=
  (settleV mode (e.ctx s) e.root).choices.foldl (fun acc ch =>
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

def strats : List Strategy := [DerProbe.sFirst, DerProbe.sLast, sSplitLast, sProbeLast]

def stratsAll : List Strategy := strats ++ [DerProbe.sMid]

/-! ## Three problems whose outcome the order changes in the model -/

-- A join's bounds `x <= -|w|` with `w != 0` exclude both cases of join 7,
-- whose inputs pass values in `0..=10`. The value `x` is named only by a case
-- of the definition of the read `r`. Atoms: 0 the selector, 1 `x`, 2 `w`, 3
-- `r`, 4 `i`, 5 `p`, 6 `g`, 7 and 8 the inputs' values.
def nearBounds : Problem :=
  { facts := [([], .ne (v 2)), ([], ofCmp .le (v 3) 1000)],
    bounds := [.le (v 1 + v 2), .le (v 1 - v 2)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨3, 2, [.sub (v 4)]⟩],
    vers := [(2, .write 0 [.sub (v 5)] (.atom 1))],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 9 }

#guard decide nearBounds.WellFormed
#guard derive DerProbe.sFirst nearBounds == .proved
#guard derive DerProbe.sLast nearBounds == .undecided [7]
#guard contradictoryState DerProbe.sFirst nearBounds
#guard !contradictoryState DerProbe.sLast nearBounds
#guard stratsAll.all (fun s => deriveV 0 s nearBounds == derive s nearBounds)
#guard stratsAll.all (fun s => deriveV 1 s nearBounds == .proved)
#guard stratsAll.all (fun s => deriveV 2 s nearBounds == .proved)
#guard stratsAll.all (fun s => deriveV 3 s nearBounds == .proved)

-- The order of probes alone: join 8's one consistent case holds the case
-- `i != p, r == o` of the definition of `r` and `w <= -1`. Probed first, it
-- closes the definition after join 7 was found near, and join 7's cases are
-- then dropped; probed second, join 7 is tried before `w <= -1` is a literal
-- and is not near in the next round. Atoms as `nearBounds`, and 9 join 8's
-- selector, 10 its value `y`, 11 `o`, 12 the value its inputs pass.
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
#guard derive DerProbe.sFirst nearProbe == .proved
#guard derive DerProbe.sLast nearProbe == .undecided [7]
#guard derive sSplitLast nearProbe == .proved
#guard derive sProbeLast nearProbe == .undecided [7]
#guard stratsAll.all (fun s => deriveV 0 s nearProbe == derive s nearProbe)
#guard stratsAll.all (fun s => deriveV 1 s nearProbe == .proved)
#guard stratsAll.all (fun s => deriveV 2 s nearProbe == .proved)
#guard stratsAll.all (fun s => deriveV 3 s nearProbe == .proved)

-- A pair of reads must name its subscripts: join 7's inputs' facts name `i`,
-- the subscript of `a[i]`, whose pair with `a[j]` is open at the root. Split
-- first, the pair's cases name `i`; where the unchanged atom is taken first,
-- `i` and `j` are one value, the pair is no longer open, and no literal names
-- `i`. Atoms: 0 the selector, 1 `x`, 4 `i`, 5 `j`, 6 `g`, 7 and 8 the inputs'
-- values, 10 `a[i]`, 11 `a[j]`, 12 `m`, 13 `q`.
def nearSubscript : Problem :=
  { facts := [([], .bor (.same 30 [] 31 [] true) Lit.bot), ([], .le (v 10 - v 11)),
              ([.le (v 13)], ofCmp .le (v 1) 1000)],
    bounds := [.le (v 1 + 1)],
    ranges := [(7, 0, 10), (8, 0, 10)],
    reads := [⟨10, 20, [.sub (v 4)]⟩, ⟨11, 20, [.sub (v 5)]⟩, ⟨4, 30, [.sub (v 12)]⟩, ⟨5, 31, [.sub (v 12)]⟩],
    joins := [{ id := 7, sel := 0, cases := [[], []], values := [(1, [some (v 7), some (v 8)])], names := [4] }],
    goal := .rel (ofCmp .le (v 6) 0), next := 14 }

#guard decide nearSubscript.WellFormed
#guard derive DerProbe.sFirst nearSubscript == .undecided [7]
#guard derive DerProbe.sLast nearSubscript == .proved
#guard stratsAll.all (fun s => deriveV 0 s nearSubscript == derive s nearSubscript)
#guard stratsAll.all (fun s => deriveV 1 s nearSubscript == .proved)
#guard stratsAll.all (fun s => deriveV 2 s nearSubscript == .proved)
#guard deriveV 3 DerProbe.sFirst nearSubscript == .undecided [7]
#guard deriveV 3 DerProbe.sLast nearSubscript == .proved

/-! ## The fixtures' problems under the other readings -/

def expectEmpty (what : String) (l : List String) : IO Unit :=
  if l.isEmpty then pure () else throw (IO.userError s!"{what}: {l}")

/-- The hand-written problems that exceed no ceiling, and the testing's
problems of a join. -/
def fixtureProblems : List (String × Problem) :=
  DerProbe.problems.filter (fun np => !(["manyAtoms", "manyInstances", "bothCeilings"].contains np.1)) ++
    (DerTesting.indexed DerTesting.joinProblems).map (fun ip => (s!"join{ip.1}", ip.2))

/-- The problems whose outcome under `mode`, in some order, is not the
model's. -/
def fixturesChanged (mode : Nat) : List String :=
  (fixtureProblems.filter (fun np =>
    strats.any (fun s => deriveV mode s np.2 != derive Strategy.canon np.2))).map (·.1)

#eval expectEmpty "fixtures whose outcome mode 1 changes" (fixturesChanged 1)
#eval expectEmpty "fixtures whose outcome mode 2 changes" (fixturesChanged 2)

/-! ## A family of problems -/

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

/-- The problem `n` of the family: a written version whose read `r` at `[i]`
opens to the joined value `x` or the old read `o`, a second old read `e` at
`[p]`, join 7 of `x`, and in every other problem join 8, whose cases are
conditioned on join 7's selector and whose value `y` is at most 1. -/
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

#guard family.all (fun p => decide p.WellFormed)

def firstFew (l : List Nat) : String := toString (l.take 8) ++ "/" ++ toString l.length

/-- The family's problems whose outcome the order changes under each mode,
and those whose first-order outcome differs between two modes, as the first
indices and the count. -/
def famReport : IO Unit := do
  let tbl := family.map (fun p => [0, 1, 2].map (fun m => strats.map (fun s => deriveV m s p)))
  let same (os : List Outcome) : Bool := os.all (fun o => o == os.headD (.undecided []))
  let idx := DerTesting.indexed tbl
  let dis (m : Nat) : List Nat := (idx.filter (fun r => !same (r.2.getD m []))).map (·.1)
  let differ (m m' : Nat) : List Nat :=
    (idx.filter (fun r =>
      (r.2.getD m []).headD (.undecided []) != (r.2.getD m' []).headD (.undecided []))).map (·.1)
  let proved (m : Nat) : Nat :=
    (tbl.filter (fun r => (r.getD m []).headD (.undecided []) == .proved)).length
  throw (IO.userError (s!"family of {family.length}: order changes the outcome in mode 0 {firstFew (dis 0)}, " ++
    s!"mode 1 {firstFew (dis 1)}, mode 2 {firstFew (dis 2)}\n" ++
    s!"first order differs: modes 0 and 1 {firstFew (differ 0 1)}, modes 1 and 2 {firstFew (differ 1 2)}\n" ++
    s!"proved in the first order: mode 0 {proved 0}, mode 1 {proved 1}, mode 2 {proved 2}"))

#eval famReport

end ChoiceProbe
