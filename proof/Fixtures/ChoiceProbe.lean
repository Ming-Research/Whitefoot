import Whitefoot
import Fixtures.Derivation
import Fixtures.DerivationTesting

/-!
# Item 803's third probe: a join of three cases whose dropped case named its near value

A scratch file of item 803's research, not part of the model's checks and
removed by the next commit. It asks of the model of DER-1 step 4:

- whether the outcome of `nearDropped`, a well-formed problem with a join of
  three cases, differs between two orders, under the model and under the
  reading in which the values that make a choice near only grow (mode 6);
- whether the outcome is one in every order once a choice's names are fixed
  when it is opened, so that a case probing drops still counts;
- the same of a family of problems with joins of three cases.

Each last command reports counts as an error, which is how a run of the check
`proof` shows them.
-/

namespace ChoiceProbe

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

/-! ## The decision with the reading of near as a parameter -/

/-- The reads and subscripts of the pairs of reads open at the root. -/
def rootPairAtoms (c : Ctx) (root : Branch) : List Atom :=
  match solve c.strat.theory c.reads (c.bounds ++ root.lits) with
  | none => []
  | some sol =>
    ((readPairs c.reads).filter (fun pr => c.isOpen root sol (.pair pr.1.atom pr.2.atom))).flatMap
      (fun pr => pr.1.atom :: pr.2.atom :: (pathAtoms pr.1.path ++ pathAtoms pr.2.path))

/-- The values that only grow: the branch's literals, the instances, every
definition, and the pairs of reads open at the root, whose reads and
subscripts are `rp`. -/
def rootAtoms (c : Ctx) (rp : List Atom) (b : Branch) : List Atom :=
  litAtoms b.lits ++ implAtoms c.insts ++ c.defs.flatMap (fun d => d.atom :: casesAtoms d.cases) ++ rp

/-- Mode 0 is the model's reading; any other mode the values that only grow,
compared as atoms (mode 6 of the earlier probes). -/
def nearV (mode : Nat) (c : Ctx) (rp : List Atom) (b : Branch) (sol? : Option Sol) : Atom → Bool :=
  if mode == 0 then nearValue (c.nearAtoms b sol?) sol?
  else fun a => (rootAtoms c rp b).contains a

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

/-- A choice with the values its cases name written into its names. The
model's probing reads a choice's names and the values of the cases it has
left, so with this the values a choice is near through stay the same set
when probing drops a case. -/
def fixNames (ch : Choice) : Choice :=
  { ch with names := ch.names ++ (casesAtoms ch.cases).filter (fun a => a != ch.sel && a != ch.atom) }

def rootV (fixed : Bool) (e : Elab) : Branch :=
  if fixed then { e.root with choices := e.root.choices.map fixNames } else e.root

def allClosedV (mode : Nat) (fixed : Bool) (e : Elab) (s : Strategy) : Bool :=
  decideV mode (e.ctx s) (rootPairAtoms (e.ctx s) e.root) (itemUniverse e.st) (rootV fixed e)

def undecidedV (mode : Nat) (fixed : Bool) (e : Elab) (s : Strategy) : List Nat :=
  (settleV mode (e.ctx s) (rootPairAtoms (e.ctx s) e.root) (rootV fixed e)).choices.foldl (fun acc ch =>
    if ch.cases.length ≥ 2 then insertSorted ch.join acc else acc) []

def deriveV (mode : Nat) (fixed : Bool) (s : Strategy) (p : Problem) : Outcome :=
  let e := elaborate p .negated
  match e.ceiling with
  | some w => .over w
  | none =>
    if allClosedV mode fixed e s then .proved
    else
      let e' := elaborate p .asserted
      if e'.ceiling.isNone && allClosedV mode fixed e' s then .refuted
      else .undecided (undecidedV mode fixed e s)

def sSplitLast : Strategy := ⟨TheoryChoice.first, fun l => l.length - 1, fun _ => 0⟩

def sProbeLast : Strategy := ⟨TheoryChoice.first, fun _ => 0, fun l => l.length - 1⟩

def sSolveLast : Strategy := ⟨⟨fun l => l.length - 1, fun _ => 0, fun _ => 0⟩, fun _ => 0, fun _ => 0⟩

def sTheoryLast : Strategy := ⟨TheoryChoice.last, fun _ => 0, fun _ => 0⟩

def strats : List Strategy :=
  [DerProbe.sFirst, DerProbe.sLast, sSplitLast, sProbeLast, sSolveLast, sTheoryLast, DerProbe.sMid]

def showO : Outcome → String
  | .proved => "P"
  | .refuted => "R"
  | .undecided js => s!"U{js}"
  | .over _ => "O"

/-! ## The candidate of the plan's review -/

-- Atoms: 0 z, 1 w, 2 u, 3 g, 4 to 6 the values join 7's inputs pass, 7 its value x,
-- 8 its selector, 9 join 8's selector, 10 its value y, 11 the value its inputs pass.
def nearDropped : Problem :=
  { facts := [([], .le (1 - v 0)), ([], ofCmp .le (v 10) 1000), ([.eq (v 8)], .le (v 7 - 100))],
    bounds := [.le (v 1 - v 2)],
    joins := [{ id := 7, sel := 8, cases := [[.le (v 0)], [.le (v 2)], [.le (v 2)]],
                values := [(7, [some (v 4), some (v 5), some (v 6)])] },
              { id := 8, sel := 9, cases := [[.le (1 - v 1)], [Lit.bot]],
                values := [(10, [some (v 11), some (v 11)])] }],
    goal := .rel (ofCmp .le (v 3) 0), next := 12 }

/-! ## A family with joins of three cases -/

-- Atoms beyond the candidate's: 12 t, 13 the second three-case join's
-- selector, 14 its value, 15 to 17 the values its inputs pass.
def fam3Facts : List (List Lit × Lit) :=
  [([], .le (1 - v 0)),
   ([], .le (1 - v 12)),
   ([], .le (v 2 - 5)),
   ([.eq (v 9)], .le (1 - v 12)),
   ([], .ne (v 0 - v 12)),
   ([], .bor (.le (1 - v 0)) (.le (1 - v 12))),
   ([.eq (v 9)], .le (1 - v 0))]

def fam3Cases : List (List (List Lit)) :=
  [[[.le (v 0)], [.le (v 2)], [.le (v 2)]],
   [[.le (v 0)], [.le (v 12)], [.le (v 2)]],
   [[.le (v 12)], [.le (v 2)], [.le (v 1)]]]

def fam3Ks : List (List Lit) := [[.le (1 - v 1)], [.le (1 - v 2)]]

def fam3Base : List (List Lit × Lit) := [([], ofCmp .le (v 10) 1000), ([.eq (v 8)], .le (v 7 - 100))]

def fam3Base2 : List (List Lit × Lit) := [([.eq (v 13)], .le (v 14 - 100))]

def fam3J (cs : List (List Lit)) : Join :=
  { id := 7, sel := 8, cases := cs, values := [(7, [some (v 4), some (v 5), some (v 6)])] }

def fam3K (kc : List Lit) : Join :=
  { id := 8, sel := 9, cases := [kc, [Lit.bot]], values := [(10, [some (v 11), some (v 11)])] }

def fam3J2 : Join :=
  { id := 9, sel := 13, cases := [[.le (v 12)], [.le (v 0)], [.le (1 - v 2)]],
    values := [(14, [some (v 15), some (v 16), some (v 17)])] }

def fam3Problem (fs : List (List Lit × Lit)) (cs : List (List Lit)) (kc : List Lit) (two : Bool) : Problem :=
  { facts := fs ++ fam3Base ++ (if two then fam3Base2 else []),
    bounds := [.le (v 1 - v 2), .le (v 1 - v 12)],
    joins := [fam3J cs, fam3K kc] ++ (if two then [fam3J2] else []),
    goal := .rel (ofCmp .le (v 3) 0), next := 18 }

def family3 : List Problem :=
  let subsets : List (List (List Lit × Lit)) :=
    [[]] ++ fam3Facts.map (fun f => [f]) ++ DerTesting.pairsOf fam3Facts
  subsets.flatMap (fun fs => fam3Cases.flatMap (fun cs => fam3Ks.flatMap (fun kc =>
    [fam3Problem fs cs kc false, fam3Problem fs cs kc true])))

def illFormed : Nat := (family3.filter (fun p => !decide p.WellFormed)).length

/-- The model, mode 6, and mode 6 with the names fixed. -/
def variants : List (Nat × Bool) := [(0, false), (6, false), (6, true)]

def fam3Table : List (List (List Outcome)) :=
  family3.map (fun p => variants.map (fun m => strats.map (fun s => deriveV m.1 m.2 s p)))

def firstFew (l : List Nat) : String := toString (l.take 5) ++ "/" ++ toString l.length

def provedFirst (i : Nat) : Nat :=
  (fam3Table.filter (fun r => (r.getD i []).headD (.undecided []) == .proved)).length

/-- The family's problems whose outcome the order changes under the variant
at `i` of `variants`. -/
def orderChanges (i : Nat) : List Nat :=
  ((DerTesting.indexed fam3Table).filter (fun r =>
    let os := r.2.getD i []
    !(os.all (fun o => o == os.headD (.undecided []))))).map (·.1)

/-- The family's problems whose first-order outcome differs between the
variants at `i` and `j` of `variants`. -/
def firstDiffers (i j : Nat) : List Nat :=
  ((DerTesting.indexed fam3Table).filter (fun r =>
    (r.2.getD i []).headD (.undecided []) != (r.2.getD j []).headD (.undecided []))).map (·.1)

/-! ## The fixtures -/

def fixtureProblems : List (String × Problem) :=
  DerProbe.problems.filter (fun np => !(["manyAtoms", "manyInstances", "bothCeilings"].contains np.1)) ++
    (DerTesting.indexed DerTesting.joinProblems).map (fun ip => (s!"join{ip.1}", ip.2))

/-- The fixtures with a join of three cases or more. -/
def fixturesThree : Nat :=
  (fixtureProblems.filter (fun np => np.2.joins.any (fun j => decide (j.cases.length ≥ 3)))).length

/-- The fixtures whose outcome under mode 6, in some order, changes when the
names are fixed. -/
def fixedChanges : List String :=
  (fixtureProblems.filter (fun np =>
    strats.any (fun s => deriveV 6 true s np.2 != deriveV 6 false s np.2))).map (·.1)

def say (text : String) : IO Unit := throw (IO.userError text)

#eval say s!"nearDropped wf {decide nearDropped.WellFormed}; model {strats.map (fun s => showO (derive s nearDropped))}; state contradictory {strats.map (fun s => contradictoryState s nearDropped)}"

#eval say s!"nearDropped mode 6 {strats.map (fun s => showO (deriveV 6 false s nearDropped))}; names fixed {strats.map (fun s => showO (deriveV 6 true s nearDropped))}"

#eval say s!"family3 of {family3.length}, {illFormed} ill-formed, {strats.length} orders; order changes: model {firstFew (orderChanges 0)}, mode 6 {firstFew (orderChanges 1)}, names fixed {firstFew (orderChanges 2)}"

#eval say s!"family3 proved first: model {provedFirst 0}, mode 6 {provedFirst 1}, names fixed {provedFirst 2}; first differs: mode 6 and fixed {firstFew (firstDiffers 1 2)}, model and mode 6 {firstFew (firstDiffers 0 1)}"

#eval say s!"fixtures: {fixtureProblems.length}, {fixturesThree} with a join of three cases; changed by fixing the names {fixedChanges}"

end ChoiceProbe
