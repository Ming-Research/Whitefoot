import Fixtures.DerivationStatementChecks
import Fixtures.DerivationTesting

/-!
# The order of settling and trials over joins of three cases with reads

DER-1 step 4 says that the order of steps, items and cases does not change
the outcome, which `DerChoiceFree` proves. The family here joins three cases
and reads written and joined versions in one problem: a version joined by a
join of three cases, whose read the problem reaches and opens as a choice
(`openRead`), a version written at another place, a second join of three
cases in half of the problems, and facts drawn singly and in pairs from a
pool. Each problem is run under four strategies.
-/

namespace DerOrderTesting

open Kernel.Der

def v (a : Atom) : Affine := Affine.var a

-- Atoms: 0 i, 1 p, 2 j, 3 z, 4 t, 5 x (join 7's value), 6 u, 7 w, 8 join 7's
-- selector, 9 to 11 its inputs' values, 12 r = version 3 at i, 13 s =
-- version 0 at j, 14 g, 15 join 8's selector, 16 y, 17 the value join 8's
-- inputs pass, 18 join 9's selector, 19 its value, 20 to 22 its inputs'
-- values, 23 q = version 2 at j.
def joinCases : List (List (List Lit)) :=
  [[[.le (v 3)], [.le (v 6)], [.le (v 6)]],
   [[.le (v 3)], [.le (v 4)], [.le (v 6)]],
   [[.le (v 4)], [.ne (v 0 - v 1)], [.le (v 7)]]]

def join7 (cs : List (List Lit)) : Join :=
  { id := 7, sel := 8, cases := cs, values := [(5, [some (v 9), some (v 10), some (v 11)])] }

def join8 (kc : List Lit) : Join :=
  { id := 8, sel := 15, cases := [kc, [Lit.bot]], values := [(16, [some (v 17), some (v 17)])] }

def join9 : Join :=
  { id := 9, sel := 18, cases := [[.le (v 4)], [.le (v 3)], [.le (1 - v 6)]],
    values := [(19, [some (v 20), some (v 21), some (v 22)])] }

def factPool : List (List Lit × Lit) :=
  [([], .le (1 - v 3)), ([], .le (1 - v 4)), ([], .ne (v 0 - v 1)), ([], .eq (v 0 - v 2)),
   ([], .le (v 12)), ([], .le (1 - v 13)), ([], .ne (v 12 - v 23)), ([.eq (v 15)], .le (1 - v 3)),
   ([], .bor (.le (1 - v 3)) (.le (1 - v 4))), ([.eq (v 8 - 1)], .le (1 - v 12))]

def problem (fs : List (List Lit × Lit)) (cs : List (List Lit)) (kc : List Lit) (two : Bool)
    (goal : Lit) : Problem :=
  { facts := fs ++ [([], ofCmp .le (v 16) 1000), ([.eq (v 8)], .le (v 5 - 100))] ++
      (if two then [([.eq (v 18)], .le (v 19 - 100))] else []),
    bounds := [.le (v 7 - v 6), .le (v 7 - v 4)],
    reads := [⟨12, 3, [.sub (v 0)]⟩, ⟨13, 0, [.sub (v 2)]⟩, ⟨23, 2, [.sub (v 2)]⟩],
    vers := [(2, .write 0 [.sub (v 1)] (.atom 5)), (3, .joined 7 [some 0, some 2, some 0])],
    joins := [join7 cs, join8 kc] ++ (if two then [join9] else []),
    goal := .rel goal, next := 24 }

/-- No fact, each fact and each pair of facts, each with one of the sets of
join cases, with one join and with two. -/
def family : List Problem :=
  let sets := [[]] ++ factPool.map (fun f => [f])
  sets.map (fun fs => problem fs (joinCases.getD (fs.length % 3) []) [.le (1 - v 7)] false (.le (v 14))) ++
  (DerTesting.indexed (sets ++ DerTesting.pairsOf factPool)).map (fun ip =>
    let cs := joinCases.getD (ip.1 % 3) []
    if ip.1 % 2 == 0 then problem ip.2 cs [.le (1 - v 7)] false (.le (v 14))
    else problem ip.2 cs [.eq (v 0 - v 1)] true (.le (v 12 - v 13)))

-- What takes `Unit` here is computed only by the checks below. Every file that
-- imports this one would compute a plain value again as it loads.
/-- The problems of the family that are not well formed. -/
def illFormed (_ : Unit) : List Nat :=
  ((DerTesting.indexed family).filter (fun ip => !decide ip.2.WellFormed)).map (·.1)

/-- The first of every choice, the last, a mix, and the last of the theory
step's orders. -/
def orders : List Strategy :=
  [DerProbe.sFirst, DerProbe.sLast, DerProbe.sMid, DerStatementCheck.sTheoryLast]

/-- The problems whose outcome, or whose state's verdict, differs between two
of the strategies. -/
def orderChanges (_ : Unit) : List Nat :=
  ((DerTesting.indexed family).filter (fun ip =>
    let os := orders.map (fun s => derive s ip.2)
    let cs := orders.map (fun s => contradictoryState s ip.2)
    !(os.all (· == os.headD (.undecided []))) || !(cs.all (· == cs.headD false)))).map (·.1)

/-- How many problems the first strategy proves. -/
def firstProved (_ : Unit) : Nat :=
  (family.filter (fun p => derive DerProbe.sFirst p == .proved)).length

/-- info: [] -/
#guard_msgs in
#eval illFormed ()

/-- info: [] -/
#guard_msgs in
#eval orderChanges ()

-- The family is not decided one way throughout: some of its problems are
-- proved, and some are not.
#guard 0 < firstProved () && firstProved () < family.length

end DerOrderTesting
