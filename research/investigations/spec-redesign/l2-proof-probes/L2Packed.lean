import Whitefoot

/-!
# The grammar analysis over sets packed into numbers

A probe of item 504: `FIRST_2`, `FOLLOW_2` and the conflict check of
`Whitefoot/Analysis.lean` written again over sets whose two-symbol strings are
one number, so that each operation is a few operations on numbers. The file
compares what it computes with the model's tables.
-/

namespace L2P

open Kernel

/-- The number of lookahead symbols, of nonterminals, and the index of the end. -/
def wLa : Nat := 122
def nNt : Nat := 289
def endIx : Nat := 121

/-- `2 ^ wLa`. -/
def modLa : Nat := 2 ^ wLa

/-- A set of strings of at most two symbols: whether it holds the empty
string, the mask of its one-symbol strings, that mask with bit `i` moved to
bit `wLa * i`, the mask of the first symbols of its two-symbol strings, and
its two-symbol strings, `(a, b)` at bit `wLa * a + b`. -/
structure PSet where
  eps : Bool
  one : Nat
  spread : Nat
  heads : Nat
  two : Nat
  deriving Inhabited

def PSet.none : PSet := { eps := false, one := 0, spread := 0, heads := 0, two := 0 }
def PSet.epsilon : PSet := { PSet.none with eps := true }
def PSet.single (i : Nat) : PSet := { PSet.none with one := 1 <<< i, spread := 1 <<< (wLa * i) }

def PSet.same (a b : PSet) : Bool := a.eps == b.eps && a.one == b.one && a.two == b.two

def PSet.firsts (p : PSet) : Nat := p.one ||| p.heads

def PSet.union (f g : PSet) : PSet :=
  { eps := f.eps || g.eps, one := f.one ||| g.one, spread := f.spread ||| g.spread,
    heads := f.heads ||| g.heads, two := f.two ||| g.two }

def PSet.cat (f g : PSet) : PSet :=
  let gf := g.firsts
  { eps := f.eps && g.eps,
    one := (if f.eps then g.one else 0) ||| (if g.eps then f.one else 0),
    spread := (if f.eps then g.spread else 0) ||| (if g.eps then f.spread else 0),
    heads := f.heads ||| (if f.eps then g.heads else 0) ||| (if gf == 0 then 0 else f.one),
    two := f.two ||| (if f.eps then g.two else 0) ||| f.spread * gf }

def getSet : List PSet → Nat → PSet
  | [], _ => PSet.none
  | p :: _, 0 => p
  | _ :: ps, i + 1 => getSet ps i

def modSet (f : PSet → PSet) : List PSet → Nat → List PSet
  | [], _ => []
  | p :: ps, 0 => f p :: ps
  | p :: ps, i + 1 => p :: modSet f ps i

/-- A symbol as a number: `2 * i` for the terminal `i`, `2 * a + 1` for the
nonterminal `a`. -/
def encSym : ISym → Nat
  | .t i => 2 * i
  | .n a => 2 * a + 1

def symP (tbl : List PSet) (s : Nat) : PSet :=
  if s % 2 == 0 then PSet.single (s / 2) else getSet tbl (s / 2)

def seqP (tbl : List PSet) : List Nat → PSet
  | [] => PSet.epsilon
  | s :: rest => (symP tbl s).cat (seqP tbl rest)

def sameTbl : List PSet → List PSet → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && sameTbl as bs
  | _, _ => false

def fixP (step : List PSet → List PSet) : Nat → List PSet → Option (List PSet)
  | 0, _ => Option.none
  | fuel + 1, x => if sameTbl (step x) x then some x else fixP step fuel (step x)

abbrev RulesP := List (Nat × List Nat)

def firstStepP (rules : RulesP) (tbl : List PSet) : List PSet :=
  rules.foldl (fun acc r => modSet (fun f => f.union (seqP acc r.2)) acc r.1) tbl

def emptyTbl : List PSet := List.replicate nNt PSet.none

def firstP (rules : RulesP) : Option (List PSet) := fixP (firstStepP rules) 1172 emptyTbl

def splitsP : List Nat → List (Nat × List Nat)
  | [] => []
  | x :: xs => (x, xs) :: splitsP xs

def followStepP (rules : RulesP) (first tbl : List PSet) : List PSet :=
  rules.foldl (fun acc r =>
    (splitsP r.2).foldl (fun acc2 sr =>
      if sr.1 % 2 == 0 then acc2
      else modSet (fun f => f.union ((seqP first sr.2).cat (getSet acc2 r.1))) acc2 (sr.1 / 2)) acc) tbl

def endEndP : PSet := { PSet.none with heads := 1 <<< endIx, two := 1 <<< (wLa * endIx + endIx) }

def followP (rules : RulesP) (starts : List Nat) (first : List PSet) : Option (List PSet) :=
  fixP (followStepP rules first) 1172 (starts.foldl (fun acc s => modSet (fun _ => endEndP) acc s) emptyTbl)

def rowAt (two i : Nat) : Nat := (two >>> (wLa * i)) % modLa

def widenP : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, acc => acc
  | o :: os, i, xa, acc => widenP os (i + 1) xa (if Nat.testBit xa i then acc ||| o else acc)

/-- Whether some `b` of the mask `oa`, counted down from `n`, has a row of `y`
that meets `wide`. -/
def meetsRow (y wide oa : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => (Nat.testBit oa b && (wide &&& rowAt y b) != 0) || meetsRow y wide oa b

def rowsMeetP (ov : List Nat) (x y : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | oa :: rest, a =>
    (rowAt x a != 0 && meetsRow y (widenP ov 0 (rowAt x a) 0) oa wLa) || rowsMeetP ov x y rest (a + 1)

def selectP (first follow : List PSet) (a : Nat) (rhs : List Nat) : Nat :=
  ((seqP first rhs).cat (getSet follow a)).two

def pairsP : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsP xs

/-- The number of pairs of arms of one nonterminal whose rows meet. -/
def conflictsOf (rules : RulesP) (ov : List Nat) (first follow : List PSet) : Nat → Nat
  | 0 => 0
  | a + 1 =>
    let sels := (rules.filter (·.1 == a)).map fun r => selectP first follow a r.2
    ((pairsP sels).filter fun xy => rowsMeetP ov xy.1 xy.2 ov 0).length + conflictsOf rules ov first follow a

def strongP (rules : RulesP) (starts ov : List Nat) : Bool :=
  match firstP rules with
  | Option.none => false
  | some first =>
    match followP rules starts first with
    | Option.none => false
    | some follow => conflictsOf rules ov first follow nNt == 0

/-- The model's rules, starts and overlap masks as numbers. -/
def rulesM : RulesP := iRules.toList.map fun r => (r.1, r.2.map encSym)
def startsM : List Nat := startNames.map ntIndex
def ovM : List Nat := overlapMasks.toList

/-- The rules as one list: each left side, the length of its right side, the
right side. -/
def flatRules : List Nat := rulesM.flatMap fun r => r.1 :: r.2.length :: r.2

def unflat : Nat → List Nat → RulesP
  | fuel + 1, a :: len :: rest => (a, rest.take len) :: unflat fuel (rest.drop len)
  | _, _ => []

/-- Whether a packed table is a table of the model. -/
def agrees (tbl : List PSet) (model : Array F2) : Bool :=
  (List.range nNt).all fun a =>
    let p := getSet tbl a
    let f := model.getD a F2.empty
    p.eps == f.eps && p.one == f.one && (List.range wLa).all fun i => rowAt p.two i == f.two.getD i 0

end L2P
