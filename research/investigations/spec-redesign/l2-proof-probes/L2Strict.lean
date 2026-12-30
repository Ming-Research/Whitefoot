import Fixtures.L2Ms
import Whitefoot

/-!
# A check of certified analysis tables that the kernel can run

A probe of item 504. Given the lowered rules and `FIRST_2` and `FOLLOW_2`
tables as numbers, the check passes when the tables are closed under the
rules and no two arms of a nonterminal have rows that one pair of tokens can
match. Every intermediate value is reduced to a numeral before it is used
(`forceNat`), since the kernel evaluates an argument again at each use.
-/

namespace L2S

open Kernel

def wLa : Nat := 122
def nNt : Nat := 289
def endIx : Nat := 121
def modLa : Nat := 2 ^ wLa

/-- Bit 0 of every row. -/
def colMask : Nat := (2 ^ (wLa * wLa) - 1) / (2 ^ wLa - 1)

/-- `k n`, with `n` reduced to a numeral first. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- `k b`, with `b` reduced first. -/
def forceBool {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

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

def PSet.cat (f g : PSet) : PSet :=
  { eps := f.eps && g.eps,
    one := (if f.eps then g.one else 0) ||| (if g.eps then f.one else 0),
    spread := (if f.eps then g.spread else 0) ||| (if g.eps then f.spread else 0),
    heads := f.heads ||| (if f.eps then g.heads else 0) ||| (if (g.one ||| g.heads) == 0 then 0 else f.one),
    two := f.two ||| (if f.eps then g.two else 0) ||| f.spread * (g.one ||| g.heads) }

def forceP {α : Type} (p : PSet) (k : PSet → α) : α :=
  forceBool p.eps fun e => forceNat p.one fun o => forceNat p.spread fun s => forceNat p.heads fun h =>
    forceNat p.two fun t => k { eps := e, one := o, spread := s, heads := h, two := t }

/-- Whether every string of the first set is one of the second. -/
def subP (x y : PSet) : Bool :=
  (!x.eps || y.eps) && (x.one ||| y.one) == y.one && (x.two ||| y.two) == y.two

def getK {α : Type} : List PSet → Nat → (PSet → α) → α
  | [], _, k => k PSet.none
  | p :: _, 0, k => k p
  | _ :: ps, i + 1, k => getK ps i k

/-- The set of a symbol: `2 * i` is the terminal `i`, `2 * a + 1` the
nonterminal `a`. -/
def symK {α : Type} (tbl : List PSet) (s : Nat) (k : PSet → α) : α :=
  if s % 2 == 0 then forceP (PSet.single (s / 2)) k else getK tbl (s / 2) k

def seqK {α : Type} (tbl : List PSet) : List Nat → (PSet → α) → α
  | [], k => k PSet.epsilon
  | s :: rest, k => seqK tbl rest fun g => symK tbl s fun f => forceP (f.cat g) k

abbrev RulesP := List (Nat × List Nat)

def takeK {α : Type} : Nat → List Nat → (List Nat → List Nat → α) → α
  | 0, xs, k => k [] xs
  | _ + 1, [], k => k [] []
  | n + 1, x :: xs, k => takeK n xs fun ys rest => k (x :: ys) rest

/-- The rules of a list that holds each left side, the length of its right
side and the right side. -/
def rulesK {α : Type} : Nat → List Nat → (RulesP → α) → α
  | fuel + 1, a :: len :: rest, k => takeK len rest fun syms rest' => rulesK fuel rest' fun rs => k ((a, syms) :: rs)
  | _, _, k => k []

/-- The sets of a list that holds five numbers for each. -/
def unpackK {α : Type} : List Nat → (List PSet → α) → α
  | e :: o :: s :: h :: t :: rest, k =>
    unpackK rest fun ps => forceBool (e != 0) fun eb => k ({ eps := eb, one := o, spread := s, heads := h, two := t } :: ps)
  | _, k => k []

/-- Whether `FIRST_2` of each rule's right side lies in its left side's set. -/
def closedFirstK (first : List PSet) : RulesP → Bool
  | [] => true
  | r :: rs => (seqK first r.2 fun s => getK first r.1 fun t => subP s t) && closedFirstK first rs

/-- The checks of one right side from its end: at each nonterminal, what
follows it, then the left side's `FOLLOW_2`, lies in its own. -/
def closedFollowRule (first follow : List PSet) (fa : PSet) : List Nat → (PSet → Bool) → Bool
  | [], k => k PSet.epsilon
  | s :: rest, k =>
    closedFollowRule first follow fa rest fun g =>
      (if s % 2 == 0 then true else getK follow (s / 2) fun fb => forceP (g.cat fa) fun c => subP c fb) &&
        symK first s fun f => forceP (f.cat g) k

def closedFollowK (first follow : List PSet) : RulesP → Bool
  | [] => true
  | r :: rs =>
    (getK follow r.1 fun fa => closedFollowRule first follow fa r.2 fun _ => true) && closedFollowK first follow rs

def endEndP : PSet := { PSet.none with heads := 1 <<< endIx, two := 1 <<< (wLa * endIx + endIx) }

def startsOk (follow : List PSet) : List Nat → Bool
  | [] => true
  | s :: rest => (getK follow s fun f => subP endEndP f) && startsOk follow rest

/-- The pairs of a flat list. -/
def flatPairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: flatPairs rest
  | _ => []

/-- A set of two-symbol strings with each string `(b, d)` also at every
`(a, c)` such that `b` overlaps `a` and `d` overlaps `c`; `extra` holds each
pair `(a, b)` of distinct overlapping symbols. -/
def widenAll (extra : List (Nat × Nat)) (y : Nat) : Nat :=
  forceNat (extra.foldl (fun acc cd => acc ||| (((y >>> cd.2) &&& colMask) <<< cd.1)) y) fun z =>
    extra.foldl (fun acc ab => acc ||| (((z >>> (wLa * ab.2)) % modLa) <<< (wLa * ab.1))) z

/-- Whether no two arms of one nonterminal, whose rules stand together, have
rows that one pair of tokens can match: `cur` is the left side of the run
plus one, `prev` the rows of its arms so far. -/
def conflictFreeK (first follow : List PSet) (extra : List (Nat × Nat)) : RulesP → Nat → List Nat → Bool
  | [], _, _ => true
  | r :: rs, cur, prev =>
    seqK first r.2 fun s => getK follow r.1 fun fa => forceNat (s.cat fa).two fun x =>
      forceNat (widenAll extra x) fun xw =>
        if cur == r.1 + 1 then prev.all (fun p => p &&& xw == 0) && conflictFreeK first follow extra rs cur (x :: prev)
        else conflictFreeK first follow extra rs (r.1 + 1) [x]

/-- Whether the left sides never go back to an earlier nonterminal. -/
def runsK : RulesP → Nat → Bool
  | [], _ => true
  | r :: rs, last => last ≤ r.1 && runsK rs r.1

def checkFirst (flat firstL : List Nat) : Bool :=
  rulesK 600 flat fun rules => unpackK firstL fun first => closedFirstK first rules

def checkFollow (flat firstL followL starts : List Nat) : Bool :=
  rulesK 600 flat fun rules => unpackK firstL fun first => unpackK followL fun follow =>
    startsOk follow starts && closedFollowK first follow rules

def checkConflicts (flat firstL followL extra : List Nat) : Bool :=
  rulesK 600 flat fun rules => unpackK firstL fun first => unpackK followL fun follow =>
    runsK rules 0 && conflictFreeK first follow (flatPairs extra) rules 0 []

/-- A symbol as a number. -/
def encSym : ISym → Nat
  | .t i => 2 * i
  | .n a => 2 * a + 1

/-- The model's rules as one list. -/
def flatRules : List Nat :=
  iRules.toList.flatMap fun r => r.1 :: r.2.length :: r.2.map encSym

/-- A table of the model as five numbers for each nonterminal. -/
def packTbl (tbl : Array F2) : List Nat :=
  (List.range nNt).flatMap fun a =>
    let f := tbl.getD a F2.empty
    let two := (List.range wLa).foldl (fun n i => n ||| (f.two.getD i 0 <<< (wLa * i))) 0
    let spread := (List.range wLa).foldl (fun n i => if Nat.testBit f.one i then n ||| (1 <<< (wLa * i)) else n) 0
    let heads := (List.range wLa).foldl (fun n i => if f.two.getD i 0 != 0 then n ||| (1 <<< i) else n) 0
    [if f.eps then 1 else 0, f.one, spread, heads, two]

def startsM : List Nat := startNames.map ntIndex

/-- Each pair of distinct symbols that overlap, as a flat list. -/
def extraM : List Nat :=
  (List.range wLa).flatMap fun a =>
    ((List.range wLa).filter fun b => b != a && Nat.testBit (overlapMasks.getD a 0) b).flatMap fun b => [a, b]

end L2S
