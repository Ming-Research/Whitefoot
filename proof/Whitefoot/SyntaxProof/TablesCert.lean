import Whitefoot.SyntaxProof.Embedded

/-!
# The kernel's check of the grammar's literal tables

The check that `TablesFirstCheck.lean`, `TablesFollowCheck.lean` and
`TablesArmsCheck.lean` have the kernel run over the literals of
`Embedded.lean`: the literal `FIRST_2` table is closed under every lowered
rule, the literal `FOLLOW_2` table under every lowered rule and holds
`SOURCE_END` twice for each start production, and no two arms of one
nonterminal have rows that one pair of tokens can match. `TablesPacked.lean`
proves each part equal to a plain form and what the plain forms say of the
literal tables.

A set of strings of at most two lookahead symbols is five numbers, `w` being
the number of lookahead symbols: whether it holds the empty string; the mask
of its one-symbol strings; its two-symbol strings, `(i, j)` at bit
`w * i + j`; the mask of its one-symbol strings with bit `i` moved to bit
`w * i`; and the mask of the first symbols of its two-symbol strings. The last
two are computed from the first three when a set is read. The check is
written with continuations, each value reduced to a numeral before it is used
again (`forceNat`), since the kernel evaluates an argument again at each of
its uses, and a table is a list the check walks
(`research/investigations/spec-redesign/LEAN-L2.md`, "What the kernel
evaluates").
-/

namespace Kernel.TablesProof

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

/-- Whether a set of the model holds the two-symbol string `(i, j)`. -/
def T2 (f : F2) (i j : Nat) : Bool := (f.two.getD i 0).testBit j

/-- A set of strings of at most two lookahead symbols as numbers: whether it
holds the empty string, the mask of its one-symbol strings, its two-symbol
strings, `(i, j)` at bit `w * i + j`, the one-symbol mask with bit `i` at bit
`w * i`, and the mask of the first symbols of its two-symbol strings. -/
structure PSet where
  eps : Bool
  one : Nat
  two : Nat
  spread : Nat
  heads : Nat

/-- The empty set. -/
def PSet.none : PSet := ⟨false, 0, 0, 0, 0⟩

/-- The set of the empty string. -/
def PSet.epsilon : PSet := ⟨true, 0, 0, 0, 0⟩

/-- The set of the one-symbol string `i`. -/
def PSet.single (w i : Nat) : PSet := ⟨false, 2 ^ i, 0, 2 ^ (w * i), 0⟩

/-- The concatenation of two sets, each string cut to its first two
symbols. -/
def PSet.cat (f g : PSet) : PSet :=
  { eps := f.eps && g.eps
    one := (if f.eps then g.one else 0) ||| (if g.eps then f.one else 0)
    two := f.two ||| (if f.eps then g.two else 0) ||| f.spread * (g.one ||| g.heads)
    spread := (if f.eps then g.spread else 0) ||| (if g.eps then f.spread else 0)
    heads := f.heads ||| (if f.eps then g.heads else 0) |||
      (if (g.one ||| g.heads) == 0 then 0 else f.one) }

/-- `k p`, with each number of `p` reduced first. -/
def forceP {α : Type} (p : PSet) (k : PSet → α) : α :=
  forceBool p.eps fun e => forceNat p.one fun o => forceNat p.two fun t =>
    forceNat p.spread fun s => forceNat p.heads fun h => k ⟨e, o, t, s, h⟩

/-- Row `i` of a set's two-symbol strings: the second symbols of its strings
that begin with `i`. -/
def rowAt (w t i : Nat) : Nat := (t >>> (w * i)) % 2 ^ w

/-- The one-symbol mask `o` with bit `i` moved to bit `w * i`, for the bits
below `n`. -/
def spreadUpTo (w o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => spreadUpTo w o n + (if o.testBit n then 2 ^ (w * n) else 0)

/-- `acc` with bit `i` set for each nonzero row `i` below `n`. -/
def headsGo (w t : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => forceNat (if rowAt w t n == 0 then acc else acc ||| 2 ^ n) (headsGo w t n)

/-- The set three numbers stand for, its two helper numbers computed. -/
def mkPSet (w e o t : Nat) : PSet := ⟨e != 0, o, t, spreadUpTo w o w, headsGo w t w 0⟩

/-- Whether a set's strings are of symbols below `w`. -/
def ranged (w : Nat) (p : PSet) : Bool := decide (p.one < 2 ^ w) && decide (p.two < 2 ^ (w * w))

/-- The sets a list of numbers holds, three numbers for each. -/
def unpackL (w : Nat) : List Nat → List PSet
  | e :: o :: t :: rest => mkPSet w e o t :: unpackL w rest
  | _ => []

/-- `k (unpackL w l)`. -/
def unpackK {α : Type} (w : Nat) : List Nat → (List PSet → α) → α
  | e :: o :: t :: rest, k => unpackK w rest fun ps => forceP (mkPSet w e o t) fun p => k (p :: ps)
  | _, k => k []

/-- `k (tbl.getD i PSet.none)`. -/
def getK {α : Type} : List PSet → Nat → (PSet → α) → α
  | [], _, k => k PSet.none
  | p :: _, 0, k => k p
  | _ :: ps, i + 1, k => getK ps i k

/-- The set of a symbol: `2 * i` is the terminal `i`, `2 * a + 1` the
nonterminal `a`. -/
def symP (w : Nat) (tbl : List PSet) (s : Nat) : PSet :=
  if s % 2 == 0 then PSet.single w (s / 2) else tbl.getD (s / 2) PSet.none

/-- `k (symP w tbl s)`. -/
def symK {α : Type} (w : Nat) (tbl : List PSet) (s : Nat) (k : PSet → α) : α :=
  if s % 2 == 0 then forceP (PSet.single w (s / 2)) k else getK tbl (s / 2) k

/-- The set of a sequence of symbols. -/
def seqP (w : Nat) (tbl : List PSet) : List Nat → PSet
  | [] => PSet.epsilon
  | s :: rest => (symP w tbl s).cat (seqP w tbl rest)

/-- `k (seqP w tbl l)`. -/
def seqK {α : Type} (w : Nat) (tbl : List PSet) : List Nat → (PSet → α) → α
  | [], k => k PSet.epsilon
  | s :: rest, k => seqK w tbl rest fun g => symK w tbl s fun f => forceP (f.cat g) k

/-- Whether every string of the first set is one of the second. -/
def subP (x y : PSet) : Bool :=
  (!x.eps || y.eps) && (x.one ||| y.one) == y.one && (x.two ||| y.two) == y.two

/-- `k (xs.take n) (xs.drop n)`. -/
def takeK {α : Type} : Nat → List Nat → (List Nat → List Nat → α) → α
  | 0, xs, k => k [] xs
  | _ + 1, [], k => k [] []
  | n + 1, x :: xs, k => takeK n xs fun ys rest => k (x :: ys) rest

/-- The rules a list of numbers holds, each its left side and its right
side's symbols as numbers, as `decodeRules` reads them. -/
def rawRules : Nat → List Nat → List (Nat × List Nat)
  | fuel + 1, a :: len :: rest => (a, rest.take len) :: rawRules fuel (rest.drop len)
  | _, _ => []

/-- `k (rawRules fuel l)`. -/
def rulesK {α : Type} : Nat → List Nat → (List (Nat × List Nat) → α) → α
  | fuel + 1, a :: len :: rest, k =>
    takeK len rest fun syms rest' => rulesK fuel rest' fun rs => k ((a, syms) :: rs)
  | _, _, k => k []

/-- The last lookahead symbol is reserved for the end of a source. -/
def rulesRanged (w nNt : Nat) (rules : List (Nat × List Nat)) : Bool :=
  rules.all fun r => decide (r.1 < nNt) && r.2.all fun s =>
    if s % 2 == 0 then decide (s / 2 < w - 1) else decide (s / 2 < nNt)

/-! ## `FIRST_2` -/

/-- Whether `FIRST_2` of each rule's right side lies in its left side's
set. -/
def firstRulesK (w : Nat) (first : List PSet) : List (Nat × List Nat) → Bool
  | [] => true
  | r :: rs => (seqK w first r.2 fun s => getK first r.1 fun t => subP s t) && firstRulesK w first rs

/-- The check of the literal `FIRST_2` table: the rules' symbols and the
table's strings are in range, and the table is closed under every rule. -/
def checkFirst (w nNt : Nat) (rulesL firstL : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => unpackK w firstL fun first =>
      firstL.length == 3 * nNt && rulesRanged w nNt rules &&
        first.all (ranged w) && firstRulesK w first rules

/-! ## `FOLLOW_2` -/

/-- The checks of one right side from its end: at each nonterminal, what
follows it, then `fa`, lies in its own set; `k` takes the set of the whole
right side. -/
def followRuleK (w : Nat) (first follow : List PSet) (fa : PSet) : List Nat → (PSet → Bool) → Bool
  | [], k => k PSet.epsilon
  | s :: rest, k =>
    followRuleK w first follow fa rest fun g =>
      (s % 2 == 0 || getK follow (s / 2) fun fb => forceP (g.cat fa) fun c => subP c fb) &&
        symK w first s fun f => forceP (f.cat g) k

/-- Whether every rule's right side meets `followRuleK`'s checks under its
left side's set. -/
def followRulesK (w : Nat) (first follow : List PSet) : List (Nat × List Nat) → Bool
  | [] => true
  | r :: rs =>
    (getK follow r.1 fun fa => followRuleK w first follow fa r.2 fun _ => true) &&
      followRulesK w first follow rs

/-- Whether each start production's set holds `SOURCE_END` twice, the last
symbol being `SOURCE_END`. -/
def startsK (w : Nat) (follow : List PSet) : List Nat → Bool
  | [] => true
  | s :: rest => (getK follow s fun f => f.two.testBit (w * (w - 1) + (w - 1))) && startsK w follow rest

/-- The check of the literal `FOLLOW_2` table: its strings are in range, it
holds `SOURCE_END` twice for each start production, and it is closed under
every rule, given the literal `FIRST_2` table. -/
def checkFollow (w nNt : Nat) (rulesL firstL followL starts : List Nat) : Bool :=
  forceNat w fun w => forceNat nNt fun nNt =>
    rulesK rulesL.length rulesL fun rules => unpackK w firstL fun first => unpackK w followL fun follow =>
      followL.length == 3 * nNt && starts.all (fun s => decide (s < nNt)) &&
        follow.all (ranged w) && startsK w follow starts && followRulesK w first follow rules

/-! ## The arms -/

/-- The pairs of a flat list. -/
def flatPairs : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: flatPairs rest
  | _ => []

/-- Each pair of distinct lookahead symbols that overlap, as a flat list:
`(a, b)` where bit `b` of `a`'s overlap mask is set. It is computed as this
file is elaborated and trusted for nothing: `ovK` checks that it holds every
such pair of the literal masks. -/
def extraNats : List Nat :=
  nats% (List.range nLaLit).flatMap fun a =>
    ((List.range nLaLit).filter fun b => b != a && (overlapLit.getD a 0).testBit b).flatMap fun b => [a, b]

/-- Bit `a` and bit `b` of each pair `(a, b)` of `extra`. -/
def extraMask (extra : List (Nat × Nat)) (a : Nat) : Nat :=
  extra.foldl (fun m p => m ||| (if p.1 == a then 2 ^ p.2 else 0)) (2 ^ a)

/-- Whether each mask of `ov`, the first being of symbol `a`, holds only its
own symbol and the symbols `extra` pairs with it. -/
def ovK (extra : List (Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | a, m :: ms => forceNat (extraMask extra a) (fun mk => (m ||| mk) == mk) && ovK extra (a + 1) ms

/-- `acc` with bit `w * i` set for each `i` below `n`. -/
def colMaskGo (w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => forceNat (acc ||| 2 ^ (w * n)) (colMaskGo w n)

/-- A set of two-symbol strings with each string `(b, d)` also at every
`(a, c)` such that `a` is `b` or `extra` pairs `a` with `b`, and `c` is `d`
or `extra` pairs `c` with `d`; `cm` has bit `w * i` set for each `i` below
`w`. -/
def widenP (w cm : Nat) (extra : List (Nat × Nat)) (y : Nat) : Nat :=
  forceNat (extra.foldl (fun acc cd => acc ||| (((y >>> cd.2) &&& cm) <<< cd.1)) y) fun z =>
    extra.foldl (fun acc ab => acc ||| (((z >>> (w * ab.2)) % 2 ^ w) <<< (w * ab.1))) z

/-- Whether no rule's rows, widened, meet the rows of an earlier rule of the
same left side: `prev` holds each earlier rule's left side and rows. -/
def armsK (w cm : Nat) (extra : List (Nat × Nat)) (first follow : List PSet) :
    List (Nat × List Nat) → List (Nat × Nat) → Bool
  | [], _ => true
  | r :: rs, prev =>
    seqK w first r.2 fun s => getK follow r.1 fun fa => forceNat (s.cat fa).two fun x =>
      forceNat (widenP w cm extra x) fun xw =>
        prev.all (fun p => p.1 != r.1 || p.2 &&& xw == 0) &&
          armsK w cm extra first follow rs ((r.1, x) :: prev)

/-- The check of the arms: the overlap pairs `extraL` cover the literal
overlap masks, and no two arms of one nonterminal have `SELECT_2` rows,
computed from the literal tables, that one pair of tokens can match. -/
def checkArms (w : Nat) (rulesL firstL followL ov extraL : List Nat) : Bool :=
  forceNat w fun w => forceNat (colMaskGo w w 0) fun cm =>
    rulesK rulesL.length rulesL fun rules => unpackK w firstL fun first => unpackK w followL fun follow =>
      extraL.all (fun i => decide (i < w)) && ovK (flatPairs extraL) 0 ov &&
        armsK w cm (flatPairs extraL) first follow rules []

end Kernel.TablesProof
