module

public import Whitefoot.Terminals

/-!
# The strong-LL(2) analysis of the grammar (GRAM-1)

The EBNF of each production is lowered to plain productions: each source
decision (a `|`, `?`, `*`, or the continuation of `+`) becomes a nonterminal
of its own, named by its production and the child-index path from that
production's root, whose alternatives are its arms in source order, a
consuming arm before an exit arm [GRAM-1]. `FIRST_2`, `FOLLOW_2` and
`SELECT_2` are computed over the lowered grammar, the end of a segment or
record counting as the terminal `SOURCE_END`.

A set of strings of at most two terminals is kept as bit masks over the
terminal indices: whether it holds the empty string, the mask of its
one-terminal strings, and for each first terminal the mask of the second
terminals of its two-terminal strings.
-/

@[expose] public section


namespace Kernel

/-- A symbol of the lowered grammar. -/
inductive GramSym where
  | t (term : Terminal)
  | n (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- A lowered production: its left side and one alternative. -/
structure Rule where
  lhs : String
  rhs : List GramSym
  deriving Repr, Inhabited

-- spec GRAM-1 b3d1d3a822dc937b
/-- The name of a source decision: its production, then the zero-based EBNF
child-index path from the production's root [GRAM-1]. The production's
ordinal by first definition and its name identify it alike. -/
def decisionName (prod : String) (path : List Nat) : String :=
  prod ++ "#" ++ ".".intercalate (path.map toString)

/-- Whether a lowered nonterminal is a production of the grammar rather than
a source decision; a decision's name holds `#`. -/
def isProductionName (name : String) : Bool := !name.toList.contains '#'

mutual
-- spec GRAM-1 b3d1d3a822dc937b
/-- Lower one EBNF node at a child-index path of a production: the symbols
it contributes to its parent's sequence and the rules of the decisions it
holds. -/
def lowerE (prod : String) (path : List Nat) : Ebnf → List GramSym × List Rule
  | .term x => ([.t x], [])
  | .ref m => ([.n m], [])
  | .seq xs => lowerSeq prod path 0 xs
  | .alt xs =>
    let nm := decisionName prod path
    let r := lowerAlts prod path 0 xs
    ([.n nm], r.2 ++ r.1.map fun a => ({ lhs := nm, rhs := a } : Rule))
  | .opt x =>
    let nm := decisionName prod path
    let r := lowerE prod (path ++ [0]) x
    ([.n nm], r.2 ++ [{ lhs := nm, rhs := r.1 }, { lhs := nm, rhs := [] }])
  | .star x =>
    let nm := decisionName prod path
    let r := lowerE prod (path ++ [0]) x
    ([.n nm], r.2 ++ [{ lhs := nm, rhs := r.1 ++ [.n nm] }, { lhs := nm, rhs := [] }])
  | .plus x =>
    let nm := decisionName prod path
    let r := lowerE prod (path ++ [0]) x
    (r.1 ++ [.n nm], r.2 ++ [{ lhs := nm, rhs := r.1 ++ [.n nm] }, { lhs := nm, rhs := [] }])

/-- Lower the children of a sequence from child index `i`. -/
def lowerSeq (prod : String) (path : List Nat) (i : Nat) : List Ebnf → List GramSym × List Rule
  | [] => ([], [])
  | x :: xs =>
    let a := lowerE prod (path ++ [i]) x
    let b := lowerSeq prod path (i + 1) xs
    (a.1 ++ b.1, a.2 ++ b.2)

/-- Lower the arms of a choice from child index `i`. -/
def lowerAlts (prod : String) (path : List Nat) (i : Nat) : List Ebnf → List (List GramSym) × List Rule
  | [] => ([], [])
  | x :: xs =>
    let a := lowerE prod (path ++ [i]) x
    let b := lowerAlts prod path (i + 1) xs
    (a.1 :: b.1, a.2 ++ b.2)
end

/-- The lowered rules of one production: the production's own rule first. -/
def lowerProduction (p : Production) : List Rule :=
  let r := lowerE p.name [] p.rhs
  { lhs := p.name, rhs := r.1 } :: r.2

/-- The lowered grammar. -/
def bnf : List Rule := grammar.flatMap lowerProduction

/-- Every terminal predicate the grammar writes, each once, in order of first
occurrence. -/
def grammarTerms : List Terminal :=
  (bnf.flatMap fun r => r.rhs.filterMap fun
    | .t x => some x
    | .n _ => none).eraseDups

/-- The position of a value in a list, or the list's length. -/
def listIndex {α : Type} [BEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else listIndex x ys + 1

/-- The number of lookahead symbols: every terminal predicate, then
`SOURCE_END`. -/
def nLa : Nat := grammarTerms.length + 1

/-- The index of `SOURCE_END`. -/
def eofIndex : Nat := grammarTerms.length

/-- The index of a terminal predicate. -/
def termIndex (x : Terminal) : Nat := listIndex x grammarTerms

/-- Every nonterminal of the lowered grammar, each once. -/
def ntNames : List String := (bnf.map (·.lhs)).eraseDups

/-- A symbol of the lowered grammar by index. -/
inductive ISym where
  | t (i : Nat)
  | n (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The index of a nonterminal. -/
def ntIndex (name : String) : Nat := listIndex name ntNames

/-- A lowered rule by index. -/
def indexRule (r : Rule) : Nat × List ISym :=
  (ntIndex r.lhs, r.rhs.map fun
    | .t x => .t (termIndex x)
    | .n m => .n (ntIndex m))

/-- The lowered rules by index, in order. -/
def iRules : Array (Nat × List ISym) := (bnf.map indexRule).toArray

/-- The mask of one index. -/
def bit (i : Nat) : Nat := 1 <<< i

/-- A set of strings of at most two lookahead symbols. -/
structure F2 where
  eps : Bool
  one : Nat
  two : Array Nat
  deriving BEq, Inhabited, Repr

/-- The empty set. -/
def F2.empty : F2 := { eps := false, one := 0, two := Array.replicate nLa 0 }

/-- The set of the empty string. -/
def F2.epsilon : F2 := { F2.empty with eps := true }

/-- The set of one string of one symbol. -/
def F2.single (i : Nat) : F2 := { F2.empty with one := bit i }

/-- The mask of the first symbols of the set's nonempty strings. -/
def F2.firsts (f : F2) : Nat :=
  (List.range nLa).foldl (fun m i => if f.two.getD i 0 != 0 then m ||| bit i else m) f.one

/-- Element-wise or of two masks arrays. -/
def orArrays (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := nLa) fun i => a.getD i.val 0 ||| b.getD i.val 0

/-- The union of two sets. -/
def F2.union (f g : F2) : F2 :=
  { eps := f.eps || g.eps, one := f.one ||| g.one, two := orArrays f.two g.two }

/-- The concatenation of two sets, each string cut to its first two
symbols. -/
def F2.cat (f g : F2) : F2 :=
  let gFirst := g.firsts
  { eps := f.eps && g.eps,
    one := (if f.eps then g.one else 0) ||| (if g.eps then f.one else 0),
    two := Array.ofFn (n := nLa) fun i =>
      f.two.getD i.val 0 |||
      (if f.eps then g.two.getD i.val 0 else 0) |||
      (if Nat.testBit f.one i.val then gFirst else 0) }

/-- The set of a symbol under a table of the nonterminals' sets. -/
def symSet (tbl : Array F2) : ISym → F2
  | .t i => F2.single i
  | .n a => tbl.getD a F2.empty

/-- The set of a sequence of symbols under a table. -/
def seqSet (tbl : Array F2) : List ISym → F2
  | [] => F2.epsilon
  | s :: rest => (symSet tbl s).cat (seqSet tbl rest)

/-- Repeat a step until it changes nothing, or `none` when the fuel runs
out first. -/
def fixpoint (step : Array F2 → Array F2) : Nat → Array F2 → Option (Array F2)
  | 0, _ => none
  | fuel + 1, x =>
    let y := step x
    if y == x then some x else fixpoint step fuel y

/-- One round of the `FIRST_2` computation. -/
def firstStep (tbl : Array F2) : Array F2 :=
  iRules.foldl (fun acc (a, rhs) => acc.modify a fun f => f.union (seqSet acc rhs)) tbl

/-- The fuel of the `FIRST_2` and `FOLLOW_2` computations: the height of a
table, the number of strings its sets can hold (the empty string, every
one-symbol and every two-symbol string, for each nonterminal), plus one. A
round that changes a table adds a string to it and none takes one away, so a
computation settles within that many rounds, and the last round sees that
nothing changes. -/
def tableFuel : Nat := ntNames.length * (1 + nLa + nLa * nLa) + 1

-- spec GRAM-1 ec2d66ccfd8190e3
/-- `FIRST_2` of every nonterminal, or `none` when it does not settle. -/
def first2? : Option (Array F2) :=
  fixpoint firstStep tableFuel (Array.replicate ntNames.length F2.empty)

/-- `FIRST_2` of every nonterminal; empty sets when it does not settle. -/
def first2 : Array F2 := first2?.getD (Array.replicate ntNames.length F2.empty)

/-- The start productions: a source record and its segments derive
`program`, a graph record `graph_file` and its segments `graph_segment`
[GRAM-2]. -/
def startNames : List String := ["program", "graph_file", "graph_segment"]

/-- The suffixes of a list, each with the element before it. -/
def splits {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: splits xs

/-- One round of the `FOLLOW_2` computation. -/
def followStep (tbl : Array F2) : Array F2 :=
  iRules.foldl (fun acc (a, rhs) =>
    (splits rhs).foldl (fun acc2 (s, rest) =>
      match s with
      | .t _ => acc2
      | .n b => acc2.modify b fun f => f.union ((seqSet first2 rest).cat (acc2.getD a F2.empty)))
      acc) tbl

/-- The `FOLLOW_2` set of a start production: `SOURCE_END` twice. -/
def endEnd : F2 :=
  { F2.empty with two := (Array.replicate nLa 0).set! eofIndex (bit eofIndex) }

-- spec GRAM-1 ec2d66ccfd8190e3
/-- `FOLLOW_2` of every nonterminal, padded with `SOURCE_END`, or `none`
when it does not settle. -/
def follow2? : Option (Array F2) :=
  let init := startNames.foldl (fun acc s => acc.set! (ntIndex s) endEnd)
    (Array.replicate ntNames.length F2.empty)
  fixpoint followStep tableFuel init

/-- `FOLLOW_2` of every nonterminal; empty sets when it does not settle. -/
def follow2 : Array F2 := follow2?.getD (Array.replicate ntNames.length F2.empty)

-- spec GRAM-1 ec2d66ccfd8190e3
-- spec GRAM-1 b3d1d3a822dc937b
/-- The `SELECT_2` rows of a lowered rule: its `FIRST_2` followed by its left
side's `FOLLOW_2`, every row two symbols long. -/
def select2 (a : Nat) (rhs : List ISym) : Array Nat :=
  ((seqSet first2 rhs).cat (follow2.getD a F2.empty)).two

/-- Each nonterminal's arms: each lowered rule of it with its `SELECT_2`
rows, in source order. -/
def arms : Array (List (List ISym × Array Nat)) :=
  iRules.foldl (fun acc (a, rhs) => acc.modify a fun l => l ++ [(rhs, select2 a rhs)])
    (Array.replicate ntNames.length [])

/-- The terminal predicates of the grammar by index, `SOURCE_END` excluded. -/
def termsArray : Array Terminal := grammarTerms.toArray

-- spec GRAM-1 b6827a7eb1261cb3
-- spec GRAM-1 d52277df76464631
/-- Whether two lookahead symbols can match one token: equal symbols; a fixed
atom and an external predicate that the atom's one raw formed token
satisfies, as `"unit"` and `literal`. Distinct external predicates admit
disjoint shapes or spellings, and distinct fixed atoms distinct bytes. -/
def laOverlap (i j : Nat) : Bool :=
  if i == j then true
  else if i == eofIndex || j == eofIndex then false
  else
    let fixedSat := fun (s : String) (e : Terminal) =>
      match formSegment 0 (bytesOf s) with
      | .ok [tok] => satisfies tok e
      | _ => false
    match termsArray.getD i default, termsArray.getD j default with
    | .fixed a, .fixed b => a == b
    | .fixed a, e => fixedSat a e
    | e, .fixed b => fixedSat b e
    | _, _ => false

/-- For each lookahead symbol, the mask of the symbols it overlaps. -/
def overlapMasks : Array Nat :=
  Array.ofFn (n := nLa) fun i =>
    (List.range nLa).foldl (fun m j => if laOverlap i.val j then m ||| bit j else m) 0

/-- The symbols of a mask. -/
def maskIndices (m : Nat) : List Nat := (List.range nLa).filter (Nat.testBit m ·)

/-- A mask widened by every symbol that overlaps one of its own. -/
def widen (m : Nat) : Nat := (maskIndices m).foldl (fun acc i => acc ||| overlapMasks.getD i 0) 0

/-- Whether two arms' `SELECT_2` rows share a two-symbol lookahead that one
pair of tokens can match. -/
def rowsMeet (x y : Array Nat) : Bool :=
  (List.range nLa).any fun a =>
    let xa := x.getD a 0
    xa != 0 && (maskIndices (overlapMasks.getD a 0)).any fun b =>
      (widen xa &&& y.getD b 0) != 0

/-- The pairs of distinct elements of a list, in order. -/
def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

/-- The elements of a list with their positions. -/
def numbered {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs

/-- Each decision whose arms share a `SELECT_2` row, with the arms' indices. -/
def conflicts : List (String × Nat × Nat) :=
  (List.range ntNames.length).flatMap fun a =>
    (pairsOf (numbered (arms.getD a []))).filterMap fun (x, y) =>
      if rowsMeet x.2.2 y.2.2 then some (ntNames.getD a "", x.1, y.1) else none

-- spec GRAM-1 ec2d66ccfd8190e3
/-- Whether the grammar is strong LL(2): `FIRST_2` and `FOLLOW_2` settle,
every nonterminal is defined, and no decision has two arms whose `SELECT_2`
rows one pair of tokens can match [GRAM-1]. -/
def strongLL2 : Bool :=
  first2?.isSome && follow2?.isSome &&
    (bnf.all fun r => r.rhs.all fun
      | .n m => ntNames.contains m
      | .t _ => true) &&
    conflicts.isEmpty

end Kernel
