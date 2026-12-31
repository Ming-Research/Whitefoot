module

public meta import Whitefoot.Analysis
public meta import Whitefoot.Derive
public import Whitefoot.Embed
public import Whitefoot.SyntaxProof.Lowered

/-!
# The lowered grammar and its tables as literal data

The model's own values, evaluated as native code when this file is
elaborated (`nats%`, `strs%`) and inserted as literals, each with the decoder
that reads it back: the lowered rules by index, the nonterminals' names,
which of them are productions, the start productions' indices, the number of
lookahead symbols, the overlap masks, and the `FIRST_2` and `FOLLOW_2`
tables. Nothing here is trusted: `GrammarDataLiteral` states that the
literals are the model's values, `GrammarTablesBounded` that the model's
tables lie below the literal tables, and the kernel checks of the pieces
read the literals (`research/investigations/spec-redesign/LEAN-L2.md`, "The
pieces of the proofs").
-/

@[expose] public section


namespace Kernel

/-- A lowered symbol as a number: `2 * i` the terminal `i`, `2 * a + 1` the
nonterminal `a`. -/
def encodeSym : ISym → Nat
  | .t i => 2 * i
  | .n a => 2 * a + 1

/-- The lowered symbol a number stands for. -/
def decodeSym (s : Nat) : ISym := if s % 2 == 0 then .t (s / 2) else .n (s / 2)

/-- Lowered rules as one list of numbers: each rule's left side, the length
of its right side, and its right side's symbols. -/
def encodeRules (rs : List (Nat × List ISym)) : List Nat :=
  rs.flatMap fun r => r.1 :: r.2.length :: r.2.map encodeSym

/-- The lowered rules a list of numbers holds; each rule takes at least two
numbers, so the list's length bounds them. -/
def decodeRules : Nat → List Nat → List (Nat × List ISym)
  | fuel + 1, a :: len :: rest => (a, (rest.take len).map decodeSym) :: decodeRules fuel (rest.drop len)
  | _, _ => []

/-- A set of strings of at most two lookahead symbols as three numbers, `w`
being the number of lookahead symbols: whether it holds the empty string, the
mask of its one-symbol strings, and its two-symbol strings, `(i, j)` at bit
`w * i + j`. -/
def packF2 (w : Nat) (f : F2) : List Nat :=
  [if f.eps then 1 else 0, f.one, (List.range w).foldl (fun n i => n ||| (f.two.getD i 0 <<< (w * i))) 0]

/-- The set three numbers stand for, `w` being the number of lookahead
symbols. -/
def unpackF2 (w e o t : Nat) : F2 :=
  { eps := e != 0, one := o, two := ((List.range w).map fun i => (t >>> (w * i)) % 2 ^ w).toArray }

/-- The sets a list of numbers holds, three numbers for each. -/
def decodeTable (w : Nat) : List Nat → List F2
  | e :: o :: t :: rest => unpackF2 w e o t :: decodeTable w rest
  | _ => []

/-- The lowered rules by index, as numbers. -/
def rulesNats : List Nat := nats% encodeRules iRules.toList

/-- The lowered rules by index. -/
def rulesLit : List (Nat × List ISym) := decodeRules rulesNats.length rulesNats

/-- The nonterminals' names, by index. -/
def namesLit : List String := strs% ntNames

/-- Which nonterminals are productions, as numbers. -/
def productionsNats : List Nat := nats% ntIsProduction.toList.map fun b => if b then 1 else 0

/-- Which nonterminals are productions rather than decisions, by index. -/
def productionsLit : List Bool := productionsNats.map (· != 0)

/-- The start productions' indices, in the order of `startNames`. -/
def startsLit : List Nat := nats% startNames.map ntIndex

/-- The number of lookahead symbols, as a list of one number. -/
def nLaNats : List Nat := nats% [nLa]

/-- The number of lookahead symbols. -/
def nLaLit : Nat := nLaNats.headD 0

/-- For each lookahead symbol, the mask of the symbols it overlaps. -/
def overlapLit : List Nat := nats% overlapMasks.toList

/-- `FIRST_2` of every nonterminal, three numbers for each. -/
def firstNats : List Nat := nats% first2.toList.flatMap (packF2 nLa)

/-- `FIRST_2` of every nonterminal, by index. -/
def firstLit : List F2 := decodeTable nLaLit firstNats

/-- `FOLLOW_2` of every nonterminal, three numbers for each. -/
def followNats : List Nat := nats% follow2.toList.flatMap (packF2 nLa)

/-- `FOLLOW_2` of every nonterminal, by index. -/
def followLit : List F2 := decodeTable nLaLit followNats

end Kernel
