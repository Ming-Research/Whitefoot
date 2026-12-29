import Fixtures.DeclaredPlaces

/-!
# The subscripts a statement's second row reads from held values

A statement that moves a part out of a binding evaluates its operands first, and its
second row reads their values. A borrow keeps its place there, so its subscripts and
endpoints are moves of the held values (`holdOperand`). `PlacesRead.heldCells` asks that
the rows give such a step the cell of the step the source writes.

A reading that tells steps apart by where their brackets stand has that, with another
cell at each bracket. One that looks at the offset does not.
-/

namespace HeldSubscripts

open Kernel

/-! ## The programs -/

/-- A call that borrows what `borrows` does and takes a part of `s`. -/
def text (params borrows : String) : String :=
  DeclaredPlaces.program ("nocopy struct Token {\n  number: u64;\n}\n\n" ++
    "nocopy struct Slip {\n  index: u64;\n  lo: u64;\n  hi: u64;\n  part: Token;\n}\n\n" ++
    "fn use_both(" ++ params ++ ", part: Token) -> r: unit pure {\n  return unit;\n}\n\n") [
    "  let v = array_filled::<u64, 4>(value: 7_u64);",
    "  let w = array_filled::<u64, 8>(value: 7_u64);",
    "  let t = Token(number: 1_u64);",
    "  let s = Slip(index: 0_u64, lo: 1_u64, hi: 3_u64, part: move t);",
    "  use_both(" ++ borrows ++ ", part: move s.part);"]

def elements : String := text "at: &u64, other: &u64" "at: &v[s.index], other: &w[s.lo]"
def run : String := text "at: &[u64], other: &u64" "at: &v[s.lo..s.hi], other: &w[s.index]"

/-! ## The second rows -/

def tokensOf (t : Tree) : String := " ".intercalate (t.tokens.map (·.text))

/-- The places in a tree that select an element or a run. -/
def subscripted (t : Tree) : List Tree :=
  t.own.filter fun p => p.prod == "place" && (p.kids.drop 1).any fun s => s.tokens.head?.any (·.text == "[")

/-- The functions of a program with the positions of their statements and the part moves there. -/
def movesOf (prm : RowParams) (src : Source) : List (SourceFn × SPos × PartMove) :=
  src.fns.flatMap fun f => (fnPositions f).flatMap fun pos =>
    (heldMoves prm src f pos afterPartMove).map (f, pos, ·)

/-- The subscripted places of the second rows whose place in the source the source types, with
that place. -/
def pairs (prm : RowParams) (src : Source) : List (Tree × Tree) :=
  (movesOf prm src).flatMap fun (f, pos, m) => (subscripted m.stmt).filterMap fun p =>
    if (typedExprs f).any (fun x => x.1 == pos && x.2.same (m.written (placeExpr p))) then some (p, m.written p) else none

def sourceOf (text : String) : Option Source := (DeclaredPlaces.treeOf text).map readSource

def rowsOf (text : String) : Option (List (String × String)) :=
  (sourceOf text).map fun src => (pairs DeclaredPlaces.params src).map fun (p, w) => (tokensOf p, tokensOf w)

#guard rowsOf elements == some [("v [ move #held0 ]", "v [ s . index ]"), ("w [ move #held1 ]", "w [ s . lo ]")]
#guard rowsOf run ==
  some [("v [ move #held0 .. move #held1 ]", "v [ s . lo .. s . hi ]"), ("w [ move #held2 ]", "w [ s . index ]")]

/-! ## The cells -/

/-- A cell of its own for each number. -/
def cell (k : Nat) : Subscript := ⟨true, false, fun _ _ i => i + k⟩

/-- Where the brackets of the source's subscripts stand. -/
def brackets (src : Source) : List Nat :=
  ((src.fns.flatMap fun f => (statementsOf f).flatMap fun (_, s) => subscripted s.stmt).flatMap fun p =>
    (p.kids.drop 1).filterMap fun s => (s.tokens.head?.filter (·.text == "[")).map (·.start)).eraseDups

/-- A reading that looks a step up by its bracket. -/
def byBracket : RowParams :=
  { DeclaredPlaces.params with
    subscript := fun src s => do
      let t ← s.tokens.head?
      let k ← (brackets src).findIdx? (· == t.start)
      return cell k }

/-- A reading that looks at the offset too, and takes a held one for another place's. -/
def byOffset : RowParams :=
  { DeclaredPlaces.params with
    subscript := fun src s =>
      if s.tokens.any (·.text == "#held0") then some (cell 5) else byBracket.subscript src s }

/-- The slot of the first element by the cells of a place's steps. -/
def firstSlots (prm : RowParams) (src : Source) (p : Tree) : List (Option Nat) :=
  (p.kids.drop 1).map fun s => (prm.subscript src s).map fun c => c.slot 0 0 0

/-- The slots at the steps of each place of the second rows, and at those of its place in the source. -/
def slotsOf (prm : RowParams) (text : String) : Option (List (List (Option Nat) × List (Option Nat))) :=
  (sourceOf text).map fun src => (pairs prm src).map fun (p, w) => (firstSlots prm src p, firstSlots prm src w)

-- Two brackets have two cells, and a step over held values has its bracket's.
#guard slotsOf byBracket elements == some [([some 0], [some 0]), ([some 1], [some 1])]
#guard slotsOf byBracket run == some [([some 0], [some 0]), ([some 1], [some 1])]
-- The control: the same step has another cell where its offset is held.
#guard slotsOf byOffset elements == some [([some 5], [some 0]), ([some 1], [some 1])]
#guard slotsOf byOffset run == some [([some 5], [some 0]), ([some 1], [some 1])]

/-! ## What restoring the written tree tells us -/

/-- Only a range with its lower endpoint held and its upper endpoint
still written gets a different cell. -/
private def mixedCell : RowParams :=
  { byBracket with
    subscript := fun src s =>
      if (s.tokens.any (·.text == "#held0")) && (s.tokens.any (·.text == "hi")) then some (cell 5)
      else byBracket.subscript src s }

/-- Restoring just the upper endpoint gives another preimage of the
typed source place. It does not occur in the generated second row. -/
private def mixedPlace : Option (String × List (Option Nat) × List (Option Nat)) := do
  let src ← sourceOf run
  let [(f, pos, m)] := movesOf mixedCell src | none
  let [p, _] := subscripted m.stmt | none
  let upper := { m with held := m.held.filter (·.1 == "#held1") }
  let mixed := upper.written p
  guard (!(subscripted m.stmt).any (·.same mixed))
  guard ((m.written (placeExpr mixed)).same (m.written (placeExpr p)))
  guard ((typedExprs f).any fun x => x.1 == pos && x.2.same (m.written (placeExpr mixed)))
  return (tokensOf mixed, firstSlots mixedCell src mixed, firstSlots mixedCell src (m.written mixed))

#guard slotsOf mixedCell run == some [([some 0], [some 0]), ([some 1], [some 1])]
#guard mixedPlace == some ("v [ move #held0 .. s . hi ]", [some 5], [some 0])

end HeldSubscripts
