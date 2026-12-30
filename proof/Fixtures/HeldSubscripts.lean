import Fixtures.DeclaredPlaces
import Whitefoot.RowExpressions
import Whitefoot.StateReading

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

abbrev Choice := Source → Tree → Option Nat

def reading (pick : Choice) : RowParams :=
  { DeclaredPlaces.params with subscript := fun src s => (pick src s).map cell }

/-- A reading that looks a step up by its bracket. -/
def bracket : Choice := fun src s => do
  let t ← s.tokens.head?
  (brackets src).findIdx? (· == t.start)

def byBracket := reading bracket

/-- A reading that looks at the offset too, and takes a held one for another place's. -/
def offset : Choice := fun src s =>
  if s.tokens.any (·.text == "#held0") then some 5 else bracket src s

def byOffset := reading offset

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
private def mixedChoice : Choice := fun src s =>
  if (s.tokens.any (·.text == "#held0")) && (s.tokens.any (·.text == "hi")) then some 5
  else bracket src s

private def mixedCell := reading mixedChoice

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

/-! ## A part move in each item of a staged return -/

private def staged := DeclaredPlaces.program (String.intercalate "\n" [
  "nocopy struct Token { number: u64; }",
  "nocopy struct Owner { index: u64; part: Token; }",
  "fn f(at: &u64, part: Token) -> n: u64 reads(at) { return at^ +wrap part.number; }",
  "fn pair() -> (a: u64, b: u64) pure {",
  "  let v = array_filled::<u64, 4>(value: 7_u64);",
  "  let w = array_filled::<u64, 8>(value: 8_u64);",
  "  let x = Token(number: 1_u64);",
  "  let y = Token(number: 2_u64);",
  "  let s = Owner(index: 0_u64, part: move x);",
  "  let t = Owner(index: 1_u64, part: move y);",
  "  return f(at: &v[s.index], part: move s.part), f(at: &w[t.index], part: move t.part);",
  "}", ""]) ["  let (a, b) = pair();"]

private def stagedPlaces : Option (List String × String) := do
  let src ← sourceOf staged
  let fn ← src.fn? "pair"
  let pi ← posInfo fn [6]
  let prm := DeclaredPlaces.params
  let some (items, 0, false) := listStage? prm src fn.name pi.stmt 0 | none
  guard (items.length == 2)
  let places ← [0, 1].mapM fun i => do
    let e ← items[i]?
    let (callee, _) ← callOf prm src e
    guard (callee.name == "f")
    let m ← partMove? pi.scope (.node "return_stmt" [e])
    let (_, first, false) ← listStage? prm src fn.name pi.stmt (if i == 0 then 0 else 22) | none
    guard (first == i && (DescribeProof.listedExpr pi.scope items first false).isNone)
    let (es, j, true) ← listStage? prm src fn.name pi.stmt (21 + 2 * i) | none
    guard (j == i && afterListed es.length j == (if i == 0 then 22 else 17))
    let expr ← DescribeProof.listedExpr pi.scope es j true
    let [p] := subscripted expr | none
    guard ((subscripted m.stmt).any (·.same p))
    return (p, m.written (placeExpr p))
  let whole ← partMove? pi.scope pi.stmt
  let [_, second] := subscripted whole.stmt | none
  let (_, restored) ← places[1]?
  guard (restored.same (whole.written (placeExpr second)))
  guard ((typedExprs fn).any fun x => x.1 == [6] && x.2.same restored)
  guard (!places.any fun x => x.1.same second)
  guard ((listStage? prm src fn.name pi.stmt 17).isNone)
  return (places.map (tokensOf ·.1), tokensOf second)

#guard stagedPlaces == some (["v [ move #held0 ]", "w [ move #held0 ]"], "w [ move #held2 ]")

/-- Both stages use #held0, but its source changes. Neither a
neighbouring stage nor a whole-list rewrite supplies this occurrence. -/
private def stagedOffsets : Option (List String) := do
  let src ← sourceOf staged
  let fn ← src.fn? "pair"
  let prm := DeclaredPlaces.params
  let [(some 21, a), (some 23, b)] := heldRows prm src fn [6] | none
  let [x] := rowExprs a.stmt | none
  let [y] := rowExprs b.stmt | none
  let recover := fun phase => writtenCallAt prm src fn [6] phase
  guard ((recover 23 x).isNone && (recover 21 y).isNone && (recover 17 y).isNone &&
    (recover 22 y).isNone)
  let pi ← posInfo fn [6]
  let whole ← partMove? pi.scope pi.stmt
  let [_, other] := rowExprs whole.stmt | none
  guard (recover 23 other).isNone
  [(21, x), (23, y)].mapM fun (phase, e) => do
    let written ← recover phase e
    let args ← suppliedOperands prm src "f" written
    let [(0, t)] := borrowOccurrences args | none
    return tokensOf t

#guard stagedOffsets == some ["s . index", "t . index"]

private def exactCall : Option (List (Nat × String)) := do
  let src ← sourceOf run
  let [(fn, pos, m)] := movesOf mixedCell src | none
  let [e] := rowExprs m.stmt | none
  let recover := writtenCallAt mixedCell src fn pos afterPartMove
  let original ← recover e
  let upper := { m with held := m.held.filter (·.1 == "#held1") }
  let mixed := upper.written e
  guard ((m.written mixed).same original && (recover mixed).isNone)
  let [a, b, c] := operandsOf e | none
  guard ((recover (withOperands e [b, a, c])).isNone &&
    (recover (withOperands e [a, c])).isNone)
  let args ← suppliedOperands mixedCell src "use_both" original
  return (borrowOccurrences args).map fun (i, t) => (i, tokensOf t)

#guard exactCall == some [(0, "s . lo"), (0, "s . hi"), (1, "s . index")]

private def stages : Option (List Nat × List (Option Held)) := do
  let src ← sourceOf staged
  let ms := DeclaredPlaces.machines { source := src, params := DeclaredPlaces.params }
  let visits := ms.filterMap fun m => do
    let [([], f)] := readyOf m | none
    guard (f.point.fn == "pair" && f.point.pos == [6])
    return (f.point.phase, [0, 1].map fun i => m.store.get? (listSlot f.act i))
  let (17, slots) ← visits.getLast? | none
  return (visits.map (·.1), slots)

#guard stages == some ([0, 21, 22, 23, 17], [some (.owned (.int 64 false 8)), some (.owned (.int 64 false 10))])

/-! ## Decide the full cell equalities for these readings -/

private def sameCells (pick : Choice) (src : Source) (m : PartMove) : Bool :=
  (heldSteps m).all fun s => pick src (m.written s) == pick src s

private theorem sameCells_iff (pick : Choice) (src : Source) (m : PartMove) :
    sameCells pick src m = true ↔ m.SameCells (reading pick) src := by
  unfold sameCells PartMove.SameCells
  rw [List.all_eq_true]
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  rw [beq_iff_eq]
  constructor
  · exact fun h => congrArg (Option.map cell) h
  · intro h
    have decodes : ∀ x : Option Nat, (x.map cell).map (fun sub => sub.slot 0 0 0) = x := by
      intro x
      cases x <;> simp [cell]
    exact (decodes _).symm.trans ((congrArg (Option.map fun sub : Subscript => sub.slot 0 0 0) h).trans (decodes _))

private def checks (pick : Choice) (src : Source) (fn : SourceFn) : Bool :=
  (fnPositions fn).all fun pos =>
    (heldRows (reading pick) src fn pos).all fun row => sameCells pick src row.2

private theorem checks_iff (pick : Choice) (src : Source) (fn : SourceFn) :
    checks pick src fn = true ↔ HeldCells (reading pick) src fn := by
  simp only [checks, HeldCells, List.all_eq_true, sameCells_iff]

private def accepts (pick : Choice) (program : String) : Option Bool := do
  let src ← sourceOf program
  return src.fns.all (checks pick src)

#guard [elements, run].all fun program =>
  accepts bracket program == some true && accepts mixedChoice program == some true &&
    accepts offset program == some false

private def secondBorrow (held : String) : Choice := fun src s =>
  if bracket src s == some 1 && s.tokens.any (·.text == held) then some 5 else bracket src s

private def stageChecks (pick : Choice) : Option (List (Option Nat × Bool) × Bool) := do
  let src ← sourceOf staged
  let fn ← src.fn? "pair"
  let prm := reading pick
  let [whole] := heldMoves prm src fn [6] 17 | none
  return ((heldRows prm src fn [6]).map fun (ph, m) => (ph, sameCells pick src m), sameCells pick src whole)

#guard stageChecks (secondBorrow "#held2") == some ([(some 21, true), (some 23, true)], false)
#guard stageChecks (secondBorrow "#held0") == some ([(some 21, true), (some 23, false)], true)
#guard accepts (secondBorrow "#held2") staged == some true
#guard accepts (secondBorrow "#held0") staged == some false

-- [REF-1, REF-4] The second bracket belongs to the same borrow. Alter
-- only its held index, leaving the range and the other argument alone.
private def indexedRun := text "at: &u64, other: &u64" "at: &v[s.lo..s.hi][s.index], other: &w[0_u64]"

#guard rowsOf indexedRun == some [
  ("v [ move #held0 .. move #held1 ] [ move #held2 ]", "v [ s . lo .. s . hi ] [ s . index ]"),
  ("w [ 0_u64 ]", "w [ 0_u64 ]")]
#guard accepts bracket indexedRun == some true
#guard accepts (secondBorrow "#held2") indexedRun == some false

end HeldSubscripts
