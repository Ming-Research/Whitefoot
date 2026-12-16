import Whitefoot.SecondCaseState
import Whitefoot.StateAnswers

/-!
# The second whole program as chapter 7 judges it

The program of `SecondCase.lean`, transcribed by hand into the bodies chapter
7 judges (`secondCaseProg`), as the fixtures transcribe their cases
(`Fixtures/OwnershipCases.lean`): every binding of the source, by the name
the construct table and part L8 give it (`binderName`), each place it forms,
each call with the paths its callee's row writes, and each scope its
statements leave. Chapter 7's events have no operation: a node that computes
a value from operands lists them as an aggregate's parts, which the
judgment reads as the node's reads; the value written is the run's
(`Fixtures/SecondCase.lean` gives it). A condition is the Bool binding its
branch tests, a counted loop's test the Bool `%more` its header branches on,
recomputed before each backedge, and `array_filled` the storage value it
returns, in part L4's layout of a storage [WIN-1].

Part L8's states answer the questions chapter 9's judgments ask of these
bodies (`secondCasePr`, by `prOfStates`): a node's state is the state of the
source point the node transcribes (`secondCasePointOf`). The cells chapter 7
reads stand for chapter 6's (L3, #762) (`secondCaseCells`).
`research/investigations/places-and-progress/SECOND-CASE.md` lists each
stand-in with its rule, owner and the points it is used at.
-/

namespace Kernel

namespace SecondCaseBody

/-- A binding's whole value. -/
def cWhole (x : String) : RPlace String := ⟨.binding x, []⟩

/-- Element `i` of the array a reference variable names. -/
def cElem (r : String) (i : Sym) : RPlace String := ⟨.binding r, [.deref, .index "Array<u64>" i]⟩

/-- A bare use of a binding. -/
def cUse (x : String) : Leaf String := .use (cWhole x) .bare

/-- A `u64`. -/
def cU64 (n : Nat) : Owned := .int 64 false n

/-- A node. -/
def cNode (evs : List (Ev String)) (succ : List Nat) (back : Option Nat := none)
    (counted : Option String := none) : Node String :=
  { evs, succ, back, counted }

/-- A storage of four zeros, in part L4's layout: `len`, `cap`, `head` and the
slots [WIN-1]. -/
def cZeros : Owned :=
  .agg false 0 (.full (cU64 4) (.full (cU64 4) (.full (cU64 0)
    (.full (.agg false 0 (Parts.ofList (List.replicate 4 (some (cU64 0))))) .nil))))

/-- L4 reserves names beginning with `%` for the machine (`namesFormed`).
The transcription gives the rows' hidden captures a distinct local name.
Source bindings keep their names [FORM-3]. -/
def localName (r : String) : String := if r.startsWith "%" then "local" ++ r else r

/-- `main`'s bindings. -/
def valuesM : String := binderName "values" [0]
def sumM : String := binderName "sum" [2]
def testM : String := localName (binderName "%test" [3])

/-- `fill`'s bindings. -/
def lowerF : String := localName (binderName "%lower" [0])
def upperF : String := localName (binderName "%upper" [0])
def iF : String := binderName "i" [0, 0]
def moreF : String := localName (binderName "%more" [0])
def vF : String := binderName "v" [0, 0, 0]

/-- `total`'s bindings. -/
def sumT : String := binderName "sum" [0]
def lowerT : String := localName (binderName "%lower" [1])
def upperT : String := localName (binderName "%upper" [1])
def iT : String := binderName "i" [1, 0]
def moreT : String := localName (binderName "%more" [1])
def vT : String := binderName "v" [1, 0, 0]

/-- The captured offset of `fill`'s subscript, read from its loop's binder. -/
def iSymF : Sym := .at 100

/-- The captured offset of `total`'s subscript. -/
def iSymT : Sym := .at 200

end SecondCaseBody

open SecondCaseBody in
/-- The program as chapter 7 judges it: `main` (0), `fill` (1), `total` (2).
In `main`, node 3 computes `sum == 18_u64` into `%test`; in `fill`, node 0
binds the loop's captures, its binder and its first test, node 2 computes
`base +wrap i`, node 3 writes `values^[i]`, node 4 advances `i` and node 5
tests again before the backedge; `total` is laid out alike, node 4 adding
`v` to `sum`. -/
def secondCaseProg : Program String := [
  { locals := [(valuesM, "Array<u64>", .own), (sumM, "u64", .own), (testM, "bool", .own)],
    nodes := [
      cNode [.init valuesM (.leaf (.lit cZeros))] [1],
      cNode [.call 1 [.ref (cWhole valuesM), .own (.lit (cU64 4)), .own (.lit (cU64 3))] [cWhole valuesM] none false] [2],
      cNode [.call 2 [.ref (cWhole valuesM)] [] (some sumM) false] [3],
      cNode [.init testM (.agg false 0 [cUse sumM, .lit (cU64 18)])] [4],
      cNode [.branch (cWhole testM)] [5, 7],
      cNode [.scopeExit [[valuesM, sumM, testM]]] [6],
      cNode [.ret (some (.leaf (.lit (exitStatusValue 0)))) none] [],
      cNode [.scopeExit [[valuesM, sumM, testM]]] [8],
      cNode [.ret (some (.leaf (.lit (exitStatusValue 1)))) none] []] },
  { params := [("values", "Array<u64>", .ref), ("count", "u64", .own), ("base", "u64", .own)],
    locals := [(lowerF, "u64", .own), (upperF, "u64", .own), (iF, "u64", .own), (moreF, "bool", .own),
      (vF, "u64", .own)],
    syms := [(iSymF, iF)],
    row := [⟨.writes, ⟨"values", []⟩⟩],
    nodes := [
      cNode [.init lowerF (.leaf (.lit (cU64 0))), .init upperF (.leaf (cUse "count")), .init iF (.leaf (cUse lowerF)),
        .init moreF (.agg false 0 [cUse iF, cUse upperF])] [1],
      cNode [.branch (cWhole moreF)] [2, 6] none (some iF),
      cNode [.init vF (.agg false 0 [cUse "base", cUse iF])] [3],
      cNode [.assign (cElem "values" iSymF) (.leaf (cUse vF)), .scopeExit []] [4],
      cNode [.assign (cWhole iF) (.agg false 0 [cUse iF]), .scopeExit []] [5],
      cNode [.assign (cWhole moreF) (.agg false 0 [cUse iF, cUse upperF]), .scopeExit [[vF]]] [] (some 1),
      cNode [.scopeExit [[lowerF, upperF, iF, moreF, "count", "base"]]] [7],
      cNode [.ret (some (.leaf (.lit .unit))) none] []] },
  { params := [("values", "Array<u64>", .ref)],
    locals := [(sumT, "u64", .own), (lowerT, "u64", .own), (upperT, "u64", .own), (iT, "u64", .own),
      (moreT, "bool", .own), (vT, "u64", .own)],
    syms := [(iSymT, iT)],
    result := some "u64",
    row := [⟨.reads, ⟨"values", []⟩⟩],
    nodes := [
      cNode [.init sumT (.leaf (.lit (cU64 0)))] [1],
      cNode [.init lowerT (.leaf (.lit (cU64 0))), .init upperT (.leaf (.lit (cU64 4))), .init iT (.leaf (cUse lowerT)),
        .init moreT (.agg false 0 [cUse iT, cUse upperT])] [2],
      cNode [.branch (cWhole moreT)] [3, 7] none (some iT),
      cNode [.init vT (.leaf (.use (cElem "values" iSymT) .bare))] [4],
      cNode [.assign (cWhole sumT) (.agg false 0 [cUse sumT, cUse vT]), .scopeExit []] [5],
      cNode [.assign (cWhole iT) (.agg false 0 [cUse iT]), .scopeExit []] [6],
      cNode [.assign (cWhole moreT) (.agg false 0 [cUse iT, cUse upperT]), .scopeExit [[vT]]] [] (some 2),
      cNode [.scopeExit [[lowerT, upperT, iT, moreT]]] [8],
      cNode [.ret (some (.leaf (cUse sumT))) none] []] }]

/-- The cells chapter 7 reads of the program's types, standing for chapter
6's (L3, #762), with the values the fixtures' table gives these types: the
integers, `unit` and the prelude's `Bool` copy; the exit status is a copy
struct of a `u8`; `Array<u64>` is a copy array of `u64`s whose subscript
selects slot `i` and whose ranges are contiguous [TYPE-12]. -/
def secondCaseCells : TypeCells String where
  copy t := t == "u64" || t == "u8" || t == "unit" || t == "bool" || t == "Status" || t == "Array<u64>"
  drop _ := true
  fields t := if t == "Status" then ["u8"] else []
  variants t := if t == "bool" then [[], []] else []
  elem t := if t == "Array<u64>" then some "u64" else none
  window _ := false
  subscript _ := { injective := true, reads := false, slot := fun _ _ i => i }
  rangeKind t := if t == "Array<u64>" then some .contiguous else none
  pageSize _ := 0
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive t := t == "u64" || t == "u8" || t == "unit"
  releaseAction _ := false
  word := "u64"

/-- The source function of each function of `secondCaseProg`. -/
def secondCaseFnName : Nat → String
  | 0 => "main"
  | 1 => "fill"
  | _ => "total"

/-- The source position each node of `secondCaseProg` transcribes: the
statement whose step the node's events make, a loop's nodes its `for`
statement's. -/
def secondCaseNodePos : Nat → Nat → SPos
  | 0, 0 => [0]
  | 0, 1 => [1]
  | 0, 2 => [2]
  | 0, 3 => [3]
  | 0, 4 => [3]
  | 0, 5 => [3, 0, 0]
  | 0, 6 => [3, 0, 0]
  | 0, _ => [4]
  | 1, 2 => [0, 0, 0]
  | 1, 3 => [0, 0, 1]
  | 1, 6 => [1]
  | 1, 7 => [1]
  | 1, _ => [0]
  | _, 0 => [0]
  | _, 3 => [1, 0, 0]
  | _, 4 => [1, 0, 1]
  | _, 8 => [2]
  | _, _ => [1]

/-- The point of part L8's symbolic code a node of `secondCaseProg` stands
at: the machine point of the statement it transcribes. -/
def secondCasePointOf (pt : Nat × Nat) : SPt :=
  { fn := secondCaseFnName pt.1, pos := secondCaseNodePos pt.1 pt.2 }

/-- The state of the node of a function, among a symbolic code's states. -/
def secondCaseStateIn (states : List (SPt × State secondCaseStateSetting)) (fn j : Nat) :
    Option (State secondCaseStateSetting) :=
  states.lookup (secondCasePointOf (fn, j))

/-- Every point's state of the program's symbolic code. -/
def secondCaseStates : List (SPt × State secondCaseStateSetting) := statesOf secondCaseSym secondCaseDerives

/-- The state of each node of `secondCaseProg`. -/
def secondCaseStateAt : Nat → Nat → Option (State secondCaseStateSetting) := secondCaseStateIn secondCaseStates

-- spec OWN-7 18ea38e63dd9d22d
/-- The answers part L8's states give chapter 9's questions of a source's
transcription, with the stand-in derivation (`prOfStates`). -/
def secondCasePrIn (states : List (SPt × State secondCaseStateSetting)) : Nat → Nat → Query String → Bool :=
  prOfStates secondCaseDerives secondCaseProg (secondCaseStateIn states)

/-- The answers to chapter 9's questions of the program. -/
def secondCasePr : Nat → Nat → Query String → Bool := secondCasePrIn secondCaseStates

/-- The states of the variant without `fill`'s requirement, whose statements
stand where the program's do, so its transcription is the program's. -/
def secondCaseUnboundStates : List (SPt × State secondCaseStateSetting) :=
  statesOf (secondCaseSymOf secondCaseUnboundSource) secondCaseDerives

end Kernel
