import Fixtures.Lowering
import Fixtures.RowsAgainstRealization
import Whitefoot.SecondCaseBodies

/-!
# The construct table's code of the second case against the realization

The second whole program's bodies node for node as the construct table's rows
run them, with the table's names, judged row by row on one execution as the
first case's are (`RowsAgainstRealization.lean`). `SecondCaseBodies.lean`
transcribes the same program for the theorems of its ownership, with a Bool
`#more` its loops branch on, which the table does not make.

The bodies ask whether each subscript is below its array's `len`. The answers
here are all yes, since part L8's states of the program answer for the other
transcription's nodes; the execution's own subscripts are in bounds.
`research/investigations/places-and-progress/SECOND-CASE.md` names what
remains and its owner.
-/

namespace OwnFixture.SecondCaseRows

open Kernel SecondCaseBody

/-- `main`'s hidden places: what `fill` returns, and the two statuses. -/
def filled : String := hiddenName "result0" [1]
def statusThen : String := hiddenName "ret0" [3, 0, 0]
def statusElse : String := hiddenName "ret0" [4]
def fillResult : String := hiddenName "ret0" [1]
def totalResult : String := hiddenName "ret0" [2]

/-- The scopes an edge leaves: one for each binding, the last declared first. -/
def scopes (xs : List String) : Ev String := .scopeExit (xs.map fun x => [x])

/-- `main` (0), `fill` (1) and `total` (2). -/
def bodies : OwnProgram String := [
  { locals := [(valuesM, "Array<u64>", .own), (filled, "unit", .own), (sumM, "u64", .own),
      (statusThen, "Status", .own), (statusElse, "Status", .own)],
    result := some "Status",
    nodes := [
      cNode [.init valuesM (.leaf (.lit cZeros))] [1],
      cNode [.call 1 [.ref (cWhole valuesM), .own (.lit (cU64 4)), .own (.lit (cU64 3))] [cWhole valuesM] (some filled)
        false] [2],
      cNode [scopes [filled]] [3],
      cNode [.call 2 [.ref (cWhole valuesM)] [] (some sumM) false] [4],
      cNode [.branch (cWhole sumM)] [5, 7],
      cNode [.init statusThen (.leaf (.lit (exitStatusValue 0))), scopes [sumM, valuesM]] [6],
      cNode [.ret (some (.leaf (cUse statusThen))) none] [],
      cNode [.init statusElse (.leaf (.lit (exitStatusValue 1))), scopes [sumM, valuesM]] [8],
      cNode [.ret (some (.leaf (cUse statusElse))) none] []] },
  { params := [("values", "Array<u64>", .ref), ("count", "u64", .own), ("base", "u64", .own)],
    locals := [(lowerF, "u64", .own), (upperF, "u64", .own), (iF, "u64", .own), (vF, "u64", .own),
      (fillResult, "unit", .own)],
    syms := [(iSymF, iF)],
    result := some "unit",
    row := [⟨.writes, ⟨"values", []⟩⟩],
    nodes := [
      -- The loop reads its upper endpoint before it writes either capture.
      cNode [.read (cWhole "count"), .init lowerF (.leaf (.lit (cU64 0))), .init upperF (.op "u64" []),
        .init iF (.leaf (cUse lowerF))] [1],
      cNode [.read (cWhole iF), .branch (cWhole upperF)] [2, 5] none (some iF),
      cNode [.init vF (.op "u64" [cUse "base", cUse iF])] [3],
      cNode [.assign (cElem "values" iSymF) (.leaf (cUse vF)), scopes [vF]] [4],
      cNode [.assign (cWhole iF) (.op "u64" [cUse iF]), scopes []] [] (some 1),
      cNode [scopes [iF, upperF, lowerF]] [6],
      cNode [.init fillResult (.leaf (.lit .unit)), scopes ["base", "count", "values"]] [7],
      cNode [.ret (some (.leaf (cUse fillResult))) none] []] },
  { params := [("values", "Array<u64>", .ref)],
    locals := [(sumT, "u64", .own), (lowerT, "u64", .own), (upperT, "u64", .own), (iT, "u64", .own),
      (vT, "u64", .own), (totalResult, "u64", .own)],
    syms := [(iSymT, iT)],
    result := some "u64",
    row := [⟨.reads, ⟨"values", []⟩⟩],
    nodes := [
      cNode [.init sumT (.leaf (.lit (cU64 0)))] [1],
      cNode [.init lowerT (.leaf (.lit (cU64 0))), .init upperT (.leaf (.lit (cU64 4))), .init iT (.leaf (cUse lowerT))]
        [2],
      cNode [.read (cWhole iT), .branch (cWhole upperT)] [3, 6] none (some iT),
      cNode [.init vT (.leaf (.use (cElem "values" iSymT) .bare))] [4],
      cNode [.assign (cWhole sumT) (.op "u64" [cUse sumT, cUse vT]), scopes [vT]] [5],
      cNode [.assign (cWhole iT) (.op "u64" [cUse iT]), scopes []] [] (some 2),
      cNode [scopes [iT, upperT, lowerT]] [7],
      cNode [.init totalResult (.leaf (cUse sumT)), scopes [sumT, "values"]] [8],
      cNode [.ret (some (.leaf (cUse totalResult))) none] []] }]

/-- The node each point of the table's code stands for. -/
def nodes : List (SourcePt × (Nat × Nat)) :=
  let at_ := fun (fn : String) (pos : SPos) (phase : Nat) => ({ fn, pos, phase } : SourcePt)
  [(at_ "main" [0] 0, (0, 0)), (at_ "main" [1] 0, (0, 1)), (at_ "main" [1] discardPhase, (0, 2)),
   (at_ "main" [2] 0, (0, 3)), (at_ "main" [3] 0, (0, 4)), (at_ "main" [3, 0, 0] 0, (0, 5)),
   (at_ "main" [3, 0, 0] 4, (0, 6)), (at_ "main" [4] 0, (0, 7)), (at_ "main" [4] 4, (0, 8)),
   (at_ "fill" [0] 0, (1, 0)), (at_ "fill" [0] 2, (1, 1)), (at_ "fill" [0, 0, 0] 0, (1, 2)),
   (at_ "fill" [0, 0, 1] 0, (1, 3)), (at_ "fill" [0] 3, (1, 4)), (at_ "fill" [0] (leavePhase 1), (1, 5)),
   (at_ "fill" [1] 0, (1, 6)), (at_ "fill" [1] 4, (1, 7)),
   (at_ "total" [0] 0, (2, 0)), (at_ "total" [1] 0, (2, 1)), (at_ "total" [1] 2, (2, 2)),
   (at_ "total" [1, 0, 0] 0, (2, 3)), (at_ "total" [1, 0, 1] 0, (2, 4)), (at_ "total" [1] 3, (2, 5)),
   (at_ "total" [1] (leavePhase 1), (2, 6)), (at_ "total" [2] 0, (2, 7)), (at_ "total" [2] 4, (2, 8))]

/-- The answers to the bodies' questions: each subscript is in bounds. -/
def inBounds (_ _ : Nat) : Query String → Bool
  | .ltLen .. => true
  | _ => false

/-- The value of a captured offset at a frame: what its loop's binder holds. -/
def offsets (m : Machine SourcePt) (f : Frame SourcePt) : Valuation := fun s =>
  match (bodies.flatMap (·.syms)).lookup s with
  | some x =>
    match m.store.get? (Place.binding f.act x) with
    | some (.owned (.int _ _ n)) => n.toNat
    | _ => s.own
  | none => s.own

def rowNodes : RowNodes where
  cells := secondCaseCells
  prog := bodies
  nodeOf p := (nodes.find? (·.1 == p)).map (·.2)
  answers := inBounds
  values := offsets

-- The bodies meet what the relation asks of the program alone.
#eval expectEq "the second case's bodies" (staticPremises secondCaseCells inBounds bodies) true

-- What the rows of the second case fail of their nodes, each with the item
-- that owns it in SECOND-CASE.md.
#eval expectEq "the second case's rows against their nodes" (codeDifferences rowNodes secondCaseCode {}) []

-- The same code with an assignment's release left out fails at its
-- assignments, so the comparison sees a wrong row.
#eval expectEq "an assignment with no release" ((codeDifferences rowNodes
    { secondCaseCode with params := { secondCaseParams with displaced := fun _ _ _ => some .vacant } } {}).map (·.1))
  ["fill [0, 0, 1] 0", "fill [0] 3", "total [1, 0, 1] 0", "total [1] 3"]

end OwnFixture.SecondCaseRows
