import Whitefoot.CallPlacesProof
import Whitefoot.CallOperands
import Fixtures.Concurrency
import Fixtures.WriteActs

/-! # Positions and multiplicities of actual effects -/

namespace ActualPlaces

open Kernel Kernel.CallPlaces Probe.Calls

def entries : List (String × RowRegion) :=
  [("a", { path := [.field "f", .payload "Some" "v", .index "i"] }),
   ("a", { path := [], selection := .interval "i" "j" }),
   ("a", { path := [], selection := .page "i", suffix := [.index "j"] }),
   ("a", { path := [], selection := .segment "j" }),
   ("a", { path := [], selection := .measure "len" }),
   ("a", { path := [], selection := .window "last" }),
   ("a", { path := [], selection := .window "next" })]

def row : EffRow :=
  [[.field "f", .payload "Some" "v", .index "i"], [.range "i" "j"], [.page "i", .index "j"],
    [.index "j"], [.measure "len"], [.part .last], [.part .next]].map (ent .writes "a")

abbrev setting (op : Option String) : StateSetting :=
  { StateProbe.stSetting with rowWrites := fun _ => entries, rowOp := fun _ => op }

def given (op : Option String) (i j : String) : CallInfo (setting op) :=
  { callee := "put", refs := [("a", "&p")], values := [("i", i), ("j", j)], result := "r",
    resultTy := RelProbe.u64, site := "call",
    contract := { params := ["a", "i", "j"], result := "r", requires := [], ensures := [] } }

def targets : List CodePath := [loc "p" [.index "k"], loc "q" []]

def boundary (es : EffRow) := bnd [refP "a", valP "i", valP "j"] es

def actuals (op : Option String) (i j : String) :=
  expanded (boundary row) (fun _ _ => targets) entries (callWrites (setting op) (given op i j))

def effects (body : Bool) (es : EffRow) (i j : String) :=
  let args := [CallArg.ref targets, .byValue false none [] i, .byValue false none [] j]
  (((boundary es).substRow args).filter (·.access.write)).map (observed body id)

#guard (boundary row).regionsRead (setting none) "put"
#guard (actuals none "0" "k").length == 14
#guard actuals none "0" "k" == effects true row "0" "k"
#guard actuals none "k" "k" == effects true row "k" "k"
#guard actuals (some "take_back") "0" "k" == effects false row "0" "k"
#guard actuals (some "place_back") "0" "k" != effects true row "0" "k"
#guard actuals none "0" "k" != effects true row "k" "0"
#guard actuals none "0" "k" != effects true row.tail "0" "k"
#guard actuals none "0" "k" != effects true (ent .reads "a" [.index "j"] :: row.tail) "0" "k"

-- The older comparison checks only position kinds, even on a page.
#guard ((actuals none "0" "k").zip (effects true row "k" "0")).all fun (a, b) =>
  a.2.root == b.2.root && b.2.isAt a.2.steps true

open Probe.Concurrency

def ops := bnd [refP "p", valP "x", valP "y", valP "z"] [ent .writes "p" []]

def args : List CallArg :=
  [.ref [loc "cell"], .byValue true (some (loc "box" [.field "data"])) [loc "i"] "v",
    .byValue false (some (loc "copy")) [] "w", .byValue false none [loc "i"] "k"]

-- The evaluation record, the state list and the argument list above are
-- written independently. The two reads of i come from different operands.
private def evaluatedAt : Nat → Option Operand
  | 1 => some ⟨"x", true, some ("box", [.field "data"]), [("i", [])]⟩
  | 2 => some ⟨"y", false, some ("copy", []), []⟩
  | 3 => some ⟨"z", false, none, [("i", [])]⟩
  | _ => none

private def accesses : List ValueAccess :=
  [⟨"x", "box", [.field "data"], true⟩, ⟨"x", "i", [], false⟩,
   ⟨"y", "copy", [], false⟩, ⟨"z", "i", [], false⟩]

private def mark (xs : List ValueAccess) : CallInfo (setting none) :=
  { callee := "mark", refs := [("p", "&cell")], values := [("x", "v"), ("y", "w"), ("z", "k")],
    valueAccesses := xs, result := "r", resultTy := RelProbe.u64, site := "call",
    contract := { params := ["p", "x", "y", "z"], result := "r", requires := [], ensures := [] } }

private def sourceCode (p : SourcePlace) := loc p.1 (p.2.map SStep.code)

private theorem complete : Evaluated ops (mark accesses) args sourceCode evaluatedAt where
  atArg
    | 0 => by intro m p os v; exact nofun
    | 1 => ⟨rfl, "v", rfl⟩
    | 2 => ⟨rfl, "w", rfl⟩
    | 3 => ⟨rfl, "k", rfl⟩
    | _ + 4 => by intro m p os v; exact nofun
  listed := rfl

example : (mark accesses).valueAccesses.map (valueEffect ops sourceCode) = byValueEffects args :=
  valueAccesses_eq complete

private theorem wrongCount (xs : List ValueAccess) (bad : xs.length ≠ accesses.length) :
    ¬ Evaluated ops (mark xs) args sourceCode evaluatedAt := by
  intro h
  exact bad (congrArg List.length (h.listed.trans complete.listed.symm))

example : ¬ Evaluated ops (mark accesses.tail) args sourceCode evaluatedAt :=
  wrongCount _ (by decide)

example : ¬ Evaluated ops (mark (accesses.eraseIdx 1)) args sourceCode evaluatedAt :=
  wrongCount _ (by decide)

example : ¬ Evaluated ops (mark (accesses ++ accesses.drop 3)) args sourceCode evaluatedAt :=
  wrongCount _ (by decide)

def locate (_ : Nat) (p : CodePath) : Option (Located String) :=
  match p.root with
  | .binding "cell" => some { place := "cell", cell := some 0, forwarded := true }
  | .binding "box" => if p.steps.isEmpty then some { place := "box" } else none
  | .binding "copy" => some { place := "copy" }
  | _ => none

def places (as : List CallArg) :=
  (callFootprint ops "mark" as locate).map fun (i, a) => (i, a.use, a.place)

def expected : List (Nat × Use × Option String) :=
  [(0, .callWrite 0 "mark" "p", some "cell"), (1, .consume, some "box"), (1, .read, none),
    (2, .read, some "copy"), (3, .read, none)]

#guard places args == expected
#guard places (args.set 1 (.byValue true none [loc "i"] "v")) != expected
#guard places (args.set 3 (.byValue false none [] "k")) != expected
#guard places (args.set 3 (.byValue false none [loc "i", loc "i"] "k")) != expected
#guard (markingJudges false).cellAcc .loop ((places args).map (·.2.1)) 0 == some (.mark "k")
#guard (markingJudges false).cellAcc .loop [.write] 0 == none

-- EFF-2 and PAR-1 before the pair comparison. The same path occurs
-- twice under one formal and once under another, after a value operand.
private def repeated :=
  let b := bnd [valP "x", refP "a", refP "b"] [ent .reads "a" [], ent .writes "b" []]
  let p := loc "cell"
  let as := [CallArg.byValue false none [] "v", .ref [p, p], .ref [p]]
  (callFootprint b "put" as (fun i _ =>
    some { place := "cell", cell := some 7, forwarded := true, onlyOld := i == 1 })).map
    fun (i, a) => (i, a.use)

#guard repeated == [(1, .cellRead 7 true), (1, .cellRead 7 true), (2, .callWrite 7 "put" "b")]

end ActualPlaces
#print axioms Kernel.CallPlaces.writesListed
#print axioms Kernel.CallPlaces.contributed

-- An entry that names a position the call is not given makes no write.
#guard (ActualPlaces.given none "0" "k").actualWrite id ("a", { path := [.index "k"] }) == none
#guard (ActualPlaces.given none "0" "k").actualWrite id ("a", { path := [], selection := .interval "i" "k" }) == none
#guard ((ActualPlaces.given none "0" "k").actualWrite id ("a", { path := [.index "i"] })).isSome
