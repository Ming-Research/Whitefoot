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

end ActualPlaces
#print axioms Kernel.CallPlaces.writesListed
