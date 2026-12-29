import Whitefoot.CallPlaces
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

end ActualPlaces
