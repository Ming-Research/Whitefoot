import Lean.Data.Json

/-!
# Reading the overlaid verdict table

The table `.github/check-spec-next.py --overlay FILE` writes: one JSON line
for each case of the redesigned language's verdict table, the manifest with
the draft's ledger laid over it (`spec/next/README.md`, "The overlay"). The
script defines the table; `lake exe syntax` and `lake exe runs` read it here
and keep no map or ledger logic of their own.
-/

namespace Overlay

/-- One case of the table: its id, its source relative to the repository, the
kind its expectation names, whether it still owes a ledger entry, and for
each rejection its expectation names the ids that rejection's rule may
become. -/
structure Case where
  id : String
  source : String
  kind : String
  owed : Bool
  rejections : List (List String)

/-- A line of the table, or why it is not one. -/
def parseLine (line : String) : Except String Case := do
  let j ← Lean.Json.parse line
  let id ← j.getObjValAs? String "id"
  let source ← j.getObjValAs? String "source"
  let kind := ((j.getObjVal? "expect").toOption.bind fun e => (e.getObjValAs? String "kind").toOption).getD ""
  let owed ← j.getObjValAs? Bool "owed"
  let named ← j.getObjValAs? (Array Lean.Json) "rejections"
  let rejections ← named.toList.mapM fun r => do
    let rules ← r.getObjValAs? (Array String) "rules"
    pure rules.toList
  pure { id, source, kind, owed, rejections }

/-- The table's cases, or the first line that is not one. -/
def parse (text : String) : Except String (List Case) :=
  ((text.splitOn "\n").filter fun l => !l.toList.all Char.isWhitespace).mapM fun line =>
    match parseLine line with
    | .ok c => .ok c
    | .error e => .error s!"an overlay line is not a case ({e}): {line}"

/-- The table in the file at `path`. -/
def readFile (path : System.FilePath) : IO (Except String (List Case)) := do
  return parse (← IO.FS.readFile path)

end Overlay
