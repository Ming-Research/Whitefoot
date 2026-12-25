import Lean.Data.Json

/-!
# Reading the overlaid verdict table

The table `.github/check-spec-next.py --overlay FILE` writes: one JSON line
for each case of the redesigned language's verdict table, the manifest with
the draft's ledger and ready lines laid over it (`spec/next/README.md`, "The overlay"). The
script defines the table; `lake exe syntax` and `lake exe runs` have it
written and read it here (`load`), and keep no map or ledger logic of their
own.
-/

namespace Overlay

/-- One case of the table: its id, its source relative to the repository, the
kind its expectation names, the exit status a run case's expectation names,
whether it still owes a ledger or ready line, and for each rejection its expectation
names the ids that rejection's rule may become. -/
structure Case where
  id : String
  source : String
  kind : String
  exit : Option Int := none
  owed : Bool
  rejections : List (List String)

/-- A line of the table, or why it is not one. -/
def parseLine (line : String) : Except String Case := do
  let j ← Lean.Json.parse line
  let id ← j.getObjValAs? String "id"
  let source ← j.getObjValAs? String "source"
  let expect := (j.getObjVal? "expect").toOption
  let kind := (expect.bind fun e => (e.getObjValAs? String "kind").toOption).getD ""
  let exit := expect.bind fun e => (e.getObjValAs? Int "exit").toOption
  let owed ← j.getObjValAs? Bool "owed"
  let named ← j.getObjValAs? (Array Lean.Json) "rejections"
  let rejections ← named.toList.mapM fun r => do
    let rules ← r.getObjValAs? (Array String) "rules"
    pure rules.toList
  pure { id, source, kind, exit, owed, rejections }

/-- The table's cases, or the first line that is not one. -/
def parse (text : String) : Except String (List Case) :=
  ((text.splitOn "\n").filter fun l => !l.toList.all Char.isWhitespace).mapM fun line =>
    match parseLine line with
    | .ok c => .ok c
    | .error e => .error s!"an overlay line is not a case ({e}): {line}"

/-- The table in the file at `path`. -/
def readFile (path : System.FilePath) : IO (Except String (List Case)) := do
  return parse (← IO.FS.readFile path)

/-- The script that writes the table, from `proof/`, where the programs run. -/
def writer : String := "../.github/check-spec-next.py"

/-- The table as the checkout's script writes it now, from the checkout's
manifest, ledger and ready lines, or why there is none. -/
def load : IO (Except String (List Case)) := do
  let (_, path) ← IO.FS.createTempFile
  let out ← IO.Process.output { cmd := "python3", args := #["-B", writer, "--overlay", path.toString] }
  if out.exitCode != 0 then
    IO.FS.removeFile path
    return .error s!"{writer} --overlay exited with {out.exitCode}: {out.stderr}"
  let cases ← readFile path
  IO.FS.removeFile path
  return cases

end Overlay
