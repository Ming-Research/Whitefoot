import Lean.Data.Json

/-!
# Reading the conformance cases

The cases of `../tests/conformance/manifest.jsonl`, as `lake exe syntax`,
`lake exe runs` and `lake exe reader` read them: one JSON object a line, beside blank lines and
comment lines that start with `#`.
-/

namespace Conformance

/-- One case: its id, its source relative to the repository, the kind its
expectation names, the exit status a run case's expectation names, and the
rule of each rejection its expectation names, in order. `span` is the byte
range an expectation pins for its one rejection, and `places` the record and
the range of each diagnostic where an expectation lists them. -/
structure Case where
  id : String
  source : String
  rules : List String
  multiple : Bool
  kind : String
  exit : Option Int := none
  rejections : List String
  span : Option (Nat × Nat) := none
  places : List (Nat × Nat × Nat) := []

/-- A line of the manifest, or why it is not a case. The case's source is the
file `cases/<id>.wf`, or for a module program the directory `cases/<id>`. -/
def parseLine (line : String) : IO (Except String Case) := do
  let read : Except String Case := do
    let j ← Lean.Json.parse line
    let id ← j.getObjValAs? String "id"
    let rules ← j.getObjValAs? (List String) "rules"
    let expect ← j.getObjVal? "expect"
    let kind ← expect.getObjValAs? String "kind"
    let exit ← if kind == "run" then some <$> expect.getObjValAs? Int "exit" else pure none
    let multiple := (expect.getObjVal? "diagnostics").toOption.isSome
    let rejections ←
      if multiple then do
        let ds ← expect.getObjValAs? (Array Lean.Json) "diagnostics"
        ds.toList.mapM fun d => d.getObjValAs? String "rule"
      else if kind == "reject" then do
        let rule ← expect.getObjValAs? String "rule"
        pure [rule]
      else if kind == "run" || kind == "accept" then pure []
      else throw s!"unknown verdict {kind}"
    let places ←
      if multiple then do
        let ds ← expect.getObjValAs? (Array Lean.Json) "diagnostics"
        ds.toList.mapM fun d => do
          return (← d.getObjValAs? Nat "source_ordinal", ← d.getObjValAs? Nat "byte_start", ← d.getObjValAs? Nat "byte_end")
      else pure []
    let span ← match expect.getObjVal? "span" with
      | .ok s => do pure (some (← s.getObjValAs? Nat "start", ← s.getObjValAs? Nat "end"))
      | .error _ => pure none
    pure { id, source := s!"tests/conformance/cases/{id}", rules, kind, exit, multiple, rejections, span, places }
  match read with
  | .error e => return .error s!"a manifest line is not a case ({e}): {line}"
  | .ok c =>
    if ← System.FilePath.isDir s!"../{c.source}" then return .ok c
    return .ok { c with source := c.source ++ ".wf" }

/-- The manifest's cases, or the first line that is not one. -/
def load : IO (Except String (List Case)) := do
  let mut cases : Array Case := #[]
  for line in (← IO.FS.readFile "../tests/conformance/manifest.jsonl").splitOn "\n" do
    if line.toList.all Char.isWhitespace || line.startsWith "#" then continue
    match ← parseLine line with
    | .ok c => cases := cases.push c
    | .error e => return .error e
  return .ok cases.toList

end Conformance
